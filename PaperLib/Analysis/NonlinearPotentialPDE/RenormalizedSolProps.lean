/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedTestFunc

import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Distribution.TestFunction.Approximation

/-!
# Structural Properties of Nonnegative Renormalized `p`-Laplace Solutions

This module establishes the foundational capacity-vanishing and PDE properties of nonnegative
renormalized $p$-Laplace solutions (`IsRenormalizedPLaplaceSol p Ω μ u`) for $1 < p \le N$ on a
bounded open domain $\Omega \subseteq \mathbb{R}^N$ with $\mu(\Omega) < \infty$.

## Main declarations

* `TauCeti.PDE.measure_eq_zero_of_tendsto_grad_zero`: capacity-vanishing criterion for finite
  $p$-capacity diffuse measures via Egorov's theorem and $C_c^\infty$ mollification.
* `TauCeti.PDE.ae_eq_zero_of_hasWeakDirichletGrad_grad_ae_zero`: zero-gradient vanishing
  $\nu$-a.e. for finite $p$-capacity diffuse measures $\nu$.
* `TauCeti.PDE.CleanRenormalizedSol`, `TauCeti.PDE.exists_cleanRenormalizedSol`: bundled clean
  nonnegative witness properties (nonnegativity $\nu$-a.e., vanishing of `lamNeg`, level-set
  gradient vanishing, linear truncation energy bound, $\mu_0$-a.e. finiteness, simplified
  truncated equation, weak $p$-supersolution inequality, $L^1$ flux integrability, and the
  distributional PDE against $C_c^1(\Omega)$).
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Capacity-Vanishing Criterion for `p`-Capacity Diffuse Measures -/

section CapacityVanishing

variable {N : ℕ}

/-- If `ν` is finite and `p`-capacity diffuse on an open set `Ω` (`1 ≤ p`), and a measurable set
`E ⊆ Ω` can be dominated `ν`-a.e. at height `c > 0` by `W_0^{1,p}(Ω)` functions whose gradients
have arbitrarily small `L^p(Ω)` norm, then `ν E = 0`. -/
theorem measure_eq_zero_of_tendsto_grad_zero {p : ℝ} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (ν.restrict Ω)]
    (hν_diff : IsPCapDiffuseOn p Ω ν)
    {E : Set (EuclideanSpace ℝ (Fin N))} (hEm : MeasurableSet E) (hEΩ : E ⊆ Ω)
    {c : ℝ} (hc : 0 < c)
    (hseq : ∀ η : ℝ≥0∞, 0 < η →
      ∃ (w : EuclideanSpace ℝ (Fin N) → ℝ)
        (gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
        HasWeakDirichletGrad p Ω w gw ∧
        (∀ᵐ x ∂(ν.restrict Ω), x ∈ E → c ≤ w x) ∧
        ∫⁻ x in Ω, ‖gw x‖ₑ ^ p ∂volume < η) :
    ν E = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  set U : Opens (EuclideanSpace ℝ (Fin N)) := Opens.interior Ω
  have hUeq : (U : Set (EuclideanSpace ℝ (Fin N))) = Ω := hΩ.interior_eq
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add]
  have hstep : ∀ k : ℕ, ∃ F : Set (EuclideanSpace ℝ (Fin N)),
      MeasurableSet F ∧ F ⊆ E ∧
      ν (E \ F) ≤ ((ε : ℝ≥0∞) / 2) * (2⁻¹ : ℝ≥0∞) ^ k ∧
      MeasureTheory.relSobolevCapacity volume p F U ≤ ((k : ℝ≥0∞) + 1)⁻¹ := fun k ↦ by
    set δk : ℝ≥0∞ := ((ε : ℝ≥0∞) / 2) * (2⁻¹ : ℝ≥0∞) ^ k
    have hδk_pos : 0 < δk := by
      refine ENNReal.mul_pos (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne'
        ENNReal.ofNat_ne_top).ne' ?_
      exact (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) k).ne'
    set target : ℝ≥0∞ := (((k : ℝ≥0∞) + 1)⁻¹) ^ (1 / p)
    have htarg_pos : 0 < target := ENNReal.rpow_pos
      (ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩))
      (ENNReal.inv_ne_top.mpr (by simp))
    set Csc : ℝ≥0∞ := ENNReal.ofReal (2 / c)
    have hCsc_pos : 0 < Csc := ENNReal.ofReal_pos.mpr (div_pos two_pos hc)
    have hCsc_top : Csc ≠ ⊤ := ENNReal.ofReal_ne_top
    set η' : ℝ≥0∞ := target / (3 * Csc)
    have hη'_pos : 0 < η' :=
      ENNReal.div_pos htarg_pos.ne' (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hCsc_top)
    have hη'_top : η' ≠ ⊤ := by
      refine ENNReal.div_ne_top ?_ (ENNReal.mul_pos (by norm_num) hCsc_pos.ne').ne'
      exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp0.le)
        (ENNReal.inv_ne_top.mpr (by simp))
    set η : ℝ≥0∞ := η' ^ p
    have hη_pos : 0 < η := ENNReal.rpow_pos hη'_pos hη'_top
    obtain ⟨w, gw, hw_wdg, hw_ge, hgw_lt⟩ := hseq η hη_pos
    rcases hasWeakDirichletGrad_iff.mp hw_wdg with
      ⟨_, _, hgw_lp, _, φSeq, hSeq, _, hφg, hqe⟩
    have hφ_ae := hqe ν inferInstance hν_diff
    obtain ⟨t, ht_m, ht_le, ht_unif⟩ := tendstoUniformlyOn_of_ae_tendsto'
      (fun j ↦ (hSeq j).1.continuous.aestronglyMeasurable) hφ_ae hδk_pos
    set N₀ := toMeasurable (ν.restrict Ω) {x | x ∈ E ∧ ¬ c ≤ w x}
    have hN₀_m : MeasurableSet N₀ := measurableSet_toMeasurable _ _
    have hN₀_zero : (ν.restrict Ω) N₀ = 0 := by
      rw [measure_toMeasurable]
      have hsub : {x | x ∈ E ∧ ¬ c ≤ w x} ⊆ {x | ¬ (x ∈ E → c ≤ w x)} := fun x hx h ↦ hx.2 (h hx.1)
      exact measure_mono_null hsub (ae_iff.mp hw_ge)
    set F := E \ (t ∪ N₀)
    have hFm : MeasurableSet F := hEm.diff (ht_m.union hN₀_m)
    have hFE : F ⊆ E := sdiff_subset
    have hdiff_le : ν (E \ F) ≤ δk := by
      have hsub : E \ F ⊆ t ∪ N₀ := fun x ⟨hxE, hxF⟩ ↦ by_contra fun h ↦ hxF ⟨hxE, h⟩
      calc ν (E \ F) = (ν.restrict Ω) (E \ F) := by
            rw [Measure.restrict_apply (hEm.diff hFm),
              inter_eq_left.mpr (sdiff_subset.trans hEΩ)]
        _ ≤ (ν.restrict Ω) (t ∪ N₀) := measure_mono hsub
        _ ≤ (ν.restrict Ω) t + (ν.restrict Ω) N₀ := measure_union_le t N₀
        _ ≤ δk + 0 := add_le_add ht_le hN₀_zero.le
        _ = δk := add_zero δk
    have hc4 : 0 < c / 4 := by linarith
    have hev1 : ∀ᶠ j in atTop, ∀ x ∈ tᶜ, dist (w x) (φSeq j x) < c / 4 :=
      Metric.tendstoUniformlyOn_iff.mp ht_unif (c / 4) hc4
    have hev2 : ∀ᶠ j in atTop,
        eLpNorm (fun x ↦ gradient (φSeq j) x - gw x) (ENNReal.ofReal p) (volume.restrict Ω) < η' :=
      hφg.eventually (gt_mem_nhds hη'_pos)
    obtain ⟨j₀, hj₁, hj₂⟩ := (hev1.and hev2).exists
    set K := tsupport (φSeq j₀)
    have hK_comp : IsCompact K := (hSeq j₀).2.1
    obtain ⟨δ₁, hδ₁_pos, hδ₁_comp⟩ := hK_comp.exists_isCompact_cthickening
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := hK_comp.exists_cthickening_subset_open hΩ (hSeq j₀).2.2
    set δ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    have hct_comp : IsCompact (cthickening δ K) :=
      hδ₁_comp.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_left _ _) K)
    have hct_sub : cthickening δ K ⊆ (U : Set (EuclideanSpace ℝ (Fin N))) := by
      rw [hUeq]; exact (cthickening_mono (min_le_right _ _) K).trans hδ₂_sub
    have hvol_lt : volume (cthickening δ K) < ⊤ := hct_comp.measure_lt_top
    set V := (volume (cthickening δ K)) ^ (1 / p)
    have hV_top : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp0.le) hvol_lt.ne
    have hε_ex : ∃ εs : ℝ, 0 < εs ∧ εs ≤ c / 4 ∧ ENNReal.ofReal εs * V ≤ η' := by
      rcases eq_or_ne V 0 with hV0 | hV0
      · exact ⟨c / 4, hc4, le_rfl, by simp [hV0]⟩
      · set qE := η' / V
        have hqE_pos : 0 < qE := ENNReal.div_pos hη'_pos.ne' hV_top
        have hqE_top : qE ≠ ⊤ := ENNReal.div_ne_top hη'_top hV0
        set εs := min (c / 4) qE.toReal
        have hεs_pos : 0 < εs := lt_min hc4 (ENNReal.toReal_pos hqE_pos.ne' hqE_top)
        refine ⟨εs, hεs_pos, min_le_left _ _, ?_⟩
        calc ENNReal.ofReal εs * V ≤ ENNReal.ofReal qE.toReal * V :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) le_rfl
          _ = qE * V := by rw [ENNReal.ofReal_toReal hqE_top]
          _ = η' := ENNReal.div_mul_cancel hV0 hV_top
    obtain ⟨εs, hεs_pos, hεs_c4, hεs_V⟩ := hε_ex
    obtain ⟨ψ₀, hψ₀_supp, hψ₀_dist⟩ :=
      (hSeq j₀).1.exists_testFunction_dist_le_and_dist_fderiv_le hK_comp subset_rfl hδ_pos
        hct_sub hεs_pos
    set ψ : 𝓓(U, ℝ) := (2 / c) • ψ₀
    have hψ_ge : ∀ x ∈ F, 1 ≤ ψ x := fun x hxF ↦ by
      have hxE : x ∈ E := hxF.1
      have hxt : x ∈ tᶜ := fun h ↦ hxF.2 (Or.inl h)
      have hxw : c ≤ w x := by_contra fun h ↦
        hxF.2 (Or.inr (subset_toMeasurable (ν.restrict Ω) _ ⟨hxE, h⟩))
      have h1 : |w x - φSeq j₀ x| < c / 4 := by
        simpa [Real.dist_eq] using hj₁ x hxt
      have h2 : |ψ₀ x - φSeq j₀ x| ≤ εs := by
        simpa [Real.dist_eq] using (hψ₀_dist x).1
      have hψ₀_lo : c / 2 ≤ ψ₀ x := by
        linarith [(abs_lt.mp h1).2, (abs_le.mp h2).1, hεs_c4]
      change 1 ≤ (2 / c) * ψ₀ x
      calc (1 : ℝ) = (2 / c) * (c / 2) := by field_simp [hc.ne']
        _ ≤ (2 / c) * ψ₀ x := mul_le_mul_of_nonneg_left hψ₀_lo (by positivity)
    have hgw_eLp : eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω) ≤ η' := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 ENNReal.ofReal_ne_top
        hgw_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      calc (∫⁻ x in Ω, ‖gw x‖ₑ ^ p ∂volume) ^ (1 / p)
          ≤ η ^ (1 / p) := ENNReal.rpow_le_rpow hgw_lt.le (one_div_nonneg.mpr hp0.le)
        _ = η' := by
            dsimp only [η]
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    have hdiff_eLp : eLpNorm (fun x ↦ gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x -
        gradient (φSeq j₀) x) (ENNReal.ofReal p) (volume.restrict Ω) ≤ η' := by
      have hgm1 : AEStronglyMeasurable (gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ))
          (volume.restrict Ω) :=
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((ψ₀.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero)).aestronglyMeasurable
            |>.restrict
      have hgm2 : AEStronglyMeasurable (gradient (φSeq j₀)) (volume.restrict Ω) :=
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((hSeq j₀).1.continuous_fderiv one_ne_zero)).aestronglyMeasurable.restrict
      have hsub_m : AEStronglyMeasurable
          (fun x ↦ gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x - gradient (φSeq j₀) x)
          (volume.restrict Ω) := hgm1.sub hgm2
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 ENNReal.ofReal_ne_top hsub_m,
        ENNReal.toReal_ofReal hp0.le]
      have hsupp_ct : Function.support (fun x ↦
          ‖gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x - gradient (φSeq j₀) x‖ₑ ^ p) ⊆
          cthickening δ K := fun x hx ↦ by_contra fun hnot ↦ hx <| by
        have h1 : fderiv ℝ (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦
            hnot (hψ₀_supp (tsupport_fderiv_subset ℝ h))
        have h2 : fderiv ℝ (φSeq j₀) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦
            hnot (self_subset_cthickening K (tsupport_fderiv_subset ℝ h))
        simp [gradient, h1, h2, ENNReal.zero_rpow_of_pos hp0]
      have hlint_le : ∫⁻ x in Ω, ‖gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x -
          gradient (φSeq j₀) x‖ₑ ^ p ∂volume ≤
            ENNReal.ofReal εs ^ p * volume (cthickening δ K) := by
        calc ∫⁻ x in Ω, ‖gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x -
              gradient (φSeq j₀) x‖ₑ ^ p ∂volume
            ≤ ∫⁻ x, ‖gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x -
              gradient (φSeq j₀) x‖ₑ ^ p ∂volume := setLIntegral_le_lintegral _ _
          _ = ∫⁻ x in cthickening δ K, ‖gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x -
              gradient (φSeq j₀) x‖ₑ ^ p ∂volume :=
                (setLIntegral_eq_of_support_subset hsupp_ct).symm
          _ ≤ ∫⁻ _ in cthickening δ K, ENNReal.ofReal εs ^ p ∂volume := by
                refine setLIntegral_mono' isClosed_cthickening.measurableSet fun x _ ↦ ?_
                refine ENNReal.rpow_le_rpow ?_ hp0.le
                rw [← ofReal_norm]
                refine ENNReal.ofReal_le_ofReal ?_
                have hng : ‖gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x -
                    gradient (φSeq j₀) x‖ =
                    dist (fderiv ℝ (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x)
                      (fderiv ℝ (φSeq j₀) x) := by
                  rw [dist_eq_norm, gradient, gradient, ← map_sub,
                    LinearIsometryEquiv.norm_map]
                rw [hng]; exact (hψ₀_dist x).2
          _ = ENNReal.ofReal εs ^ p * volume (cthickening δ K) := by
                rw [setLIntegral_const]
      calc (∫⁻ x in Ω, ‖gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x -
              gradient (φSeq j₀) x‖ₑ ^ p ∂volume) ^ (1 / p)
          ≤ (ENNReal.ofReal εs ^ p * volume (cthickening δ K)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hlint_le (one_div_nonneg.mpr hp0.le)
        _ = ENNReal.ofReal εs * V := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
              ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
        _ ≤ η' := hεs_V
    have hψ₀_eLp : eLpNorm (gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
        (volume.restrict Ω) ≤ 3 * η' := by
      have hp1E : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
      have hdecomp : gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) =
          (fun x ↦ gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x - gradient (φSeq j₀) x) +
          ((fun x ↦ gradient (φSeq j₀) x - gw x) + gw) := by
        ext x; simp
      rw [hdecomp]
      calc eLpNorm _ (ENNReal.ofReal p) (volume.restrict Ω)
          ≤ eLpNorm (fun x ↦ gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x -
              gradient (φSeq j₀) x) (ENNReal.ofReal p) (volume.restrict Ω) +
            eLpNorm ((fun x ↦ gradient (φSeq j₀) x - gw x) + gw)
              (ENNReal.ofReal p) (volume.restrict Ω) := eLpNorm_add_le hp1E
        _ ≤ eLpNorm (fun x ↦ gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x -
              gradient (φSeq j₀) x) (ENNReal.ofReal p) (volume.restrict Ω) +
            (eLpNorm (fun x ↦ gradient (φSeq j₀) x - gw x)
              (ENNReal.ofReal p) (volume.restrict Ω) +
             eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω)) :=
              add_le_add le_rfl (eLpNorm_add_le hp1E)
        _ ≤ η' + (η' + η') := add_le_add hdiff_eLp (add_le_add hj₂.le hgw_eLp)
        _ = 3 * η' := by ring
    have hψ_eLp : eLpNorm (gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
        (volume.restrict Ω) ≤ target := by
      have hgrad_smul : gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) =
          (2 / c) • gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) := by
        ext x
        have hfd : fderiv ℝ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x =
            (2 / c) • fderiv ℝ (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x := by
          change fderiv ℝ (fun y ↦ (2 / c) • (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ) y) x = _
          exact fderiv_const_smul
            ((ψ₀.contDiff.of_le (by simp)).differentiable one_ne_zero x) (2 / c)
        simp [gradient, hfd]
      rw [hgrad_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
      calc Csc * eLpNorm (gradient (ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
            (volume.restrict Ω)
          ≤ Csc * (3 * η') := mul_le_mul_of_nonneg_left hψ₀_eLp zero_le
        _ = (3 * Csc) * (target / (3 * Csc)) := by ring
        _ = target := ENNReal.mul_div_cancel (ENNReal.mul_pos (by norm_num) hCsc_pos.ne').ne'
              (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hCsc_top)
    have hcap_le : MeasureTheory.relSobolevCapacity volume p F U ≤ ((k : ℝ≥0∞) + 1)⁻¹ := by
      have hgm : AEStronglyMeasurable (gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ))
          (volume.restrict Ω) :=
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((ψ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero)).aestronglyMeasurable
            |>.restrict
      have hlint : ∫⁻ x in (U : Set (EuclideanSpace ℝ (Fin N))),
          ‖gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ₑ ^ p ∂volume =
          eLpNorm (gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
            (volume.restrict Ω) ^ p := by
        rw [hUeq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 ENNReal.ofReal_ne_top hgm,
          ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          ENNReal.rpow_one]
      calc MeasureTheory.relSobolevCapacity volume p F U
          ≤ ∫⁻ x in (U : Set (EuclideanSpace ℝ (Fin N))),
              ‖gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ₑ ^ p ∂volume :=
            MeasureTheory.relSobolevCapacity_le_lintegral volume p hψ_ge
        _ = eLpNorm (gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
              (volume.restrict Ω) ^ p := hlint
        _ ≤ target ^ p := ENNReal.rpow_le_rpow hψ_eLp hp0.le
        _ = ((k : ℝ≥0∞) + 1)⁻¹ := by
            dsimp only [target]
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    exact ⟨F, hFm, hFE, hdiff_le, hcap_le⟩
  choose F hFm hFE hFdiff hFcap using hstep
  set Fint := ⋂ k : ℕ, F k
  have hFint_m : MeasurableSet Fint := MeasurableSet.iInter hFm
  have hFint_sub : Fint ⊆ E := (iInter_subset F 0).trans (hFE 0)
  have hcap_zero : MeasureTheory.relSobolevCapacity volume p Fint U = 0 := by
    refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun a ha _ ↦ ?_)
    rw [zero_add]
    obtain ⟨k, hk⟩ := exists_nat_gt ((a : ℝ)⁻¹)
    have hka : (a : ℝ≥0∞)⁻¹ ≤ (k : ℝ≥0∞) + 1 := by
      have h1 : (a : ℝ)⁻¹ ≤ (k : ℝ) + 1 := by linarith
      have h2 : ENNReal.ofReal (a : ℝ)⁻¹ ≤ ENNReal.ofReal ((k : ℝ) + 1) :=
        ENNReal.ofReal_le_ofReal h1
      rw [ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.mpr ha), ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one] at h2
      exact h2
    calc MeasureTheory.relSobolevCapacity volume p Fint U
        ≤ MeasureTheory.relSobolevCapacity volume p (F k) U :=
          MeasureTheory.relSobolevCapacity_mono_set volume p (iInter_subset F k) U
      _ ≤ ((k : ℝ≥0∞) + 1)⁻¹ := hFcap k
      _ ≤ ((a : ℝ≥0∞)⁻¹)⁻¹ := ENNReal.inv_le_inv.mpr hka
      _ = (a : ℝ≥0∞) := inv_inv _
  have hν_Fint : ν Fint = 0 :=
    isPCapDiffuseOn_iff.mp hν_diff Fint hFint_m (hFint_sub.trans hEΩ)
      (le_antisymm ((MeasureTheory.relSobolevOuterCapacity_le_relSobolevCapacity volume p
        Fint U).trans_eq hcap_zero) zero_le)
  have hE_cov : E ⊆ Fint ∪ ⋃ k : ℕ, E \ F k := fun x hxE ↦ by
    by_cases h : x ∈ Fint
    · exact Or.inl h
    · rw [mem_iInter] at h; push Not at h
      rcases h with ⟨k, hk⟩
      exact Or.inr (mem_iUnion.mpr ⟨k, hxE, hk⟩)
  calc ν E ≤ ν (Fint ∪ ⋃ k : ℕ, E \ F k) := measure_mono hE_cov
    _ ≤ ν Fint + ν (⋃ k : ℕ, E \ F k) := measure_union_le _ _
    _ ≤ 0 + ∑' k : ℕ, ν (E \ F k) := by rw [hν_Fint]; exact add_le_add le_rfl (measure_iUnion_le _)
    _ = ∑' k : ℕ, ν (E \ F k) := zero_add _
    _ ≤ ∑' k : ℕ, ((ε : ℝ≥0∞) / 2) * (2⁻¹ : ℝ≥0∞) ^ k := tsum_le_tsum hFdiff
    _ = ((ε : ℝ≥0∞) / 2) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
    _ = ((ε : ℝ≥0∞) / 2) * 2 := by rw [ENNReal.tsum_geometric_two]
    _ = (ε : ℝ≥0∞) := ENNReal.div_mul_cancel (by norm_num) ENNReal.ofNat_ne_top

/-- If `w` has weak Dirichlet gradient `gw` on open `Ω` (`1 ≤ p`) and `gw = 0` a.e. on `Ω`,
then `w = 0` `ν`-a.e. on `Ω` for every finite `p`-capacity diffuse measure `ν`. -/
theorem ae_eq_zero_of_hasWeakDirichletGrad_grad_ae_zero {p : ℝ} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) (hgw : gw =ᵐ[volume.restrict Ω] 0)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (ν.restrict Ω)]
    (hν_diff : IsPCapDiffuseOn p Ω ν) :
    w =ᵐ[ν.restrict Ω] 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases hasWeakDirichletGrad_iff.mp hw with ⟨_, _, _, _, φSeq, hSeq, _, _, hqe⟩
  have hφ_ae := hqe ν inferInstance hν_diff
  have hw_asm : AEStronglyMeasurable w (ν.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun j ↦ (hSeq j).1.continuous.aestronglyMeasurable) hφ_ae
  set w' := hw_asm.mk w
  have hw'_m : Measurable w' := hw_asm.stronglyMeasurable_mk.measurable
  have hw'_ae : w =ᵐ[ν.restrict Ω] w' := hw_asm.ae_eq_mk
  have hgw_int : ∫⁻ x in Ω, ‖gw x‖ₑ ^ p ∂volume = 0 := by
    calc ∫⁻ x in Ω, ‖gw x‖ₑ ^ p ∂volume
        = ∫⁻ _ in Ω, (0 : ℝ≥0∞) ∂volume :=
          lintegral_congr_ae (hgw.mono fun x hx ↦ by
            simp [hx, ENNReal.zero_rpow_of_pos hp0])
      _ = 0 := lintegral_zero
  have hpos_zero : ∀ n : ℕ, ν {x | x ∈ Ω ∧ ((n : ℝ) + 1)⁻¹ ≤ w' x} = 0 := fun n ↦ by
    refine measure_eq_zero_of_tendsto_grad_zero hp hΩ hν_diff
      (hΩ.measurableSet.inter (measurableSet_le measurable_const hw'_m))
      (fun _ hx ↦ hx.1) (c := ((n : ℝ) + 1)⁻¹) (by positivity)
      fun η hη ↦ ⟨w, gw, hw, ?_, hgw_int.symm ▸ hη⟩
    filter_upwards [hw'_ae] with x hxw hxE
    rw [hxw]; exact hxE.2
  have hneg_zero : ∀ n : ℕ, ν {x | x ∈ Ω ∧ ((n : ℝ) + 1)⁻¹ ≤ -w' x} = 0 := fun n ↦ by
    have hneg_wdg := hw.smul hp hΩ.measurableSet (-1 : ℝ)
    have hneg_int : ∫⁻ x in Ω, ‖Ω.indicator (fun x ↦ (-1 : ℝ) • gw x) x‖ₑ ^ p ∂volume = 0 := by
      calc ∫⁻ x in Ω, ‖Ω.indicator (fun x ↦ (-1 : ℝ) • gw x) x‖ₑ ^ p ∂volume
          = ∫⁻ _ in Ω, (0 : ℝ≥0∞) ∂volume := by
            refine lintegral_congr_ae ?_
            filter_upwards [hgw, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
            simp [hxΩ, hx, ENNReal.zero_rpow_of_pos hp0]
        _ = 0 := lintegral_zero
    refine measure_eq_zero_of_tendsto_grad_zero hp hΩ hν_diff
      (hΩ.measurableSet.inter (measurableSet_le measurable_const hw'_m.neg))
      (fun _ hx ↦ hx.1) (c := ((n : ℝ) + 1)⁻¹) (by positivity) fun η hη ↦
        ⟨fun x ↦ (-1 : ℝ) * w x, Ω.indicator fun x ↦ (-1 : ℝ) • gw x, hneg_wdg, ?_,
          hneg_int.symm ▸ hη⟩
    filter_upwards [hw'_ae] with x hxw hxE
    simp only [neg_one_mul, hxw]; exact hxE.2
  have hnull : (ν.restrict Ω) {x | w' x ≠ 0} = 0 := by
    have hsub : {x | w' x ≠ 0} ∩ Ω ⊆
        (⋃ n : ℕ, {x | x ∈ Ω ∧ ((n : ℝ) + 1)⁻¹ ≤ w' x}) ∪
        (⋃ n : ℕ, {x | x ∈ Ω ∧ ((n : ℝ) + 1)⁻¹ ≤ -w' x}) := fun x ⟨hne, hxΩ⟩ ↦ by
      have habs : 0 < |w' x| := abs_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_gt (|w' x|⁻¹)
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ |w' x| := by
        rw [inv_le_comm₀ (by positivity) habs]; linarith
      rcases le_or_gt 0 (w' x) with h0 | h0
      · rw [abs_of_nonneg h0] at hinv; exact Or.inl (mem_iUnion.mpr ⟨n, hxΩ, hinv⟩)
      · rw [abs_of_neg h0] at hinv; exact Or.inr (mem_iUnion.mpr ⟨n, hxΩ, hinv⟩)
    rw [Measure.restrict_apply' hΩ.measurableSet]
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff]
    exact ⟨measure_iUnion_null hpos_zero, measure_iUnion_null hneg_zero⟩
  have hw'_zero : w' =ᵐ[ν.restrict Ω] 0 := by
    rw [Filter.EventuallyEq, ae_iff]; exact hnull
  exact hw'_ae.trans hw'_zero

end CapacityVanishing

/-! ### 2. Clean Nonnegative Witness Properties of Renormalized Solutions -/

section CleanSolution

variable {N : ℕ}

private def negTestPhi (t : ℝ) : ℝ :=
  if t < 0 then t ^ 2 / (1 + t ^ 2) else 0

private def negTestPhiDeriv (t : ℝ) : ℝ :=
  if t < 0 then 2 * t / (1 + t ^ 2) ^ 2 else 0

private lemma negTestPhi_zero : negTestPhi 0 = 0 := by simp [negTestPhi]

private lemma negTestPhi_nonneg (t : ℝ) : 0 ≤ negTestPhi t := by
  dsimp only [negTestPhi]; split_ifs with h
  · positivity
  · exact le_rfl

private lemma negTestPhi_le_one (t : ℝ) : negTestPhi t ≤ 1 := by
  dsimp only [negTestPhi]; split_ifs with h
  · rw [div_le_one (by positivity)]; linarith
  · exact zero_le_one

private lemma negTestPhi_eq_zero_iff (t : ℝ) : negTestPhi t = 0 ↔ 0 ≤ t := by
  dsimp only [negTestPhi]; split_ifs with h
  · constructor
    · intro h0
      have hne : t ^ 2 / (1 + t ^ 2) ≠ 0 := div_ne_zero (pow_ne_zero 2 h.ne) (by positivity)
      exact absurd h0 hne
    · intro hge; linarith
  · push Not at h; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

private lemma hasDerivAt_negTestPhi (t : ℝ) : HasDerivAt negTestPhi (negTestPhiDeriv t) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (1 + s ^ 2))
        (((2 * t) * (1 + t ^ 2) - t ^ 2 * (2 * t)) / (1 + t ^ 2) ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + s ^ 2) (0 + 2 * t) t :=
        (hasDerivAt_const t (1 : ℝ)).add h1
      rw [zero_add] at h2
      exact h1.div h2 hpos
    have hsimp : ((2 * t) * (1 + t ^ 2) - t ^ 2 * (2 * t)) / (1 + t ^ 2) ^ 2 =
        negTestPhiDeriv t := by
      simp only [negTestPhiDeriv, hlt, ↓reduceIte]; ring
    rw [← hsimp]
    exact hd.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
      simp [negTestPhi, mem_Iio.mp hs])
  · simp only [negTestPhiDeriv, lt_irrefl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ s : ℝ, s ≠ 0 → ‖s⁻¹ • (negTestPhi s - negTestPhi 0)‖ ≤ |s| := fun s hs ↦ by
      rw [negTestPhi_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      dsimp only [negTestPhi]; split_ifs with h
      · have h1 : (1 : ℝ) ≤ 1 + s ^ 2 := by nlinarith
        rw [abs_div, abs_of_pos (by positivity : 0 < 1 + s ^ 2), abs_pow, sq, ← mul_div_assoc,
          inv_mul_cancel_left₀ (abs_ne_zero.mpr hs)]
        exact div_le_self (abs_nonneg s) h1
      · simp
    have hlim : Tendsto (fun s : ℝ ↦ |s|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuousAt_id.norm.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [Real.norm_eq_abs] using hbound s hs
  · simp only [negTestPhiDeriv, not_lt.mpr hgt.le, ↓reduceIte]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
        simp [negTestPhi, not_lt.mpr (mem_Ioi.mp hs).le])

private lemma contDiff_negTestPhi : ContDiff ℝ 1 negTestPhi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_negTestPhi t).differentiableAt, ?_⟩
  have hderiv : deriv negTestPhi = negTestPhiDeriv := funext fun t ↦ (hasDerivAt_negTestPhi t).deriv
  rw [hderiv, continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hc : ContinuousAt (fun s : ℝ ↦ 2 * s / (1 + s ^ 2) ^ 2) t :=
      (continuousAt_const.mul continuousAt_id).div
        ((continuousAt_const.add (continuousAt_id.pow 2)).pow 2) (by positivity)
    exact hc.congr (eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
      simp [negTestPhiDeriv, mem_Iio.mp hs])
  · rw [ContinuousAt]
    simp only [negTestPhiDeriv, lt_irrefl, ↓reduceIte]
    have hlim : Tendsto (fun s : ℝ ↦ 2 * |s|) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (continuous_abs.continuousAt.tendsto (x := (0 : ℝ)))
    refine squeeze_zero_norm (fun s ↦ ?_) hlim
    dsimp only [negTestPhiDeriv]; split_ifs with h
    · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos two_pos,
        abs_of_pos (by positivity : 0 < (1 + s ^ 2) ^ 2)]
      have h1 : (1 : ℝ) ≤ (1 + s ^ 2) ^ 2 := by nlinarith [sq_nonneg s]
      exact div_le_self (by positivity) h1
    · simp
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
        simp [negTestPhiDeriv, not_lt.mpr (mem_Ioi.mp hs).le])

private lemma negTestPhi_deriv_nonpos (t : ℝ) : deriv negTestPhi t ≤ 0 := by
  rw [(hasDerivAt_negTestPhi t).deriv]; dsimp only [negTestPhiDeriv]; split_ifs with h
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · exact le_rfl

private lemma abs_deriv_negTestPhi_le_one (t : ℝ) : |deriv negTestPhi t| ≤ 1 := by
  rw [(hasDerivAt_negTestPhi t).deriv]; dsimp only [negTestPhiDeriv]; split_ifs with h
  · rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 2),
      div_le_one (by positivity)]
    have h1 : 2 * |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have h2 : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
    linarith
  · simp

private lemma symmTruncEReal_nonneg_iff {k : ℝ} (hk : 0 < k) (z : EReal) :
    0 ≤ symmTruncEReal k z ↔ (0 : EReal) ≤ z := by
  cases z with
  | bot =>
    simp only [symmTruncEReal_bot, not_le.mpr (neg_lt_zero.mpr hk), false_iff]
    exact not_le.mpr (EReal.bot_lt_coe 0)
  | top =>
    simp only [symmTruncEReal_top, hk.le, true_iff]; exact le_top
  | coe t =>
    simp only [symmTruncEReal_coe, symmTrunc_def, EReal.coe_nonneg]
    constructor
    · intro h
      by_contra hlt; push Not at hlt
      have h1 : min k t = t := min_eq_right (hlt.le.trans hk.le)
      rw [h1] at h
      have h2 : max (-k) t < 0 := max_lt (neg_lt_zero.mpr hk) hlt
      linarith
    · intro ht
      exact (le_min hk.le ht).trans (le_max_right (-k) (min k t))

/-- Bundled clean properties of a nonnegative renormalized `p`-Laplace solution `u` on bounded
open `Ω ⊆ ℝ^N` (`1 < p ≤ N`) with finite nonnegative measure `μ`. -/
structure CleanRenormalizedSol (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → EReal)
    (gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))) : Prop where
  /-- Borel measurability of `u`. -/
  u_meas : Measurable u
  /-- Zero boundary extension of `u` outside `Ω`. -/
  u_compl : ∀ x ∈ Ωᶜ, u x = 0
  /-- Almost-everywhere finiteness of `u` on `Ω` with respect to Lebesgue measure. -/
  u_fin_vol : ∀ᵐ x ∂(volume.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤
  /-- Nonnegativity `0 ≤ u` `ν`-a.e. on `Ω` for every finite `p`-capacity diffuse measure `ν`. -/
  u_nonneg : ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
    IsPCapDiffuseOn p Ω ν → ∀ᵐ x ∂(ν.restrict Ω), (0 : EReal) ≤ u x
  /-- Nonnegativity `0 ≤ u` almost everywhere on `Ω` with respect to Lebesgue measure. -/
  u_nonneg_vol : ∀ᵐ x ∂(volume.restrict Ω), (0 : EReal) ≤ u x
  /-- Almost-everywhere finiteness of `u` on `Ω` with respect to the diffuse part `μ₀`. -/
  u_fin_μ0 : ∀ᵐ x ∂(μ₀.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤
  /-- Restriction decomposition `μ|_Ω = μ₀|_Ω + μs|_Ω` into diffuse and concentrated parts. -/
  μ_decomp : μ.restrict Ω = μ₀.restrict Ω + μs.restrict Ω
  /-- Finiteness of the diffuse part `μ₀` restricted to `Ω`. -/
  μ0_fin : IsFiniteMeasure (μ₀.restrict Ω)
  /-- Finiteness of the concentrated part `μs` restricted to `Ω`. -/
  μs_fin : IsFiniteMeasure (μs.restrict Ω)
  /-- `p`-capacity diffuseness of `μ₀` on `Ω`. -/
  μ0_diff : IsPCapDiffuseOn p Ω μ₀
  /-- Almost-everywhere strong measurability of the generalized gradient `gradU` on `Ω`. -/
  gradU_meas : AEStronglyMeasurable gradU (volume.restrict Ω)
  /-- Weak Dirichlet gradient membership `T_k(u) ∈ W_0^{1,p}(Ω)` with gradient `gradTrunc k`. -/
  gradTrunc_wdg : ∀ k : ℝ, 0 < k →
    HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) (gradTrunc k)
  /-- Consistency `gradTrunc k = 1_{u ≤ k} gradU` a.e. on `Ω` for every `k > 0`. -/
  gradTrunc_ae : ∀ k : ℝ, 0 < k →
    gradTrunc k =ᵐ[volume.restrict Ω] fun x ↦ if u x ≤ (k : EReal) then gradU x else 0
  /-- Strict consistency `gradTrunc k = 1_{u < k} gradU` a.e. on `Ω` for every `k > 0`. -/
  gradTrunc_ae_lt : ∀ k : ℝ, 0 < k →
    gradTrunc k =ᵐ[volume.restrict Ω] fun x ↦ if u x < (k : EReal) then gradU x else 0
  /-- Vanishing of `gradU` a.e. on every real level set `{x ∈ Ω | u x = c}`. -/
  gradU_zero_level : ∀ c : ℝ, ∀ᵐ x ∂(volume.restrict Ω), u x = (c : EReal) → gradU x = 0
  /-- Finiteness of the positive level measure `lamPos k` restricted to `Ω` for `k > 0`. -/
  lamPos_fin : ∀ k : ℝ, 0 < k → IsFiniteMeasure ((lamPos k).restrict Ω)
  /-- `p`-capacity diffuseness of `lamPos k` on `Ω` for every `k > 0`. -/
  lamPos_diff : ∀ k : ℝ, 0 < k → IsPCapDiffuseOn p Ω (lamPos k)
  /-- Concentration of `lamPos k` on `{x ∈ Ω | u x = k}` for every `k > 0`. -/
  lamPos_supp : ∀ k : ℝ, 0 < k → (lamPos k) {x | x ∈ Ω ∧ u x = (k : EReal)}ᶜ = 0
  /-- Narrow convergence `lamPos k → μs` on `Ω` as `k → ∞`. -/
  lamPos_narrow : TendstoNarrowOn Ω atTop lamPos μs
  /-- Simplified nonnegative truncated variational identity at every height `k > 0`. -/
  trunc_eq : ∀ k : ℝ, 0 < k → ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
    HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
    ∫ x in Ω, ⟪pLaplaceVec p (gradTrunc k x), gradPhi x⟫_ℝ ∂volume =
      (∫ x in {y | y ∈ Ω ∧ u y < (k : EReal)}, φ x ∂μ₀) + ∫ x in Ω, φ x ∂(lamPos k)
  /-- Weak `p`-supersolution inequality for `T_k(u)` against nonnegative bounded `W_0^{1,p}(Ω)`
  test functions. -/
  supersol : ∀ k : ℝ, 0 < k → ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
    HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) → (∀ x ∈ Ω, 0 ≤ φ x) →
    0 ≤ ∫ x in Ω, ⟪pLaplaceVec p (gradTrunc k x), gradPhi x⟫_ℝ ∂volume
  /-- Linear truncation energy bound `∫_Ω ‖gradTrunc m‖^p ≤ m * μ.real Ω` for every `m > 0`. -/
  energy : ∀ m : ℝ, 0 < m → ∫ x in Ω, ‖gradTrunc m x‖ ^ p ∂volume ≤ m * μ.real Ω
  /-- `L^1(Ω)` integrability of the `p`-Laplace flux `pLaplaceVec p (gradU ·)`. -/
  pLaplace_int : IntegrableOn (fun x ↦ pLaplaceVec p (gradU x)) Ω volume
  /-- Distributional `p`-Laplace equation `-Δ_p u = μ` against compactly supported `C^1(Ω)`
  test functions. -/
  dist_eq : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, ⟪pLaplaceVec p (gradU x), gradient φ x⟫_ℝ ∂volume = ∫ x in Ω, φ x ∂μ

/-- Extracts all clean nonnegative structural properties from `IsRenormalizedPLaplaceSol`. -/
theorem exists_cleanRenormalizedSol [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hsol : IsRenormalizedPLaplaceSol p Ω μ u) :
    ∃ (μ₀ μs : Measure (EuclideanSpace ℝ (Fin N)))
      (gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))),
      CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hvol_fin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  have hvol_diff : IsPCapDiffuseOn p Ω volume :=
    isPCapDiffuseOn_volume_of_isBounded hp1.le hΩb
  have hN2 : 2 ≤ N := by
    have h1 : (1 : ℝ) < (N : ℝ) := hp1.trans_le hpN
    have h2 : 1 < N := by exact_mod_cast h1
    omega
  rcases isRenormalizedPLaplaceSol_iff.mp hsol with ⟨μ₀, μs, f, g, hdecomp, hsigned⟩
  rcases isCapacityDecomp_iff.mp hdecomp with
    ⟨hμ_decomp, hμ0_fin, hμs_fin, hμ0_diff, _, _⟩
  rcases hsigned with
    ⟨hu_meas, _, hu_compl, hu_fin_vol, gradU, gradTrunc, lamPos, lamNeg,
     hgradU_meas, hgt, hmemLp_pL, hlam_props, hlamPos_narrow, hlamNeg_narrow, hrenEq⟩
  -- Step 1: Nonnegativity `0 ≤ u` `ν`-a.e. for every finite `p`-cap diffuse `ν`.
  have hu_nonneg : ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
      IsPCapDiffuseOn p Ω ν → ∀ᵐ x ∂(ν.restrict Ω), (0 : EReal) ≤ u x := by
    set w := fun x ↦ symmTruncEReal 1 (u x)
    set gw := gradTrunc 1
    have hw_wdg : HasWeakDirichletGrad p Ω w gw := (hgt 1 one_pos).1
    have hgw_ae : gw =ᵐ[volume.restrict Ω]
        fun x ↦ if ((-1 : ℝ) : EReal) ≤ u x ∧ u x ≤ (1 : EReal) then gradU x else 0 :=
      (hgt 1 one_pos).2
    set φ := fun x ↦ negTestPhi (w x)
    set gφ := Ω.indicator fun x ↦ deriv negTestPhi (w x) • gw x
    have hφ_wdg : HasWeakDirichletGrad p Ω φ gφ :=
      hw_wdg.comp_contDiff hp1.le hΩm contDiff_negTestPhi negTestPhi_zero zero_le_one
        abs_deriv_negTestPhi_le_one
    have hφ_bdd : ∃ M : ℝ, ∀ x, |φ x| ≤ M :=
      ⟨1, fun x ↦ by rw [abs_of_nonneg (negTestPhi_nonneg _)]; exact negTestPhi_le_one _⟩
    have hint_pos : ∀ k : ℝ, 1 < k →
        ∫ x in Ω, (-deriv negTestPhi (w x)) * ‖gw x‖ ^ p ∂volume ≤
          ∫ x in Ω, (1 : ℝ) ∂(lamNeg k) := fun k hk1 ↦ by
      have hk0 : 0 < k := zero_lt_one.trans hk1
      have heq := hrenEq k hk0 φ gφ hφ_wdg hφ_bdd
      simp only [Measure.restrict_zero, integral_zero_measure, sub_zero] at heq
      set Ak := {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}
      have hAk_m : MeasurableSet Ak :=
        hΩm.inter ((measurableSet_lt measurable_const hu_meas).inter
          (measurableSet_lt hu_meas measurable_const))
      have hAk_sub : Ak ⊆ Ω := fun _ h ↦ h.1
      have hlamPos_zero : ∫ x in Ω, φ x ∂(lamPos k) = 0 := by
        have hsupp := (hlam_props k hk0).2.2.2.2.1
        have hae : φ =ᵐ[(lamPos k).restrict Ω] 0 := by
          rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hΩm]
          refine measure_mono_null (t := {x | x ∈ Ω ∧ u x = (k : EReal)}ᶜ)
            (fun x ⟨hneq, hxΩ⟩ hmem ↦ hneq ?_) hsupp
          have hux : u x = (k : EReal) := hmem.2
          have hwx : w x = 1 := by
            dsimp only [w]; rw [hux, symmTruncEReal_coe, symmTrunc_def,
              min_eq_left hk1.le, max_eq_right (by linarith)]
          simp only [φ, hwx, Pi.zero_apply]
          exact (negTestPhi_eq_zero_iff 1).mpr zero_le_one
        rw [integral_congr_ae hae]
        exact integral_zero _ _
      have hμ0_nonneg : 0 ≤ ∫ x in Ak, φ x ∂μ₀ :=
        integral_nonneg fun x ↦ negTestPhi_nonneg (w x)
      have hlamNeg_le : ∫ x in Ω, φ x ∂(lamNeg k) ≤ ∫ x in Ω, (1 : ℝ) ∂(lamNeg k) := by
        have : IsFiniteMeasure ((lamNeg k).restrict Ω) := (hlam_props k hk0).2.1
        have hφ_int : IntegrableOn φ Ω (lamNeg k) := by
          have hφ_m : Measurable φ := contDiff_negTestPhi.continuous.measurable.comp
            ((continuous_symmTruncEReal zero_le_one).measurable.comp hu_meas)
          exact Integrable.of_bound hφ_m.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (negTestPhi_nonneg _)]; exact negTestPhi_le_one _)
        exact integral_mono hφ_int (integrable_const (1 : ℝ)) fun x ↦ negTestPhi_le_one (w x)
      have hLHS_eq : ∫ x in Ak, ⟪pLaplaceVec p (gradU x), gφ x⟫_ℝ ∂volume =
          -(∫ x in Ω, (-deriv negTestPhi (w x)) * ‖gw x‖ ^ p ∂volume) := by
        rw [← integral_neg, ← inter_eq_right.mpr hAk_sub, ← setIntegral_indicator hAk_m]
        refine integral_congr_ae ?_
        filter_upwards [hgw_ae, ae_restrict_mem hΩm] with x hxgw hxΩ
        by_cases hxAk : x ∈ Ak
        · rw [indicator_of_mem hxAk]
          simp only [gφ, indicator_of_mem hxΩ, neg_mul, neg_neg]
          by_cases hu1 : ((-1 : ℝ) : EReal) ≤ u x ∧ u x ≤ (1 : EReal)
          · have hxg : gw x = gradU x := by rw [hxgw]; simp only [hu1, and_self, ↓reduceIte]
            rw [hxg, real_inner_smul_right, inner_pLaplaceVec_self hp1]
          · have hxg : gw x = 0 := by rw [hxgw]; simp only [hu1, ↓reduceIte]
            rw [hxg, smul_zero, inner_zero_right, norm_zero, Real.zero_rpow hp0.ne', mul_zero]
        · rw [indicator_of_notMem hxAk]
          have hnot1 : ¬ (((-1 : ℝ) : EReal) ≤ u x ∧ u x ≤ (1 : EReal)) := fun h ↦ hxAk
            ⟨hxΩ, (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le h.1,
              h.2.trans_lt (EReal.coe_lt_coe_iff.mpr hk1)⟩
          have hxg : gw x = 0 := by rw [hxgw]; simp only [hnot1, ↓reduceIte]
          rw [hxg, norm_zero, Real.zero_rpow hp0.ne', mul_zero, neg_zero]
      rw [hLHS_eq, hlamPos_zero, sub_zero] at heq
      linarith
    have hlamNeg_tend : Tendsto (fun k : ℝ ↦ ∫ x in Ω, (1 : ℝ) ∂(lamNeg k)) atTop (𝓝 0) := by
      simpa using tendstoNarrowOn_iff.mp hlamNeg_narrow (fun _ ↦ (1 : ℝ)) continuous_const
        ⟨1, fun _ ↦ by norm_num⟩
    have hint_le0 : ∫ x in Ω, (-deriv negTestPhi (w x)) * ‖gw x‖ ^ p ∂volume ≤ 0 :=
      ge_of_tendsto hlamNeg_tend (eventually_atTop.mpr ⟨2, fun k hk ↦ hint_pos k (by linarith)⟩)
    have hgw_int : IntegrableOn (fun x ↦ ‖gw x‖ ^ p) Ω volume := by
      have hlp := (hasWeakDirichletGrad_iff.mp hw_wdg).2.2.1
      change Integrable _ (volume.restrict Ω)
      simpa [ENNReal.toReal_ofReal hp0.le] using
        hlp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    have hint_int : IntegrableOn (fun x ↦ (-deriv negTestPhi (w x)) * ‖gw x‖ ^ p) Ω volume := by
      have hmeas : AEStronglyMeasurable (fun x ↦ (-deriv negTestPhi (w x)) * ‖gw x‖ ^ p)
          (volume.restrict Ω) := by
        have h1 : Measurable (fun x ↦ -deriv negTestPhi (w x)) :=
          ((contDiff_negTestPhi.continuous_deriv le_rfl).measurable.comp
            ((continuous_symmTruncEReal zero_le_one).measurable.comp hu_meas)).neg
        exact h1.aestronglyMeasurable.mul hgw_int.aestronglyMeasurable
      refine hgw_int.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) p)
        (abs_deriv_negTestPhi_le_one (w x))
    have hint_nonneg : ∀ x, 0 ≤ (-deriv negTestPhi (w x)) * ‖gw x‖ ^ p := fun x ↦
      mul_nonneg (neg_nonneg.mpr (negTestPhi_deriv_nonpos (w x)))
        (Real.rpow_nonneg (norm_nonneg _) p)
    have hint_eq0 : ∫ x in Ω, (-deriv negTestPhi (w x)) * ‖gw x‖ ^ p ∂volume = 0 :=
      le_antisymm hint_le0 (integral_nonneg hint_nonneg)
    have hae_prod0 : (fun x ↦ (-deriv negTestPhi (w x)) * ‖gw x‖ ^ p) =ᵐ[volume.restrict Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg hint_nonneg hint_int).mp hint_eq0
    have hgφ_ae0 : gφ =ᵐ[volume.restrict Ω] 0 := by
      filter_upwards [hae_prod0, ae_restrict_mem hΩm] with x hx hxΩ
      simp only [gφ, indicator_of_mem hxΩ, Pi.zero_apply] at hx ⊢
      rcases mul_eq_zero.mp hx with hd0 | hn0
      · rw [neg_eq_zero.mp hd0, zero_smul]
      · have hgn : ‖gw x‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) hp0.ne').mp hn0
        rw [norm_eq_zero.mp hgn, smul_zero]
    intro ν hν_fin hν_diff
    have hφ_ae0 : φ =ᵐ[ν.restrict Ω] 0 :=
      ae_eq_zero_of_hasWeakDirichletGrad_grad_ae_zero hp1.le hΩ hφ_wdg hgφ_ae0 hν_diff
    filter_upwards [hφ_ae0] with x hx
    exact (symmTruncEReal_nonneg_iff one_pos (u x)).mp ((negTestPhi_eq_zero_iff (w x)).mp hx)
  have hu_nonneg_vol : ∀ᵐ x ∂(volume.restrict Ω), (0 : EReal) ≤ u x :=
    hu_nonneg volume hvol_fin hvol_diff
  have hu_nonneg_μ0 : ∀ᵐ x ∂(μ₀.restrict Ω), (0 : EReal) ≤ u x :=
    hu_nonneg μ₀ hμ0_fin hμ0_diff
  -- Step 2: Vanishing of `lamNeg k` on `Ω`.
  have hlamNeg_zero : ∀ k : ℝ, 0 < k → (lamNeg k).restrict Ω = 0 := fun k hk ↦ by
    have hfin := (hlam_props k hk).2.1
    have hdiff := (hlam_props k hk).2.2.2.1
    have hsupp := (hlam_props k hk).2.2.2.2.2
    have hnn := hu_nonneg (lamNeg k) hfin hdiff
    have heq_neg : ∀ᵐ x ∂((lamNeg k).restrict Ω), u x = ((-k : ℝ) : EReal) := by
      rw [ae_iff, Measure.restrict_apply' hΩm]
      exact measure_mono_null (t := {x | x ∈ Ω ∧ u x = ((-k : ℝ) : EReal)}ᶜ)
        (fun x ⟨hne, hxΩ⟩ hmem ↦ hne hmem.2) hsupp
    have hfalse : ∀ᵐ x ∂((lamNeg k).restrict Ω), False := by
      filter_upwards [hnn, heq_neg] with x h0 heq
      rw [heq] at h0
      have h0' : (0 : ℝ) ≤ -k := EReal.coe_le_coe_iff.mp h0
      linarith
    have huniv : ((lamNeg k).restrict Ω) univ = 0 := by
      simpa using ae_iff.mp hfalse
    exact Measure.measure_univ_eq_zero.mp huniv
  -- Step 3: `gradU = 0` a.e. on every real level set `{u = c}`.
  have hgradU_zero_level : ∀ c : ℝ, ∀ᵐ x ∂(volume.restrict Ω), u x = (c : EReal) → gradU x = 0 :=
    fun c ↦ by
      set k := |c| + 1
      have hk : 0 < k := by positivity
      have hlev := (hgt k hk).1.gradient_ae_eq_zero_on_level_set hp1.le hΩ c
      filter_upwards [hlev, (hgt k hk).2] with x hx_lev hx_gt hux
      have hle1 : -k ≤ c := by linarith [neg_abs_le c]
      have hle2 : c ≤ k := by linarith [le_abs_self c]
      have hsymm : symmTruncEReal k (u x) = c := by
        rw [hux, symmTruncEReal_coe, symmTrunc_def, min_eq_right hle2, max_eq_right hle1]
      have hrange : ((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal) := by
        rw [hux]; exact ⟨EReal.coe_le_coe_iff.mpr hle1, EReal.coe_le_coe_iff.mpr hle2⟩
      have hgx : gradTrunc k x = gradU x := by
        rw [hx_gt]; simp only [hrange, and_self, ↓reduceIte]
      rw [← hgx]
      exact hx_lev hsymm
  -- Step 4: Clean a.e. formulas for `gradTrunc k`.
  have hgradTrunc_ae : ∀ k : ℝ, 0 < k →
      gradTrunc k =ᵐ[volume.restrict Ω] fun x ↦ if u x ≤ (k : EReal) then gradU x else 0 :=
    fun k hk ↦ by
      filter_upwards [(hgt k hk).2, hu_nonneg_vol] with x hxg hx0
      have hneg : ((-k : ℝ) : EReal) ≤ u x :=
        (EReal.coe_le_coe_iff.mpr (by linarith)).trans hx0
      rw [hxg]; simp only [hneg, true_and]
  have hgradTrunc_ae_lt : ∀ k : ℝ, 0 < k →
      gradTrunc k =ᵐ[volume.restrict Ω] fun x ↦ if u x < (k : EReal) then gradU x else 0 :=
    fun k hk ↦ by
      filter_upwards [hgradTrunc_ae k hk, hgradU_zero_level k] with x hxg hlev
      rw [hxg]
      by_cases hlt : u x < (k : EReal)
      · simp only [hlt, hlt.le, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        by_cases hle : u x ≤ (k : EReal)
        · simp only [hle, ↓reduceIte]
          exact hlev (le_antisymm hle (not_lt.mp hlt))
        · simp only [hle, ↓reduceIte]
  -- Step 5: Simplified nonnegative truncated equation and weak supersolution property.
  have htrunc_eq : ∀ k : ℝ, 0 < k → ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      ∫ x in Ω, ⟪pLaplaceVec p (gradTrunc k x), gradPhi x⟫_ℝ ∂volume =
        (∫ x in {y | y ∈ Ω ∧ u y < (k : EReal)}, φ x ∂μ₀) + ∫ x in Ω, φ x ∂(lamPos k) :=
    fun k hk φ gradPhi hφ hφ_bdd ↦ by
      have heq := hrenEq k hk φ gradPhi hφ hφ_bdd
      rw [hlamNeg_zero k hk, integral_zero_measure, add_zero] at heq
      simp only [Measure.restrict_zero, integral_zero_measure, sub_zero] at heq
      set Ak := {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}
      set Bk := {y | y ∈ Ω ∧ u y < (k : EReal)}
      have hAk_m : MeasurableSet Ak :=
        hΩm.inter ((measurableSet_lt measurable_const hu_meas).inter
          (measurableSet_lt hu_meas measurable_const))
      have hLHS : ∫ x in Ak, ⟪pLaplaceVec p (gradU x), gradPhi x⟫_ℝ ∂volume =
          ∫ x in Ω, ⟪pLaplaceVec p (gradTrunc k x), gradPhi x⟫_ℝ ∂volume := by
        have hsub : Ak ⊆ Ω := fun _ h ↦ h.1
        rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator hAk_m]
        refine integral_congr_ae ?_
        filter_upwards [hgradTrunc_ae_lt k hk, hu_nonneg_vol, ae_restrict_mem hΩm]
          with x hxg hx0 hxΩ
        have hneg : ((-k : ℝ) : EReal) < u x :=
          (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hx0
        by_cases hlt : u x < (k : EReal)
        · have hxAk : x ∈ Ak := ⟨hxΩ, hneg, hlt⟩
          simp only [indicator_of_mem hxAk, hxg, hlt, ↓reduceIte]
        · have hxAk : x ∉ Ak := fun h ↦ hlt h.2.2
          simp only [indicator_of_notMem hxAk, hxg, hlt, ↓reduceIte, pLaplaceVec_zero,
            inner_zero_left]
      have hRHS : ∫ x in Ak, φ x ∂μ₀ = ∫ x in Bk, φ x ∂μ₀ := by
        have hres : μ₀.restrict Ak = μ₀.restrict Bk := by
          refine Measure.restrict_congr_set ?_
          rw [Filter.eventuallyEqSet_iff, ae_iff]
          have hnull : (μ₀.restrict Ω) {x | ¬ (0 : EReal) ≤ u x} = 0 := ae_iff.mp hu_nonneg_μ0
          rw [Measure.restrict_apply' hΩm] at hnull
          refine measure_mono_null (t := {x | ¬ (0 : EReal) ≤ u x} ∩ Ω) (fun x hx ↦ ?_) hnull
          simp only [mem_ofPred_eq] at hx
          by_cases hxΩ : x ∈ Ω
          · refine ⟨fun h0 ↦ hx ?_, hxΩ⟩
            have hneg : ((-k : ℝ) : EReal) < u x :=
              (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le h0
            exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hneg, h.2⟩⟩
          · exact absurd ⟨fun h ↦ absurd h.1 hxΩ, fun h ↦ absurd h.1 hxΩ⟩ hx
        rw [hres]
      rw [hLHS, hRHS] at heq
      linarith
  have hsupersol : ∀ k : ℝ, 0 < k → ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) → (∀ x ∈ Ω, 0 ≤ φ x) →
      0 ≤ ∫ x in Ω, ⟪pLaplaceVec p (gradTrunc k x), gradPhi x⟫_ℝ ∂volume :=
    fun k hk φ gradPhi hφ hφ_bdd hφ_nn ↦ by
      rw [htrunc_eq k hk φ gradPhi hφ hφ_bdd]
      have h1 : 0 ≤ ∫ x in {y | y ∈ Ω ∧ u y < (k : EReal)}, φ x ∂μ₀ :=
        setIntegral_nonneg (hΩm.inter (measurableSet_lt hu_meas measurable_const))
          fun x hx ↦ hφ_nn x hx.1
      have h2 : 0 ≤ ∫ x in Ω, φ x ∂(lamPos k) :=
        setIntegral_nonneg hΩm fun x hx ↦ hφ_nn x hx
      linarith
  -- Step 6: Energy bound `∫_Ω ‖gradTrunc m‖^p ≤ m * μ.real Ω`.
  have hμ0_ne : μ₀ Ω ≠ ⊤ :=
    ne_of_lt (by simpa [Measure.restrict_apply_univ] using hμ0_fin.measure_univ_lt_top)
  have hμs_ne : μs Ω ≠ ⊤ :=
    ne_of_lt (by simpa [Measure.restrict_apply_univ] using hμs_fin.measure_univ_lt_top)
  have henergy : ∀ m : ℝ, 0 < m → ∫ x in Ω, ‖gradTrunc m x‖ ^ p ∂volume ≤ m * μ.real Ω :=
    fun m hm ↦ by
      have hstep_k : ∀ k : ℝ, m < k →
          ∫ x in Ω, ‖gradTrunc m x‖ ^ p ∂volume ≤
            m * μ₀.real Ω + m * ∫ x in Ω, (1 : ℝ) ∂(lamPos k) := fun k hmk ↦ by
        have hk : 0 < k := hm.trans hmk
        have heq := htrunc_eq k hk (fun x ↦ symmTruncEReal m (u x)) (gradTrunc m)
          (hgt m hm).1 ⟨m, fun x ↦ abs_symmTruncEReal_le hm.le (u x)⟩
        have hLHS : ∫ x in Ω, ⟪pLaplaceVec p (gradTrunc k x), gradTrunc m x⟫_ℝ ∂volume =
            ∫ x in Ω, ‖gradTrunc m x‖ ^ p ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hgradTrunc_ae k hk, hgradTrunc_ae m hm] with x hgk hgm
          rw [hgk, hgm]
          by_cases hle : u x ≤ (m : EReal)
          · have hlek : u x ≤ (k : EReal) := hle.trans (EReal.coe_le_coe_iff.mpr hmk.le)
            simp only [hlek, hle, ↓reduceIte, inner_pLaplaceVec_self hp1]
          · simp only [hle, ↓reduceIte, inner_zero_right, norm_zero, Real.zero_rpow hp0.ne']
        have h1 : ∫ x in {y | y ∈ Ω ∧ u y < (k : EReal)}, symmTruncEReal m (u x) ∂μ₀ ≤
            m * μ₀.real Ω := by
          set Bk := {y | y ∈ Ω ∧ u y < (k : EReal)}
          have hBk_sub : Bk ⊆ Ω := fun _ h ↦ h.1
          have hμ0_Bk_fin : IsFiniteMeasure (μ₀.restrict Bk) :=
            ⟨by
              rw [Measure.restrict_apply_univ]
              exact (measure_mono hBk_sub).trans_lt hμ0_ne.lt_top⟩
          have hsm : Measurable (fun x ↦ symmTruncEReal m (u x)) :=
            (continuous_symmTruncEReal hm.le).measurable.comp hu_meas
          have hint_m : IntegrableOn (fun x ↦ symmTruncEReal m (u x)) Bk μ₀ :=
            Integrable.of_bound hsm.aestronglyMeasurable m (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs]; exact abs_symmTruncEReal_le hm.le (u x))
          calc ∫ x in Bk, symmTruncEReal m (u x) ∂μ₀
              ≤ ∫ _ in Bk, m ∂μ₀ := integral_mono hint_m (integrable_const m) fun x ↦
                (le_abs_self _).trans (abs_symmTruncEReal_le hm.le (u x))
            _ = μ₀.real Bk * m := by rw [setIntegral_const, smul_eq_mul]
            _ ≤ μ₀.real Ω * m :=
                mul_le_mul_of_nonneg_right (measureReal_mono hBk_sub hμ0_ne) hm.le
            _ = m * μ₀.real Ω := mul_comm _ _
        have h2 : ∫ x in Ω, symmTruncEReal m (u x) ∂(lamPos k) ≤
            m * ∫ x in Ω, (1 : ℝ) ∂(lamPos k) := by
          have : IsFiniteMeasure ((lamPos k).restrict Ω) := (hlam_props k hk).1
          have hsm : Measurable (fun x ↦ symmTruncEReal m (u x)) :=
            (continuous_symmTruncEReal hm.le).measurable.comp hu_meas
          have hint_m : IntegrableOn (fun x ↦ symmTruncEReal m (u x)) Ω (lamPos k) :=
            Integrable.of_bound hsm.aestronglyMeasurable m (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs]; exact abs_symmTruncEReal_le hm.le (u x))
          calc ∫ x in Ω, symmTruncEReal m (u x) ∂(lamPos k)
              ≤ ∫ _ in Ω, m ∂(lamPos k) := integral_mono hint_m (integrable_const m) fun x ↦
                (le_abs_self _).trans (abs_symmTruncEReal_le hm.le (u x))
            _ = m * ∫ _ in Ω, (1 : ℝ) ∂(lamPos k) := by
                rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one,
                  mul_comm]
        rw [hLHS] at heq; linarith
      have htend : Tendsto (fun k : ℝ ↦ m * μ₀.real Ω + m * ∫ x in Ω, (1 : ℝ) ∂(lamPos k))
          atTop (𝓝 (m * μ₀.real Ω + m * μs.real Ω)) := by
        have h1 : Tendsto (fun k : ℝ ↦ ∫ x in Ω, (1 : ℝ) ∂(lamPos k)) atTop
            (𝓝 (∫ x in Ω, (1 : ℝ) ∂μs)) :=
          tendstoNarrowOn_iff.mp hlamPos_narrow (fun _ ↦ (1 : ℝ)) continuous_const
            ⟨1, fun _ ↦ by norm_num⟩
        have h2 : ∫ x in Ω, (1 : ℝ) ∂μs = μs.real Ω := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        rw [h2] at h1
        exact tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
      have hle_sum : ∫ x in Ω, ‖gradTrunc m x‖ ^ p ∂volume ≤ m * μ₀.real Ω + m * μs.real Ω :=
        ge_of_tendsto htend (eventually_atTop.mpr ⟨m + 1, fun k hk ↦ hstep_k k (by linarith)⟩)
      have hμ_sum : μ.real Ω = μ₀.real Ω + μs.real Ω := by
        have h := congrArg (fun ν : Measure _ ↦ ν univ) hμ_decomp
        simp only [add_apply, Measure.restrict_apply_univ] at h
        rw [Measure.real, Measure.real, Measure.real, h, ENNReal.toReal_add hμ0_ne hμs_ne]
      rw [hμ_sum]; linarith
  -- Step 7: `μ₀ {x ∈ Ω | u x = ⊤} = 0`, hence `u` is finite `μ₀.restrict Ω`-a.e.
  have hu_fin_μ0 : ∀ᵐ x ∂(μ₀.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤ := by
    have htop_zero : μ₀ {x | x ∈ Ω ∧ u x = ⊤} = 0 := by
      refine measure_eq_zero_of_tendsto_grad_zero hp1.le hΩ hμ0_diff
        (hΩm.inter (hu_meas (measurableSet_singleton (⊤ : EReal))))
        (fun _ h ↦ h.1) one_pos fun η hη ↦ ?_
      have htend0 : Tendsto (fun m : ℝ ↦ ENNReal.ofReal (m ^ (1 - p) * μ.real Ω)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℝ ↦ m ^ (-(p - 1))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (sub_pos.mpr hp1)
        have hexp : (1 : ℝ) - p = -(p - 1) := by ring
        rw [hexp]
        have h3 : Tendsto (fun m : ℝ ↦ m ^ (-(p - 1)) * μ.real Ω) atTop (𝓝 (0 * μ.real Ω)) :=
          h1.mul tendsto_const_nhds
        rw [zero_mul] at h3
        simpa [Function.comp_def] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp h3
      have hev : ∀ᶠ m : ℝ in atTop,
          1 ≤ m ∧ ENNReal.ofReal (m ^ (1 - p) * μ.real Ω) < η :=
        (eventually_ge_atTop (1 : ℝ)).and (htend0.eventually (gt_mem_nhds hη))
      obtain ⟨m, hm1, hm_lt⟩ := hev.exists
      have hm0 : 0 < m := zero_lt_one.trans_le hm1
      refine ⟨fun x ↦ m⁻¹ * symmTruncEReal m (u x), Ω.indicator fun x ↦ m⁻¹ • gradTrunc m x,
        (hgt m hm0).1.smul hp1.le hΩm m⁻¹, ?_, ?_⟩
      · refine Eventually.of_forall fun x hx ↦ ?_
        dsimp only
        rw [hx.2, symmTruncEReal_top, inv_mul_cancel₀ hm0.ne']
      · have hgm_lp : MemLp (gradTrunc m) (ENNReal.ofReal p) (volume.restrict Ω) :=
          (hasWeakDirichletGrad_iff.mp (hgt m hm0).1).2.2.1
        have hgm_int : IntegrableOn (fun x ↦ ‖gradTrunc m x‖ ^ p) Ω volume := by
          change Integrable _ (volume.restrict Ω)
          simpa [ENNReal.toReal_ofReal hp0.le] using
            hgm_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        have hlint_eq : ∫⁻ x in Ω, ‖Ω.indicator (fun x ↦ m⁻¹ • gradTrunc m x) x‖ₑ ^ p ∂volume =
            ENNReal.ofReal (m ^ (-p) * ∫ x in Ω, ‖gradTrunc m x‖ ^ p ∂volume) := by
          have hcongr : ∫⁻ x in Ω, ‖Ω.indicator (fun x ↦ m⁻¹ • gradTrunc m x) x‖ₑ ^ p ∂volume =
              ∫⁻ x in Ω, ENNReal.ofReal (m ^ (-p) * ‖gradTrunc m x‖ ^ p) ∂volume := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_mem hΩm] with x hxΩ
            rw [indicator_of_mem hxΩ, ← ofReal_norm, norm_smul, Real.norm_of_nonneg (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
              Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow hm0.le,
              ← Real.rpow_neg hm0.le]
          rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hgm_int.const_mul (m ^ (-p)))
            (Eventually.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg hm0.le _)
              (Real.rpow_nonneg (norm_nonneg _) p)), integral_const_mul]
        rw [hlint_eq]
        refine (ENNReal.ofReal_le_ofReal ?_).trans_lt hm_lt
        calc m ^ (-p) * ∫ x in Ω, ‖gradTrunc m x‖ ^ p ∂volume
            ≤ m ^ (-p) * (m * μ.real Ω) :=
              mul_le_mul_of_nonneg_left (henergy m hm0) (Real.rpow_nonneg hm0.le _)
          _ = (m ^ (-p) * m) * μ.real Ω := by ring
          _ = m ^ (1 - p) * μ.real Ω := by
              congr 1
              rw [← Real.rpow_add_one hm0.ne' (-p)]; congr 1; ring
    have hnot_top : ∀ᵐ x ∂(μ₀.restrict Ω), u x ≠ ⊤ := by
      rw [ae_iff, Measure.restrict_apply' hΩm]
      refine measure_mono_null (t := {x | x ∈ Ω ∧ u x = ⊤})
        (fun x ⟨hx, hxΩ⟩ ↦ ⟨hxΩ, not_not.mp hx⟩) htop_zero
    filter_upwards [hu_nonneg_μ0, hnot_top] with x hx0 hxtop
    refine ⟨fun hbot ↦ ?_, hxtop⟩
    rw [hbot] at hx0
    exact (EReal.bot_lt_coe 0).not_ge hx0
  -- Step 8: Integrability of `pLaplaceVec p (gradU ·)` and distributional PDE.
  have hpLaplace_int : IntegrableOn (fun x ↦ pLaplaceVec p (gradU x)) Ω volume := by
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hquot : 1 < (N : ℝ) / ((N : ℝ) - 1) := by
      rw [one_lt_div hN1_pos]; linarith
    set r := (1 + (N : ℝ) / ((N : ℝ) - 1)) / 2
    have hr1 : 1 < r := by dsimp only [r]; linarith
    have hrN : r < (N : ℝ) / ((N : ℝ) - 1) := by dsimp only [r]; linarith
    have hmem : MemLp (fun x ↦ pLaplaceVec p (gradU x)) (ENNReal.ofReal r) (volume.restrict Ω) :=
      hmemLp_pL r hr1 hrN
    exact hmem.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1.le)
  have hdist_eq : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, ⟪pLaplaceVec p (gradU x), gradient φ x⟫_ℝ ∂volume = ∫ x in Ω, φ x ∂μ :=
    fun φ hφ_cd hφ_supp hφ_sub ↦ by
      have hφ_wdg : HasWeakDirichletGrad p Ω φ (gradient φ) :=
        hasWeakDirichletGrad_of_contDiff hφ_cd hφ_supp hφ_sub
      obtain ⟨M₀, hM₀⟩ := hφ_supp.exists_bound_of_continuous hφ_cd.continuous
      have hφ_bdd : ∃ M : ℝ, ∀ x, |φ x| ≤ M :=
        ⟨M₀, fun x ↦ by simpa [Real.norm_eq_abs] using hM₀ x⟩
      have hgradφ_cont : Continuous (gradient φ) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ_cd.continuous_fderiv one_ne_zero)
      have hgradφ_supp : HasCompactSupport (gradient φ) :=
        (hφ_supp.fderiv ℝ).comp_left (map_zero _)
      obtain ⟨M₁, hM₁⟩ := hgradφ_supp.exists_bound_of_continuous hgradφ_cont
      have hseq : ∀ n : ℕ,
          ∫ x in Ω, ⟪pLaplaceVec p (gradTrunc ((n : ℝ) + 1) x), gradient φ x⟫_ℝ ∂volume =
            (∫ x in {y | y ∈ Ω ∧ u y < (((n : ℝ) + 1 : ℝ) : EReal)}, φ x ∂μ₀) +
              ∫ x in Ω, φ x ∂(lamPos ((n : ℝ) + 1)) := fun n ↦
        htrunc_eq ((n : ℝ) + 1) (by positivity) φ (gradient φ) hφ_wdg hφ_bdd
      have hLHS_tend : Tendsto (fun n : ℕ ↦
          ∫ x in Ω, ⟪pLaplaceVec p (gradTrunc ((n : ℝ) + 1) x), gradient φ x⟫_ℝ ∂volume) atTop
          (𝓝 (∫ x in Ω, ⟪pLaplaceVec p (gradU x), gradient φ x⟫_ℝ ∂volume)) := by
        have hdom : IntegrableOn (fun x ↦ ‖pLaplaceVec p (gradU x)‖ * max M₁ 0) Ω volume :=
          hpLaplace_int.norm.mul_const (max M₁ 0)
        refine tendsto_integral_of_dominated_convergence
          (fun x ↦ ‖pLaplaceVec p (gradU x)‖ * max M₁ 0) ?_ hdom ?_ ?_
        · intro n
          have hgm := (hasWeakDirichletGrad_iff.mp (hgt ((n : ℝ) + 1) (by positivity)).1).2.2.1
          exact ((continuous_pLaplaceVec hp1).comp_aestronglyMeasurable
            hgm.aestronglyMeasurable).inner hgradφ_cont.aestronglyMeasurable.restrict
        · intro n
          filter_upwards [hgradTrunc_ae ((n : ℝ) + 1) (by positivity)] with x hxg
          rw [Real.norm_eq_abs]
          refine (abs_real_inner_le_norm _ _).trans ?_
          refine mul_le_mul ?_ ((hM₁ x).trans (le_max_left M₁ 0)) (norm_nonneg _) (norm_nonneg _)
          rw [hxg]; split_ifs
          · exact le_rfl
          · simp
        · filter_upwards [hu_fin_vol,
            ae_all_iff.mpr fun n : ℕ ↦ hgradTrunc_ae ((n : ℝ) + 1) (by positivity)]
            with x hxfin hxgt
          have hev : ∀ᶠ n : ℕ in atTop,
              ⟪pLaplaceVec p (gradTrunc ((n : ℝ) + 1) x), gradient φ x⟫_ℝ =
                ⟪pLaplaceVec p (gradU x), gradient φ x⟫_ℝ := by
            cases hx_eq : u x with
            | bot => exact absurd hx_eq hxfin.1
            | top => exact absurd hx_eq hxfin.2
            | coe s =>
              obtain ⟨N₀, hN₀⟩ := exists_nat_gt s
              refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
              have hle : (s : EReal) ≤ (((n : ℝ) + 1 : ℝ) : EReal) := by
                refine EReal.coe_le_coe_iff.mpr ?_
                have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith
              rw [hxgt n, hx_eq]; simp only [hle, ↓reduceIte]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      have hμ0_tend : Tendsto (fun n : ℕ ↦
          ∫ x in {y | y ∈ Ω ∧ u y < (((n : ℝ) + 1 : ℝ) : EReal)}, φ x ∂μ₀) atTop
          (𝓝 (∫ x in Ω, φ x ∂μ₀)) := by
        have hrew : ∀ n : ℕ,
            ∫ x in {y | y ∈ Ω ∧ u y < (((n : ℝ) + 1 : ℝ) : EReal)}, φ x ∂μ₀ =
              ∫ x in Ω, {y | u y < (((n : ℝ) + 1 : ℝ) : EReal)}.indicator φ x ∂μ₀ := fun n ↦ by
          have hm : MeasurableSet {y | u y < (((n : ℝ) + 1 : ℝ) : EReal)} :=
            measurableSet_lt hu_meas measurable_const
          rw [setIntegral_indicator hm]
          rfl
        simp_rw [hrew]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M₀ 0) ?_
          (integrable_const (max M₀ 0)) ?_ ?_
        · intro n
          have hm : MeasurableSet {y | u y < (((n : ℝ) + 1 : ℝ) : EReal)} :=
            measurableSet_lt hu_meas measurable_const
          exact hφ_cd.continuous.aestronglyMeasurable.restrict.indicator hm
        · intro n
          refine Eventually.of_forall fun x ↦ ?_
          by_cases hx : u x < (((n : ℝ) + 1 : ℝ) : EReal)
          · rw [indicator_of_mem hx]; exact (hM₀ x).trans (le_max_left M₀ 0)
          · rw [indicator_of_notMem hx, norm_zero]; exact le_max_right M₀ 0
        · filter_upwards [hu_fin_μ0] with x hxfin
          have hev : ∀ᶠ n : ℕ in atTop,
              {y | u y < (((n : ℝ) + 1 : ℝ) : EReal)}.indicator φ x = φ x := by
            cases hx_eq : u x with
            | bot => exact absurd hx_eq hxfin.1
            | top => exact absurd hx_eq hxfin.2
            | coe s =>
              obtain ⟨N₀, hN₀⟩ := exists_nat_gt s
              refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
              have hlt : u x < (((n : ℝ) + 1 : ℝ) : EReal) := by
                rw [hx_eq]; refine EReal.coe_lt_coe_iff.mpr ?_
                have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith
              exact indicator_of_mem hlt φ
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      have hlam_tend : Tendsto (fun n : ℕ ↦ ∫ x in Ω, φ x ∂(lamPos ((n : ℝ) + 1))) atTop
          (𝓝 (∫ x in Ω, φ x ∂μs)) := by
        have hnar := tendstoNarrowOn_iff.mp hlamPos_narrow φ hφ_cd.continuous hφ_bdd
        have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact hnar.comp hnat
      have hRHS_tend : Tendsto (fun n : ℕ ↦
          (∫ x in {y | y ∈ Ω ∧ u y < (((n : ℝ) + 1 : ℝ) : EReal)}, φ x ∂μ₀) +
            ∫ x in Ω, φ x ∂(lamPos ((n : ℝ) + 1))) atTop
          (𝓝 ((∫ x in Ω, φ x ∂μ₀) + ∫ x in Ω, φ x ∂μs)) :=
        hμ0_tend.add hlam_tend
      have heq_lim : ∫ x in Ω, ⟪pLaplaceVec p (gradU x), gradient φ x⟫_ℝ ∂volume =
          (∫ x in Ω, φ x ∂μ₀) + ∫ x in Ω, φ x ∂μs :=
        tendsto_nhds_unique (hLHS_tend.congr fun n ↦ hseq n) hRHS_tend
      have hφ_μ0 : IntegrableOn φ Ω μ₀ :=
        Integrable.of_bound hφ_cd.continuous.aestronglyMeasurable M₀ (Eventually.of_forall hM₀)
      have hφ_μs : IntegrableOn φ Ω μs :=
        Integrable.of_bound hφ_cd.continuous.aestronglyMeasurable M₀ (Eventually.of_forall hM₀)
      rw [heq_lim, ← integral_add_measure hφ_μ0 hφ_μs, ← hμ_decomp]
  exact ⟨μ₀, μs, gradU, gradTrunc, lamPos,
    ⟨hu_meas, hu_compl, hu_fin_vol, hu_nonneg, hu_nonneg_vol, hu_fin_μ0, hμ_decomp, hμ0_fin,
     hμs_fin, hμ0_diff, hgradU_meas, fun k hk ↦ (hgt k hk).1, hgradTrunc_ae, hgradTrunc_ae_lt,
     hgradU_zero_level, fun k hk ↦ (hlam_props k hk).1, fun k hk ↦ (hlam_props k hk).2.2.1,
     fun k hk ↦ (hlam_props k hk).2.2.2.2.1, hlamPos_narrow, htrunc_eq, hsupersol, henergy,
     hpLaplace_int, hdist_eq⟩⟩

end CleanSolution

end TauCeti.PDE
