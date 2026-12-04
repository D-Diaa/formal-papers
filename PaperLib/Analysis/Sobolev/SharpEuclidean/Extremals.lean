/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Inequality

import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Classification of Sharp Euclidean Sobolev Extremals and Strictness on Bounded Domains

This module completes the Cordero-Erausquin--Nazaret--Villani (2004) extremal-classification
theorem on `D^{1,p}_0(ℝⁿ)` (`1 < p < n`), proving that:

1. every nonnegative nonzero extremal in `D^{1,p}_0(ℝⁿ)` is almost everywhere equal to a positive
   Talenti bubble `talentiBubble p c lam y₀`;
2. every (possibly sign-changing) nonzero extremal in `D^{1,p}_0(ℝⁿ)` has constant sign a.e. and is
   almost everywhere equal to a signed Talenti bubble `talentiBubble p c lam y₀` (`c ≠ 0`);
3. strict inequality holds in the sharp Euclidean Sobolev inequality whenever `{y | u y = 0}` has
   positive Lebesgue measure — in particular whenever `u` vanishes a.e. outside a ball or has
   compact support;
4. conversely, every Talenti bubble belongs to `D^{1,p}_0(ℝⁿ)` with explicit value and gradient, and
   attains equality in the sharp Euclidean Sobolev inequality.

## Main declarations

* `TauCeti.exists_talentiBubble_ae_eq_of_sobolev_eq_nonneg`:
  classification of nonnegative extremals in `D^{1,p}_0(ℝⁿ)` as positive Talenti bubbles.
* `TauCeti.exists_talentiBubble_ae_eq_of_sobolev_eq`:
  classification of all nonzero extremals in `D^{1,p}_0(ℝⁿ)` as signed Talenti bubbles.
* `TauCeti.sharp_sobolev_strict_of_volume_zero_pos`,
  `TauCeti.sharp_sobolev_strict_of_ae_eq_zero_outside_ball`,
  `TauCeti.sharp_sobolev_strict_of_hasCompactSupport`:
  strict Euclidean Sobolev inequality whenever `{y | u y = 0}` has positive measure.
* `TauCeti.exists_d1p0_talentiBubble`:
  every Talenti bubble belongs to `D^{1,p}_0(ℝⁿ)` and attains equality in the sharp Sobolev
  inequality.
-/

public section

noncomputable section

open Filter InnerProductSpace LineDeriv MeasureTheory Metric Module Real Set TopologicalSpace
  Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

/-! ### 1. Strict slice positivity and classification of normalized nonnegative extremals -/

section NonnegExtremals

/-- One-dimensional Osgood--Gronwall uniqueness on an open convex interval `I ⊆ ℝ`: if `wy : ℝ → ℝ`
is continuous and nonnegative with integrable weak derivative `wy'` on `ℝ`, and on every compact
subinterval `[a, b] ⊆ I` (`a < b`) there exists `M ≥ 0` such that `|wy'(t)| ≤ M * wy(t)^r`
(`1 ≤ r`) for a.e. `t ∈ (a, b)`, then either `wy` vanishes identically on `I` or `0 < wy(t)` for
every `t ∈ I`. -/
private theorem eq_zero_or_pos_on_interval_of_weakDeriv_le_rpow {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {wy wy' : ℝ → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hwy_cont : Continuous wy) (hwy_nn : ∀ t, 0 ≤ wy t)
    (hwy'_int : Integrable wy' volume)
    (hwy_weak : HasWeakLineDerivOn volume (⊤ : Opens ℝ) wy wy' 1)
    (hode : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Ioo a b), |wy' t| ≤ M * wy t ^ r) :
    (∀ t ∈ I, wy t = 0) ∨ (∀ t ∈ I, 0 < wy t) := by
  by_cases hex0 : ∃ t₀ ∈ I, wy t₀ = 0
  · left
    obtain ⟨t₀, ht₀, hwy0⟩ := hex0
    have hstep : ∀ a ∈ I, wy a = 0 → ∃ δ > 0, ∀ t ∈ Ioo (a - δ) (a + δ), wy t = 0 := by
      intro a ha hwa
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hI_open a ha
      set ρ : ℝ := δ₀ / 2
      have hρ : 0 < ρ := half_pos hδ₀
      have hρ_lt : ρ < δ₀ := half_lt_self hδ₀
      have hsub : Icc (a - ρ) (a + ρ) ⊆ I := fun t ht ↦ hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      obtain ⟨M, hM0, haeM⟩ := hode (a - ρ) (a + ρ) (by linarith) hsub
      obtain ⟨smax, _, hsmax⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr (by linarith : a - ρ ≤ a + ρ)) hwy_cont.continuousOn
      set B : ℝ := max (wy smax) 1
      have hB1 : 1 ≤ B := le_max_right _ _
      have hB0 : 0 < B := zero_lt_one.trans_le hB1
      set K : ℝ := M * B ^ (r - 1) + 1
      have hK : 0 < K := by dsimp [K]; positivity
      have haeK : ∀ᵐ t : ℝ, t ∈ Ioo (a - ρ) (a + ρ) → |wy' t| ≤ K * wy t := by
        rw [← ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [haeM, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
        have hwt_le : wy t ≤ B := (hsmax (Ioo_subset_Icc_self htIoo)).trans (le_max_left _ _)
        have hr_le : wy t ^ r ≤ B ^ (r - 1) * wy t := by
          rcases eq_or_lt_of_le (hwy_nn t) with h0 | hpos
          · rw [← h0, Real.zero_rpow (zero_lt_one.trans_le hr).ne', mul_zero]
          · calc wy t ^ r = wy t ^ (r - 1) * wy t := by
                  rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
              _ ≤ B ^ (r - 1) * wy t :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hpos.le hwt_le (sub_nonneg.mpr hr)) hpos.le
        calc |wy' t| ≤ M * wy t ^ r := ht
          _ ≤ M * (B ^ (r - 1) * wy t) := mul_le_mul_of_nonneg_left hr_le hM0
          _ ≤ K * wy t := by dsimp [K]; nlinarith [hwy_nn t]
      set δ : ℝ := min (ρ / 2) (1 / (2 * K))
      have hδ : 0 < δ := lt_min (half_pos hρ) (by positivity)
      have hδρ : δ < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
      have hKδ : K * δ ≤ 1 / 2 := by
        calc K * δ ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
          _ = 1 / 2 := by field_simp [hK.ne']
      obtain ⟨s, hs_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr (by linarith : a - δ ≤ a + δ)) hwy_cont.continuousOn
      have ha_mem : a ∈ Icc (a - δ) (a + δ) := ⟨by linarith, by linarith⟩
      have hws_le_half : wy s ≤ (1 / 2) * wy s := by
        have hftc :=
          (hwy_weak.mono (Ω' := ⟨Ioo (a - δ) (a + δ), isOpen_Ioo⟩) le_top).integral_eq_sub
            hwy'_int.integrableOn hwy_cont.continuousOn .rfl ha_mem hs_mem
        rw [hwa, sub_zero] at hftc
        have hae_uIoc : ∀ᵐ τ : ℝ, τ ∈ Set.uIoc a s → ‖wy' τ‖ ≤ K * wy s := by
          refine haeK.mono fun τ hτ hτ_mem ↦ ?_
          have hτ_δ : τ ∈ Icc (a - δ) (a + δ) :=
            uIcc_subset_Icc ha_mem hs_mem (uIoc_subset_uIcc hτ_mem)
          have hτ_ρ : τ ∈ Ioo (a - ρ) (a + ρ) := ⟨by linarith [hτ_δ.1], by linarith [hτ_δ.2]⟩
          rw [Real.norm_eq_abs]
          exact (hτ hτ_ρ).trans (mul_le_mul_of_nonneg_left (hs_max hτ_δ) hK.le)
        have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_uIoc
        rw [hftc, Real.norm_of_nonneg (hwy_nn s)] at hnorm_int
        have hsa : |s - a| ≤ δ :=
          abs_sub_le_iff.mpr ⟨by linarith [hs_mem.2], by linarith [hs_mem.1]⟩
        calc wy s ≤ K * wy s * |s - a| := hnorm_int
          _ ≤ K * wy s * δ := mul_le_mul_of_nonneg_left hsa (mul_nonneg hK.le (hwy_nn s))
          _ = (K * δ) * wy s := by ring
          _ ≤ (1 / 2) * wy s := mul_le_mul_of_nonneg_right hKδ (hwy_nn s)
      exact ⟨δ, hδ, fun t ht ↦ le_antisymm
        ((hs_max (Ioo_subset_Icc_self ht)).trans (by linarith [hwy_nn s])) (hwy_nn t)⟩
    let V : Set ℝ := {t : ℝ | ∃ δ > 0, ∀ s ∈ Ioo (t - δ) (t + δ), wy s = 0}
    have hV_open : IsOpen V := by
      rw [Metric.isOpen_iff]
      rintro t ⟨δ, hδ, htδ⟩
      refine ⟨δ / 2, half_pos hδ, fun t' ht' ↦ ⟨δ / 2, half_pos hδ, fun s hs ↦ htδ s ?_⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht'
      exact ⟨by linarith [hs.1, ht'.2, half_lt_self hδ],
        by linarith [hs.2, ht'.1, half_lt_self hδ]⟩
    have hPos_open : IsOpen {t : ℝ | 0 < wy t} := isOpen_lt continuous_const hwy_cont
    have hcov : I ⊆ V ∪ {t : ℝ | 0 < wy t} := fun t htI ↦ by
      rcases eq_or_lt_of_le (hwy_nn t) with h0 | hpos
      · exact Or.inl (hstep t htI h0.symm)
      · exact Or.inr hpos
    have hdisj : I ∩ (V ∩ {t : ℝ | 0 < wy t}) = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨_, ⟨δ, hδ, htδ⟩, hpos : 0 < wy t⟩
      have h0 : wy t = 0 := htδ t ⟨by linarith, by linarith⟩
      linarith
    rcases isPreconnected_iff_subset_of_disjoint.mp hI_conv.isPreconnected V {t | 0 < wy t}
        hV_open hPos_open hcov hdisj with hIV | hIPos
    · intro t htI
      obtain ⟨δ, hδ, htδ⟩ := hIV htI
      exact htδ t ⟨by linarith, by linarith⟩
    · exact absurd (hIPos ht₀) (by simp [hwy0])
  · right
    push Not at hex0
    exact fun t ht ↦ lt_of_le_of_ne (hwy_nn t) (hex0 t ht).symm

/-- Extend a unit vector `e : EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) to an `OrthonormalBasis` whose
first vector is `e`. -/
private theorem exists_orthonormalBasis_zero_eq {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      b ⟨0, by omega⟩ = e := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have horth : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ e) := by
    refine ⟨fun i ↦ by simpa using he, fun i j hij ↦ ?_⟩
    exfalso
    exact hij (Subtype.ext ((mem_singleton_iff.mp i.2).trans (mem_singleton_iff.mp j.2).symm))
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb i₀ (mem_singleton i₀)⟩

private theorem hasCompactSupport_lineSection_aux {n : ℕ} {F : Type*} [Zero F]
    {ψ : EuclideanSpace ℝ (Fin n) → F} (hψ : HasCompactSupport ψ)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) :
    HasCompactSupport (fun t : ℝ ↦ ψ ((y : EuclideanSpace ℝ (Fin n)) + t • e)) := by
  obtain ⟨R, hR⟩ := hψ.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ) (R + ‖(y : EuclideanSpace ℝ (Fin n))‖)) fun t ht ↦ ?_
  have hnorm := mem_closedBall_zero_iff.mp (hR (subset_tsupport ψ (Function.mem_support.mp ht)))
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  have htri : |t| ≤ ‖(y : EuclideanSpace ℝ (Fin n)) + t • e‖ +
      ‖(y : EuclideanSpace ℝ (Fin n))‖ := by
    calc |t| = ‖((y : EuclideanSpace ℝ (Fin n)) + t • e) - (y : EuclideanSpace ℝ (Fin n))‖ := by
          rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- If `v ≥ 0` on a nonempty open convex domain `D ⊆ ℝⁿ` (`n ≥ 1`) has the property that along
every coordinate direction `e_j`, almost every parallel line slice in `D` has a representative that
is either identically `0` on the slice or strictly positive everywhere on the slice, and `v` is not
a.e. zero on `D`, then `0 < v x` for a.e. `x ∈ D`. -/
private theorem ae_pos_on_domain_of_slice_dichotomy {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_ne : D.Nonempty) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_meas : AEStronglyMeasurable v volume)
    (hv_nn : 0 ≤ᵐ[volume] v)
    (hv_not_zero : ¬ v =ᵐ[volume.restrict D] 0)
    (hdich : ∀ j : Fin n,
      let e := EuclideanSpace.basisFun (Fin n) ℝ j
      ∀ᵐ y : (ℝ ∙ e)ᗮ, ∃ wy : ℝ → ℝ,
        ((fun t ↦ v ((y : EuclideanSpace ℝ (Fin n)) + t • e)) =ᵐ[volume] wy) ∧
        ((∀ t, (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D → wy t = 0) ∨
          (∀ t, (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D → 0 < wy t))) :
    ∀ᵐ x ∂volume.restrict D, 0 < v x := by
  set Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨D, hD_open⟩
  set χ : EuclideanSpace ℝ (Fin n) → ℝ := {x | 0 < v x}.indicator 1
  have hS_nm : NullMeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 < v x} volume :=
    hv_meas.aemeasurable.nullMeasurable (measurableSet_lt measurable_const measurable_id)
  have hχ_meas : AEStronglyMeasurable χ volume :=
    aestronglyMeasurable_const.indicator₀ hS_nm
  have hχ_loc : LocallyIntegrableOn χ Ω volume := by
    change LocallyIntegrableOn χ D volume
    rw [locallyIntegrableOn_iff hD_open.isLocallyClosed]
    intro K _ hK
    refine (integrableOn_const (C := (1 : ℝ)) hK.measure_lt_top.ne).mono' hχ_meas.restrict
      (.of_forall fun x ↦ ?_)
    dsimp [χ]
    by_cases hx : 0 < v x <;> simp [hx]
  set eb := EuclideanSpace.basisFun (Fin n) ℝ
  have hχ_dir : ∀ j : Fin n, HasWeakLineDerivOn volume Ω χ 0 (eb j) := fun j ↦ by
    set e := eb j
    have he : ‖e‖ = 1 := eb.orthonormal.1 j
    have hL := measurePreserving_orthogonalLineEquiv e he
    refine hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, hχ_loc, locallyIntegrableOn_const 0, fun ψ ↦ ?_⟩
    simp only [Pi.zero_apply, smul_zero, integral_zero, neg_zero]
    have hemb := (orthogonalLineEquiv e he).toHomeomorph.measurableEmbedding
    have hint1 : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
        lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalLineEquiv e he p) e •
          χ (orthogonalLineEquiv e he p)) (volume.prod volume) := by
      simpa only [Function.comp_def] using hL.integrable_comp_of_integrable
        (integrable_lineDeriv_smul_of_locallyIntegrableOn hχ_loc ψ e)
    rw [← hL.integral_comp hemb
        (fun x ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x e • χ x),
      integral_prod _ hint1]
    have hzero_ae : ∀ᵐ y : (ℝ ∙ e)ᗮ,
        ∫ t : ℝ, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
          (orthogonalLineEquiv e he (y, t)) e • χ (orthogonalLineEquiv e he (y, t)) = 0 := by
      filter_upwards [hdich j] with y ⟨wy, hwy_ae, hwy_or⟩
      simp only [orthogonalLineEquiv_apply]
      set Iy : Set ℝ := {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D}
      have hIy_open : IsOpen Iy :=
        hD_open.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have hline_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun t : ℝ ↦ (y : EuclideanSpace ℝ (Fin n)) + t • e) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      let ψy : 𝓓(⟨Iy, hIy_open⟩, ℝ) :=
        ⟨fun t ↦ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) ((y : EuclideanSpace ℝ (Fin n)) + t • e),
          ψ.contDiff.comp hline_smooth,
          hasCompactSupport_lineSection_aux ψ.hasCompactSupport e he y,
          (tsupport_comp_subset_preimage (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
            hline_smooth.continuous).trans fun _ ht ↦ ψ.tsupport_subset ht⟩
      have hψy_coe : (ψy : ℝ → ℝ) = fun t ↦
          (ψ : EuclideanSpace ℝ (Fin n) → ℝ) ((y : EuclideanSpace ℝ (Fin n)) + t • e) := rfl
      have hderiv_ψy : ∀ t : ℝ, lineDeriv ℝ (ψy : ℝ → ℝ) t 1 =
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
            ((y : EuclideanSpace ℝ (Fin n)) + t • e) e := fun t ↦ by
        have hd1 := (ψ.contDiff.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable
          one_ne_zero ((y : EuclideanSpace ℝ (Fin n)) + t • e)
        have hd2 : HasDerivAt (fun s : ℝ ↦ (y : EuclideanSpace ℝ (Fin n)) + s • e) e t := by
          simpa using (hasDerivAt_id t).smul_const e |>.const_add (y : EuclideanSpace ℝ (Fin n))
        have hd_comp : HasDerivAt (ψy : ℝ → ℝ)
            (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
              ((y : EuclideanSpace ℝ (Fin n)) + t • e) e) t := by
          rw [hψy_coe]; exact hd1.hasFDerivAt.comp_hasDerivAt t hd2
        have hline1 : HasLineDerivAt ℝ (ψy : ℝ → ℝ)
            (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
              ((y : EuclideanSpace ℝ (Fin n)) + t • e) e) t 1 := by
          have h1 : HasDerivAt (fun s : ℝ ↦ t + s • (1 : ℝ)) 1 0 := by
            simpa only [smul_eq_mul, mul_one] using (hasDerivAt_id' (0 : ℝ)).const_add t
          have h0 : HasDerivAt (ψy : ℝ → ℝ)
              (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
                ((y : EuclideanSpace ℝ (Fin n)) + t • e) e) (t + (0 : ℝ) • (1 : ℝ)) := by
            simpa only [zero_smul, add_zero] using hd_comp
          simpa only [HasLineDerivAt, Function.comp_def, mul_one] using h0.comp (0 : ℝ) h1
        rw [hd1.lineDeriv_eq_fderiv, hline1.lineDeriv]
      obtain ⟨c_y, hc_y⟩ : ∃ c : ℝ, ∀ t ∈ Iy, (if 0 < wy t then (1 : ℝ) else 0) = c := by
        rcases hwy_or with h0 | hpos
        · exact ⟨0, fun t ht ↦ by simp [h0 t ht]⟩
        · exact ⟨1, fun t ht ↦ by simp [hpos t ht]⟩
      have hcongr_t : (fun t : ℝ ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
            ((y : EuclideanSpace ℝ (Fin n)) + t • e) e •
            χ ((y : EuclideanSpace ℝ (Fin n)) + t • e)) =ᵐ[volume]
          fun t : ℝ ↦ lineDeriv ℝ (ψy : ℝ → ℝ) t 1 • c_y := by
        filter_upwards [hwy_ae] with t (hvt : v ((y : EuclideanSpace ℝ (Fin n)) + t • e) = wy t)
        rw [← hderiv_ψy t]
        by_cases htIy : t ∈ Iy
        · have hχ_eq : χ ((y : EuclideanSpace ℝ (Fin n)) + t • e) = c_y := by
            simp only [χ, indicator_apply, mem_ofPred_eq, Pi.one_apply, hvt]
            exact hc_y t htIy
          rw [hχ_eq]
        · have htsupp : t ∉ tsupport (ψy : ℝ → ℝ) := fun h ↦ htIy (ψy.tsupport_subset h)
          have hd0 : lineDeriv ℝ (ψy : ℝ → ℝ) t 1 = 0 := by
            have hf0 : fderiv ℝ (ψy : ℝ → ℝ) t = 0 := by
              by_contra hne
              exact htsupp (tsupport_fderiv_subset ℝ
                (subset_tsupport _ (Function.mem_support.mpr hne)))
            rw [((ψy.contDiff.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable
              one_ne_zero t).lineDeriv_eq_fderiv, hf0, zero_apply]
          simp [hd0]
      rw [integral_congr_ae hcongr_t]
      simpa using (hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Iy, hIy_open⟩) (v := (1 : ℝ))
        c_y).integral_lineDeriv_smul_eq_neg_integral_smul ψy
    exact (integral_congr_ae hzero_ae).trans (by simp)
  have hχ_fderiv : HasWeakFDerivOn (μ := volume) Ω χ 0 := by
    refine eb.toBasis.hasWeakFDerivOn_of_forall (μ := volume) hχ_loc fun j ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, Pi.zero_apply, zero_apply]
    exact hχ_dir j
  obtain ⟨gχ, _, hχ_ae, hgχ_deriv⟩ :=
    hχ_fderiv.exists_contDiffOn_one_ae_eq continuousOn_const
  obtain ⟨x₀, hx₀D⟩ := hD_ne
  have hgχ_const : ∀ x ∈ D, gχ x = gχ x₀ := fun x hxD ↦ by
    refine hD_conv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun y hy ↦ (hgχ_deriv y hy).differentiableAt.differentiableWithinAt) (fun y hy ↦ ?_)
      hxD hx₀D
    rw [fderivWithin_eq_fderiv (𝕜 := ℝ) (hD_open.uniqueDiffWithinAt hy)
      (hgχ_deriv y hy).differentiableAt, (hgχ_deriv y hy).fderiv]
    rfl
  have hχ_const_ae : χ =ᵐ[volume.restrict D] fun _ ↦ gχ x₀ := by
    filter_upwards [hχ_ae, ae_restrict_mem hD_open.measurableSet] with x hx hxD
    rw [hx, hgχ_const x hxD]
  have hneBot : (ae (volume.restrict D)).NeBot :=
    ae_restrict_neBot.mpr (hD_open.measure_pos volume ⟨x₀, hx₀D⟩).ne'
  obtain ⟨x₁, hx₁⟩ := hχ_const_ae.exists
  have hor01 : gχ x₀ = 0 ∨ gχ x₀ = 1 := by
    dsimp [χ] at hx₁
    by_cases hpos : 0 < v x₁
    · exact Or.inr (by simpa [hpos] using hx₁.symm)
    · exact Or.inl (by simpa [hpos] using hx₁.symm)
  rcases hor01 with h0 | h1
  · exfalso
    apply hv_not_zero
    filter_upwards [hχ_const_ae, ae_restrict_of_ae hv_nn] with x hx hvx
    rw [h0] at hx
    dsimp [χ] at hx
    by_contra hne0
    have hpos : 0 < v x := lt_of_le_of_ne hvx (Ne.symm hne0)
    simp [hpos] at hx
  · filter_upwards [hχ_const_ae] with x hx
    rw [h1] at hx
    dsimp [χ] at hx
    by_contra hnp
    simp [hnp] at hx

/-- Local boundedness of `‖gradient F‖` on any compact subset of `D = interior {φ ≠ ⊤}` for a
proper convex potential `φ`. -/
private theorem exists_norm_gradient_toReal_le_on_compact {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hbot : ∀ x, φ x ≠ ⊥)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKD : K ⊆ interior {x | φ x ≠ ⊤}) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ‖gradient (fun z ↦ (φ z).toReal) x‖ ≤ L := by
  set D : Set (EuclideanSpace ℝ (Fin n)) := interior {x | φ x ≠ ⊤}
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (φ z).toReal
  have hF_lip : LocallyLipschitzOn D F :=
    ((convexOn_toReal hconv hbot).subset interior_subset
      (convex_setOf_ne_top hconv).interior).locallyLipschitzOn isOpen_interior
  obtain ⟨δ, hδ, hδD⟩ := hK.exists_cthickening_subset_open isOpen_interior hKD
  obtain ⟨L, hL_lip⟩ := (hF_lip.mono hδD).exists_lipschitzOnWith_of_compact hK.cthickening
  refine ⟨(L : ℝ), NNReal.coe_nonneg L, fun x hxK ↦ ?_⟩
  by_cases hdiff : DifferentiableAt ℝ F x
  · have hnhds : Metric.cthickening δ K ∈ 𝓝 x :=
      Filter.mem_of_superset (Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening hδ _ hxK)) (Metric.thickening_subset_cthickening _ _)
    simpa [gradient] using norm_fderiv_le_of_lipschitzOn ℝ hnhds hL_lip
  · simp [gradient_eq_zero_of_not_differentiableAt hdiff]

/-- Core classification of normalized nonnegative extremals over plain measurable functions
`uFn : ℝⁿ → ℝ` and `Dv : ℝⁿ → ℝⁿ`, avoiding `whnf` unfolding of `D1p0.sobolevEmbeddingL`. -/
private theorem exists_unit_talentiBubble_core {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n)
    {uFn : EuclideanSpace ℝ (Fin n) → ℝ}
    (huFn_mem : MemLp uFn (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hu_nn : 0 ≤ᵐ[volume] uFn)
    (hnorm : ∫ y : EuclideanSpace ℝ (Fin n), max (uFn y) 0 ^ sobolevConjugate n p = 1)
    {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {wseq : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)}
    {Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin n) × ℝ | φ z.1 ≤ z.2})
    (hbot : ∀ x, φ x ≠ ⊥)
    (hH : ∀ᵐ x : EuclideanSpace ℝ (Fin n), φ x ≠ ⊤ →
      (H x).IsPositive ∧ ∀ ε > 0, ∀ᶠ x' in 𝓝 x,
        ∀ y' ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ x',
          ‖y' - gradient (fun z ↦ (φ z).toReal) x - H x (x' - x)‖ ≤ ε * ‖x' - x‖)
    (hr1 : 1 ≤ sobolevConjugate n p / cenvExp n p)
    (hv_meas : AEStronglyMeasurable (fun x ↦ max (uFn x) 0 ^ cenvExp n p) volume)
    (hv_int : Integrable
      (fun x ↦ |max (uFn x) 0 ^ cenvExp n p| ^ (sobolevConjugate n p / cenvExp n p)) volume)
    (hDv_int : Integrable Dv volume)
    (hw_lim : Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n),
      ‖wseq k x - max (uFn x) 0 ^ cenvExp n p‖ₑ ^ (sobolevConjugate n p / cenvExp n p))
      atTop (𝓝 0))
    (hDw_lim : Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n),
      ‖gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) x - Dv x‖ₑ) atTop (𝓝 0))
    (hv_zero_compl : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      x ∉ interior {z | φ z ≠ ⊤} → max (uFn x) 0 ^ cenvExp n p = 0)
    (hDvF_int : IntegrableOn (fun x ↦ ‖Dv x‖ * ‖gradient (fun z ↦ (φ z).toReal) x‖)
      (interior {z | φ z ≠ ⊤}))
    (hMA_pos : ∀ᵐ x ∂volume.restrict (interior {z | φ z ≠ ⊤}),
      0 < max (uFn x) 0 ^ sobolevConjugate n p →
        max (uFn x) 0 ^ sobolevConjugate n p =
          (H x).det * talentiProfile p (gradient (fun z ↦ (φ z).toReal) x) ^
            sobolevConjugate n p)
    (hAMGM_rig : ∀ᵐ x ∂volume.restrict (interior {z | φ z ≠ ⊤}),
      0 < max (uFn x) 0 ^ cenvExp n p →
        H x = (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap / (n : ℝ)) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    (hIBP_eq : ∫ x in interior {z | φ z ≠ ⊤},
        max (uFn x) 0 ^ cenvExp n p *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap =
      -∫ x in interior {z | φ z ≠ ⊤},
        ⟪Dv x, gradient (fun z ↦ (φ z).toReal) x⟫_ℝ)
    {C : ℝ} (hC_pos : 0 < C)
    (hDv_law : ∀ᵐ x ∂volume.restrict (interior {z | φ z ≠ ⊤}),
      ‖Dv x‖ = C * (max (uFn x) 0 ^ cenvExp n p) ^ (sobolevConjugate n p / cenvExp n p) *
        ‖gradient (fun z ↦ (φ z).toReal) x‖ ^ (1 / (p - 1))) :
    ∃ (scale : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)), 0 < scale ∧
      uFn =ᵐ[volume] talentiBubble p 1 scale y₀ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hn : 2 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hp.trans hpn)
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  set q : ℝ := cenvExp n p
  have hq_pos : 0 < q := zero_lt_one.trans (one_lt_cenvExp hn hp hpn)
  set r : ℝ := sobolevConjugate n p / q
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (uFn x) 0 ^ q
  set D : Set (EuclideanSpace ℝ (Fin n)) := interior {z | φ z ≠ ⊤}
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (φ z).toReal
  have hD_open : IsOpen D := isOpen_interior
  have hD_conv : Convex ℝ D := (convex_setOf_ne_top hconv).interior
  have hv_nn : 0 ≤ᵐ[volume] v := .of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _
  have hv_r_eq : ∀ x, v x ^ r = max (uFn x) 0 ^ sobolevConjugate n p := fun x ↦ by
    dsimp [v, r]
    rw [← Real.rpow_mul (le_max_right _ _), mul_div_cancel₀ _ hq_pos.ne']
  have hu_zero_compl : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∉ D →
      max (uFn x) 0 ^ sobolevConjugate n p = 0 := by
    filter_upwards [hv_zero_compl] with x hx hxD
    rw [← hv_r_eq x]
    dsimp [v]
    rw [hx hxD, Real.zero_rpow (zero_lt_one.trans_le hr1).ne']
  have hv_not_zero : ¬ v =ᵐ[volume.restrict D] 0 := by
    intro hv0
    have hD0 : ∀ᵐ x ∂volume.restrict D, max (uFn x) 0 ^ sobolevConjugate n p = 0 := by
      filter_upwards [hv0] with x (hx : v x = 0)
      rw [← hv_r_eq x, hx, Real.zero_rpow (zero_lt_one.trans_le hr1).ne']
    rw [ae_restrict_iff' hD_open.measurableSet] at hD0
    have hall0 : (fun x ↦ max (uFn x) 0 ^ sobolevConjugate n p) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hD0, hu_zero_compl] with x hx1 hx2
      by_cases hxD : x ∈ D
      · exact hx1 hxD
      · exact hx2 hxD
    have h0 : ∫ y : EuclideanSpace ℝ (Fin n), max (uFn y) 0 ^ sobolevConjugate n p = 0 :=
      (integral_congr_ae hall0).trans (by simp)
    linarith [hnorm]
  have hD_ne : D.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    apply hv_not_zero
    simp [hemp, Measure.restrict_empty, EventuallyEq]
  have hslice_dich_unit : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      ∀ᵐ y : (ℝ ∙ e)ᗮ, ∀ wy : ℝ → ℝ, Continuous wy →
        ((fun t ↦ v ((y : EuclideanSpace ℝ (Fin n)) + t • e)) =ᵐ[volume] wy) →
        ((∀ t, (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D → wy t = 0) ∨
          (∀ t, (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D → 0 < wy t)) := by
    intro e he
    have hL := measurePreserving_orthogonalLineEquiv e he
    have hDv_law_global : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∈ D →
        ‖Dv x‖ = C * v x ^ r * ‖gradient F x‖ ^ (1 / (p - 1)) :=
      (ae_restrict_iff' hD_open.measurableSet).mp hDv_law
    have hslice_ex := exists_ae_line_continuous_weakDeriv hr1 hv_meas hv_int hDv_int hw_lim
      hDw_lim hv_nn hD_conv hv_zero_compl e he
    filter_upwards [hslice_ex,
      Measure.ae_ae_of_ae_prod (hL.quasiMeasurePreserving.ae hDv_law_global)]
      with y ⟨wy₀, hwy₀_cont, hwy₀_nn, _, _, _, _, hwy₀'_int, hwy₀_ae, hwy₀_weak⟩ hy_law
      wy hwy_cont hwy_ae
    have hwy_eq : wy = wy₀ :=
      Measure.eq_of_ae_eq (hwy_ae.symm.trans hwy₀_ae) hwy_cont hwy₀_cont
    subst hwy_eq
    set Iy : Set ℝ := {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D}
    have hIy_open : IsOpen Iy :=
      hD_open.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hIy_conv : Convex ℝ Iy := by
      intro t₁ ht₁ t₂ ht₂ a b ha hb hab
      change (y : EuclideanSpace ℝ (Fin n)) + (a * t₁ + b * t₂) • e ∈ D
      have heq_pt : (y : EuclideanSpace ℝ (Fin n)) + (a * t₁ + b * t₂) • e =
          a • ((y : EuclideanSpace ℝ (Fin n)) + t₁ • e) +
            b • ((y : EuclideanSpace ℝ (Fin n)) + t₂ • e) := by
        rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, hab,
          one_smul, add_smul]
      rw [heq_pt]; exact hD_conv ht₁ ht₂ ha hb hab
    refine eq_zero_or_pos_on_interval_of_weakDeriv_le_rpow hIy_open hIy_conv hr1
      hwy_cont hwy₀_nn hwy₀'_int hwy₀_weak fun a b hab hIcc_sub ↦ ?_
    set seg : Set (EuclideanSpace ℝ (Fin n)) :=
      (fun t : ℝ ↦ (y : EuclideanSpace ℝ (Fin n)) + t • e) '' Icc a b
    have hseg_cpt : IsCompact seg :=
      isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
    have hseg_D : seg ⊆ D := by
      rintro _ ⟨t, ht, rfl⟩; exact hIcc_sub ht
    obtain ⟨L, hL0, hL_bd⟩ := exists_norm_gradient_toReal_le_on_compact hconv hbot hseg_cpt hseg_D
    refine ⟨C * L ^ (1 / (p - 1)), by positivity, ?_⟩
    filter_upwards [ae_restrict_of_ae hy_law, ae_restrict_of_ae hwy_ae,
      ae_restrict_mem measurableSet_Ioo] with t ht_law hvt htIoo
    simp only [orthogonalLineEquiv_apply] at ht_law
    have htD : (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D := hIcc_sub (Ioo_subset_Icc_self htIoo)
    have ht_seg : (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ seg :=
      ⟨t, Ioo_subset_Icc_self htIoo, rfl⟩
    calc |⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ|
        ≤ ‖Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e)‖ := by
          simpa [he] using abs_real_inner_le_norm (Dv (_ + t • e)) e
      _ = C * v ((y : EuclideanSpace ℝ (Fin n)) + t • e) ^ r *
            ‖gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e)‖ ^ (1 / (p - 1)) := ht_law htD
      _ ≤ C * v ((y : EuclideanSpace ℝ (Fin n)) + t • e) ^ r * L ^ (1 / (p - 1)) := by
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (hL_bd _ ht_seg) (by positivity)) ?_
          exact mul_nonneg hC_pos.le
            (Real.rpow_nonneg (Real.rpow_nonneg (le_max_right _ _) _) _)
      _ = (C * L ^ (1 / (p - 1))) * wy t ^ r := by rw [hvt]; ring
  have hv_pos_D : ∀ᵐ x ∂volume.restrict D, 0 < v x := by
    refine ae_pos_on_domain_of_slice_dichotomy hD_open hD_conv hD_ne hv_meas hv_nn hv_not_zero
      fun j ↦ ?_
    set e := EuclideanSpace.basisFun (Fin n) ℝ j
    have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 j
    filter_upwards [exists_ae_line_continuous_weakDeriv hr1 hv_meas hv_int hDv_int hw_lim hDw_lim
        hv_nn hD_conv hv_zero_compl e he,
      hslice_dich_unit e he] with y ⟨wy, hwy_cont, _, _, _, _, _, _, hwy_ae, _⟩ hy_dich
    exact ⟨wy, hwy_ae, hy_dich wy hwy_cont hwy_ae⟩
  have hpos_all_unit : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      ∀ᵐ y : (ℝ ∙ e)ᗮ, ∀ wy : ℝ → ℝ, Continuous wy →
        ((fun t ↦ v ((y : EuclideanSpace ℝ (Fin n)) + t • e)) =ᵐ[volume] wy) →
        ∀ t, (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D → 0 < wy t := by
    intro e he
    have hL := measurePreserving_orthogonalLineEquiv e he
    have hv_pos_global : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∈ D → 0 < v x :=
      (ae_restrict_iff' hD_open.measurableSet).mp hv_pos_D
    filter_upwards [hslice_dich_unit e he,
      Measure.ae_ae_of_ae_prod (hL.quasiMeasurePreserving.ae hv_pos_global)]
      with y hy_dich hy_pos wy hwy_cont hwy_ae t htD
    rcases hy_dich wy hwy_cont hwy_ae with h0_all | hpos_all
    · set Iy : Set ℝ := {s : ℝ | (y : EuclideanSpace ℝ (Fin n)) + s • e ∈ D}
      have hIy_open : IsOpen Iy :=
        hD_open.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have hneBot_Iy : (ae (volume.restrict Iy)).NeBot :=
        ae_restrict_neBot.mpr (hIy_open.measure_pos volume ⟨t, htD⟩).ne'
      have hcontr : ∀ᵐ s ∂volume.restrict Iy, False := by
        filter_upwards [ae_restrict_of_ae hy_pos, ae_restrict_of_ae hwy_ae,
          ae_restrict_mem hIy_open.measurableSet] with s hs_pos hsv hsIy
        simp only [orthogonalLineEquiv_apply] at hs_pos
        have h1 : 0 < wy s := hsv ▸ hs_pos hsIy
        have h2 : wy s = 0 := h0_all s hsIy
        linarith
      exact False.elim hcontr.exists.choose_spec
    · exact hpos_all t htD
  set lam : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap / (n : ℝ)
  have hH_smul_ae : ∀ᵐ x ∂volume.restrict D,
      H x = lam x • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    filter_upwards [hAMGM_rig, hv_pos_D] with x hx hvx
    exact hx hvx
  have hlam_weak : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      HasWeakLineDerivOn volume ⟨D, isOpen_interior⟩
        (fun x ↦ ⟪gradient F x, e⟫_ℝ) lam e := by
    intro e he
    obtain ⟨b, hb0⟩ := exists_orthonormalBasis_zero_eq hn e he
    let i₀ : Fin n := ⟨0, by omega⟩
    have hweak_b := (alexandrov_trace_ibp hconv hbot hH hr1 hv_meas hv_int hDv_int hw_lim hDw_lim
      hv_nn hv_zero_compl hDvF_int b).2.2 hIBP_eq
      (fun i ↦ hpos_all_unit (b i) (b.orthonormal.1 i)) i₀
    rw [hb0] at hweak_b
    refine hweak_b.congr_ae_deriv ?_
    filter_upwards [hH_smul_ae] with x hx
    rw [hx, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  obtain ⟨lam₀, b₀, hlam_const_ae, hgrad_aff_ae⟩ :=
    exists_affine_ae_eq_gradient_of_hessian_eq_smul_id hn hconv hbot hD_ne hlam_weak
  have hH_const_ae : ∀ᵐ x ∂volume.restrict D,
      H x = lam₀ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    filter_upwards [hH_smul_ae, hlam_const_ae] with x hx hlamx
    rw [hx, hlamx]
  have hdet_ae : ∀ᵐ x ∂volume.restrict D, (H x).det = lam₀ ^ n := by
    filter_upwards [hH_const_ae] with x hx
    rw [hx, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
      finrank_euclideanSpace_fin]
  have hlam₀_nn : 0 ≤ lam₀ := by
    have hneBot_D : (ae (volume.restrict D)).NeBot :=
      ae_restrict_neBot.mpr (hD_open.measure_pos volume hD_ne).ne'
    have hae_nn : ∀ᵐ x ∂volume.restrict D, 0 ≤ lam₀ := by
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩
      have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, by omega⟩
      filter_upwards [ae_restrict_of_ae hH, hH_const_ae,
        ae_restrict_mem hD_open.measurableSet] with x hx hHx hxD
      have hpos_x := (hx (interior_subset hxD)).1
      have hq_nn := ((H x).isPositive_iff.mp hpos_x).2 e₀
      rw [hHx, smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one] at hq_nn
      exact hq_nn
    exact hae_nn.exists.choose_spec
  have hMA_D : ∀ᵐ x ∂volume.restrict D,
      max (uFn x) 0 ^ sobolevConjugate n p =
        lam₀ ^ n * talentiProfile p (lam₀ • x + b₀) ^ sobolevConjugate n p := by
    filter_upwards [hMA_pos, hv_pos_D, hdet_ae, hgrad_aff_ae] with x hma hvx hdetx hgradx
    have hupos : 0 < max (uFn x) 0 ^ sobolevConjugate n p := by
      rw [← hv_r_eq x]; exact Real.rpow_pos_of_pos hvx r
    rw [hma hupos, hdetx, hgradx]
  have hlam₀_pos : 0 < lam₀ := by
    rcases eq_or_lt_of_le hlam₀_nn with rfl | hpos
    · exfalso
      apply hv_not_zero
      filter_upwards [hMA_D] with x hx
      rw [zero_pow (by omega : n ≠ 0), zero_mul] at hx
      have hu0 : max (uFn x) 0 = 0 := by
        by_contra hne
        have hp_pos : 0 < max (uFn x) 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hp_pos _).ne' hx
      dsimp [v]; rw [hu0, Real.zero_rpow hq_pos.ne']
    · exact hpos
  set scale : ℝ := lam₀⁻¹
  have hscale_pos : 0 < scale := inv_pos.mpr hlam₀_pos
  set y₀ : EuclideanSpace ℝ (Fin n) := -(scale • b₀)
  have haff_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      lam₀ • x + b₀ = scale⁻¹ • (x - y₀) := fun x ↦ by
    dsimp [scale, y₀]
    rw [inv_inv, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hlam₀_pos.ne', one_smul]
  have hbubble_pstar : ∀ x : EuclideanSpace ℝ (Fin n),
      lam₀ ^ n * talentiProfile p (lam₀ • x + b₀) ^ sobolevConjugate n p =
        talentiBubble p 1 scale y₀ x ^ sobolevConjugate n p := fun x ↦ by
    rw [haff_eq x, talentiBubble_def, one_mul,
      Real.mul_rpow (Real.rpow_nonneg hscale_pos.le _) (talentiProfile_nonneg hp hpn _),
      ← Real.rpow_mul hscale_pos.le,
      neg_div, neg_mul, sub_div_mul_sobolevConjugate hp0.ne' hpn]
    congr 1
    dsimp [scale]
    rw [Real.inv_rpow hlam₀_pos.le, Real.rpow_neg hlam₀_pos.le, inv_inv, Real.rpow_natCast]
  have hbubble_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ talentiBubble p 1 scale y₀ x ^ sobolevConjugate n p)
      volume := by
    have hprof_int := integrable_talentiProfile_rpow_sobolevConjugate hp hpn
    have hcomp_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        scale ^ (-(n : ℝ)) * talentiProfile p (scale⁻¹ • (x - y₀)) ^ sobolevConjugate n p)
        volume := by
      have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          talentiProfile p (scale⁻¹ • x) ^ sobolevConjugate n p) volume :=
        hprof_int.comp_smul (inv_ne_zero hscale_pos.ne')
      exact (h1.comp_sub_right y₀).const_mul (scale ^ (-(n : ℝ)))
    refine hcomp_int.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [talentiBubble_def, one_mul,
      Real.mul_rpow (Real.rpow_nonneg hscale_pos.le _) (talentiProfile_nonneg hp hpn _),
      ← Real.rpow_mul hscale_pos.le, neg_div, neg_mul, sub_div_mul_sobolevConjugate hp0.ne' hpn]
  have hset_int_D : ∫ x in D, talentiBubble p 1 scale y₀ x ^ sobolevConjugate n p = 1 := by
    have hcongr_D : (fun x ↦ talentiBubble p 1 scale y₀ x ^ sobolevConjugate n p) =ᵐ[
        volume.restrict D] fun x ↦ max (uFn x) 0 ^ sobolevConjugate n p := by
      filter_upwards [hMA_D] with x hx
      rw [hx, hbubble_pstar x]
    rw [integral_congr_ae hcongr_D]
    have hpos_int : Integrable (fun x ↦ max (uFn x) 0 ^ sobolevConjugate n p) volume := by
      have h := huFn_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hpstar_pos.le] at h
      refine h.mono' (((continuous_id.max continuous_const).rpow_const fun _ ↦
        Or.inr hpstar_pos.le).comp_aestronglyMeasurable huFn_mem.aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _), Real.norm_eq_abs]
      exact Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _))
        hpstar_pos.le
    have hcompl_int : ∫ x in Dᶜ, max (uFn x) 0 ^ sobolevConjugate n p = 0 := by
      refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (by simp)
      exact (ae_restrict_iff' hD_open.measurableSet.compl).mpr hu_zero_compl
    have hadd := integral_add_compl hD_open.measurableSet hpos_int
    linarith
  have hcompl_int_bubble :
      ∫ x in Dᶜ, talentiBubble p 1 scale y₀ x ^ sobolevConjugate n p = 0 := by
    have hfull := integral_talentiBubble_rpow_sobolevConjugate hp hpn zero_le_one hscale_pos y₀
    rw [Real.one_rpow] at hfull
    have hadd := integral_add_compl hD_open.measurableSet hbubble_int
    linarith
  have hDc_null : volume Dᶜ = 0 := by
    have hae0 : ∀ᵐ x ∂volume.restrict Dᶜ,
        talentiBubble p 1 scale y₀ x ^ sobolevConjugate n p = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun x ↦ Real.rpow_nonneg
          (talentiBubble_nonneg hp hpn zero_le_one hscale_pos y₀ x) _)
        hbubble_int.integrableOn).mp hcompl_int_bubble
    rw [ae_restrict_iff' hD_open.measurableSet.compl] at hae0
    have hemp_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∉ Dᶜ := by
      filter_upwards [hae0] with x hx hxDc
      exact (Real.rpow_pos_of_pos (talentiBubble_pos hp hpn one_pos hscale_pos y₀ x) _).ne'
        (hx hxDc)
    exact mem_ae_iff.mp (hemp_ae.mono fun _ hx ↦ not_not.mp hx)
  have hD_univ : D = univ :=
    eq_univ_of_convex_isOpen_volume_compl_eq_zero hD_conv hD_open hD_ne hDc_null
  refine ⟨scale, y₀, hscale_pos, ?_⟩
  rw [hD_univ, Measure.restrict_univ] at hMA_D
  filter_upwards [hu_nn, hMA_D] with x (hux : 0 ≤ uFn x) hx
  rw [hbubble_pstar x] at hx
  have h1 : max (uFn x) 0 = talentiBubble p 1 scale y₀ x := by
    have hpow : (max (uFn x) 0 ^ sobolevConjugate n p) ^ (1 / sobolevConjugate n p) =
        (talentiBubble p 1 scale y₀ x ^ sobolevConjugate n p) ^ (1 / sobolevConjugate n p) :=
      congrArg (fun t : ℝ ↦ t ^ (1 / sobolevConjugate n p)) hx
    rwa [← Real.rpow_mul (le_max_right _ _),
      ← Real.rpow_mul (talentiBubble_nonneg hp hpn zero_le_one hscale_pos y₀ x),
      mul_one_div_cancel hpstar_pos.ne', Real.rpow_one, Real.rpow_one] at hpow
  rwa [max_eq_left hux] at h1

/-- **Classification of nonnegative sharp Euclidean Sobolev extremals (`1 < p < n`)**: every
nonzero `u ∈ D^{1,p}_0(ℝⁿ)` that is almost everywhere nonnegative and attains equality in the sharp
Euclidean Sobolev inequality is almost everywhere equal to a positive Talenti bubble
`talentiBubble p c lam y₀` (`0 < c`, `0 < lam`). -/
theorem exists_talentiBubble_ae_eq_of_sobolev_eq_nonneg {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) [Fact (1 ≤ ENNReal.ofReal p)]
    {u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    (hu_ne : u ≠ 0)
    (hu_nn : 0 ≤ᵐ[volume]
      (D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ))
    (heq : (∫ y : EuclideanSpace ℝ (Fin n),
      |(D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) y| ^ sobolevConjugate n p) ^
        (((n : ℝ) - p) / (n : ℝ)) =
      sharpSobolevConst n p ^ p *
        ∫ y : EuclideanSpace ℝ (Fin n),
          ‖(u.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p) :
    ∃ (c lam : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)), 0 < c ∧ 0 < lam ∧
      (D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] talentiBubble p c lam y₀ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  let hexp := inv_sobolevConjugate_add_inv_finrank n hp hpn
  set uFn : EuclideanSpace ℝ (Fin n) → ℝ :=
    (D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ)
  set DuFn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (u.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  have hDu_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin n), ‖DuFn y‖ ^ p := by
    rw [← norm_d1p0_rpow_eq_integral hp u]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hu_ne) p
  have hRHS_pos : 0 < sharpSobolevConst n p ^ p * ∫ y, ‖DuFn y‖ ^ p :=
    mul_pos (Real.rpow_pos_of_pos (sharpSobolevConst_pos hp hpn) p) hDu_pos
  set Iu : ℝ := ∫ y : EuclideanSpace ℝ (Fin n), |uFn y| ^ sobolevConjugate n p
  have hIu_nn : 0 ≤ Iu := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hIu_pos : 0 < Iu := by
    rcases eq_or_lt_of_le hIu_nn with h0 | hpos
    · exfalso
      rw [← h0, Real.zero_rpow (div_pos hnp hn0).ne'] at heq
      linarith
    · exact hpos
  set c : ℝ := Iu ^ (1 / sobolevConjugate n p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hIu_pos _
  have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  set u' : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) := c⁻¹ • u
  have hu'_ae : (D1p0.sobolevEmbeddingL hexp u' : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun y ↦ c⁻¹ * uFn y := by
    dsimp only [u']
    rw [map_smul]
    exact (ae_eq_volume_of_restrict_top (Lp.coeFn_smul c⁻¹ (D1p0.sobolevEmbeddingL hexp u))).mono
      fun y hy ↦ by simpa [uFn, smul_eq_mul] using hy
  have hDu'_ae : (u'.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      fun y ↦ c⁻¹ • DuFn y := by
    dsimp only [u']
    exact (ae_eq_volume_of_restrict_top (Lp.coeFn_smul c⁻¹ u.1)).mono fun y hy ↦ by
      simpa [DuFn] using hy
  have hu'_nn : 0 ≤ᵐ[volume]
      (D1p0.sobolevEmbeddingL hexp u' : EuclideanSpace ℝ (Fin n) → ℝ) := by
    filter_upwards [hu'_ae, hu_nn] with y hy huy
    change 0 ≤ (D1p0.sobolevEmbeddingL hexp u' : EuclideanSpace ℝ (Fin n) → ℝ) y
    rw [hy]; exact mul_nonneg hcinv_pos.le huy
  have hnorm_u' : ∫ y : EuclideanSpace ℝ (Fin n),
      max ((D1p0.sobolevEmbeddingL hexp u' : EuclideanSpace ℝ (Fin n) → ℝ) y) 0 ^
        sobolevConjugate n p = 1 := by
    have hcongr : (fun y ↦
        max ((D1p0.sobolevEmbeddingL hexp u' : EuclideanSpace ℝ (Fin n) → ℝ) y) 0 ^
          sobolevConjugate n p) =ᵐ[volume]
        fun y ↦ (c⁻¹) ^ sobolevConjugate n p * |uFn y| ^ sobolevConjugate n p := by
      filter_upwards [hu'_ae, hu_nn] with y
        (hy : (D1p0.sobolevEmbeddingL hexp u' : EuclideanSpace ℝ (Fin n) → ℝ) y = c⁻¹ * uFn y)
        (huy : 0 ≤ uFn y)
      rw [hy, max_eq_left (mul_nonneg hcinv_pos.le huy),
        Real.mul_rpow hcinv_pos.le huy, abs_of_nonneg huy]
    rw [integral_congr_ae hcongr, integral_const_mul]
    change (c⁻¹) ^ sobolevConjugate n p * Iu = 1
    rw [Real.inv_rpow hc_pos.le]
    dsimp [c]
    rw [← Real.rpow_mul hIu_pos.le, one_div_mul_cancel hpstar_pos.ne', Real.rpow_one,
      inv_mul_cancel₀ hIu_pos.ne']
  have hfull_u' : sharpSobolevConst n p ^ p *
      (∫ y : EuclideanSpace ℝ (Fin n),
        ‖(u'.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p) = 1 := by
    have hcongr_Du' : (fun y ↦
        ‖(u'.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p) =ᵐ[volume]
        fun y ↦ (c⁻¹) ^ p * ‖DuFn y‖ ^ p := by
      filter_upwards [hDu'_ae] with y
        (hy : (u'.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y = c⁻¹ • DuFn y)
      rw [hy, norm_smul, Real.norm_of_nonneg hcinv_pos.le,
        Real.mul_rpow hcinv_pos.le (norm_nonneg _)]
    have hcinv_p : (c⁻¹) ^ p = (Iu ^ (((n : ℝ) - p) / (n : ℝ)))⁻¹ := by
      rw [Real.inv_rpow hc_pos.le]
      dsimp [c]
      rw [← Real.rpow_mul hIu_pos.le]
      congr 2; rw [sobolevConjugate_def]; field_simp [hp0.ne', hn0.ne', hnp.ne']
    rw [integral_congr_ae hcongr_Du', integral_const_mul, hcinv_p,
      show sharpSobolevConst n p ^ p * ((Iu ^ (((n : ℝ) - p) / (n : ℝ)))⁻¹ * ∫ y, ‖DuFn y‖ ^ p) =
        (Iu ^ (((n : ℝ) - p) / (n : ℝ)))⁻¹ * (sharpSobolevConst n p ^ p * ∫ y, ‖DuFn y‖ ^ p) by
        ring,
      ← heq, inv_mul_cancel₀ (Real.rpow_pos_of_pos hIu_pos _).ne']
  obtain ⟨φ, H, wseq, hconv, hbot, hH, hr1, hv_meas, hv_int, hDv_int, hw_lim, hDw_lim,
    hv_zero_compl, hDvF_int, hMA_pos, hAMGM_rig, hIBP_eq, C, hC_pos, hDv_law⟩ :=
    (cenv_transport_of_normalized_posPart hp hpn u' hnorm_u').2 hfull_u'
  have hu'Fn_mem : MemLp (D1p0.sobolevEmbeddingL hexp u' : EuclideanSpace ℝ (Fin n) → ℝ)
      (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    memLp_volume_of_restrict_top (Lp.memLp (D1p0.sobolevEmbeddingL hexp u'))
  obtain ⟨lam, y₀, hlam_pos, hbubble_u'⟩ :=
    exists_unit_talentiBubble_core hp hpn hu'Fn_mem hu'_nn hnorm_u' hconv hbot hH hr1 hv_meas
      hv_int hDv_int hw_lim hDw_lim hv_zero_compl hDvF_int hMA_pos hAMGM_rig hIBP_eq hC_pos
      hDv_law
  refine ⟨c, lam, y₀, hc_pos, hlam_pos, ?_⟩
  filter_upwards [hu'_ae, hbubble_u'] with y hy hby
  have h1 : c⁻¹ * uFn y = talentiBubble p 1 lam y₀ y := hy.symm.trans hby
  have h2 : c * (c⁻¹ * uFn y) = c * talentiBubble p 1 lam y₀ y := congrArg (fun t ↦ c * t) h1
  rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, talentiBubble_def, one_mul,
    ← mul_assoc] at h2
  exact h2

end NonnegExtremals

/-! ### 2. Signed extremals and strictness on functions vanishing on positive measure -/

section SignedExtremalsAndStrictness

/-- **Classification of arbitrary sharp Euclidean Sobolev extremals (`1 < p < n`)**: every nonzero
`u ∈ D^{1,p}_0(ℝⁿ)` attaining equality in the sharp Euclidean Sobolev inequality has constant sign
almost everywhere and is almost everywhere equal to a signed Talenti bubble
`talentiBubble p c lam y₀` (`c ≠ 0`, `0 < lam`). -/
theorem exists_talentiBubble_ae_eq_of_sobolev_eq {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) [Fact (1 ≤ ENNReal.ofReal p)]
    {u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    (hu_ne : u ≠ 0)
    (heq : (∫ y : EuclideanSpace ℝ (Fin n),
      |(D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) y| ^ sobolevConjugate n p) ^
        (((n : ℝ) - p) / (n : ℝ)) =
      sharpSobolevConst n p ^ p *
        ∫ y : EuclideanSpace ℝ (Fin n),
          ‖(u.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p) :
    ∃ (c lam : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)), c ≠ 0 ∧ 0 < lam ∧
      (D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] talentiBubble p c lam y₀ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  let hexp := inv_sobolevConjugate_add_inv_finrank n hp hpn
  set uFn : EuclideanSpace ℝ (Fin n) → ℝ :=
    (D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ)
  set DuFn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (u.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  have huFn_mem : MemLp uFn (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    memLp_volume_of_restrict_top (Lp.memLp (D1p0.sobolevEmbeddingL hexp u))
  have hDuFn_mem : MemLp DuFn (ENNReal.ofReal p) volume :=
    memLp_volume_of_restrict_top (Lp.memLp u.1)
  have hDu_p_int : Integrable (fun x ↦ ‖DuFn x‖ ^ p) volume := by
    have h := hDuFn_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have hu_abs_int : Integrable (fun x ↦ |uFn x| ^ sobolevConjugate n p) volume := by
    have h := huFn_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hpstar_pos.le] at h
    exact h.congr (.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have hpos_int : Integrable (fun x ↦ max (uFn x) 0 ^ sobolevConjugate n p) volume := by
    refine hu_abs_int.mono'
      (((continuous_id.max continuous_const).rpow_const fun _ ↦
        Or.inr hpstar_pos.le).comp_aestronglyMeasurable huFn_mem.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hpstar_pos.le
  have hneg_int : Integrable (fun x ↦ max (-uFn x) 0 ^ sobolevConjugate n p) volume := by
    refine hu_abs_int.mono'
      (((continuous_neg.max continuous_const).rpow_const fun _ ↦
        Or.inr hpstar_pos.le).comp_aestronglyMeasurable huFn_mem.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le (neg_le_abs _) (abs_nonneg _)) hpstar_pos.le
  set Ipos : ℝ := ∫ y : EuclideanSpace ℝ (Fin n), max (uFn y) 0 ^ sobolevConjugate n p
  set Ineg : ℝ := ∫ y : EuclideanSpace ℝ (Fin n), max (-uFn y) 0 ^ sobolevConjugate n p
  have hsplit_abs : ∫ y : EuclideanSpace ℝ (Fin n), |uFn y| ^ sobolevConjugate n p =
      Ipos + Ineg := by
    dsimp only [Ipos, Ineg]
    rw [← integral_add hpos_int hneg_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rcases le_total 0 (uFn y) with hy | hy
    · rw [abs_of_nonneg hy, max_eq_left hy, max_eq_right (neg_nonpos.mpr hy),
        Real.zero_rpow hpstar_pos.ne', add_zero]
    · rw [abs_of_nonpos hy, max_eq_right hy, max_eq_left (neg_nonneg.mpr hy),
        Real.zero_rpow hpstar_pos.ne', zero_add]
  have hneg_u_ae : (D1p0.sobolevEmbeddingL hexp (-u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun y ↦ -uFn y := by
    rw [map_neg]
    exact (ae_eq_volume_of_restrict_top (Lp.coeFn_neg (D1p0.sobolevEmbeddingL hexp u))).mono
      fun y hy ↦ by simpa [uFn] using hy
  have hneg_Du_ae : ((-u).1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      fun y ↦ -DuFn y :=
    (ae_eq_volume_of_restrict_top (Lp.coeFn_neg u.1)).mono fun y hy ↦ by simpa [DuFn] using hy
  have hpos_ineq : Ipos ^ (((n : ℝ) - p) / (n : ℝ)) ≤
      sharpSobolevConst n p ^ p *
        ∫ y in {y : EuclideanSpace ℝ (Fin n) | 0 < uFn y}, ‖DuFn y‖ ^ p :=
    sharp_sobolev_posPart_integral hp hpn u
  have hneg_ineq : Ineg ^ (((n : ℝ) - p) / (n : ℝ)) ≤
      sharpSobolevConst n p ^ p *
        ∫ y in {y : EuclideanSpace ℝ (Fin n) | uFn y < 0}, ‖DuFn y‖ ^ p := by
    have hraw := sharp_sobolev_posPart_integral hp hpn (-u)
    have hL : ∫ y : EuclideanSpace ℝ (Fin n),
        max ((D1p0.sobolevEmbeddingL hexp (-u) : EuclideanSpace ℝ (Fin n) → ℝ) y) 0 ^
          sobolevConjugate n p = Ineg :=
      integral_congr_ae (hneg_u_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    have hset_ae : ({y : EuclideanSpace ℝ (Fin n) |
        0 < (D1p0.sobolevEmbeddingL hexp (-u) : EuclideanSpace ℝ (Fin n) → ℝ) y} :
          Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] {y | uFn y < 0} := by
      filter_upwards [hneg_u_ae] with y hy
      simp only [hy, neg_pos]
    have hR : ∫ y in {y : EuclideanSpace ℝ (Fin n) |
          0 < (D1p0.sobolevEmbeddingL hexp (-u) : EuclideanSpace ℝ (Fin n) → ℝ) y},
          ‖((-u).1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p =
        ∫ y in {y : EuclideanSpace ℝ (Fin n) | uFn y < 0}, ‖DuFn y‖ ^ p := by
      rw [setIntegral_congr_set hset_ae]
      exact integral_congr_ae (ae_restrict_of_ae (hneg_Du_ae.mono fun y hy ↦ by
        dsimp only; rw [hy, norm_neg]))
    rwa [hL, hR] at hraw
  have hθ1 : ((n : ℝ) - p) / (n : ℝ) < 1 := (div_lt_one hn0).mpr (by linarith)
  have hSneg_nm : NullMeasurableSet {y : EuclideanSpace ℝ (Fin n) | uFn y < 0} volume :=
    huFn_mem.aestronglyMeasurable.aemeasurable.nullMeasurable
      (measurableSet_lt measurable_id measurable_const)
  have hdisj : Disjoint {y : EuclideanSpace ℝ (Fin n) | 0 < uFn y}
      {y : EuclideanSpace ℝ (Fin n) | uFn y < 0} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (show 0 < uFn _ from h1) h2
  have hgrad_sum :
      (∫ y in {y : EuclideanSpace ℝ (Fin n) | 0 < uFn y}, ‖DuFn y‖ ^ p) +
        (∫ y in {y : EuclideanSpace ℝ (Fin n) | uFn y < 0}, ‖DuFn y‖ ^ p) ≤
      ∫ y : EuclideanSpace ℝ (Fin n), ‖DuFn y‖ ^ p := by
    rw [← setIntegral_union₀ hdisj.aedisjoint hSneg_nm hDu_p_int.integrableOn
      hDu_p_int.integrableOn]
    exact setIntegral_le_integral hDu_p_int (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hupper_sum : Ipos ^ (((n : ℝ) - p) / (n : ℝ)) + Ineg ^ (((n : ℝ) - p) / (n : ℝ)) ≤
      (Ipos + Ineg) ^ (((n : ℝ) - p) / (n : ℝ)) := by
    calc Ipos ^ (((n : ℝ) - p) / (n : ℝ)) + Ineg ^ (((n : ℝ) - p) / (n : ℝ))
        ≤ sharpSobolevConst n p ^ p *
            ((∫ y in {y | 0 < uFn y}, ‖DuFn y‖ ^ p) +
              (∫ y in {y | uFn y < 0}, ‖DuFn y‖ ^ p)) := by linarith [hpos_ineq, hneg_ineq]
      _ ≤ sharpSobolevConst n p ^ p * ∫ y, ‖DuFn y‖ ^ p :=
          mul_le_mul_of_nonneg_left hgrad_sum
            (Real.rpow_nonneg (sharpSobolevConst_pos hp hpn).le _)
      _ = (Ipos + Ineg) ^ (((n : ℝ) - p) / (n : ℝ)) := by rw [← hsplit_abs, heq]
  have hIpos_nn : 0 ≤ Ipos := integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _
  have hIneg_nn : 0 ≤ Ineg := integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _
  -- Either `Ineg = 0` or `Ipos = 0` (by `rpow_add_lt_add_rpow_of_lt_one`):
  have hor0 : Ineg = 0 ∨ Ipos = 0 := by
    by_contra hboth
    push Not at hboth
    have hpos1 : 0 < Ineg := lt_of_le_of_ne hIneg_nn hboth.1.symm
    have hpos2 : 0 < Ipos := lt_of_le_of_ne hIpos_nn hboth.2.symm
    exact absurd hupper_sum (not_le_of_gt (rpow_add_lt_add_rpow_of_lt_one hpos2 hpos1 hθ1))
  rcases hor0 with hIneg0 | hIpos0
  · -- Case `Ineg = 0`: `0 ≤ uFn` a.e.
    have hae_neg0 : (fun y ↦ max (-uFn y) 0 ^ sobolevConjugate n p) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _) hneg_int).mp hIneg0
    have hu_nn : 0 ≤ᵐ[volume] uFn := by
      filter_upwards [hae_neg0] with y (hy : max (-uFn y) 0 ^ sobolevConjugate n p = 0)
      by_contra hlt
      push Not at hlt
      have hm : 0 < max (-uFn y) 0 := lt_max_of_lt_left (neg_pos.mpr hlt)
      exact (Real.rpow_pos_of_pos hm _).ne' hy
    obtain ⟨c, lam, y₀, hc, hlam, hbubble⟩ :=
      exists_talentiBubble_ae_eq_of_sobolev_eq_nonneg hp hpn hu_ne hu_nn heq
    exact ⟨c, lam, y₀, hc.ne', hlam, hbubble⟩
  · -- Case `Ipos = 0`: `0 ≤ -uFn` a.e., apply nonnegative classification to `-u`.
    have hae_pos0 : (fun y ↦ max (uFn y) 0 ^ sobolevConjugate n p) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _) hpos_int).mp hIpos0
    have hnegu_nn : 0 ≤ᵐ[volume]
        (D1p0.sobolevEmbeddingL hexp (-u) : EuclideanSpace ℝ (Fin n) → ℝ) := by
      filter_upwards [hneg_u_ae, hae_pos0] with y hy
        (hp0_y : max (uFn y) 0 ^ sobolevConjugate n p = 0)
      change 0 ≤ (D1p0.sobolevEmbeddingL hexp (-u) : EuclideanSpace ℝ (Fin n) → ℝ) y
      rw [hy]
      by_contra hlt
      push Not at hlt
      have hm : 0 < max (uFn y) 0 := lt_max_of_lt_left (neg_lt_zero.mp hlt)
      exact (Real.rpow_pos_of_pos hm _).ne' hp0_y
    have heq_neg : (∫ y : EuclideanSpace ℝ (Fin n),
        |(D1p0.sobolevEmbeddingL hexp (-u) : EuclideanSpace ℝ (Fin n) → ℝ) y| ^
          sobolevConjugate n p) ^ (((n : ℝ) - p) / (n : ℝ)) =
        sharpSobolevConst n p ^ p *
          ∫ y : EuclideanSpace ℝ (Fin n),
            ‖((-u).1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p := by
      have hL : ∫ y : EuclideanSpace ℝ (Fin n),
          |(D1p0.sobolevEmbeddingL hexp (-u) : EuclideanSpace ℝ (Fin n) → ℝ) y| ^
            sobolevConjugate n p =
          ∫ y : EuclideanSpace ℝ (Fin n), |uFn y| ^ sobolevConjugate n p :=
        integral_congr_ae (hneg_u_ae.mono fun y hy ↦ by dsimp only; rw [hy, abs_neg])
      have hR : ∫ y : EuclideanSpace ℝ (Fin n),
          ‖((-u).1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p =
          ∫ y : EuclideanSpace ℝ (Fin n), ‖DuFn y‖ ^ p :=
        integral_congr_ae (hneg_Du_ae.mono fun y hy ↦ by dsimp only; rw [hy, norm_neg])
      rw [hL, hR]; exact heq
    obtain ⟨c', lam, y₀, hc', hlam, hbubble_neg⟩ :=
      exists_talentiBubble_ae_eq_of_sobolev_eq_nonneg hp hpn (neg_ne_zero.mpr hu_ne)
        hnegu_nn heq_neg
    refine ⟨-c', lam, y₀, (neg_lt_zero.mpr hc').ne, hlam, ?_⟩
    filter_upwards [hneg_u_ae, hbubble_neg] with y hy hby
    have h1 : -uFn y = talentiBubble p c' lam y₀ y := hy.symm.trans hby
    rw [talentiBubble_def, neg_mul, neg_mul, ← talentiBubble_def, ← h1, neg_neg]

/-- **Strict Euclidean Sobolev inequality when `{y | u y = 0}` has positive measure** (`1 < p < n`):
if `u ∈ D^{1,p}_0(ℝⁿ)` is nonzero and `0 < volume {y | u y = 0}`, then the sharp Euclidean Sobolev
inequality is strict (in all three equivalent forms: `Lp`-norm, `p`-th power, and Bochner
integral). -/
theorem sharp_sobolev_strict_of_volume_zero_pos {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) [Fact (1 ≤ ENNReal.ofReal p)]
    {u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    (hu_ne : u ≠ 0)
    (hvol : 0 < volume {y : EuclideanSpace ℝ (Fin n) |
      (D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) y = 0}) :
    (∫ y : EuclideanSpace ℝ (Fin n),
      |(D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) y| ^ sobolevConjugate n p) ^
        (((n : ℝ) - p) / (n : ℝ)) <
      sharpSobolevConst n p ^ p *
        ∫ y : EuclideanSpace ℝ (Fin n),
          ‖(u.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p ∧
    ‖D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u‖ ^ p <
      sharpSobolevConst n p ^ p * ‖u‖ ^ p ∧
    ‖D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u‖ <
      sharpSobolevConst n p * ‖u‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hstrict_int : (∫ y : EuclideanSpace ℝ (Fin n),
      |(D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) y| ^ sobolevConjugate n p) ^
        (((n : ℝ) - p) / (n : ℝ)) <
      sharpSobolevConst n p ^ p *
        ∫ y : EuclideanSpace ℝ (Fin n),
          ‖(u.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p := by
    refine lt_of_le_of_ne (sharp_sobolev_d1p0_integral hp hpn u) fun heq ↦ ?_
    obtain ⟨c, lam, y₀, hc_ne, hlam, hbubble⟩ :=
      exists_talentiBubble_ae_eq_of_sobolev_eq hp hpn hu_ne heq
    have hbubble_ne_zero : ∀ y : EuclideanSpace ℝ (Fin n), talentiBubble p c lam y₀ y ≠ 0 :=
      fun y ↦ mul_ne_zero (mul_ne_zero hc_ne (Real.rpow_pos_of_pos hlam _).ne')
        (talentiProfile_pos hp hpn _).ne'
    have hsub : {y : EuclideanSpace ℝ (Fin n) |
        (D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
          EuclideanSpace ℝ (Fin n) → ℝ) y = 0} ⊆
        {y : EuclideanSpace ℝ (Fin n) |
          (D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
            EuclideanSpace ℝ (Fin n) → ℝ) y ≠ talentiBubble p c lam y₀ y} :=
      fun y hy0 heq_y ↦ hbubble_ne_zero y (heq_y.symm.trans hy0)
    have hnull : volume {y : EuclideanSpace ℝ (Fin n) |
        (D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
          EuclideanSpace ℝ (Fin n) → ℝ) y ≠ talentiBubble p c lam y₀ y} = 0 := hbubble
    exact (hvol.trans_le ((measure_mono hsub).trans_eq hnull)).false
  have hstrict_rpow :
      ‖D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u‖ ^ p <
        sharpSobolevConst n p ^ p * ‖u‖ ^ p := by
    rwa [norm_sobolevEmbeddingL_rpow_eq_integral hp hpn u, norm_d1p0_rpow_eq_integral hp u]
  have : Fact (1 ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨ENNReal.one_le_ofReal.mpr (one_lt_sobolevConjugate hp hpn).le⟩
  have hstrict_norm :
      ‖D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u‖ <
        sharpSobolevConst n p * ‖u‖ := by
    by_contra hge
    push Not at hge
    have hle := Real.rpow_le_rpow
      (mul_nonneg (sharpSobolevConst_pos hp hpn).le (norm_nonneg u)) hge hp0.le
    rw [Real.mul_rpow (sharpSobolevConst_pos hp hpn).le (norm_nonneg u)] at hle
    exact not_lt_of_ge hle hstrict_rpow
  exact ⟨hstrict_int, hstrict_rpow, hstrict_norm⟩

/-- **Strict Euclidean Sobolev inequality for functions vanishing a.e. outside a ball**
(`1 < p < n`). -/
theorem sharp_sobolev_strict_of_ae_eq_zero_outside_ball {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) [Fact (1 ≤ ENNReal.ofReal p)]
    {u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    (hu_ne : u ≠ 0) (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (hout : ∀ᵐ y : EuclideanSpace ℝ (Fin n), y ∉ Metric.ball x₀ R →
      (D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) y = 0) :
    ‖D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u‖ <
      sharpSobolevConst n p * ‖u‖ := by
  have hn : 2 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hp.trans hpn)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, by omega⟩
  set x₁ : EuclideanSpace ℝ (Fin n) := x₀ + (max R 0 + 2) • e₀
  have hball_disj : ∀ y ∈ Metric.ball x₁ 1, y ∉ Metric.ball x₀ R := by
    intro y hy₁ hy₀
    rw [Metric.mem_ball, dist_eq_norm] at hy₁ hy₀
    have htri : ‖x₁ - x₀‖ ≤ ‖y - x₀‖ + ‖y - x₁‖ := by
      calc ‖x₁ - x₀‖ = ‖(y - x₀) - (y - x₁)‖ := by abel_nf
        _ ≤ ‖y - x₀‖ + ‖y - x₁‖ := norm_sub_le _ _
    have hx₁x₀ : ‖x₁ - x₀‖ = max R 0 + 2 := by
      dsimp [x₁]
      rw [add_sub_cancel_left, norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith [le_max_left R 0]
  have hvol_pos : 0 < volume {y : EuclideanSpace ℝ (Fin n) |
      (D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) y = 0} := by
    set S₀ := {y : EuclideanSpace ℝ (Fin n) |
      (D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) y = 0}
    have hsub_ae : (Metric.ball x₁ 1 : Set (EuclideanSpace ℝ (Fin n))) ≤ᵐ[volume] S₀ := by
      filter_upwards [hout] with y hy hyB
      exact hy (hball_disj y hyB)
    exact (Metric.measure_ball_pos volume x₁ one_pos).trans_le (measure_mono_ae hsub_ae)
  exact (sharp_sobolev_strict_of_volume_zero_pos hp hpn hu_ne hvol_pos).2.2

/-- **Strict Euclidean Sobolev inequality for compactly supported functions** (`1 < p < n`): if
`u ∈ D^{1,p}_0(ℝⁿ)` is nonzero and its `L^{p*}` representative agrees a.e. with a compactly
supported function `g : ℝⁿ → ℝ`, then `‖u‖_{L^{p*}} < S_{n,p} * ‖u‖_{D^{1,p}_0}`. -/
theorem sharp_sobolev_strict_of_hasCompactSupport {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) [Fact (1 ≤ ENNReal.ofReal p)]
    {u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    (hu_ne : u ≠ 0) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hgc : HasCompactSupport g)
    (hug : (D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] g) :
    ‖D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u‖ <
      sharpSobolevConst n p * ‖u‖ := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  refine sharp_sobolev_strict_of_ae_eq_zero_outside_ball hp hpn hu_ne 0 R ?_
  filter_upwards [hug] with y hy hyB
  rw [hy]
  exact image_eq_zero_of_notMem_tsupport fun hts ↦ hyB (hR hts)

end SignedExtremalsAndStrictness

/-! ### 3. Membership of every Talenti bubble in `D^{1,p}_0(ℝⁿ)` and attainment of equality -/

section BubbleMembership

/-- **Every Talenti bubble belongs to `D^{1,p}_0(ℝⁿ)` (`1 < p < n`)**: for any amplitude `c : ℝ`,
scale `0 < lam`, and center `y₀ : EuclideanSpace ℝ (Fin n)`, there exists an element
`u ∈ D^{1,p}_0(ℝⁿ)` whose `L^{p*}` representative is a.e. equal to `talentiBubble p c lam y₀` and
whose weak gradient is a.e. equal to `gradient (talentiBubble p c lam y₀)`. Moreover, `u` attains
exact equality in the sharp Euclidean Sobolev inequality. -/
theorem exists_d1p0_talentiBubble {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) [Fact (1 ≤ ENNReal.ofReal p)]
    (c : ℝ) {lam : ℝ} (hlam : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n)) :
    let hexp := inv_sobolevConjugate_add_inv_finrank n hp hpn
    ∃ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
      ((D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        talentiBubble p c lam y₀) ∧
      ((u.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
        gradient (talentiBubble p c lam y₀)) ∧
      (∫ y : EuclideanSpace ℝ (Fin n),
        |(D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ) y| ^
          sobolevConjugate n p) ^ (((n : ℝ) - p) / (n : ℝ)) =
        sharpSobolevConst n p ^ p *
          ∫ y : EuclideanSpace ℝ (Fin n),
            ‖(u.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p ∧
      ‖D1p0.sobolevEmbeddingL hexp u‖ = sharpSobolevConst n p * ‖u‖ := by
  intro hexp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have : Fact (1 ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨ENNReal.one_le_ofReal.mpr (one_lt_sobolevConjugate hp hpn).le⟩
  set U : EuclideanSpace ℝ (Fin n) → ℝ := talentiBubble p c lam y₀
  have hnorm_gradU : ∀ x, ‖gradient U x‖ = ‖fderiv ℝ U x‖ := fun x ↦
    LinearIsometryEquiv.norm_map _ _
  have hU_abs_eq : ∀ x, |U x| = talentiBubble p |c| lam y₀ x := fun x ↦ by
    dsimp [U]
    rw [talentiBubble_def, talentiBubble_def, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hlam _),
      abs_of_pos (talentiProfile_pos hp hpn _)]
  have hnorm_fderiv_abs : ∀ x,
      ‖fderiv ℝ U x‖ = ‖fderiv ℝ (talentiBubble p |c| lam y₀) x‖ := fun x ↦ by
    dsimp [U]
    rw [norm_fderiv_talentiBubble hp c hlam y₀ x, norm_fderiv_talentiBubble hp |c| hlam y₀ x,
      abs_abs]
  obtain ⟨φ_seq, hU_mem, hgradU_mem, hφ_lim_val_vol, hφ_lim_grad_vol⟩ :=
    exists_testFunction_approx_talentiBubble hp hpn c hlam y₀
  have hμ_top : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hU_mem_top : MemLp U (ENNReal.ofReal (sobolevConjugate n p))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) := by
    rwa [hμ_top]
  have hgradU_mem_top : MemLp (gradient U) (ENNReal.ofReal p)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) := by
    rwa [hμ_top]
  have hφ_lim_val : Tendsto (fun k ↦ eLpNorm ((φ_seq k : EuclideanSpace ℝ (Fin n) → ℝ) - U)
      (ENNReal.ofReal (sobolevConjugate n p))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))) atTop (𝓝 0) :=
    hφ_lim_val_vol.congr fun k ↦ by rw [hμ_top]
  have hφ_lim_grad : Tendsto (fun k ↦ eLpNorm
      (gradient (φ_seq k : EuclideanSpace ℝ (Fin n) → ℝ) - gradient U)
      (ENNReal.ofReal p) ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))) atTop (𝓝 0) :=
    hφ_lim_grad_vol.congr fun k ↦ by rw [hμ_top]
  obtain ⟨u, hu_ae_top, hDu_ae_top⟩ :=
    D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
      ENNReal.ofReal_ne_top hexp hU_mem_top hgradU_mem_top φ_seq hφ_lim_val hφ_lim_grad
  have hu_ae : (D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] U :=
    ae_eq_volume_of_restrict_top hu_ae_top
  have hDu_ae : (u.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      gradient U :=
    ae_eq_volume_of_restrict_top hDu_ae_top
  have hint_lhs : ∫ y : EuclideanSpace ℝ (Fin n),
      |(D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ) y| ^
        sobolevConjugate n p = |c| ^ sobolevConjugate n p := by
    have hcongr : (fun y ↦
        |(D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ) y| ^
          sobolevConjugate n p) =ᵐ[volume]
        fun y ↦ talentiBubble p |c| lam y₀ y ^ sobolevConjugate n p :=
      hu_ae.mono fun y hy ↦ by dsimp only; rw [hy, hU_abs_eq y]
    rw [integral_congr_ae hcongr]
    exact integral_talentiBubble_rpow_sobolevConjugate hp hpn (abs_nonneg c) hlam y₀
  have hint_rhs : ∫ y : EuclideanSpace ℝ (Fin n),
      ‖(u.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p =
      |c| ^ p * sharpSobolevConst n p ^ (-p) := by
    have hcongr : (fun y ↦
        ‖(u.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p) =ᵐ[volume]
        fun y ↦ ‖fderiv ℝ (talentiBubble p |c| lam y₀) y‖ ^ p :=
      hDu_ae.mono fun y hy ↦ by dsimp only; rw [hy, hnorm_gradU y, hnorm_fderiv_abs y]
    rw [integral_congr_ae hcongr]
    exact integral_norm_fderiv_talentiBubble_rpow hp hpn (abs_nonneg c) hlam y₀
  have heq_int : (∫ y : EuclideanSpace ℝ (Fin n),
      |(D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ) y| ^
        sobolevConjugate n p) ^ (((n : ℝ) - p) / (n : ℝ)) =
      sharpSobolevConst n p ^ p *
        ∫ y : EuclideanSpace ℝ (Fin n),
          ‖(u.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p := by
    rw [hint_lhs, hint_rhs, ← Real.rpow_mul (abs_nonneg c),
      show sobolevConjugate n p * (((n : ℝ) - p) / (n : ℝ)) = p by
        rw [sobolevConjugate_def]; field_simp [hn0.ne', hnp.ne'],
      mul_comm (|c| ^ p), ← mul_assoc, ← Real.rpow_add (sharpSobolevConst_pos hp hpn),
      add_neg_cancel, Real.rpow_zero, one_mul]
  have heq_rpow : ‖D1p0.sobolevEmbeddingL hexp u‖ ^ p =
      (sharpSobolevConst n p * ‖u‖) ^ p := by
    rw [Real.mul_rpow (sharpSobolevConst_pos hp hpn).le (norm_nonneg u),
      norm_sobolevEmbeddingL_rpow_eq_integral hp hpn u, norm_d1p0_rpow_eq_integral hp u]
    exact heq_int
  have heq_norm : ‖D1p0.sobolevEmbeddingL hexp u‖ = sharpSobolevConst n p * ‖u‖ := by
    have hpow := congrArg (fun t : ℝ ↦ t ^ (1 / p)) heq_rpow
    rwa [← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul (mul_nonneg (sharpSobolevConst_pos hp hpn).le (norm_nonneg u)),
      mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hpow
  exact ⟨u, hu_ae, hDu_ae, heq_int, heq_norm⟩

end BubbleMembership

end TauCeti
