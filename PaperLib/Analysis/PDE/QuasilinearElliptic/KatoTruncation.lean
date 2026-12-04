/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.QuasilinearElliptic.WeakDivSolution

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Generalized Kato's Inequality and Upper-Level Truncation

This module proves the generalized Kato inequality (`generalizedKato_posPart`) for weak
divergence subsolutions `div A(x, ∇v) ≥ a(x)` and its dual upper-level truncation corollary
(`weakDivSupersol_minConst`) for weak divergence supersolutions `-div A(x, ∇u) ≥ a(x)` under
Carathéodory `p`-ellipticity (`1 < p`).

## Main declarations

* `PDE.generalizedKato_posPart`: if `(v, gradV) ∈ W^{1,p}_{\mathrm{loc}}(Ω)` satisfies
  `div A(x, ∇v) ≥ a(x)` in `Ω`, then `v₊ = max v 0` satisfies
  `div A(x, ∇v₊) ≥ 1_{v > 0}(x) a(x)` in `Ω`.
* `PDE.weakDivSupersol_minConst`: if `(u, gradU) ∈ W^{1,p}_{\mathrm{loc}}(Ω)` satisfies
  `-div A(x, ∇u) ≥ a(x)` in `Ω` and `ε ∈ ℝ`, then `u_ε = min u ε` satisfies
  `-div A(x, ∇u_ε) ≥ 1_{u < ε}(x) a(x)` in `Ω`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

section KatoTruncation

private lemma locallyIntegrableOn_ite_pos {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {v a : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (ha : LocallyIntegrableOn a (Ω : Set (EuclideanSpace ℝ (Fin n))) volume) :
    LocallyIntegrableOn (fun x ↦ if 0 < v x then a x else 0)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
  classical
  rw [MeasureTheory.locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hKΩ hK_cpt
  have haK : IntegrableOn a K volume := ha.integrableOn_compact_subset hKΩ hK_cpt
  let v₀ := hv.mk v
  have hmeas_set : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 < v₀ x} :=
    measurableSet_lt measurable_const hv.stronglyMeasurable_mk.measurable
  have hmeas : AEStronglyMeasurable (fun x ↦ if 0 < v x then a x else 0) (volume.restrict K) := by
    have hsm : AEStronglyMeasurable ({x : EuclideanSpace ℝ (Fin n) | 0 < v₀ x}.indicator a)
        (volume.restrict K) :=
      haK.aestronglyMeasurable.indicator hmeas_set
    refine hsm.congr ?_
    have hae : v =ᵐ[volume.restrict K] v₀ :=
      ae_restrict_of_ae_restrict_of_subset hKΩ hv.ae_eq_mk
    filter_upwards [hae] with x hx
    simp [Set.indicator_apply, hx]
  refine haK.norm.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  split_ifs <;> simp

/-- **Generalized Kato's inequality**: if `(v, gradV) ∈ W^{1,p}_{\mathrm{loc}}(Ω)` satisfies
`div A(x, ∇v) ≥ a(x)` in `Ω`, then the positive part `v₊ = max v 0` satisfies
`div A(x, ∇v₊) ≥ 1_{v > 0}(x) a(x)` in `Ω`. -/
theorem generalizedKato_posPart {n : ℕ} {p C₁ C₂ : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsWeakDivSubsol p C₁ C₂ A Ω v gradV a) :
    IsWeakDivSubsol p C₁ C₂ A Ω (fun x ↦ max (v x) 0)
      (fun x ↦ if 0 < v x then gradV x else 0)
      (fun x ↦ if 0 < v x then a x else 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 ≤ p := hv.elliptic.one_lt_p.le
  refine ⟨hv.elliptic, hv.w1pLoc.posPart hp1,
    locallyIntegrableOn_ite_pos hv.w1pLoc.aestronglyMeasurable_val hv.source_locInt, ?_⟩
  intro φ hφ hφc hφΩ hφ0
  let L : Set E := tsupport φ
  have hL_cpt : IsCompact L := hφc.isCompact
  have hL_meas : MeasurableSet L := hL_cpt.measurableSet
  obtain ⟨Mψ, hMψ⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hMψ_nn : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hφc.norm
  have hMφ_nn : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ ⟨0, rfl⟩)
  let G : ℕ → ℝ → ℝ := fun k t ↦ Real.smoothTransition (((k : ℝ) + 1) * t)
  have hG_c1 : ∀ k, ContDiff ℝ 1 (G k) := fun k ↦
    (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.mul contDiff_id)
  have hG_deriv : ∀ k t,
      deriv (G k) t = ((k : ℝ) + 1) * deriv Real.smoothTransition (((k : ℝ) + 1) * t) := by
    intro k t
    have h1 : HasDerivAt (fun s : ℝ ↦ ((k : ℝ) + 1) * s) ((k : ℝ) + 1) t := by
      simpa using (hasDerivAt_id t).const_mul ((k : ℝ) + 1)
    have h2 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (((k : ℝ) + 1) * t)) (((k : ℝ) + 1) * t) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    simpa [G, Function.comp_def] using (h2.comp t h1).deriv.trans (mul_comm _ _)
  have hG_bdd : ∀ k t, |G k t| ≤ 1 := fun k t ↦ Real.smoothTransition.abs_le_one _
  have hG_deriv_bdd : ∀ k t, |deriv (G k) t| ≤ ((k : ℝ) + 1) * Mψ := fun k t ↦ by
    rw [hG_deriv, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hMψ _) (by positivity)
  have hG_deriv_nn : ∀ k t, 0 ≤ deriv (G k) t := fun k t ↦ by
    rw [hG_deriv]
    exact mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg
  have hG_nn : ∀ k x, 0 ≤ G k (v x) := fun k x ↦ Real.smoothTransition.nonneg _
  have htest : ∀ k,
      (∫ x in L, a x * (φ x * G k (v x)) ∂volume) ≤
        -(∫ x in L, G k (v x) * ⟪A x (gradV x), ∇ φ x⟫_ℝ ∂volume) := by
    intro k
    have hk := hv.test_mul_comp hφ hφc hφΩ hφ0 (hG_c1 k) (hG_bdd k) (hG_deriv_bdd k)
      (ae_of_all _ fun x ↦ hG_nn k x)
    have hgL : MemLp gradV (ENNReal.ofReal p) (volume.restrict L) :=
      (hv.w1pLoc.memLp_of_isCompact hL_cpt hφΩ).2
    have hAA_int : IntegrableOn (fun x ↦ ⟪A x (gradV x), gradV x⟫_ℝ) L volume :=
      hv.elliptic.integrableOn_inner hgL hgL
    have hgradφ_mem : MemLp (∇ φ) (ENNReal.ofReal p) (volume.restrict L) :=
      ((hasWeakW1pLoc_of_contDiffOn (p := p) (Ω := ⊤)
        (hφ.of_le (by simp)).contDiffOn).memLp_of_isCompact
        hL_cpt (fun _ _ ↦ trivial)).2
    have hAgradφ_int : IntegrableOn (fun x ↦ ⟪A x (gradV x), ∇ φ x⟫_ℝ) L volume :=
      hv.elliptic.integrableOn_inner hgL hgradφ_mem
    have hv_sm_Ω := hv.w1pLoc.aestronglyMeasurable_val
    have hv_sm_L : AEStronglyMeasurable v (volume.restrict L) :=
      hv_sm_Ω.mono_measure (Measure.restrict_mono hφΩ le_rfl)
    have hterm1_sm : AEStronglyMeasurable
        (fun x ↦ φ x * deriv (G k) (v x) * ⟪A x (gradV x), gradV x⟫_ℝ) (volume.restrict L) := by
      have hd_cont : Continuous (deriv (G k)) :=
        (hG_c1 k).continuous_deriv le_rfl
      exact (hφ.continuous.aestronglyMeasurable.mul
        (hd_cont.comp_aestronglyMeasurable hv_sm_L)).mul hAA_int.aestronglyMeasurable
    have hterm1_int : IntegrableOn
        (fun x ↦ φ x * deriv (G k) (v x) * ⟪A x (gradV x), gradV x⟫_ℝ) L volume := by
      refine ((hAA_int.norm.const_mul (Mφ * (((k : ℝ) + 1) * Mψ))).mono' hterm1_sm
        (ae_of_all _ fun x ↦ ?_))
      calc ‖φ x * deriv (G k) (v x) * ⟪A x (gradV x), gradV x⟫_ℝ‖
          = (|φ x| * |deriv (G k) (v x)|) * ‖⟪A x (gradV x), gradV x⟫_ℝ‖ := by
            simp only [Real.norm_eq_abs, abs_mul]
        _ ≤ (Mφ * (((k : ℝ) + 1) * Mψ)) * ‖⟪A x (gradV x), gradV x⟫_ℝ‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMφ ⟨x, rfl⟩)
              (hG_deriv_bdd k (v x)) (abs_nonneg _) hMφ_nn
    have hterm2_sm : AEStronglyMeasurable
        (fun x ↦ G k (v x) * ⟪A x (gradV x), ∇ φ x⟫_ℝ) (volume.restrict L) := by
      exact ((hG_c1 k).continuous.comp_aestronglyMeasurable hv_sm_L).mul
        hAgradφ_int.aestronglyMeasurable
    have hterm2_int : IntegrableOn
        (fun x ↦ G k (v x) * ⟪A x (gradV x), ∇ φ x⟫_ℝ) L volume := by
      refine hAgradφ_int.norm.mono' hterm2_sm (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hG_bdd k (v x))
    have hL_eq : (∫ x in (Ω : Set E), a x * (φ x * G k (v x)) ∂volume) =
        ∫ x in L, a x * (φ x * G k (v x)) ∂volume := by
      rw [← integral_indicator Ω.isOpen.measurableSet, ← integral_indicator hL_meas]
      congr 1; ext x
      by_cases hxL : x ∈ L
      · simp [indicator_of_mem hxL, indicator_of_mem (hφΩ hxL)]
      · simp [indicator_of_notMem hxL, image_eq_zero_of_notMem_tsupport hxL]
    have hR_eq :
        (∫ x in (Ω : Set E),
            ⟪A x (gradV x), (φ x * deriv (G k) (v x)) • gradV x + G k (v x) • ∇ φ x⟫_ℝ ∂volume) =
          ∫ x in L,
            (φ x * deriv (G k) (v x) * ⟪A x (gradV x), gradV x⟫_ℝ +
              G k (v x) * ⟪A x (gradV x), ∇ φ x⟫_ℝ) ∂volume := by
      rw [← integral_indicator Ω.isOpen.measurableSet, ← integral_indicator hL_meas]
      congr 1; ext x
      by_cases hxL : x ∈ L
      · simp [indicator_of_mem hxL, indicator_of_mem (hφΩ hxL), inner_add_right,
          real_inner_smul_right, mul_assoc]
      · by_cases hxΩ : x ∈ (Ω : Set E)
        · rw [indicator_of_mem hxΩ, indicator_of_notMem hxL,
            image_eq_zero_of_notMem_tsupport hxL, gradient_of_notMem_tsupport hxL]
          simp
        · simp [indicator_of_notMem hxΩ, indicator_of_notMem hxL]
    rw [hL_eq, hR_eq, integral_add hterm1_int hterm2_int] at hk
    have hterm1_nn :
        0 ≤ ∫ x in L, φ x * deriv (G k) (v x) * ⟪A x (gradV x), gradV x⟫_ℝ ∂volume := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_of_ae hv.elliptic.elliptic] with x hx
      have h0 : 0 ≤ ⟪A x (gradV x), gradV x⟫_ℝ := by
        rw [real_inner_comm]
        exact (mul_nonneg hv.elliptic.c1_pos.le (Real.rpow_nonneg (norm_nonneg _) _)).trans
          (hx (gradV x))
      exact mul_nonneg (mul_nonneg (hφ0 x) (hG_deriv_nn k (v x))) h0
    linarith
  have hG_lim : ∀ x, Tendsto (fun k ↦ G k (v x)) atTop
      (nhds (if 0 < v x then (1 : ℝ) else 0)) := by
    intro x
    rcases lt_or_ge 0 (v x) with hpos | hnonpos
    · rw [ite_eq_left hpos]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / v x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hk1 : 1 / v x < (k : ℝ) + 1 := hN.trans_le (by exact_mod_cast (by omega : N ≤ k + 1))
      have harg : (1 : ℝ) ≤ ((k : ℝ) + 1) * v x := by
        calc (1 : ℝ) = (1 / v x) * v x := by field_simp [hpos.ne']
          _ ≤ ((k : ℝ) + 1) * v x := mul_le_mul_of_nonneg_right hk1.le hpos.le
      exact (Real.smoothTransition.one_of_one_le harg).symm
    · rw [ite_eq_right (not_lt.2 hnonpos)]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      have harg : ((k : ℝ) + 1) * v x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos
      exact (Real.smoothTransition.zero_of_nonpos harg).symm
  have haL : IntegrableOn a L volume := hv.source_locInt.integrableOn_compact_subset hφΩ hL_cpt
  have htend_L : Tendsto (fun k ↦ ∫ x in L, a x * (φ x * G k (v x)) ∂volume) atTop
      (nhds (∫ x in L, (if 0 < v x then a x else 0) * φ x ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ Mφ * ‖a x‖) ?_
      (haL.norm.const_mul Mφ) ?_ ?_
    · intro k
      have hv_sm_L : AEStronglyMeasurable v (volume.restrict L) :=
        hv.w1pLoc.aestronglyMeasurable_val.mono_measure (Measure.restrict_mono hφΩ le_rfl)
      exact haL.aestronglyMeasurable.mul
        (hφ.continuous.aestronglyMeasurable.mul
          ((hG_c1 k).continuous.comp_aestronglyMeasurable hv_sm_L))
    · intro k
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, mul_comm Mφ]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |φ x| * |G k (v x)| ≤ Mφ * 1 :=
            mul_le_mul (by simpa [Real.norm_eq_abs] using hMφ ⟨x, rfl⟩)
              (hG_bdd k (v x)) (abs_nonneg _) hMφ_nn
        _ = Mφ := mul_one _
    · refine ae_of_all _ fun x ↦ ?_
      have heq : (if 0 < v x then a x else 0) * φ x =
          a x * (φ x * if 0 < v x then 1 else 0) := by
        split_ifs <;> ring
      rw [heq]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (hG_lim x))
  have hgL : MemLp gradV (ENNReal.ofReal p) (volume.restrict L) :=
    (hv.w1pLoc.memLp_of_isCompact hL_cpt hφΩ).2
  have hgradφ_mem : MemLp (∇ φ) (ENNReal.ofReal p) (volume.restrict L) :=
    ((hasWeakW1pLoc_of_contDiffOn (p := p) (Ω := ⊤)
      (hφ.of_le (by simp)).contDiffOn).memLp_of_isCompact
      hL_cpt (fun _ _ ↦ trivial)).2
  have hAgradφ_int : IntegrableOn (fun x ↦ ⟪A x (gradV x), ∇ φ x⟫_ℝ) L volume :=
    hv.elliptic.integrableOn_inner hgL hgradφ_mem
  have htend_R : Tendsto (fun k ↦ -(∫ x in L, G k (v x) * ⟪A x (gradV x), ∇ φ x⟫_ℝ ∂volume))
      atTop (nhds (-(∫ x in L, ⟪A x (if 0 < v x then gradV x else 0), ∇ φ x⟫_ℝ ∂volume))) := by
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖⟪A x (gradV x), ∇ φ x⟫_ℝ‖) ?_ hAgradφ_int.norm ?_ ?_
    · intro k
      have hv_sm_L : AEStronglyMeasurable v (volume.restrict L) :=
        hv.w1pLoc.aestronglyMeasurable_val.mono_measure (Measure.restrict_mono hφΩ le_rfl)
      exact ((hG_c1 k).continuous.comp_aestronglyMeasurable hv_sm_L).mul
        hAgradφ_int.aestronglyMeasurable
    · intro k
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hG_bdd k (v x))
    · filter_upwards [ae_restrict_of_ae hv.elliptic.ae_map_zero] with x hx
      have heq : ⟪A x (if 0 < v x then gradV x else 0), ∇ φ x⟫_ℝ =
          (if 0 < v x then (1 : ℝ) else 0) * ⟪A x (gradV x), ∇ φ x⟫_ℝ := by
        split_ifs <;> simp [hx]
      rw [heq]
      exact (hG_lim x).mul tendsto_const_nhds
  have hlim : (∫ x in L, (if 0 < v x then a x else 0) * φ x ∂volume) ≤
      -(∫ x in L, ⟪A x (if 0 < v x then gradV x else 0), ∇ φ x⟫_ℝ ∂volume) :=
    le_of_tendsto_of_tendsto htend_L htend_R (Eventually.of_forall htest)
  have hL_eq : (∫ x in (Ω : Set E), (if 0 < v x then a x else 0) * φ x ∂volume) =
      ∫ x in L, (if 0 < v x then a x else 0) * φ x ∂volume := by
    rw [← integral_indicator Ω.isOpen.measurableSet, ← integral_indicator hL_meas]
    congr 1; ext x
    by_cases hxL : x ∈ L
    · simp [indicator_of_mem hxL, indicator_of_mem (hφΩ hxL)]
    · simp [indicator_of_notMem hxL, image_eq_zero_of_notMem_tsupport hxL]
  have hR_eq : (∫ x in (Ω : Set E), ⟪A x (if 0 < v x then gradV x else 0), ∇ φ x⟫_ℝ ∂volume) =
      ∫ x in L, ⟪A x (if 0 < v x then gradV x else 0), ∇ φ x⟫_ℝ ∂volume := by
    rw [← integral_indicator Ω.isOpen.measurableSet, ← integral_indicator hL_meas]
    congr 1; ext x
    by_cases hxL : x ∈ L
    · simp [indicator_of_mem hxL, indicator_of_mem (hφΩ hxL)]
    · simp [indicator_of_notMem hxL, fderiv_of_notMem_tsupport ℝ hxL]
  rwa [hL_eq, hR_eq]

/-- **Upper-level truncation of weak divergence supersolutions** (Corollary 3.1): if
`(u, gradU) ∈ W^{1,p}_{\mathrm{loc}}(Ω)` satisfies `-div A(x, ∇u) ≥ a(x)` in `Ω`, then
`u_ε = min u ε` satisfies `-div A(x, ∇u_ε) ≥ 1_{u < ε}(x) a(x)` in `Ω`. -/
theorem weakDivSupersol_minConst {n : ℕ} {p C₁ C₂ : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsWeakDivSupersol p C₁ C₂ A Ω u gradU a) (ε : ℝ) :
    IsWeakDivSupersol p C₁ C₂ A Ω (fun x ↦ min (u x) ε)
      (fun x ↦ if u x < ε then gradU x else 0)
      (fun x ↦ if u x < ε then a x else 0) := by
  have hkato := (generalizedKato_posPart (hu.const_sub ε)).const_sub ε
  have hA : (fun x ξ ↦ -(-A x (-(-ξ)))) = A := by ext x ξ i; simp
  have hval : (fun x ↦ ε - max (ε - u x) 0) = fun x ↦ min (u x) ε := by
    ext x
    rcases le_total (u x) ε with hle | hle
    · rw [min_eq_left hle, max_eq_left (sub_nonneg.2 hle), sub_sub_cancel]
    · rw [min_eq_right hle, max_eq_right (sub_nonpos.2 hle), sub_zero]
  have hgrad : (-fun x ↦ if 0 < ε - u x then (-gradU) x else 0) =
      fun x ↦ if u x < ε then gradU x else 0 := by
    ext x
    simp only [Pi.neg_apply, sub_pos]
    split_ifs <;> simp
  have hsrc : (fun x ↦ if 0 < ε - u x then a x else 0) =
      fun x ↦ if u x < ε then a x else 0 := by
    ext x
    simp only [sub_pos]
  rwa [hA, hval, hgrad, hsrc] at hkato

end KatoTruncation

end PDE
