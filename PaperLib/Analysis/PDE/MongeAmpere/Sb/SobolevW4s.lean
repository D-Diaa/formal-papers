/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sBoundary

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Global `W^{4,s}` (`s > n`) Bounds and Cauchy Lifting on Uniformly Convex `C⁵` Domains

Patches the interior compact `W^{4,s}` uniform and difference bounds (`W4sInterior`,
`W4sInteriorCauchy`) with finite boundary-chart covers (`W4sBoundary`) to prove global
`W^{4,s}(Ω)` estimates (`exists_global_w4s_bounds_sb`) and completeness lifting of
`C³ ∩ D⁴ L^s` Cauchy sequences into `Wkp volume ⟨Ω, hΩo⟩ s 4`
(`exists_wkp4_of_c4_cauchy_limit_sb`).
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass mongeAmpereDet mongeAmpereHessian)
open Bornology Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace TauCeti.PDE

section GlobalW4s

private lemma memLp_iteratedFDeriv_four_of_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : ContDiffOn ℝ 4 f Ω) (hf_bnd : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 4 f x‖ ≤ M) :
    MemLp (iteratedFDeriv ℝ 4 f) s (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  exact MemLp.of_bound
    ((ContinuousOn.continuousOn_iteratedFDeriv hf hΩo (by simp)).aestronglyMeasurable
      hΩo.measurableSet) M
    ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ hf_bnd x hx)

private lemma eLpNorm_ne_top_subset_of_memLp {n : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    (hS : S ⊆ Ω) (hf : MemLp f s (volume.restrict Ω)) :
    eLpNorm f s (volume.restrict S) ≠ ⊤ :=
  ((eLpNorm_mono_measure _ (Measure.restrict_mono hS le_rfl)).trans_lt hf.eLpNorm_lt_top).ne

/-- **Global `W^{4,s}(Ω)` (`s > n`) uniform and difference a priori estimates** on a bounded
uniformly convex `C⁵` domain `Ω`, patched from finite boundary charts and an interior compact
remainder. -/
theorem exists_global_w4s_bounds_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : ((m + 1 : ℕ) : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {γ : ℝ≥0} (hγ : 0 < γ)
    {lam_H Lam_H Mu K2 Mφ c_g C_g Mg1 Kg : ℝ}
    (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H) (hMu : 1 ≤ Mu) (hK2 : 0 ≤ K2)
    (hMφ : 0 ≤ Mφ) (hc_g : 0 < c_g) (hcC : c_g ≤ C_g) (hMg1 : 0 ≤ Mg1) (hKg : 0 ≤ Kg)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ : ContDiffOn ℝ 4 φ Ω)
    (hφ_bnd : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k φ x‖ ≤ Mφ) :
    ∃ (C_unif C_diff : ℝ), 0 ≤ C_unif ∧ 0 ≤ C_diff ∧
      (∀ {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mu4 : ℝ},
        0 ≤ Mu4 → ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω →
        ContDiffOn ℝ 2 g Ω →
        (∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu4) →
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
        (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu) →
        (∀ x ∈ Ω, ∀ y ∈ Ω,
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
            K2 * dist x y ^ (γ : ℝ)) →
        (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ Mg1) →
        eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        EqOn u φ (frontier Ω) →
        lpNorm (iteratedFDeriv ℝ 4 u) s (volume.restrict Ω) ≤ C_unif) ∧
      (∀ {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
          {Mu4 δu δg0 δg1 δKg : ℝ},
        0 ≤ Mu4 → 0 ≤ δu → 0 ≤ δg0 → 0 ≤ δg1 → 0 ≤ δKg →
        ContinuousOn u₁ (closure Ω) → ContinuousOn u₂ (closure Ω) →
        ContDiffOn ℝ 4 u₁ Ω → ContDiffOn ℝ 4 u₂ Ω →
        ContDiffOn ℝ 2 g₁ Ω → ContDiffOn ℝ 2 g₂ Ω →
        (∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₁ x‖ ≤ Mu4) →
        (∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₂ x‖ ≤ Mu4) →
        UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H →
        UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H →
        (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₁ x‖ ≤ Mu) →
        (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₂ x‖ ≤ Mu) →
        (∀ x ∈ Ω, ∀ y ∈ Ω,
          ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₁ y‖ ≤
            K2 * dist x y ^ (γ : ℝ)) →
        (∀ x ∈ Ω, ∀ y ∈ Ω,
          ‖iteratedFDeriv ℝ 2 u₂ x - iteratedFDeriv ℝ 2 u₂ y‖ ≤
            K2 * dist x y ^ (γ : ℝ)) →
        (∀ k ≤ 3, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ k u₁ x - iteratedFDeriv ℝ k u₂ x‖ ≤ δu) →
        (∀ x ∈ Ω, c_g ≤ g₁ x ∧ g₁ x ≤ C_g) →
        (∀ x ∈ Ω, c_g ≤ g₂ x ∧ g₂ x ≤ C_g) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x‖ ≤ Mg1) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₂ x‖ ≤ Mg1) →
        (∀ x ∈ Ω, |g₁ x - g₂ x| ≤ δg0) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x - iteratedFDeriv ℝ 1 g₂ x‖ ≤ δg1) →
        eLpNorm (iteratedFDeriv ℝ 2 g₁) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
        eLpNorm (iteratedFDeriv ℝ 2 g₂) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
        eLpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω) ≤
          ENNReal.ofReal δKg →
        (∀ x ∈ Ω, mongeAmpereDet u₁ x = g₁ x) →
        (∀ x ∈ Ω, mongeAmpereDet u₂ x = g₂ x) →
        EqOn u₁ φ (frontier Ω) → EqOn u₂ φ (frontier Ω) →
        lpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict Ω) ≤
          C_diff * (δu + δg0 + δg1 + δKg)) := by
  have hs1 : 1 < s := lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos m) hs
  have hMu_nn : 0 ≤ Mu := zero_le_one.trans hMu
  have hchart : ∀ p : EuclideanSpace ℝ (Fin (m + 1)),
      ∃ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (Cu Cd : ℝ),
        IsOpen U ∧ (p ∈ frontier Ω → p ∈ U) ∧ 0 ≤ Cu ∧ 0 ≤ Cd ∧
        (∀ {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mu4 : ℝ},
          0 ≤ Mu4 → ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω →
          ContDiffOn ℝ 2 g Ω →
          (∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu4) →
          UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
          (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu) →
          (∀ x ∈ Ω, ∀ y ∈ Ω,
            ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
              K2 * dist x y ^ (γ : ℝ)) →
          (∀ x ∈ Ω, c_g ≤ g x) → (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ Mg1) →
          eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
          (∀ x ∈ Ω, mongeAmpereDet u x = g x) → EqOn u φ (frontier Ω) →
          lpNorm (iteratedFDeriv ℝ 4 u) s (volume.restrict (U ∩ Ω)) ≤ Cu) ∧
        (∀ {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
            {Mu4 δu δg0 δg1 δKg : ℝ},
          0 ≤ Mu4 → 0 ≤ δu → 0 ≤ δg0 → 0 ≤ δg1 → 0 ≤ δKg →
          ContinuousOn u₁ (closure Ω) → ContinuousOn u₂ (closure Ω) →
          ContDiffOn ℝ 4 u₁ Ω → ContDiffOn ℝ 4 u₂ Ω →
          ContDiffOn ℝ 2 g₁ Ω → ContDiffOn ℝ 2 g₂ Ω →
          (∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₁ x‖ ≤ Mu4) →
          (∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₂ x‖ ≤ Mu4) →
          UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H →
          UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H →
          (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₁ x‖ ≤ Mu) →
          (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₂ x‖ ≤ Mu) →
          (∀ x ∈ Ω, ∀ y ∈ Ω,
            ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₁ y‖ ≤
              K2 * dist x y ^ (γ : ℝ)) →
          (∀ x ∈ Ω, ∀ y ∈ Ω,
            ‖iteratedFDeriv ℝ 2 u₂ x - iteratedFDeriv ℝ 2 u₂ y‖ ≤
              K2 * dist x y ^ (γ : ℝ)) →
          (∀ k ≤ 3, ∀ x ∈ Ω,
            ‖iteratedFDeriv ℝ k u₁ x - iteratedFDeriv ℝ k u₂ x‖ ≤ δu) →
          (∀ x ∈ Ω, c_g ≤ g₁ x) → (∀ x ∈ Ω, c_g ≤ g₂ x) →
          (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x‖ ≤ Mg1) →
          (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₂ x‖ ≤ Mg1) →
          (∀ x ∈ Ω, |g₁ x - g₂ x| ≤ δg0) →
          (∀ x ∈ Ω,
            ‖iteratedFDeriv ℝ 1 g₁ x - iteratedFDeriv ℝ 1 g₂ x‖ ≤ δg1) →
          eLpNorm (iteratedFDeriv ℝ 2 g₂) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
          eLpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω) ≤
            ENNReal.ofReal δKg →
          (∀ x ∈ Ω, mongeAmpereDet u₁ x = g₁ x) →
          (∀ x ∈ Ω, mongeAmpereDet u₂ x = g₂ x) →
          EqOn u₁ φ (frontier Ω) → EqOn u₂ φ (frontier Ω) →
          lpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict (U ∩ Ω)) ≤
            Cd * (δu + δg0 + δg1 + δKg)) := fun p ↦ by
    by_cases hp : p ∈ frontier Ω
    · obtain ⟨c⟩ := exists_graphBoundaryChart hΩ (by norm_num) (by simp) hp
      obtain ⟨r₀, Cu, Cd, hr₀_pos, hr₀_lt, hCu, hCd, hunif, hdiff⟩ :=
        exists_boundary_chart_w4s_bounds hΩ.isOpen c hs1 hs_top hγ hlam hLam hMu_nn hK2 hMφ
          hc_g hMg1 hKg hφ_cont hφ hφ_bnd
      exact ⟨c.Φ '' ball 0 r₀, Cu, Cd, c.isOpen_image_ball hr₀_lt.le,
        fun _ ↦ ⟨0, mem_ball_self hr₀_pos, c.Φ_zero⟩, hCu, hCd, hunif, hdiff⟩
    · refine ⟨∅, 0, 0, isOpen_empty, fun hp' ↦ absurd hp' hp, le_rfl, le_rfl,
        fun {_ _ _} _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp,
        fun {_ _ _ _ _ _ _ _ _} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ ↦ by simp⟩
  let Up : EuclideanSpace ℝ (Fin (m + 1)) → Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    fun p ↦ (hchart p).choose
  let Cup : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun p ↦ (hchart p).choose_spec.choose
  let Cdp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun p ↦ (hchart p).choose_spec.choose_spec.choose
  have hUp_open : ∀ p, IsOpen (Up p) := fun p ↦ (hchart p).choose_spec.choose_spec.choose_spec.1
  have hUp_mem : ∀ p ∈ frontier Ω, p ∈ Up p :=
    fun p hp ↦ (hchart p).choose_spec.choose_spec.choose_spec.2.1 hp
  have hCup_nn : ∀ p, 0 ≤ Cup p :=
    fun p ↦ (hchart p).choose_spec.choose_spec.choose_spec.2.2.1
  have hCdp_nn : ∀ p, 0 ≤ Cdp p :=
    fun p ↦ (hchart p).choose_spec.choose_spec.choose_spec.2.2.2.1
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, _, ht_fin, ht_cov⟩ :=
    hfr_cpt.elim_finite_subcover_image (fun p _ ↦ hUp_open p)
      fun p hp ↦ mem_biUnion hp (hUp_mem p hp)
  let tf : Finset (EuclideanSpace ℝ (Fin (m + 1))) := ht_fin.toFinset
  have hfr_sub : frontier Ω ⊆ ⋃ p ∈ tf, Up p := fun x hx ↦ by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht_cov hx)
    exact mem_iUnion₂.2 ⟨p, ht_fin.mem_toFinset.2 hp, hxp⟩
  let V : Set (EuclideanSpace ℝ (Fin (m + 1))) := ⋃ p ∈ tf, Up p
  have hV_open : IsOpen V := isOpen_biUnion fun p _ ↦ hUp_open p
  let K : Set (EuclideanSpace ℝ (Fin (m + 1))) := closure Ω \ V
  have hK_cpt : IsCompact K := hΩ.isCompact_closure.diff hV_open
  have hK_sub : K ⊆ Ω := fun x hx ↦ by
    have hxnfr : x ∉ frontier Ω := fun hxf ↦ hx.2 (hfr_sub hxf)
    have hxint : x ∈ interior Ω := by
      rw [← closure_sdiff_frontier Ω]
      exact ⟨hx.1, hxnfr⟩
    rwa [hΩ.isOpen.interior_eq] at hxint
  obtain ⟨M_K, hMK_nn, hK_unif⟩ := exists_lpNorm_iteratedFDeriv_four_compact_bound_sb
    (Nat.succ_pos m) hΩ.isOpen hs1 hs_top hγ hMu hK2 hMu_nn hc_g hcC hlam hLam hKg hK_cpt hK_sub
  obtain ⟨C_K, hCK_nn, hK_diff⟩ := exists_lpNorm_iteratedFDeriv_four_compact_sub_le_sb
    (Nat.succ_pos m) hΩ.isOpen hs1 hs_top hγ hMu hK2 hMu_nn hc_g hcC hlam hLam hKg hK_cpt hK_sub
  let t_opt : Finset (Option (EuclideanSpace ℝ (Fin (m + 1)))) := insert none (tf.image some)
  let B : Option (EuclideanSpace ℝ (Fin (m + 1))) → Set (EuclideanSpace ℝ (Fin (m + 1)))
    | none => K
    | some p => Up p ∩ Ω
  have hBm : ∀ i ∈ t_opt, MeasurableSet (B i) := fun i _ ↦ by
    cases i with
    | none => exact hK_cpt.measurableSet
    | some p => exact ((hUp_open p).inter hΩ.isOpen).measurableSet
  have hB_sub : ∀ i, B i ⊆ Ω := fun i ↦ by
    cases i with
    | none => exact hK_sub
    | some p => exact inter_subset_right
  have hΩ_cov : Ω ⊆ ⋃ i ∈ t_opt, B i := fun x hx ↦ by
    by_cases hxV : x ∈ V
    · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxV
      exact mem_iUnion₂.2 ⟨some p, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp),
        ⟨hxp, hx⟩⟩
    · exact mem_iUnion₂.2 ⟨none, Finset.mem_insert_self _ _, ⟨subset_closure hx, hxV⟩⟩
  refine ⟨M_K + ∑ p ∈ tf, Cup p, 2 * C_K + ∑ p ∈ tf, Cdp p,
    add_nonneg hMK_nn (Finset.sum_nonneg fun p _ ↦ hCup_nn p),
    add_nonneg (mul_nonneg zero_le_two hCK_nn) (Finset.sum_nonneg fun p _ ↦ hCdp_nn p),
    ?_, ?_⟩
  · intro u g Mu4 hMu4 hu_cont hu hg hu4 hu_ell hu3 hu_hol hg_bnd hg1 hg2 hdet hbdry
    have hmem : MemLp (iteratedFDeriv ℝ 4 u) s (volume.restrict Ω) :=
      memLp_iteratedFDeriv_four_of_bound hΩ.isOpen hΩ.isBounded hu fun x hx ↦ hu4 4 le_rfl x hx
    have hmeas_B : ∀ i ∈ t_opt,
        AEStronglyMeasurable (iteratedFDeriv ℝ 4 u) (volume.restrict (B i)) := fun i _ ↦
      hmem.aestronglyMeasurable.mono_measure (Measure.restrict_mono (hB_sub i) le_rfl)
    have hfin_B : ∀ i ∈ t_opt,
        eLpNorm (iteratedFDeriv ℝ 4 u) s (volume.restrict (B i)) ≠ ⊤ := fun i _ ↦
      eLpNorm_ne_top_subset_of_memLp (hB_sub i) hmem
    have hsum := lpNorm_le_sum_of_subset_biUnion hΩ.isOpen.measurableSet hBm hΩ_cov
      hmem.aestronglyMeasurable hmeas_B hfin_B
    have hsum_eq : ∑ i ∈ t_opt, lpNorm (iteratedFDeriv ℝ 4 u) s (volume.restrict (B i)) =
        lpNorm (iteratedFDeriv ℝ 4 u) s (volume.restrict K) +
          ∑ p ∈ tf, lpNorm (iteratedFDeriv ℝ 4 u) s (volume.restrict (Up p ∩ Ω)) := by
      rw [Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; simpa using h)]
    rw [hsum_eq] at hsum
    refine hsum.trans (add_le_add ?_ (Finset.sum_le_sum fun p _ ↦ ?_))
    · exact hK_unif hu hg hg_bnd hdet hu_ell (fun x hx ↦ hu3 2 (by omega) x hx) hu_hol
        (fun x hx ↦ hu3 3 (by omega) x hx) hg2
    · exact (hchart p).choose_spec.choose_spec.choose_spec.2.2.2.2.1 hMu4 hu_cont hu hg hu4
        hu_ell hu3 hu_hol (fun x hx ↦ (hg_bnd x hx).1) hg1 hg2 hdet hbdry
  · intro u₁ u₂ g₁ g₂ Mu4 δu δg0 δg1 δKg hMu4 hδu hδg0 hδg1 hδKg hu₁_cont
      hu₂_cont hu₁ hu₂ hg₁ hg₂ hu₁4 hu₂4 hH₁ hH₂ hu₁_bnd hu₂_bnd hu₁_hol hu₂_hol
      hdu hg₁_bnd hg₂_bnd hg₁_1 hg₂_1 hdg0 hdg1 hg₁_2s hg₂_2s hg_diff2s hdet₁ hdet₂
      hbdry₁ hbdry₂
    have hdiff_cd : ContDiffOn ℝ 4 (u₁ - u₂) Ω := hu₁.sub hu₂
    have hdiff_bnd : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 4 (u₁ - u₂) x‖ ≤ 2 * Mu4 :=
      fun x hx ↦ by
        rw [iteratedFDeriv_sub_apply (hu₁.contDiffAt (hΩ.isOpen.mem_nhds hx))
          (hu₂.contDiffAt (hΩ.isOpen.mem_nhds hx))]
        exact (norm_sub_le _ _).trans (by linarith [hu₁4 4 le_rfl x hx, hu₂4 4 le_rfl x hx])
    have hmem : MemLp (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict Ω) :=
      memLp_iteratedFDeriv_four_of_bound hΩ.isOpen hΩ.isBounded hdiff_cd hdiff_bnd
    have hmeas_B : ∀ i ∈ t_opt,
        AEStronglyMeasurable (iteratedFDeriv ℝ 4 (u₁ - u₂)) (volume.restrict (B i)) :=
      fun i _ ↦ hmem.aestronglyMeasurable.mono_measure (Measure.restrict_mono (hB_sub i) le_rfl)
    have hfin_B : ∀ i ∈ t_opt,
        eLpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict (B i)) ≠ ⊤ :=
      fun i _ ↦ eLpNorm_ne_top_subset_of_memLp (hB_sub i) hmem
    have hsum := lpNorm_le_sum_of_subset_biUnion hΩ.isOpen.measurableSet hBm hΩ_cov
      hmem.aestronglyMeasurable hmeas_B hfin_B
    have hsum_eq :
        ∑ i ∈ t_opt, lpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict (B i)) =
          lpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict K) +
            ∑ p ∈ tf,
              lpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict (Up p ∩ Ω)) := by
      rw [Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; simpa using h)]
    rw [hsum_eq] at hsum
    have hK_le : lpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict K) ≤
        2 * C_K * (δu + δg0 + δg1 + δKg) := by
      have hsub := hK_diff hδu hδu hδKg hu₁ hu₂ hg₁ hg₂ hg₁_bnd hg₂_bnd hdet₁ hdet₂ hH₁
        hH₂ (fun x hx ↦ hu₁_bnd 2 (by omega) x hx) (fun x hx ↦ hu₂_bnd 2 (by omega) x hx)
        hu₁_hol hu₂_hol (fun x hx ↦ hu₁_bnd 3 (by omega) x hx)
        (fun x hx ↦ hu₂_bnd 3 (by omega) x hx) hg₁_2s hg₂_2s
        (fun x hx ↦ hdu 2 (by omega) x hx) (fun x hx ↦ hdu 3 (by omega) x hx) hg_diff2s
      refine hsub.trans ?_
      have harg : δKg + δu + δu ≤ 2 * (δu + δg0 + δg1 + δKg) := by linarith
      calc C_K * (δKg + δu + δu) ≤ C_K * (2 * (δu + δg0 + δg1 + δKg)) :=
            mul_le_mul_of_nonneg_left harg hCK_nn
        _ = 2 * C_K * (δu + δg0 + δg1 + δKg) := by ring
    have hB_le : ∀ p ∈ tf,
        lpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict (Up p ∩ Ω)) ≤
          Cdp p * (δu + δg0 + δg1 + δKg) := fun p _ ↦
      (hchart p).choose_spec.choose_spec.choose_spec.2.2.2.2.2 hMu4 hδu hδg0 hδg1 hδKg
        hu₁_cont hu₂_cont hu₁ hu₂ hg₁ hg₂ hu₁4 hu₂4 hH₁ hH₂ hu₁_bnd hu₂_bnd hu₁_hol
        hu₂_hol hdu (fun x hx ↦ (hg₁_bnd x hx).1) (fun x hx ↦ (hg₂_bnd x hx).1) hg₁_1 hg₂_1
        hdg0 hdg1 hg₂_2s hg_diff2s hdet₁ hdet₂ hbdry₁ hbdry₂
    refine hsum.trans ((add_le_add hK_le (Finset.sum_le_sum hB_le)).trans_eq ?_)
    rw [← Finset.sum_mul]
    ring

/-- **Completeness lifting to `W^{4,s}(Ω)`**: any sequence `u k ∈ C⁴(Ω)` that is Cauchy in
`C³(Ω)` and has `D⁴ (u k)` Cauchy in `L^s(Ω)` converges to a limit represented by an element of
`Wkp volume ⟨Ω, hΩo⟩ s 4`. -/
theorem exists_wkp4_of_c4_cauchy_limit_sb {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (_hs_top : s ≠ ⊤)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {u_lim : EuclideanSpace ℝ (Fin n) → ℝ}
    {M3 : ℝ} (_hM3 : 0 ≤ M3)
    (hu_cd : ∀ k, ContDiffOn ℝ 4 (u k) Ω)
    (hu_bnd3 : ∀ k, ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m (u k) x‖ ≤ M3)
    (hu_bnd4 : ∀ k, ∃ M4 : ℝ, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 4 (u k) x‖ ≤ M4)
    (hu_cauchy3 : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ m ≤ 3, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ m (u j) x - iteratedFDeriv ℝ m (u k) x‖ ≤ ε)
    (hu_cauchy4 : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      lpNorm (iteratedFDeriv ℝ 4 (u j - u k)) s (volume.restrict Ω) ≤ ε)
    (hu_tend : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (u_lim x))) :
    ∃ uW : Wkp volume ⟨Ω, hΩo⟩ s 4,
      (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u_lim := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  have hu_mem : ∀ k, ∀ i ≤ 4, MemLp (iteratedFDeriv ℝ i (u k)) s (volume.restrict Ω) :=
    fun k i hi ↦ by
      have hm : AEStronglyMeasurable (iteratedFDeriv ℝ i (u k)) (volume.restrict Ω) :=
        (ContinuousOn.continuousOn_iteratedFDeriv (hu_cd k) hΩo
          (by exact_mod_cast hi)).aestronglyMeasurable hΩo.measurableSet
      by_cases hi3 : i ≤ 3
      · exact MemLp.of_bound hm M3
          ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ hu_bnd3 k i hi3 x hx)
      · obtain ⟨M4, hM4⟩ := hu_bnd4 k
        have hi4 : i = 4 := by omega
        subst hi4
        exact MemLp.of_bound hm M4
          ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ hM4 x hx)
  choose uW huW_val using fun k ↦
    Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := ⟨Ω, hΩo⟩) (p := s)
      4 (hu_cd k) (hu_mem k)
  let V_s : ℝ := ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal
  have hVs_nn : 0 ≤ V_s := ENNReal.toReal_nonneg
  have huW_cauchy : CauchySeq uW := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (6 * (V_s + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N3, hN3⟩ := hu_cauchy3 δ hδ_pos
    obtain ⟨N4, hN4⟩ := hu_cauchy4 (ε / 6) (by positivity)
    refine ⟨max N3 N4, fun j hj k hk ↦ ?_⟩
    have hj3 : N3 ≤ j := (le_max_left N3 N4).trans hj
    have hk3 : N3 ≤ k := (le_max_left N3 N4).trans hk
    have hj4 : N4 ≤ j := (le_max_right N3 N4).trans hj
    have hk4 : N4 ≤ k := (le_max_right N3 N4).trans hk
    have hsub_val :
        (Wkp.value 4 (uW j - uW k) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
          u j - u k := by
      have hv : Wkp.value 4 (uW j - uW k) = Wkp.value 4 (uW j) - Wkp.value 4 (uW k) := by
        rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
      rw [hv]
      filter_upwards [Lp.coeFn_sub (Wkp.value 4 (uW j)) (Wkp.value 4 (uW k)),
        huW_val j, huW_val k] with x hx h1 h2
      rw [hx, Pi.sub_apply, h1, h2, Pi.sub_apply]
    have hnorm := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 4 (uW j - uW k)
      ((hu_cd j).sub (hu_cd k)) hsub_val
    have hlt4 : ∀ i ∈ Finset.range 4,
        lpNorm (iteratedFDeriv ℝ i (u j - u k)) s (volume.restrict Ω) ≤ ε / 6 :=
      fun i hi ↦ by
        have hi3 : i ≤ 3 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hm : AEStronglyMeasurable (iteratedFDeriv ℝ i (u j - u k)) (volume.restrict Ω) :=
          (ContinuousOn.continuousOn_iteratedFDeriv ((hu_cd j).sub (hu_cd k)) hΩo
            (by exact_mod_cast hi3.trans (by omega : 3 ≤ 4))).aestronglyMeasurable
            hΩo.measurableSet
        have hae :
            ∀ᵐ x ∂volume.restrict Ω, ‖iteratedFDeriv ℝ i (u j - u k) x‖ ≤ δ :=
          (ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
            rw [iteratedFDeriv_sub_apply
              (((hu_cd j).of_le (by exact_mod_cast hi3.trans (by omega : 3 ≤ 4))).contDiffAt
                (hΩo.mem_nhds hx))
              (((hu_cd k).of_le (by exact_mod_cast hi3.trans (by omega : 3 ≤ 4))).contDiffAt
                (hΩo.mem_nhds hx))]
            exact hN3 j hj3 k hk3 i hi3 x hx
        have he : eLpNorm (iteratedFDeriv ℝ i (u j - u k)) s (volume.restrict Ω) ≤
            ENNReal.ofReal δ * (volume.restrict Ω) univ ^ (1 / s.toReal) := by
          rw [mul_comm, one_div]; exact eLpNorm_le_of_ae_bound (p := s) hm hae
        have hfin : ENNReal.ofReal δ * (volume.restrict Ω) univ ^ (1 / s.toReal) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
        have hlp : lpNorm (iteratedFDeriv ℝ i (u j - u k)) s (volume.restrict Ω) ≤ δ * V_s :=
          (ENNReal.toReal_mono hfin he).trans_eq (by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le])
        refine hlp.trans ?_
        have hdiv : δ * V_s ≤ (ε / (6 * (V_s + 1))) * (V_s + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
        refine hdiv.trans_eq ?_
        have hVs1 : V_s + 1 ≠ 0 := by linarith
        field_simp [hVs1]
    have hsum4 :
        ∑ i ∈ Finset.range 4,
          lpNorm (iteratedFDeriv ℝ i (u j - u k)) s (volume.restrict Ω) ≤ 4 * (ε / 6) :=
      (Finset.sum_le_sum hlt4).trans_eq (by simp [Finset.sum_const])
    have h4 := hN4 j hj4 k hk4
    rw [dist_eq_norm]
    calc ‖uW j - uW k‖
        ≤ ∑ i ∈ Finset.range 5,
            lpNorm (iteratedFDeriv ℝ i (u j - u k)) s (volume.restrict Ω) := hnorm
      _ = (∑ i ∈ Finset.range 4,
            lpNorm (iteratedFDeriv ℝ i (u j - u k)) s (volume.restrict Ω)) +
            lpNorm (iteratedFDeriv ℝ 4 (u j - u k)) s (volume.restrict Ω) :=
          Finset.sum_range_succ _ 4
      _ ≤ 4 * (ε / 6) + ε / 6 := add_le_add hsum4 h4
      _ < ε := by linarith
  obtain ⟨uW_lim, huW_lim⟩ := cauchySeq_tendsto_of_complete huW_cauchy
  have hval_tend :
      Tendsto (fun k ↦ Wkp.value 4 (uW k)) atTop (𝓝 (Wkp.value 4 uW_lim)) := by
    have hL := ((Wkp.valueL (mu := volume) (Omega := ⟨Ω, hΩo⟩) (p := s) 4).continuous.tendsto
      uW_lim).comp huW_lim
    simp_rw [← Wkp.valueL_apply 4]
    exact hL
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hval_tend).exists_seq_tendsto_ae
  refine ⟨uW_lim, ?_⟩
  filter_upwards [ae_restrict_mem hΩo.measurableSet, hψ_ae,
    ae_all_iff.2 fun k ↦ huW_val (ψ k)] with x hxΩ hx_ae h_eq
  have h1 : Tendsto
      (fun k ↦ (Wkp.value 4 (uW (ψ k)) : EuclideanSpace ℝ (Fin n) → ℝ) x) atTop
      (𝓝 ((Wkp.value 4 uW_lim : EuclideanSpace ℝ (Fin n) → ℝ) x)) := hx_ae
  have h2 : Tendsto (fun k ↦ u (ψ k) x) atTop (𝓝 (u_lim x)) :=
    (hu_tend x hxΩ).comp hψ_mono.tendsto_atTop
  have h1' : Tendsto (fun k ↦ u (ψ k) x) atTop
      (𝓝 ((Wkp.value 4 uW_lim : EuclideanSpace ℝ (Fin n) → ℝ) x)) :=
    h1.congr fun k ↦ h_eq k
  exact tendsto_nhds_unique h1' h2

end GlobalW4s

end TauCeti.PDE

end
