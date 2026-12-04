/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticPDE.BoundaryCalderonZygmund
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SobolevGlobal
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SobolevMorrey
public import TauCeti.Analysis.Holder.Normed

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Chain-Rule, Smooth Approximation, and Representative Tools (under standard Lean axioms)

Standard Lean axioms analytic infrastructure in `MongeAmpere/Sb` (independent of
`BoundaryRegularity`) for
the `W^{4,s}(Ω)` (`s > n`) Monge–Ampère regularity and Leray–Schauder continuation proof:

1. Supercritical `W^{2,s}` (`s > n`) power chain rule (`exists_wkp_rpow_of_bounds_sb`).
2. Smooth `W^{2,s}` approximation of `wW` and `wW⁻¹` (`exists_smooth_approx_wkp2_inv_sb`).
3. Exponent lowering (`exists_wkp_lower_exponent_sb`) and `C³` representatives
   (`exists_wkp_of_contDiffOn_three_sb`).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti.PDE

section ChainRuleAndApprox

private lemma rpow_neg_two_sb {t : ℝ} (ht : 0 < t) : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]

private lemma rpow_neg_three_sb {t : ℝ} (ht : 0 < t) : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]

private lemma hasWeakFDerivOn_rpow_chain_of_bounds_sb
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_gt1 : 1 < s) (hs_top : s ≠ ⊤)
    {c_w : ℝ} (hcw : 0 < c_w) (r : ℝ)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c : ContinuousOn w (closure Ω)) (hw_low : ∀ x ∈ Ω, c_w ≤ w x)
    (hwW_val : (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_cont : ContinuousOn g (closure Ω))
    (hg_ae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) : EuclideanSpace ℝ (Fin n) → _)
      =ᵐ[volume.restrict Ω] g) :
    HasWeakFDerivOn volume ⟨Ω, hΩo⟩ (fun x ↦ (w x) ^ r)
      (fun x ↦ innerSL ℝ ((r * (w x) ^ (r - 1)) • g x)) ∧
    HasWeakFDerivOn volume ⟨Ω, hΩo⟩ (fun x ↦ (r * (w x) ^ (r - 1)) • g x)
      (fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
          ((r * (r - 1) * (w x) ^ (r - 2)) • innerSL ℝ (g x)) (g x) +
        (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR _
          (r * (w x) ^ (r - 1)) (Wkp.iteratedGradient 1 wW x)) := by
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  have hw_weak : HasWeakFDerivOn volume Omega w (fun x ↦ innerSL ℝ (g x)) := by
    have h0 := Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 wW)
    rw [Wkp.value_one, Wkp.value_lowerOrder_one] at h0
    refine (h0.congr_ae hwW_val).congr_ae_deriv ?_
    filter_upwards [hg_ae] with x hx; rw [hx]
  have hrpow_cd :
      ∀ (m : WithTop ℕ∞) (e : ℝ), ContDiffOn ℝ m (fun t : ℝ ↦ t ^ e) (Ioi 0) :=
    fun m e t ht ↦ (Real.contDiffAt_rpow_const_of_ne ht.ne').contDiffWithinAt
  have hw_maps : MapsTo w Ω (Ioi 0) := fun x hx ↦ hcw.trans_le (hw_low x hx)
  have h1_weak : HasWeakFDerivOn volume Omega (fun x ↦ (w x) ^ r)
      (fun x ↦ innerSL ℝ ((r * (w x) ^ (r - 1)) • g x)) :=
    (hw_weak.contDiffOn_comp (hw_c.mono subset_closure) isOpen_Ioi (hrpow_cd 1 r)
      hw_maps).congr_ae_deriv ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
        ext v
        have hd : HasDerivAt (fun t : ℝ ↦ t ^ r) (r * (w x) ^ (r - 1)) (w x) :=
          Real.hasDerivAt_rpow_const (Or.inl (hw_maps hx).ne')
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_smul_left,
          hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        ring)
  let h' : ℝ → ℝ := fun t ↦ r * t ^ (r - 1)
  have hh'_cd : ContDiffOn ℝ 1 h' (Ioi 0) := contDiffOn_const.mul (hrpow_cd 1 (r - 1))
  let Dh' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun x ↦ (r * (r - 1) * (w x) ^ (r - 2)) • innerSL ℝ (g x)
  have hh'_weak : HasWeakFDerivOn volume Omega (fun x ↦ h' (w x)) Dh' :=
    (hw_weak.contDiffOn_comp (hw_c.mono subset_closure) isOpen_Ioi hh'_cd hw_maps).congr_ae_deriv
      ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
        ext v
        have hd : HasDerivAt h' (r * ((r - 1) * (w x) ^ (r - 1 - 1))) (w x) :=
          (Real.hasDerivAt_rpow_const (Or.inl (hw_maps hx).ne')).const_mul r
        rw [show r - 1 - 1 = r - 2 by ring] at hd
        simp only [Dh', ContinuousLinearMap.comp_apply, hd.hasFDerivAt.fderiv,
          ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
        ring)
  have hg_weak : HasWeakFDerivOn volume Omega g (Wkp.iteratedGradient 1 wW) :=
    (Wkp.hasWeakFDerivOn_iteratedGradient 0 wW).congr_ae hg_ae
  set s' : ℝ≥0∞ := (1 - s⁻¹)⁻¹
  have : Fact (1 ≤ s') := ⟨ENNReal.one_le_inv.mpr tsub_le_self⟩
  have hs'_ne_top : s' ≠ ⊤ := by
    rw [ne_eq, ENNReal.inv_eq_top, tsub_eq_zero_iff_le]
    exact not_le.mpr (ENNReal.inv_lt_one.mpr hs_gt1)
  have hconj : s'⁻¹ + s⁻¹ ≤ 1 := by
    rw [inv_inv, tsub_add_cancel_of_le (ENNReal.inv_le_one.mpr Fact.out)]
  have hDh'_cont : ContinuousOn Dh' Ω :=
    (continuousOn_const.mul ((hrpow_cd 0 (r - 2)).continuousOn.comp
      (hw_c.mono subset_closure) hw_maps)).smul
      ((innerSL ℝ).continuous.comp_continuousOn (hg_cont.mono subset_closure))
  exact ⟨h1_weak, hh'_weak.bilin_of_memLp
    (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n)))
    (p := s') (p' := s') (q := s) (q' := s) hs'_ne_top hs'_ne_top hs_top hs_top
    hconj hconj hconj hg_weak
    (fun K hK hKΩ ↦ ((hh'_cd.continuousOn.comp (hw_c.mono subset_closure) hw_maps).mono hKΩ
      |>.memLp_restrict_of_subset_isCompact hK hK.measurableSet Subset.rfl s'))
    (fun K hK hKΩ ↦ (hDh'_cont.mono hKΩ).memLp_restrict_of_subset_isCompact hK hK.measurableSet
      Subset.rfl s')
    (fun K hK hKΩ ↦ (hg_cont.mono (hKΩ.trans subset_closure)).memLp_restrict_of_subset_isCompact
      hK hK.measurableSet Subset.rfl s)
    (fun K _ hKΩ ↦
      (Lp.memLp (Wkp.iteratedGradient 1 wW)).mono_measure (Measure.restrict_mono hKΩ le_rfl))⟩

private lemma wkp2_of_lp_weak_chain_sb {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (v₀ : Lp ℝ s (volume.restrict Omega))
    (v₁ : Lp (EuclideanSpace ℝ (Fin n)) s (volume.restrict Omega))
    (v₂ : Lp (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) s
      (volume.restrict Omega))
    (h1 : HasWeakFDerivOn volume Omega v₀ (fun x ↦ innerSL ℝ (v₁ x)))
    (h2 : HasWeakFDerivOn volume Omega v₁ v₂) :
    ∃ gW : Wkp volume Omega s 2,
      Wkp.value 2 gW = v₀ ∧
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 gW) = v₁ ∧
      Wkp.iteratedGradient 1 gW = v₂ ∧
      ‖gW‖ ≤ ‖v₀‖ + ‖v₁‖ + ‖v₂‖ := by
  let gW₁ : Wkp volume Omega s 1 := W1p.mk v₀ v₁ h1
  have hval₁ : Wkp.value 1 gW₁ = v₀ := (Wkp.value_one gW₁).trans (W1p.value_mk v₀ v₁ h1)
  have hgrad₁ : Wkp.iteratedGradient 0 gW₁ = v₁ :=
    (Wkp.iteratedGradient_zero gW₁).trans (W1p.gradient_mk v₀ v₁ h1)
  have hg2 : HasWeakFDerivOn volume Omega (Wkp.iteratedGradient 0 gW₁) v₂ := hgrad₁ ▸ h2
  let gW : Wkp volume Omega s 2 := Wkp.mk 0 gW₁ v₂ hg2
  refine ⟨gW, (Wkp.value_mk 0 gW₁ v₂ hg2).trans hval₁, ?_,
    Wkp.iteratedGradient_mk 0 gW₁ v₂ hg2, ?_⟩
  · rw [Wkp.lowerOrder_mk 0 gW₁ v₂ hg2]; exact hgrad₁
  · have hle1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 gW
    rw [Wkp.lowerOrder_mk 0 gW₁ v₂ hg2, Wkp.iteratedGradient_mk 0 gW₁ v₂ hg2] at hle1
    have hle0 : ‖gW₁‖ ≤ ‖v₀‖ + ‖v₁‖ := by
      have h := W1p.norm_le_norm_value_add_norm_gradient (W1p.mk v₀ v₁ h1)
      rwa [W1p.value_mk, W1p.gradient_mk] at h
    exact hle1.trans (add_le_add_left hle0 ‖v₂‖)

private lemma lp_const_bound_of_ae_sb {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    {F : Type} [NormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin n) → F)
    {K : ℝ} (hK : 0 ≤ K)
    (hf_m : AEStronglyMeasurable f (volume.restrict Ω))
    (hpt : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ K) :
    ∃ v : Lp F s (volume.restrict Ω),
      (v : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] f ∧
      ‖v‖ ≤ K * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal := by
  have hs_pos : 0 < s.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hs_top
  have hmem : MemLp f s (volume.restrict Ω) := MemLp.of_bound hf_m K hpt
  refine ⟨hmem.toLp f, hmem.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  have hle : eLpNorm f s (volume.restrict Ω) ≤
      ENNReal.ofReal K * (volume.restrict Ω) univ ^ (1 / s.toReal) := by
    rw [mul_comm, one_div]; exact eLpNorm_le_of_ae_bound (p := s) hf_m hpt
  have hfin : ENNReal.ofReal K * (volume.restrict Ω) univ ^ (1 / s.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  exact (ENNReal.toReal_mono hfin hle).trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK])

private lemma lp_dom_bound_of_ae_sb {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ≥0∞} {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (f : EuclideanSpace ℝ (Fin n) → F) (g : Lp G s (volume.restrict Ω))
    {c : ℝ} (hc : 0 ≤ c)
    (hf_m : AEStronglyMeasurable f (volume.restrict Ω))
    (hpt : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ c * ‖g x‖) :
    ∃ v : Lp F s (volume.restrict Ω),
      (v : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] f ∧
      ‖v‖ ≤ c * ‖g‖ := by
  have hmem : MemLp f s (volume.restrict Ω) :=
    ((Lp.memLp g).norm.const_mul c).of_le hf_m
      (hpt.mono fun x hx ↦ hx.trans_eq (Real.norm_of_nonneg (by positivity)).symm)
  refine ⟨hmem.toLp f, hmem.coeFn_toLp,
    Lp.norm_le_mul_norm_of_ae_le_mul (f := hmem.toLp f) (g := g) (c := c)
      (by filter_upwards [hmem.coeFn_toLp, hpt] with x h1 h2; rwa [h1])⟩

private lemma exists_lp_rpow_derivatives_of_bounds_sb
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    {c_w M_w C_M : ℝ} (hcw : 0 < c_w) (_hCM_nn : 0 ≤ C_M) (r : ℝ)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c : ContinuousOn w (closure Ω)) (hw_bnd : ∀ x ∈ Ω, c_w ≤ w x ∧ w x ≤ M_w)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_cont : ContinuousOn g (closure Ω))
    (hg_bnd : ∀ x ∈ closure Ω, ‖g x‖ ≤ C_M * ‖wW‖)
    (hg_ae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) : EuclideanSpace ℝ (Fin n) → _)
      =ᵐ[volume.restrict Ω] g) :
    ∃ (v₀ : Lp ℝ s (volume.restrict Ω))
      (v₁ : Lp (EuclideanSpace ℝ (Fin n)) s (volume.restrict Ω))
      (v₂ : Lp (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) s
        (volume.restrict Ω)),
      (v₀ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] (fun x ↦ (w x) ^ r) ∧
      (v₁ : EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω]
        (fun x ↦ (r * (w x) ^ (r - 1)) • g x) ∧
      (v₂ : EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω]
        (fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
            ((r * (r - 1) * (w x) ^ (r - 2)) • innerSL ℝ (g x)) (g x) +
          (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR _
            (r * (w x) ^ (r - 1)) (Wkp.iteratedGradient 1 wW x)) ∧
      ‖v₀‖ ≤ max (c_w ^ r) (M_w ^ r) *
        ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal ∧
      ‖v₁‖ ≤ |r| * max (c_w ^ (r - 1)) (M_w ^ (r - 1)) * ‖wW‖ ∧
      ‖v₂‖ ≤ |r * (r - 1)| * max (c_w ^ (r - 2)) (M_w ^ (r - 2)) * C_M ^ 2 *
          ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal * ‖wW‖ ^ 2 +
        |r| * max (c_w ^ (r - 1)) (M_w ^ (r - 1)) * ‖wW‖ := by
  set B0 : ℝ := max (c_w ^ r) (M_w ^ r)
  set B1 : ℝ := |r| * max (c_w ^ (r - 1)) (M_w ^ (r - 1))
  set B2 : ℝ := |r * (r - 1)| * max (c_w ^ (r - 2)) (M_w ^ (r - 2))
  have hB0_nn : 0 ≤ B0 := le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _)
  have hB1_nn : 0 ≤ B1 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _))
  have hB2_nn : 0 ≤ B2 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _))
  have hpow_bnd :
      ∀ (e : ℝ) {t : ℝ}, c_w ≤ t → t ≤ M_w → t ^ e ≤ max (c_w ^ e) (M_w ^ e) :=
    fun e {t} h1 h2 ↦ by
      by_cases he : 0 ≤ e
      · exact (Real.rpow_le_rpow (hcw.trans_le h1).le h2 he).trans (le_max_right _ _)
      · push Not at he; exact (Real.rpow_le_rpow_of_nonpos hcw h1 he.le).trans (le_max_left _ _)
  have hrpow_cont : ∀ e : ℝ, ContinuousOn (fun t : ℝ ↦ t ^ e) (Ioi 0) :=
    fun e t ht ↦ (Real.continuousAt_rpow_const t e (Or.inl ht.ne')).continuousWithinAt
  have hw_maps : MapsTo w Ω (Ioi 0) := fun x hx ↦ hcw.trans_le (hw_bnd x hx).1
  obtain ⟨v₀, hv₀_ae, hv₀_n⟩ :=
    lp_const_bound_of_ae_sb hs_top (fun x ↦ (w x) ^ r) hB0_nn
      (((hrpow_cont r).comp (hw_c.mono subset_closure) hw_maps).aestronglyMeasurable
        hΩo.measurableSet)
      ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hcw.trans_le (hw_bnd x hx).1).le _)]
        exact hpow_bnd r (hw_bnd x hx).1 (hw_bnd x hx).2)
  obtain ⟨v₁, hv₁_ae, hv₁_n⟩ :=
    lp_dom_bound_of_ae_sb (fun x ↦ (r * (w x) ^ (r - 1)) • g x)
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW)) hB1_nn
      (((continuousOn_const.mul ((hrpow_cont (r - 1)).comp (hw_c.mono subset_closure)
        hw_maps)).smul (hg_cont.mono subset_closure)).aestronglyMeasurable hΩo.measurableSet)
      (by
        filter_upwards [ae_restrict_mem hΩo.measurableSet, hg_ae] with x hx hgx
        rw [← hgx, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (hcw.trans_le (hw_bnd x hx).1).le _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hpow_bnd (r - 1) (hw_bnd x hx).1 (hw_bnd x hx).2) (abs_nonneg r)) (norm_nonneg _))
  have hv₁_n' : ‖v₁‖ ≤ B1 * ‖wW‖ := hv₁_n.trans (mul_le_mul_of_nonneg_left
    ((Wkp.norm_iteratedGradient_le 0 (Wkp.lowerOrder 1 wW)).trans (Wkp.norm_lowerOrder_le 1 wW))
    hB1_nn)
  let Dh' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun x ↦ (r * (r - 1) * (w x) ^ (r - 2)) • innerSL ℝ (g x)
  have hDh'_cont : ContinuousOn Dh' Ω :=
    (continuousOn_const.mul ((hrpow_cont (r - 2)).comp (hw_c.mono subset_closure) hw_maps)).smul
      ((innerSL ℝ).continuous.comp_continuousOn (hg_cont.mono subset_closure))
  let T1 :=
    fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
      (Dh' x) (g x)
  let T2 :=
    fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR _
      (r * (w x) ^ (r - 1)) (Wkp.iteratedGradient 1 wW x)
  obtain ⟨vT1, hvT1_ae, hvT1_n⟩ := lp_const_bound_of_ae_sb hs_top T1
    (K := B2 * C_M ^ 2 * ‖wW‖ ^ 2) (by positivity)
    ((((ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL
      (EuclideanSpace ℝ (Fin n))).continuous₂.comp_continuousOn
      (hDh'_cont.prodMk (hg_cont.mono subset_closure))).aestronglyMeasurable hΩo.measurableSet)
    ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖(r * (r - 1) * (w x) ^ (r - 2) * ⟪g x, v⟫_ℝ) • g x‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (hcw.trans_le (hw_bnd x hx).1).le _)]
      have hgx_sq : ‖g x‖ ^ 2 ≤ C_M ^ 2 * ‖wW‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (hg_bnd x (subset_closure hx)) 2).trans_eq (by ring)
      have hcoeff : |r * (r - 1)| * (w x) ^ (r - 2) ≤ B2 :=
        mul_le_mul_of_nonneg_left (hpow_bnd (r - 2) (hw_bnd x hx).1 (hw_bnd x hx).2) (abs_nonneg _)
      calc |r * (r - 1)| * (w x) ^ (r - 2) * |⟪g x, v⟫_ℝ| * ‖g x‖
          ≤ B2 * (‖g x‖ * ‖v‖) * ‖g x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hcoeff (abs_real_inner_le_norm _ _) (abs_nonneg _) hB2_nn) (norm_nonneg _)
        _ = B2 * ‖g x‖ ^ 2 * ‖v‖ := by ring
        _ ≤ B2 * (C_M ^ 2 * ‖wW‖ ^ 2) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgx_sq hB2_nn) (norm_nonneg _)
        _ = _ := by ring)
  obtain ⟨vT2, hvT2_ae, hvT2_n⟩ := lp_dom_bound_of_ae_sb T2 (Wkp.iteratedGradient 1 wW) hB1_nn
    ((((ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR
      (EuclideanSpace ℝ (Fin n))).continuous₂.comp_aestronglyMeasurable₂
      ((continuousOn_const.mul ((hrpow_cont (r - 1)).comp (hw_c.mono subset_closure)
        hw_maps)).aestronglyMeasurable hΩo.measurableSet)
      (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 wW))))
    ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖(r * (w x) ^ (r - 1)) • (Wkp.iteratedGradient 1 wW x v)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (hcw.trans_le (hw_bnd x hx).1).le _)]
      calc |r| * (w x) ^ (r - 1) * ‖Wkp.iteratedGradient 1 wW x v‖
          ≤ B1 * (‖Wkp.iteratedGradient 1 wW x‖ * ‖v‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (hpow_bnd (r - 1) (hw_bnd x hx).1 (hw_bnd x hx).2) (abs_nonneg _))
              ((Wkp.iteratedGradient 1 wW x).le_opNorm v) (norm_nonneg _) hB1_nn
        _ = B1 * ‖Wkp.iteratedGradient 1 wW x‖ * ‖v‖ := by ring)
  have hvT2_n' : ‖vT2‖ ≤ B1 * ‖wW‖ :=
    hvT2_n.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 wW) hB1_nn)
  refine ⟨v₀, v₁, vT1 + vT2, hv₀_ae, hv₁_ae, ?_, hv₀_n, hv₁_n', ?_⟩
  · filter_upwards [Lp.coeFn_add vT1 vT2, hvT1_ae, hvT2_ae] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  · linarith [norm_add_le vT1 vT2]

/-- **Supercritical `W^{2,s}` (`s > n`) chain rule for real power maps `w ↦ w ^ r`. (under standard
  Lean axioms)** -/
theorem exists_wkp_rpow_of_bounds_sb
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {c_w M_w : ℝ} (hcw : 0 < c_w) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) {w : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn w (closure Ω) →
        (∀ x ∈ Ω, c_w ≤ w x ∧ w x ≤ M_w) →
        (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w →
        ∃ gW : Wkp volume ⟨Ω, hΩo⟩ s 2,
          (Wkp.value 2 gW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
            (fun x ↦ (w x) ^ r) ∧
          ‖gW‖ ≤ C * (1 + ‖wW‖ + ‖wW‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  obtain ⟨C_M, G_map, hCM_nn, -, hex_grad⟩ :=
    exists_wkp2_gradMorrey_sb hn hΩo hΩb hΩc hs hs_top
  set V_s : ℝ := ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal
  have hs_gt1 : 1 < s := lt_of_le_of_lt (by exact_mod_cast hn) hs
  have hVs_nn : 0 ≤ V_s := ENNReal.toReal_nonneg
  set B0 : ℝ := max (c_w ^ r) (M_w ^ r)
  set B1 : ℝ := |r| * max (c_w ^ (r - 1)) (M_w ^ (r - 1))
  set B2 : ℝ := |r * (r - 1)| * max (c_w ^ (r - 2)) (M_w ^ (r - 2))
  have hB0_nn : 0 ≤ B0 := le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _)
  have hB1_nn : 0 ≤ B1 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _))
  have hB2_nn : 0 ≤ B2 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _))
  set C : ℝ := 1 + B0 * V_s + B1 + B1 + B2 * C_M ^ 2 * V_s
  refine ⟨C, by positivity, fun wW {w} hw_c hw_bnd hwW_val ↦ ?_⟩
  obtain ⟨hg_cont, hg_bnd, hg_ae⟩ := hex_grad wW
  obtain ⟨h1_weak, hB_weak⟩ :=
    hasWeakFDerivOn_rpow_chain_of_bounds_sb hΩo hs_gt1 hs_top hcw r wW
      hw_c (fun x hx ↦ (hw_bnd x hx).1) hwW_val hg_cont hg_ae
  obtain ⟨v₀, v₁, v₂, hv₀_ae, hv₁_ae, hv₂_ae, hv₀_n, hv₁_n, hv₂_n⟩ :=
    exists_lp_rpow_derivatives_of_bounds_sb hΩo hs_top hcw hCM_nn r wW hw_c hw_bnd
      hg_cont hg_bnd hg_ae
  obtain ⟨gW, hgW_val, -, -, hgW_le⟩ :=
    wkp2_of_lp_weak_chain_sb (Omega := ⟨Ω, hΩo⟩) v₀ v₁ v₂
      ((h1_weak.congr_ae hv₀_ae.symm).congr_ae_deriv
        (by filter_upwards [hv₁_ae] with x hx; rw [hx]))
      ((hB_weak.congr_ae hv₁_ae.symm).congr_ae_deriv hv₂_ae.symm)
  refine ⟨gW, hgW_val ▸ hv₀_ae, ?_⟩
  have hnn_w : 0 ≤ ‖wW‖ := norm_nonneg wW
  have hnn_w2 : 0 ≤ ‖wW‖ ^ 2 := sq_nonneg ‖wW‖
  have hC1 : B0 * V_s ≤ C := by
    dsimp only [C]; linarith [show 0 ≤ B2 * C_M ^ 2 * V_s by positivity]
  have hC2 : B1 + B1 ≤ C := by
    dsimp only [C]
    linarith [show 0 ≤ B0 * V_s by positivity, show 0 ≤ B2 * C_M ^ 2 * V_s by positivity]
  have hC3 : B2 * C_M ^ 2 * V_s ≤ C := by
    dsimp only [C]; linarith [show 0 ≤ B0 * V_s by positivity]
  calc ‖gW‖
      ≤ B0 * V_s + (B1 + B1) * ‖wW‖ + (B2 * C_M ^ 2 * V_s) * ‖wW‖ ^ 2 := by linarith
    _ ≤ C * 1 + C * ‖wW‖ + C * ‖wW‖ ^ 2 := by nlinarith
    _ = C * (1 + ‖wW‖ + ‖wW‖ ^ 2) := by ring

private lemma abs_rpow_neg2_sub_le_sb {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |a ^ (-2 : ℝ) - b ^ (-2 : ℝ)| ≤ 2 * m⁻¹ ^ 3 * |a - b| := by
  have ha0 : 0 < a := hm.trans_le ha
  have hb0 : 0 < b := hm.trans_le hb
  rw [rpow_neg_two_sb ha0, rpow_neg_two_sb hb0,
    inv_sub_inv (pow_pos ha0 2).ne' (pow_pos hb0 2).ne',
    show b ^ 2 - a ^ 2 = (b + a) * (b - a) by ring, abs_div, abs_mul,
    abs_of_pos (add_pos hb0 ha0), abs_of_pos (mul_pos (pow_pos ha0 2) (pow_pos hb0 2)),
    abs_sub_comm, mul_comm (a ^ 2) (b ^ 2)]
  have ha_inv : a⁻¹ ≤ m⁻¹ := inv_anti₀ hm ha
  have hb_inv : b⁻¹ ≤ m⁻¹ := inv_anti₀ hm hb
  have hba : (b + a) / (b ^ 2 * a ^ 2) ≤ 2 * m⁻¹ ^ 3 := by
    have h1 : b / (b ^ 2 * a ^ 2) = b⁻¹ * a⁻¹ ^ 2 := by field_simp
    have h2 : a / (b ^ 2 * a ^ 2) = a⁻¹ * b⁻¹ ^ 2 := by field_simp
    rw [add_div, h1, h2]
    have p1 : b⁻¹ * a⁻¹ ^ 2 ≤ m⁻¹ ^ 3 :=
      (mul_le_mul hb_inv (pow_le_pow_left₀ (by positivity) ha_inv 2)
        (by positivity) (by positivity)).trans_eq (by ring)
    have p2 : a⁻¹ * b⁻¹ ^ 2 ≤ m⁻¹ ^ 3 :=
      (mul_le_mul ha_inv (pow_le_pow_left₀ (by positivity) hb_inv 2)
        (by positivity) (by positivity)).trans_eq (by ring)
    linarith
  calc (b + a) * |a - b| / (b ^ 2 * a ^ 2)
      = ((b + a) / (b ^ 2 * a ^ 2)) * |a - b| := by ring
    _ ≤ 2 * m⁻¹ ^ 3 * |a - b| := mul_le_mul_of_nonneg_right hba (abs_nonneg _)

private lemma abs_rpow_neg3_sub_le_sb {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |a ^ (-3 : ℝ) - b ^ (-3 : ℝ)| ≤ 3 * m⁻¹ ^ 4 * |a - b| := by
  have ha0 : 0 < a := hm.trans_le ha
  have hb0 : 0 < b := hm.trans_le hb
  rw [rpow_neg_three_sb ha0, rpow_neg_three_sb hb0,
    inv_sub_inv (pow_pos ha0 3).ne' (pow_pos hb0 3).ne',
    show b ^ 3 - a ^ 3 = (b ^ 2 + b * a + a ^ 2) * (b - a) by ring, abs_div, abs_mul,
    abs_of_pos (by positivity : 0 < b ^ 2 + b * a + a ^ 2),
    abs_of_pos (by positivity : 0 < a ^ 3 * b ^ 3), abs_sub_comm,
    mul_comm (a ^ 3) (b ^ 3)]
  have hb_inv : b⁻¹ ≤ m⁻¹ := inv_anti₀ hm hb
  have ha_inv : a⁻¹ ≤ m⁻¹ := inv_anti₀ hm ha
  have hsum : (b ^ 2 + b * a + a ^ 2) / (b ^ 3 * a ^ 3) ≤ 3 * m⁻¹ ^ 4 := by
    have h1 : b ^ 2 / (b ^ 3 * a ^ 3) = b⁻¹ * a⁻¹ ^ 3 := by field_simp
    have h2 : (b * a) / (b ^ 3 * a ^ 3) = b⁻¹ ^ 2 * a⁻¹ ^ 2 := by field_simp
    have h3 : a ^ 2 / (b ^ 3 * a ^ 3) = b⁻¹ ^ 3 * a⁻¹ := by field_simp
    rw [add_div, add_div, h1, h2, h3]
    have p1 : b⁻¹ * a⁻¹ ^ 3 ≤ m⁻¹ ^ 4 :=
      (mul_le_mul hb_inv (pow_le_pow_left₀ (by positivity) ha_inv 3)
        (by positivity) (by positivity)).trans_eq (by ring)
    have p2 : b⁻¹ ^ 2 * a⁻¹ ^ 2 ≤ m⁻¹ ^ 4 :=
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hb_inv 2)
        (pow_le_pow_left₀ (by positivity) ha_inv 2)
        (by positivity) (by positivity)).trans_eq (by ring)
    have p3 : b⁻¹ ^ 3 * a⁻¹ ≤ m⁻¹ ^ 4 :=
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hb_inv 3) ha_inv
        (by positivity) (by positivity)).trans_eq (by ring)
    linarith
  calc (b ^ 2 + b * a + a ^ 2) * |a - b| / (b ^ 3 * a ^ 3)
      = ((b ^ 2 + b * a + a ^ 2) / (b ^ 3 * a ^ 3)) * |a - b| := by ring
    _ ≤ 3 * m⁻¹ ^ 4 * |a - b| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

private lemma aesm_precompL_sb {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ Ω)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : ContinuousOn v Ω) :
    AEStronglyMeasurable
      (fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
        (φ x • innerSL ℝ (v x)) (v x))
      (volume.restrict Ω) := by
  have h1 : ContinuousOn
      (fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
        (φ x • innerSL ℝ (v x))) Ω :=
    ((ContinuousLinearMap.lsmul ℝ ℝ
      (E := EuclideanSpace ℝ (Fin n))).precompL _).continuous.comp_continuousOn
      (hφ.smul ((innerSL ℝ).continuous.comp_continuousOn hv))
  exact (h1.clm_apply hv).aestronglyMeasurable hΩo.measurableSet

private lemma aesm_precompR_sb {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ≥0∞}
    (hΩo : IsOpen Ω) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ Ω)
    (H : Lp (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) s
      (volume.restrict Ω)) :
    AEStronglyMeasurable
      (fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR _
        (φ x) (H x))
      (volume.restrict Ω) :=
  ((ContinuousLinearMap.lsmul ℝ ℝ
    (E := EuclideanSpace ℝ (Fin n))).precompR (EuclideanSpace ℝ (Fin n))
    ).continuous₂.comp_aestronglyMeasurable₂
    (hφ.aestronglyMeasurable hΩo.measurableSet) (Lp.aestronglyMeasurable H)

private lemma smooth_approx_inv_hess_err_sb
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {c_w C_M N_T B_w : ℝ} (hcw : 0 < c_w) (hCM_nn : 0 ≤ C_M)
    (hNT_nn : 0 ≤ N_T) (hBw_nn : 0 ≤ B_w)
    (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hw_cont : ContinuousOn w (closure Ω))
    (hw_low : ∀ x ∈ closure Ω, c_w / 2 ≤ w x)
    (Dw_cont : ContinuousOn Dw (closure Ω))
    (wk : EuclideanSpace ℝ (Fin n) → ℝ) (hwk_cd : ContDiff ℝ ∞ wk)
    (hwk_low : ∀ x ∈ closure Ω, c_w / 2 ≤ wk x)
    (wW gW wWk gWk : Wkp volume ⟨Ω, hΩo⟩ s 2)
    (Dw_bnd : ∀ x ∈ Ω, ‖Dw x‖ ≤ C_M * ‖wW‖)
    (hwk_grad_bnd : ∀ x ∈ Ω, ‖∇ wk x‖ ≤ B_w)
    (hw_err : ∀ x ∈ Ω, |wk x - w x| ≤ N_T * ‖wWk - wW‖)
    (hgrad_err : ∀ x ∈ Ω, ‖∇ wk x - Dw x‖ ≤ C_M * ‖wWk - wW‖)
    (hg1_ae : (Wkp.iteratedGradient 1 gW : EuclideanSpace ℝ (Fin n) → _)
      =ᵐ[volume.restrict Ω]
      fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
          ((-1 * (-1 - 1) * (w x) ^ (-3 : ℝ)) • innerSL ℝ (Dw x)) (Dw x) +
        (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR _
          (-1 * (w x) ^ (-2 : ℝ)) (Wkp.iteratedGradient 1 wW x))
    (hgWk_g1 : (Wkp.iteratedGradient 1 gWk : EuclideanSpace ℝ (Fin n) → _)
      =ᵐ[volume.restrict Ω]
      fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
          ((-1 * (-1 - 1) * (wk x) ^ (-3 : ℝ)) • innerSL ℝ (∇ wk x)) (∇ wk x) +
        (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR _
          (-1 * (wk x) ^ (-2 : ℝ)) (Wkp.iteratedGradient 1 wWk x)) :
    ‖Wkp.iteratedGradient 1 (gWk - gW)‖ ≤
      ((6 * (2 / c_w) ^ 4 * B_w ^ 2 * N_T + 4 * (2 / c_w) ^ 3 * B_w * C_M +
          4 * (2 / c_w) ^ 3 * (C_M * ‖wW‖) * C_M) *
          ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal +
        (2 / c_w) ^ 2 + 2 * (2 / c_w) ^ 3 * N_T * ‖wW‖) * ‖wWk - wW‖ := by
  have hcw2 : 0 < c_w / 2 := by positivity
  have hcw2_inv : (c_w / 2)⁻¹ = 2 / c_w := by field_simp
  set V_s : ℝ := ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal
  set M_Dw : ℝ := C_M * ‖wW‖
  let Lbil := ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))
  let A1 : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ Lbil.precompL _ ((2 * (wk x) ^ (-3 : ℝ)) • innerSL ℝ (∇ wk x)) (∇ wk x) -
      Lbil.precompL _ ((2 * (w x) ^ (-3 : ℝ)) • innerSL ℝ (Dw x)) (Dw x)
  let A2 : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ Lbil.precompR _ (-1 * (wk x) ^ (-2 : ℝ)) (Wkp.iteratedGradient 1 (wWk - wW) x)
  let A3 : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ Lbil.precompR _ (-(wk x) ^ (-2 : ℝ) - -(w x) ^ (-2 : ℝ))
      (Wkp.iteratedGradient 1 wW x)
  have hl : Wkp.iteratedGradient 1 (gWk - gW) =
      Wkp.iteratedGradient 1 gWk - Wkp.iteratedGradient 1 gW := by
    rw [← Wkp.iteratedGradientL_apply, map_sub, Wkp.iteratedGradientL_apply,
      Wkp.iteratedGradientL_apply]
  have hwl : Wkp.iteratedGradient 1 (wWk - wW) =
      Wkp.iteratedGradient 1 wWk - Wkp.iteratedGradient 1 wW := by
    rw [← Wkp.iteratedGradientL_apply, map_sub, Wkp.iteratedGradientL_apply,
      Wkp.iteratedGradientL_apply]
  have hae : (Wkp.iteratedGradient 1 (gWk - gW) : EuclideanSpace ℝ (Fin n) → _)
      =ᵐ[volume.restrict Ω] fun x ↦ A1 x + A2 x + A3 x := by
    rw [hl]
    filter_upwards [Lp.coeFn_sub (Wkp.iteratedGradient 1 gWk) (Wkp.iteratedGradient 1 gW),
      hgWk_g1, hg1_ae,
      Lp.coeFn_sub (Wkp.iteratedGradient 1 wWk) (Wkp.iteratedGradient 1 wW)] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3]
    have hcoeff : (-1 : ℝ) * (-1 - 1) = 2 := by ring
    have hr1 : (-1 : ℝ) * (wk x) ^ (-2 : ℝ) = -(wk x) ^ (-2 : ℝ) := neg_one_mul _
    have hr2 : (-1 : ℝ) * (w x) ^ (-2 : ℝ) = -(w x) ^ (-2 : ℝ) := neg_one_mul _
    have hwdiff : Wkp.iteratedGradient 1 (wWk - wW) x =
        Wkp.iteratedGradient 1 wWk x - Wkp.iteratedGradient 1 wW x := by
      rw [hwl, h4, Pi.sub_apply]
    dsimp only [A1, A2, A3, Lbil]
    rw [hcoeff, hr1, hr2, hwdiff]
    simp only [map_sub, sub_apply]
    abel
  have hrpow_cont : ∀ e : ℝ, ContinuousOn (fun t : ℝ ↦ t ^ e) (Ioi 0) :=
    fun e t ht ↦ (Real.continuousAt_rpow_const t e (Or.inl ht.ne')).continuousWithinAt
  have hwk_maps : MapsTo wk Ω (Ioi 0) :=
    fun x hx ↦ hcw2.trans_le (hwk_low x (subset_closure hx))
  have hw_maps : MapsTo w Ω (Ioi 0) :=
    fun x hx ↦ hcw2.trans_le (hw_low x (subset_closure hx))
  have hwk_n3 : ContinuousOn (fun x ↦ 2 * (wk x) ^ (-3 : ℝ)) Ω :=
    continuousOn_const.mul ((hrpow_cont (-3)).comp hwk_cd.continuous.continuousOn hwk_maps)
  have hw_n3 : ContinuousOn (fun x ↦ 2 * (w x) ^ (-3 : ℝ)) Ω :=
    continuousOn_const.mul ((hrpow_cont (-3)).comp (hw_cont.mono subset_closure) hw_maps)
  have hwk_n2 : ContinuousOn (fun x ↦ -1 * (wk x) ^ (-2 : ℝ)) Ω :=
    continuousOn_const.mul ((hrpow_cont (-2)).comp hwk_cd.continuous.continuousOn hwk_maps)
  have hw_n2 : ContinuousOn (fun x ↦ -(wk x) ^ (-2 : ℝ) - -(w x) ^ (-2 : ℝ)) Ω :=
    ((hrpow_cont (-2)).comp hwk_cd.continuous.continuousOn hwk_maps).neg.sub
      ((hrpow_cont (-2)).comp (hw_cont.mono subset_closure) hw_maps).neg
  have hgwk_cont : ContinuousOn (∇ wk) Ω :=
    (hwk_cd.gradient_right (m := 0) (by norm_num)).continuous.continuousOn
  have hA1_meas : AEStronglyMeasurable A1 (volume.restrict Ω) :=
    (aesm_precompL_sb hΩo hwk_n3 hgwk_cont).sub
      (aesm_precompL_sb hΩo hw_n3 (Dw_cont.mono subset_closure))
  have hA2_meas : AEStronglyMeasurable A2 (volume.restrict Ω) :=
    aesm_precompR_sb hΩo hwk_n2 (Wkp.iteratedGradient 1 (wWk - wW))
  have hA3_meas : AEStronglyMeasurable A3 (volume.restrict Ω) :=
    aesm_precompR_sb hΩo hw_n2 (Wkp.iteratedGradient 1 wW)
  obtain ⟨vA1, hvA1_ae, hvA1_n⟩ := lp_const_bound_of_ae_sb hs_top A1
    (K := (6 * (2 / c_w) ^ 4 * B_w ^ 2 * N_T + 4 * (2 / c_w) ^ 3 * B_w * C_M +
      4 * (2 / c_w) ^ 3 * M_Dw * C_M) * ‖wWk - wW‖) (by positivity) hA1_meas
    ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hgk_n : ‖∇ wk x‖ ≤ B_w := hwk_grad_bnd x hx
      have hDw_n : ‖Dw x‖ ≤ M_Dw := Dw_bnd x hx
      have hdiff : A1 x v =
          (2 * ((wk x) ^ (-3 : ℝ) - (w x) ^ (-3 : ℝ)) * ⟪∇ wk x, v⟫_ℝ) • ∇ wk x +
          (2 * (w x) ^ (-3 : ℝ) * ⟪∇ wk x - Dw x, v⟫_ℝ) • ∇ wk x +
          (2 * (w x) ^ (-3 : ℝ) * ⟪Dw x, v⟫_ℝ) • (∇ wk x - Dw x) := by
        simp only [A1, Lbil, sub_apply, ContinuousLinearMap.precompL_apply,
          ContinuousLinearMap.lsmul_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
          inner_sub_left, smul_sub]
        module
      rw [hdiff]
      have hp3 :
          |(wk x) ^ (-3 : ℝ) - (w x) ^ (-3 : ℝ)| ≤ 3 * (2 / c_w) ^ 4 * |wk x - w x| := by
        simpa only [hcw2_inv] using abs_rpow_neg3_sub_le_sb hcw2
          (hwk_low x (subset_closure hx)) (hw_low x (subset_closure hx))
      have hw3_b : |(w x) ^ (-3 : ℝ)| ≤ (2 / c_w) ^ 3 := by
        have hwx_pos : 0 < w x := hcw2.trans_le (hw_low x (subset_closure hx))
        have hw_inv : (w x)⁻¹ ≤ 2 / c_w := by
          simpa [inv_div] using inv_anti₀ hcw2 (hw_low x (subset_closure hx))
        rw [abs_of_nonneg (Real.rpow_nonneg hwx_pos.le _), rpow_neg_three_sb hwx_pos, ← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.2 hwx_pos.le) hw_inv 3
      have t1 :
          ‖(2 * ((wk x) ^ (-3 : ℝ) - (w x) ^ (-3 : ℝ)) * ⟪∇ wk x, v⟫_ℝ) •
              ∇ wk x‖ ≤
            6 * (2 / c_w) ^ 4 * B_w ^ 2 * N_T * ‖wWk - wW‖ * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
        calc 2 * |(wk x) ^ (-3 : ℝ) - (w x) ^ (-3 : ℝ)| *
              |⟪∇ wk x, v⟫_ℝ| * ‖∇ wk x‖
            ≤ 2 * (3 * (2 / c_w) ^ 4 * (N_T * ‖wWk - wW‖)) * (B_w * ‖v‖) * B_w :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hp3.trans
                (mul_le_mul_of_nonneg_left (hw_err x hx) (by positivity))) zero_le_two)
                ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgk_n
                  (norm_nonneg _))) (abs_nonneg _) (by positivity))
                hgk_n (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have t2 : ‖(2 * (w x) ^ (-3 : ℝ) * ⟪∇ wk x - Dw x, v⟫_ℝ) • ∇ wk x‖ ≤
          2 * (2 / c_w) ^ 3 * B_w * C_M * ‖wWk - wW‖ * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
        calc 2 * |(w x) ^ (-3 : ℝ)| * |⟪∇ wk x - Dw x, v⟫_ℝ| * ‖∇ wk x‖
            ≤ 2 * (2 / c_w) ^ 3 * (C_M * ‖wWk - wW‖ * ‖v‖) * B_w :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hw3_b zero_le_two)
                ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
                  (hgrad_err x hx) (norm_nonneg _))) (abs_nonneg _) (by positivity))
                hgk_n (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have t3 : ‖(2 * (w x) ^ (-3 : ℝ) * ⟪Dw x, v⟫_ℝ) • (∇ wk x - Dw x)‖ ≤
          2 * (2 / c_w) ^ 3 * M_Dw * C_M * ‖wWk - wW‖ * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
        calc 2 * |(w x) ^ (-3 : ℝ)| * |⟪Dw x, v⟫_ℝ| * ‖∇ wk x - Dw x‖
            ≤ 2 * (2 / c_w) ^ 3 * (M_Dw * ‖v‖) * (C_M * ‖wWk - wW‖) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hw3_b zero_le_two)
                ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hDw_n
                  (norm_nonneg _))) (abs_nonneg _) (by positivity))
                (hgrad_err x hx) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      calc ‖(2 * ((wk x) ^ (-3 : ℝ) - (w x) ^ (-3 : ℝ)) *
              ⟪∇ wk x, v⟫_ℝ) • ∇ wk x +
            (2 * (w x) ^ (-3 : ℝ) * ⟪∇ wk x - Dw x, v⟫_ℝ) • ∇ wk x +
            (2 * (w x) ^ (-3 : ℝ) * ⟪Dw x, v⟫_ℝ) • (∇ wk x - Dw x)‖
          ≤ ‖(2 * ((wk x) ^ (-3 : ℝ) - (w x) ^ (-3 : ℝ)) *
                ⟪∇ wk x, v⟫_ℝ) • ∇ wk x‖ +
            ‖(2 * (w x) ^ (-3 : ℝ) * ⟪∇ wk x - Dw x, v⟫_ℝ) • ∇ wk x‖ +
            ‖(2 * (w x) ^ (-3 : ℝ) * ⟪Dw x, v⟫_ℝ) • (∇ wk x - Dw x)‖ :=
              (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ _ := by
            have hnn2 : 0 ≤ (2 / c_w) ^ 3 * B_w * C_M * ‖wWk - wW‖ * ‖v‖ := by positivity
            have hnn3 : 0 ≤ (2 / c_w) ^ 3 * M_Dw * C_M * ‖wWk - wW‖ * ‖v‖ := by positivity
            linarith [t1, t2, t3, hnn2, hnn3])
  obtain ⟨vA2, hvA2_ae, hvA2_n⟩ := lp_dom_bound_of_ae_sb A2
    (Wkp.iteratedGradient 1 (wWk - wW)) (by positivity : 0 ≤ (2 / c_w) ^ 2) hA2_meas
    ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖(-1 * (wk x) ^ (-2 : ℝ)) • (Wkp.iteratedGradient 1 (wWk - wW) x v)‖ ≤ _
      have hpos : 0 < wk x := hcw2.trans_le (hwk_low x (subset_closure hx))
      have hwk_inv : (wk x)⁻¹ ≤ 2 / c_w := by
        simpa [inv_div] using inv_anti₀ hcw2 (hwk_low x (subset_closure hx))
      rw [norm_smul, Real.norm_eq_abs, neg_one_mul, abs_neg,
        abs_of_nonneg (Real.rpow_nonneg hpos.le _), rpow_neg_two_sb hpos, ← inv_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 hpos.le) hwk_inv 2)
        ((Wkp.iteratedGradient 1 (wWk - wW) x).le_opNorm v) (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
  obtain ⟨vA3, hvA3_ae, hvA3_n⟩ := lp_dom_bound_of_ae_sb A3 (Wkp.iteratedGradient 1 wW)
    (by positivity : 0 ≤ 2 * (2 / c_w) ^ 3 * N_T * ‖wWk - wW‖) hA3_meas
    ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖(-(wk x) ^ (-2 : ℝ) - -(w x) ^ (-2 : ℝ)) •
        (Wkp.iteratedGradient 1 wW x v)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs,
        show -(wk x) ^ (-2 : ℝ) - -(w x) ^ (-2 : ℝ) =
          -((wk x) ^ (-2 : ℝ) - (w x) ^ (-2 : ℝ)) by ring, abs_neg]
      have hp2 :
          |(wk x) ^ (-2 : ℝ) - (w x) ^ (-2 : ℝ)| ≤ 2 * (2 / c_w) ^ 3 * |wk x - w x| := by
        simpa only [hcw2_inv] using abs_rpow_neg2_sub_le_sb hcw2
          (hwk_low x (subset_closure hx)) (hw_low x (subset_closure hx))
      exact (mul_le_mul (hp2.trans (mul_le_mul_of_nonneg_left (hw_err x hx) (by positivity)))
        ((Wkp.iteratedGradient 1 wW x).le_opNorm v) (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
  have hvA2_n' : ‖vA2‖ ≤ (2 / c_w) ^ 2 * ‖wWk - wW‖ :=
    hvA2_n.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 (wWk - wW))
      (by positivity))
  have hvA3_n' : ‖vA3‖ ≤ 2 * (2 / c_w) ^ 3 * N_T * ‖wW‖ * ‖wWk - wW‖ :=
    (hvA3_n.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 wW)
      (by positivity))).trans_eq (by ring)
  have heq : Wkp.iteratedGradient 1 (gWk - gW) = vA1 + vA2 + vA3 := by
    apply Lp.ext
    filter_upwards [hae, hvA1_ae, hvA2_ae, hvA3_ae, Lp.coeFn_add (vA1 + vA2) vA3,
      Lp.coeFn_add vA1 vA2] with x h0 h1 h2 h3 h4 h5
    rw [h4, Pi.add_apply, h5, Pi.add_apply, h0, h1, h2, h3]
  rw [heq]
  calc ‖vA1 + vA2 + vA3‖ ≤ ‖vA1‖ + ‖vA2‖ + ‖vA3‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ _ := by linarith

private lemma smooth_approx_inv_tendsto_sb
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {c_w C_w C_M N_T B_w : ℝ} (hcw : 0 < c_w) (_hcC : c_w ≤ C_w) (hCM_nn : 0 ≤ C_M)
    (hNT_nn : 0 ≤ N_T) (hBw_nn : 0 ≤ B_w)
    (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hw_cont : ContinuousOn w (closure Ω))
    (hw_bnd : ∀ x ∈ closure Ω, c_w ≤ w x ∧ w x ≤ C_w)
    (Dw_cont : ContinuousOn Dw (closure Ω))
    (w_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hw_cd : ∀ k, ContDiff ℝ ∞ (w_k k))
    (hwk_bnd : ∀ k, ∀ x ∈ closure Ω, c_w / 2 ≤ w_k k x ∧ w_k k x ≤ 2 * C_w)
    (hgk_bnd : ∀ k, ∀ x ∈ closure Ω,
      1 / (2 * C_w) ≤ (w_k k x)⁻¹ ∧ (w_k k x)⁻¹ ≤ 2 / c_w)
    (wW gW : Wkp volume ⟨Ω, hΩo⟩ s 2) (wW_k gW_k : ℕ → Wkp volume ⟨Ω, hΩo⟩ s 2)
    (Dw_bnd : ∀ x ∈ closure Ω, ‖Dw x‖ ≤ C_M * ‖wW‖)
    (hgk_grad_bnd : ∀ k, ∀ x ∈ Ω, ‖∇ (w_k k) x‖ ≤ B_w)
    (hwW_tend : Tendsto (fun k ↦ ‖wW_k k - wW‖) atTop (𝓝 0))
    (hw_unif : ∀ k, ∀ x ∈ closure Ω, |w_k k x - w x| ≤ N_T * ‖wW_k k - wW‖)
    (hgrad_unif :
      ∀ k, ∀ x ∈ closure Ω, ‖∇ (w_k k) x - Dw x‖ ≤ C_M * ‖wW_k k - wW‖)
    (hgW_v_ae : (Wkp.value 2 gW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ (w x)⁻¹)
    (hg0_ae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 gW) : EuclideanSpace ℝ (Fin n) → _)
      =ᵐ[volume.restrict Ω] fun x ↦ (-1 * (w x) ^ (-2 : ℝ)) • Dw x)
    (hg1_ae : (Wkp.iteratedGradient 1 gW : EuclideanSpace ℝ (Fin n) → _)
      =ᵐ[volume.restrict Ω]
      fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
          ((-1 * (-1 - 1) * (w x) ^ (-3 : ℝ)) • innerSL ℝ (Dw x)) (Dw x) +
        (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR _
          (-1 * (w x) ^ (-2 : ℝ)) (Wkp.iteratedGradient 1 wW x))
    (hgW_k_val : ∀ k, (Wkp.value 2 (gW_k k) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Ω] fun x ↦ (w_k k x)⁻¹)
    (hgW_k_g0 : ∀ k, (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (gW_k k)) :
      EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω]
      fun x ↦ (-1 * (w_k k x) ^ (-2 : ℝ)) • ∇ (w_k k) x)
    (hgW_k_g1 : ∀ k, (Wkp.iteratedGradient 1 (gW_k k) : EuclideanSpace ℝ (Fin n) → _)
      =ᵐ[volume.restrict Ω]
      fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
          ((-1 * (-1 - 1) * (w_k k x) ^ (-3 : ℝ)) •
            innerSL ℝ (∇ (w_k k) x)) (∇ (w_k k) x) +
        (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR _
          (-1 * (w_k k x) ^ (-2 : ℝ)) (Wkp.iteratedGradient 1 (wW_k k) x)) :
    Tendsto (fun k ↦ ‖gW_k k - gW‖) atTop (𝓝 0) := by
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  have hcw2 : 0 < c_w / 2 := by positivity
  have hcw2_inv : (c_w / 2)⁻¹ = 2 / c_w := by field_simp
  set V_s : ℝ := ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal
  have hVs_nn : 0 ≤ V_s := ENNReal.toReal_nonneg
  have hnorm_sum : ∀ u : Wkp volume Omega s 2,
      ‖u‖ ≤ ‖Wkp.value 2 u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
        ‖Wkp.iteratedGradient 1 u‖ := fun u ↦ by
    have h1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u
    have h0 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 (Wkp.lowerOrder 1 u)
    rw [Wkp.lowerOrder_zero, Wkp.value_lowerOrder_one] at h0
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hc_lo : c_w / 2 ≤ c_w := by linarith
  have hinv_diff : ∀ {a b : ℝ}, c_w / 2 ≤ a → c_w / 2 ≤ b →
      |a⁻¹ - b⁻¹| ≤ (2 / c_w) ^ 2 * |a - b| := fun {a b} ha hb ↦ by
    have ha0 : 0 < a := hcw2.trans_le ha
    have hb0 : 0 < b := hcw2.trans_le hb
    rw [inv_sub_inv ha0.ne' hb0.ne', abs_div, abs_mul, abs_of_pos hb0, abs_of_pos ha0,
      abs_sub_comm]
    have hprod : c_w / 2 * (c_w / 2) ≤ a * b := mul_le_mul ha hb hcw2.le ha0.le
    rw [div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [show (2 / c_w) ^ 2 = (c_w / 2 * (c_w / 2))⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) hprod
  set M_Dw : ℝ := C_M * ‖wW‖
  have hM_Dw_nn : 0 ≤ M_Dw := mul_nonneg hCM_nn (norm_nonneg wW)
  set M_tot : ℝ := (2 / c_w) ^ 2 * N_T * V_s +
    ((2 / c_w) ^ 2 * C_M + 2 * (2 / c_w) ^ 3 * M_Dw * N_T) * V_s +
    ((6 * (2 / c_w) ^ 4 * B_w ^ 2 * N_T + 4 * (2 / c_w) ^ 3 * B_w * C_M +
        4 * (2 / c_w) ^ 3 * M_Dw * C_M) * V_s +
      (2 / c_w) ^ 2 + 2 * (2 / c_w) ^ 3 * N_T * ‖wW‖) + 1
  have hM_tot_pos : 0 < M_tot := by positivity
  rw [Metric.tendsto_atTop] at hwW_tend
  obtain ⟨K, hK⟩ := hwW_tend (ε / (2 * M_tot)) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hdk : ‖wW_k k - wW‖ < ε / (2 * M_tot) := by simpa [Real.dist_eq] using hK k hk
  have hw_err : ∀ x ∈ Ω, |w_k k x - w x| ≤ N_T * ‖wW_k k - wW‖ :=
    fun x hx ↦ hw_unif k x (subset_closure hx)
  have hgrad_err : ∀ x ∈ Ω, ‖∇ (w_k k) x - Dw x‖ ≤ C_M * ‖wW_k k - wW‖ :=
    fun x hx ↦ hgrad_unif k x (subset_closure hx)
  have hL0 :
      ‖Wkp.value 2 (gW_k k - gW)‖ ≤ ((2 / c_w) ^ 2 * N_T * V_s) * ‖wW_k k - wW‖ := by
    have hae : (Wkp.value 2 (gW_k k - gW) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict Ω] fun x ↦ (w_k k x)⁻¹ - (w x)⁻¹ := by
      rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
      filter_upwards [Lp.coeFn_sub (Wkp.value 2 (gW_k k)) (Wkp.value 2 gW),
        hgW_k_val k, hgW_v_ae] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    obtain ⟨v, hv_ae, hv_n⟩ := lp_const_bound_of_ae_sb hs_top
      (fun x ↦ (w_k k x)⁻¹ - (w x)⁻¹) (K := (2 / c_w) ^ 2 * N_T * ‖wW_k k - wW‖)
      (by positivity)
      ((Lp.aestronglyMeasurable (Wkp.value 2 (gW_k k - gW))).congr hae)
      ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]
        exact (hinv_diff (hwk_bnd k x (subset_closure hx)).1
          (hc_lo.trans (hw_bnd x (subset_closure hx)).1)).trans
          ((mul_le_mul_of_nonneg_left (hw_err x hx) (by positivity)).trans_eq (by ring)))
    have heq : Wkp.value 2 (gW_k k - gW) = v := Lp.ext (hae.trans hv_ae.symm)
    have hv_n' : ‖v‖ ≤ (2 / c_w) ^ 2 * N_T * ‖wW_k k - wW‖ * V_s := hv_n
    rw [heq]
    exact hv_n'.trans_eq (by ring)
  have hL1 : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (gW_k k - gW))‖ ≤
      (((2 / c_w) ^ 2 * C_M + 2 * (2 / c_w) ^ 3 * M_Dw * N_T) * V_s) * ‖wW_k k - wW‖ := by
    have hae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (gW_k k - gW)) :
        EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω]
        fun x ↦ (-1 * (w_k k x) ^ (-2 : ℝ)) • ∇ (w_k k) x -
          (-1 * (w x) ^ (-2 : ℝ)) • Dw x := by
      have hl : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (gW_k k - gW)) =
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (gW_k k)) -
            Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 gW) := by
        simp only [← Wkp.iteratedGradientL_apply, ← Wkp.lowerOrderL_apply, map_sub]
      rw [hl]
      filter_upwards [Lp.coeFn_sub (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (gW_k k)))
          (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 gW)),
        hgW_k_g0 k, hg0_ae] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    obtain ⟨v, hv_ae, hv_n⟩ := lp_const_bound_of_ae_sb hs_top
      (fun x ↦
        (-1 * (w_k k x) ^ (-2 : ℝ)) • ∇ (w_k k) x - (-1 * (w x) ^ (-2 : ℝ)) • Dw x)
      (K := ((2 / c_w) ^ 2 * C_M + 2 * (2 / c_w) ^ 3 * M_Dw * N_T) * ‖wW_k k - wW‖)
      (by positivity)
      ((Lp.aestronglyMeasurable _).congr hae)
      ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
        have hsp :
            (-1 * (w_k k x) ^ (-2 : ℝ)) • ∇ (w_k k) x - (-1 * (w x) ^ (-2 : ℝ)) • Dw x =
              (-1 * (w_k k x) ^ (-2 : ℝ)) • (∇ (w_k k) x - Dw x) +
                (-(w_k k x) ^ (-2 : ℝ) - -(w x) ^ (-2 : ℝ)) • Dw x := by
          simp only [neg_one_mul, neg_smul, smul_sub, sub_neg_eq_add, add_smul]; abel
        rw [hsp]
        have h1 : ‖(-1 * (w_k k x) ^ (-2 : ℝ)) • (∇ (w_k k) x - Dw x)‖ ≤
            (2 / c_w) ^ 2 * C_M * ‖wW_k k - wW‖ := by
          have hpos : 0 < w_k k x := hcw2.trans_le (hwk_bnd k x (subset_closure hx)).1
          rw [norm_smul, Real.norm_eq_abs, neg_one_mul, abs_neg,
            abs_of_nonneg (Real.rpow_nonneg hpos.le _), rpow_neg_two_sb hpos, ← inv_pow]
          calc (w_k k x)⁻¹ ^ 2 * ‖∇ (w_k k) x - Dw x‖
              ≤ (2 / c_w) ^ 2 * (C_M * ‖wW_k k - wW‖) :=
                mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 hpos.le)
                  (hgk_bnd k x (subset_closure hx)).2 2) (hgrad_err x hx) (norm_nonneg _)
                  (by positivity)
            _ = (2 / c_w) ^ 2 * C_M * ‖wW_k k - wW‖ := by ring
        have h2 : ‖(-(w_k k x) ^ (-2 : ℝ) - -(w x) ^ (-2 : ℝ)) • Dw x‖ ≤
            2 * (2 / c_w) ^ 3 * M_Dw * N_T * ‖wW_k k - wW‖ := by
          rw [norm_smul, Real.norm_eq_abs, show -(w_k k x) ^ (-2 : ℝ) - -(w x) ^ (-2 : ℝ) =
            -((w_k k x) ^ (-2 : ℝ) - (w x) ^ (-2 : ℝ)) by ring, abs_neg]
          have hp2 : |(w_k k x) ^ (-2 : ℝ) - (w x) ^ (-2 : ℝ)| ≤
              2 * (2 / c_w) ^ 3 * |w_k k x - w x| := by
            simpa only [hcw2_inv] using abs_rpow_neg2_sub_le_sb hcw2
              (hwk_bnd k x (subset_closure hx)).1 (hc_lo.trans (hw_bnd x (subset_closure hx)).1)
          calc |(w_k k x) ^ (-2 : ℝ) - (w x) ^ (-2 : ℝ)| * ‖Dw x‖
              ≤ (2 * (2 / c_w) ^ 3 * |w_k k x - w x|) * M_Dw :=
                mul_le_mul hp2 (Dw_bnd x (subset_closure hx)) (norm_nonneg _) (by positivity)
            _ ≤ (2 * (2 / c_w) ^ 3 * (N_T * ‖wW_k k - wW‖)) * M_Dw :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw_err x hx)
                  (by positivity)) hM_Dw_nn
            _ = 2 * (2 / c_w) ^ 3 * M_Dw * N_T * ‖wW_k k - wW‖ := by ring
        exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
    have heq : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (gW_k k - gW)) = v :=
      Lp.ext (hae.trans hv_ae.symm)
    rw [heq]
    refine hv_n.trans_eq ?_
    dsimp only [V_s]
    ring
  have hL2 : ‖Wkp.iteratedGradient 1 (gW_k k - gW)‖ ≤
      ((6 * (2 / c_w) ^ 4 * B_w ^ 2 * N_T + 4 * (2 / c_w) ^ 3 * B_w * C_M +
          4 * (2 / c_w) ^ 3 * M_Dw * C_M) * V_s +
        (2 / c_w) ^ 2 + 2 * (2 / c_w) ^ 3 * N_T * ‖wW‖) * ‖wW_k k - wW‖ :=
    smooth_approx_inv_hess_err_sb hΩo hs_top hcw hCM_nn hNT_nn hBw_nn w Dw hw_cont
      (fun x hx ↦ hc_lo.trans (hw_bnd x hx).1) Dw_cont (w_k k) (hw_cd k)
      (fun x hx ↦ (hwk_bnd k x hx).1) wW gW (wW_k k) (gW_k k)
      (fun x hx ↦ Dw_bnd x (subset_closure hx)) (hgk_grad_bnd k) hw_err hgrad_err
      hg1_ae (hgW_k_g1 k)
  have hnorm_tot : ‖gW_k k - gW‖ ≤ M_tot * ‖wW_k k - wW‖ := by
    calc ‖gW_k k - gW‖ ≤ ‖Wkp.value 2 (gW_k k - gW)‖ +
            ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (gW_k k - gW))‖ +
            ‖Wkp.iteratedGradient 1 (gW_k k - gW)‖ := hnorm_sum _
      _ ≤ M_tot * ‖wW_k k - wW‖ := by
          have hadd := add_le_add (add_le_add hL0 hL1) hL2
          refine hadd.trans ?_
          have hnn : 0 ≤ ‖wW_k k - wW‖ := norm_nonneg _
          dsimp only [M_tot]
          linarith [hnn]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  calc ‖gW_k k - gW‖ ≤ M_tot * ‖wW_k k - wW‖ := hnorm_tot
    _ ≤ M_tot * (ε / (2 * M_tot)) := mul_le_mul_of_nonneg_left hdk.le hM_tot_pos.le
    _ = ε / 2 := by field_simp [hM_tot_pos.ne']
    _ < ε := half_lt_self hε

/-- Smooth `W^{2,s}(Ω)` (`s > n`) approximation of `wW` and its reciprocal `wW⁻¹`:
produces `w_k ∈ C^∞(ℝⁿ)` (`g_k := (w_k)⁻¹`) with uniform `[c_w / 2, 2 * C_w]` and `C¹`
bounds on `closure Ω` such that `w_k → w`, `∇ w_k → Dw` uniformly on `closure Ω`,
`wW_k → wW`, and `gW_k → gW` in `W^{2,s}(Ω)`. -/
theorem exists_smooth_approx_wkp2_inv_sb
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {c_w C_w : ℝ} (hcw : 0 < c_w) (hcC : c_w ≤ C_w)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_cont : ContinuousOn w (closure Ω))
    (hw_bnd : ∀ x ∈ closure Ω, c_w ≤ w x ∧ w x ≤ C_w)
    (hw_ae : (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w) :
    ∃ (Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (gW : Wkp volume ⟨Ω, hΩo⟩ s 2)
      (w_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
      (wW_k gW_k : ℕ → Wkp volume ⟨Ω, hΩo⟩ s 2)
      (B₁ : ℝ),
      0 ≤ B₁ ∧
      ContinuousOn Dw (closure Ω) ∧
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) : EuclideanSpace ℝ (Fin n) → _)
        =ᵐ[volume.restrict Ω] Dw ∧
      (Wkp.value 2 gW : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict Ω] (fun x ↦ (w x)⁻¹) ∧
      (∀ k, ContDiff ℝ ∞ (w_k k)) ∧
      (∀ k, ContDiffOn ℝ ∞ (fun x ↦ (w_k k x)⁻¹) Ω) ∧
      (∀ k, (Wkp.value 2 (wW_k k) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict Ω] w_k k) ∧
      (∀ k, (Wkp.value 2 (gW_k k) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (w_k k x)⁻¹)) ∧
      (∀ k, ∀ x ∈ closure Ω, c_w / 2 ≤ w_k k x ∧ w_k k x ≤ 2 * C_w) ∧
      (∀ k, ∀ x ∈ closure Ω,
        1 / (2 * C_w) ≤ (w_k k x)⁻¹ ∧ (w_k k x)⁻¹ ≤ 2 / c_w) ∧
      (∀ k, ∀ x ∈ closure Ω, |w_k k x| ≤ B₁ ∧ ‖∇ (w_k k) x‖ ≤ B₁ ∧
        |(w_k k x)⁻¹| ≤ B₁ ∧ ‖∇ (fun y ↦ (w_k k y)⁻¹) x‖ ≤ B₁) ∧
      Tendsto (fun k ↦ ‖wW_k k - wW‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖gW_k k - gW‖) atTop (𝓝 0) ∧
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ closure Ω,
        |w_k k x - w x| ≤ ε ∧ ‖∇ (w_k k) x - Dw x‖ ≤ ε) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  have hs_gt1 : 1 < s := lt_of_le_of_lt (by exact_mod_cast hn) hs
  have hcw2 : 0 < c_w / 2 := by positivity
  let e := euclideanSplitEquiv hn
  let Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := e '' Ω
  have hΩ'o : IsOpen Ω' := e.toHomeomorph.isOpenMap Ω hΩo
  have hΩ'b : Bornology.IsBounded Ω' := e.isometry.lipschitzWith.isBounded_image hΩb
  obtain ⟨L, hΩ'L⟩ := hΩc.exists_isLipschitzDomainWith_image_of_isBounded hΩo hΩb
    e.toAffineIsometryEquiv
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  let Omega' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := ⟨Ω', hΩ'o⟩
  have hpre : (Omega : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' (Omega' : Set _) := by
    ext x; simp [Omega, Omega', Ω', e]
  have hdense := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (mu := volume) (Ω := Omega') (p := s) hs_top hΩ'L hΩ'b 2
  have hex_psi : ∀ k : ℕ,
      ∃ ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))), ℝ),
        ‖Wkp.restrictL (le_top : Omega' ≤ ⊤) 2
          (Wkp.ofTestFunctionₗ (mu := volume) (p := s) 2 ψ) -
          (wkpCompLIE e hpre 2).symm wW‖ < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨ψ, hψ⟩ := Metric.mem_closure_range_iff.1 (hdense ((wkpCompLIE e hpre 2).symm wW))
      (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨ψ, by rwa [dist_eq_norm, norm_sub_rev] at hψ⟩
  choose ψ₀ hψ₀_norm using hex_psi
  obtain ⟨T₀, -, hT₀_ae⟩ := exists_wkp_holderEmbeddingL_sb hn hΩo hΩb hΩc hs hs_top
    (γ := (1 / 2 : ℝ≥0)) (by norm_num)
  obtain ⟨C_M, G_map, hCM_nn, hG_sub, hex_grad⟩ :=
    exists_wkp2_gradMorrey_sb hn hΩo hΩb hΩc hs hs_top
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (‖T₀‖ / min (c_w / 2) C_w)
  let w_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ ψ₀ (k + K₀) (e x)
  let wW_k : ℕ → Wkp volume Omega s 2 := fun k ↦
    wkpCompLIE (p := s) e hpre 2 (Wkp.restrictL (p := s) (le_top : Omega' ≤ ⊤) 2
      (Wkp.ofTestFunctionₗ (mu := volume) (p := s) 2 (ψ₀ (k + K₀))))
  have hw_cd : ∀ k, ContDiff ℝ ∞ (w_k k) :=
    fun k ↦ (ψ₀ (k + K₀)).contDiff.comp e.contDiff
  have hw_k_ae : ∀ k,
      (Wkp.value 2 (wW_k k) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        w_k k := fun k ↦ by
    have hmp := measurePreserving_restrict_of_lie e hpre
    have h1 := value_wkpCompLIE_ae (p := s) e hpre 2
      (Wkp.restrictL (p := s) (le_top : Omega' ≤ ⊤) 2
        (Wkp.ofTestFunctionₗ (mu := volume) (p := s) 2 (ψ₀ (k + K₀))))
    have h2 := hmp.quasiMeasurePreserving.ae_eq_comp
      (Wkp.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := s) (le_top : Omega' ≤ ⊤) 2
        (ψ₀ (k + K₀)))
    exact h1.trans h2
  have hwW_k_err : ∀ k, ‖wW_k k - wW‖ < 1 / (((k + K₀ : ℕ) : ℝ) + 1) := fun k ↦ by
    let I := wkpCompLIE (p := s) e hpre 2
    have h1 : wW_k k - wW =
        I (Wkp.restrictL (p := s) (le_top : Omega' ≤ ⊤) 2
          (Wkp.ofTestFunctionₗ (mu := volume) (p := s) 2 (ψ₀ (k + K₀))) - I.symm wW) := by
      rw [map_sub, I.apply_symm_apply]
    rw [h1, LinearIsometryEquiv.norm_map]
    simpa [Nat.cast_add] using hψ₀_norm (k + K₀)
  have hT₀_eq_w : ∀ x (hx : x ∈ closure Ω), T₀ wW ⟨x, hx⟩ = w x := fun x hx ↦
    holderSpace_apply_eq_of_ae_eq_sb hΩo (T₀ wW) hw_cont (by
      filter_upwards [hT₀_ae wW, (ae_restrict_iff' hΩo.measurableSet).1 hw_ae] with y h1 h2 hy
      exact (h1 hy).trans (h2 hy)) x hx
  have hT₀_eq_wk :
      ∀ k, ∀ x (hx : x ∈ closure Ω), T₀ (wW_k k) ⟨x, hx⟩ = w_k k x := fun k x hx ↦
    holderSpace_apply_eq_of_ae_eq_sb hΩo (T₀ (wW_k k)) (hw_cd k).continuous.continuousOn (by
      filter_upwards [hT₀_ae (wW_k k), (ae_restrict_iff' hΩo.measurableSet).1 (hw_k_ae k)]
        with y h1 h2 hy
      exact (h1 hy).trans (h2 hy)) x hx
  have hw_unif :
      ∀ k, ∀ x ∈ closure Ω, |w_k k x - w x| ≤ ‖T₀‖ * ‖wW_k k - wW‖ :=
    fun k x hx ↦ by
      rw [← hT₀_eq_wk k x hx, ← hT₀_eq_w x hx, ← HolderSpace.sub_apply, ← map_sub]
      exact ((T₀ (wW_k k - wW)).norm_apply_le ⟨x, hx⟩).trans (T₀.le_opNorm _)
  have hw_unif_small : ∀ k, ∀ x ∈ closure Ω, |w_k k x - w x| ≤ min (c_w / 2) C_w :=
    fun k x hx ↦ by
      have hmin_pos : 0 < min (c_w / 2) C_w := lt_min hcw2 (hcw.trans_le hcC)
      have hden_pos : (0 : ℝ) < ((k + K₀ : ℕ) : ℝ) + 1 := by positivity
      have hk_gt : ‖T₀‖ / min (c_w / 2) C_w < ((k + K₀ : ℕ) : ℝ) + 1 := by
        calc ‖T₀‖ / min (c_w / 2) C_w < (K₀ : ℝ) := hK₀
          _ ≤ ((k + K₀ : ℕ) : ℝ) + 1 := by push_cast; linarith
      have hmul : ‖T₀‖ * (1 / (((k + K₀ : ℕ) : ℝ) + 1)) ≤ min (c_w / 2) C_w := by
        rw [mul_one_div, div_le_iff₀ hden_pos]
        exact ((div_lt_iff₀ hmin_pos).1 hk_gt).le.trans_eq (mul_comm _ _)
      exact (hw_unif k x hx).trans ((mul_le_mul_of_nonneg_left (hwW_k_err k).le
        (norm_nonneg _)).trans hmul)
  have hwk_bnd :
      ∀ k, ∀ x ∈ closure Ω, c_w / 2 ≤ w_k k x ∧ w_k k x ≤ 2 * C_w :=
    fun k x hx ↦ by
      have hd := abs_le.1 (hw_unif_small k x hx)
      have h1 := hd.1.trans' (neg_le_neg (min_le_left _ _))
      have h2 := hd.2.trans (min_le_right _ _)
      constructor <;> linarith [(hw_bnd x hx).1, (hw_bnd x hx).2]
  have hgk_bnd :
      ∀ k, ∀ x ∈ closure Ω,
        1 / (2 * C_w) ≤ (w_k k x)⁻¹ ∧ (w_k k x)⁻¹ ≤ 2 / c_w :=
    fun k x hx ↦ by
      have hpos : 0 < w_k k x := hcw2.trans_le (hwk_bnd k x hx).1
      refine ⟨?_, ?_⟩
      · simpa [one_div] using inv_anti₀ hpos (hwk_bnd k x hx).2
      · simpa [inv_div] using inv_anti₀ hcw2 (hwk_bnd k x hx).1
  have hgk_cd : ∀ k, ContDiffOn ℝ ∞ (fun x ↦ (w_k k x)⁻¹) Ω := fun k x hx ↦
    ((hw_cd k).contDiffAt.inv
      ((hcw2.trans_le (hwk_bnd k x (subset_closure hx)).1).ne')).contDiffWithinAt
  have hgrad_wk_eq :
      ∀ k, ∀ x ∈ closure Ω, G_map (wW_k k) x = ∇ (w_k k) x :=
    fun k x hx ↦ by
      have hae1 := (hex_grad (wW_k k)).2.2
      have hval1 :
          (Wkp.value 1 (Wkp.lowerOrder 1 (wW_k k)) : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict Ω] w_k k := by
        rw [Wkp.value_one, Wkp.value_lowerOrder_one]; exact hw_k_ae k
      have hae2 := Wkp.iteratedGradient_ae_eq_of_contDiffOn (mu := volume) (Omega := Omega)
        (p := s) 0 (Wkp.lowerOrder 1 (wW_k k))
        (((hw_cd k).of_le (by norm_num)).contDiffOn (s := (Omega : Set _))) hval1
      have hae_on : ∀ᵐ y ∂volume, ∀ hy : y ∈ Ω, G_map (wW_k k) y = ∇ (w_k k) y := by
        filter_upwards [(ae_restrict_iff' hΩo.measurableSet).1 (hae1.symm.trans hae2)]
          with y hy hyΩ
        simpa [iteratedGradientChain_zero] using hy hyΩ
      have hgrad_c : Continuous (∇ (w_k k)) :=
        ((hw_cd k).gradient_right (m := 0) (by norm_num)).continuous
      exact congrFun (hΩo.ext_closure_of_ae_eq (continuousOn_iff_continuous_domRestrict.1
        (hex_grad (wW_k k)).1)
        (continuousOn_iff_continuous_domRestrict.1 hgrad_c.continuousOn) hae_on) ⟨x, hx⟩
  obtain ⟨Dw_cont, Dw_bnd, Dw_ae⟩ := hex_grad wW
  set Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := G_map wW
  have hgrad_unif :
      ∀ k, ∀ x ∈ closure Ω, ‖∇ (w_k k) x - Dw x‖ ≤ C_M * ‖wW_k k - wW‖ :=
    fun k x hx ↦ by
      rw [← hgrad_wk_eq k x hx, ← hG_sub (wW_k k) wW x hx]
      exact (hex_grad (wW_k k - wW)).2.1 x hx
  have hwW_tend : Tendsto (fun k ↦ ‖wW_k k - wW‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Filter.Tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K₀)))
      (fun k ↦ norm_nonneg _) (fun k ↦ by
        simpa [Nat.cast_add] using (hwW_k_err k).le)
  have hwW_k_bnd : ∀ k, ‖wW_k k‖ ≤ ‖wW‖ + 1 := fun k ↦ by
    have hle1 : (1 : ℝ) ≤ ((k + K₀ : ℕ) : ℝ) + 1 := by
      exact_mod_cast Nat.le_add_left 1 (k + K₀)
    have hlt : ‖wW_k k - wW‖ < 1 := (hwW_k_err k).trans_le (div_le_self zero_le_one hle1)
    calc ‖wW_k k‖ ≤ ‖wW_k k - wW‖ + ‖wW‖ := by
          simpa only [sub_add_cancel] using norm_add_le (wW_k k - wW) wW
      _ ≤ 1 + ‖wW‖ := by linarith
      _ = ‖wW‖ + 1 := add_comm _ _
  let B_w : ℝ := max (2 * C_w) (C_M * (‖wW‖ + 1))
  let B₁ : ℝ := max B_w (max (2 / c_w) ((2 / c_w) ^ 2 * B_w))
  have hB_w_nn : 0 ≤ B_w :=
    le_trans (mul_nonneg zero_le_two (hcw.le.trans hcC)) (le_max_left _ _)
  have hB1_nn : 0 ≤ B₁ := le_trans hB_w_nn (le_max_left _ _)
  have hinv_grad :
      ∀ k, ∀ x ∈ closure Ω,
        ∇ (fun y ↦ (w_k k y)⁻¹) x = -((w_k k x)⁻¹) ^ 2 • ∇ (w_k k) x :=
    fun k x hx ↦ by
      have hpos : w_k k x ≠ 0 := (hcw2.trans_le (hwk_bnd k x hx).1).ne'
      have hfd : fderiv ℝ (fun y ↦ (w_k k y)⁻¹) x =
          (-((w_k k x)⁻¹) ^ 2) • fderiv ℝ (w_k k) x := by
        have hd : fderiv ℝ (fun y ↦ (w_k k y)⁻¹) x =
            ContinuousLinearMap.toSpanSingleton ℝ (-(w_k k x ^ 2)⁻¹) ∘SL
              fderiv ℝ (w_k k) x := by
          have hwk_diff : DifferentiableAt ℝ (w_k k) x :=
            ((hw_cd k).differentiable (by simp)).differentiableAt (x := x)
          exact ((hasFDerivAt_inv hpos).comp x hwk_diff.hasFDerivAt).fderiv
        rw [hd]
        ext v
        simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          inv_pow, smul_eq_mul]
        ring
      simp only [gradient, hfd, map_smul]
  have hB1_bnd :
      ∀ k, ∀ x ∈ closure Ω,
        |w_k k x| ≤ B₁ ∧ ‖∇ (w_k k) x‖ ≤ B₁ ∧
          |(w_k k x)⁻¹| ≤ B₁ ∧ ‖∇ (fun y ↦ (w_k k y)⁻¹) x‖ ≤ B₁ :=
    fun k x hx ↦ by
      have h1 : |w_k k x| ≤ B_w := by
        rw [abs_of_nonneg (hcw2.le.trans (hwk_bnd k x hx).1)]
        exact (hwk_bnd k x hx).2.trans (le_max_left _ _)
      have h2 : ‖∇ (w_k k) x‖ ≤ B_w := by
        rw [← hgrad_wk_eq k x hx]
        exact ((hex_grad (wW_k k)).2.1 x hx).trans
          ((mul_le_mul_of_nonneg_left (hwW_k_bnd k) hCM_nn).trans (le_max_right _ _))
      have h3 : |(w_k k x)⁻¹| ≤ 2 / c_w := by
        rw [abs_of_nonneg (inv_nonneg.2 (hcw2.le.trans (hwk_bnd k x hx).1))]
        exact (hgk_bnd k x hx).2
      have h4 : ‖∇ (fun y ↦ (w_k k y)⁻¹) x‖ ≤ (2 / c_w) ^ 2 * B_w := by
        have hw_inv_nn : 0 ≤ (w_k k x)⁻¹ := inv_nonneg.2 (hcw2.le.trans (hwk_bnd k x hx).1)
        rw [hinv_grad k x hx, norm_smul, Real.norm_eq_abs, abs_neg, abs_pow,
          abs_of_nonneg hw_inv_nn]
        exact mul_le_mul (pow_le_pow_left₀ hw_inv_nn (hgk_bnd k x hx).2 2) h2
          (norm_nonneg _) (by positivity)
      exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _),
        h3.trans ((le_max_left _ _).trans (le_max_right _ _)),
        h4.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hrpow_neg1 : ∀ t : ℝ, t ^ (-1 : ℝ) = t⁻¹ := Real.rpow_neg_one
  obtain ⟨hw1, hwB⟩ := hasWeakFDerivOn_rpow_chain_of_bounds_sb hΩo hs_gt1 hs_top hcw (-1) wW
    hw_cont (fun x hx ↦ (hw_bnd x (subset_closure hx)).1) hw_ae Dw_cont Dw_ae
  obtain ⟨v₀, v₁, v₂, hv₀_ae, hv₁_ae, hv₂_ae, -, -, -⟩ :=
    exists_lp_rpow_derivatives_of_bounds_sb hΩo hs_top hcw hCM_nn (-1) wW hw_cont
      (fun x hx ↦ hw_bnd x (subset_closure hx)) Dw_cont Dw_bnd Dw_ae
  obtain ⟨gW, hgW_val, hgW_g0, hgW_g1, -⟩ :=
    wkp2_of_lp_weak_chain_sb (Omega := Omega) v₀ v₁ v₂
      ((hw1.congr_ae hv₀_ae.symm).congr_ae_deriv
        (by filter_upwards [hv₁_ae] with x hx; rw [hx]))
      ((hwB.congr_ae hv₁_ae.symm).congr_ae_deriv hv₂_ae.symm)
  have hgW_v_ae : (Wkp.value 2 gW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      (fun x ↦ (w x)⁻¹) := by
    filter_upwards [hgW_val ▸ hv₀_ae] with x hx
    simpa [hrpow_neg1] using hx
  have hg_k_all : ∀ k, ∃ gW_k : Wkp volume Omega s 2,
      (Wkp.value 2 gW_k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (w_k k x)⁻¹) ∧
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 gW_k) : EuclideanSpace ℝ (Fin n) → _)
        =ᵐ[volume.restrict Ω] (fun x ↦ (-1 * (w_k k x) ^ (-2 : ℝ)) • ∇ (w_k k) x) ∧
      (Wkp.iteratedGradient 1 gW_k : EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω]
        (fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
            ((-1 * (-1 - 1) * (w_k k x) ^ (-3 : ℝ)) •
              innerSL ℝ (∇ (w_k k) x)) (∇ (w_k k) x) +
          (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR _
            (-1 * (w_k k x) ^ (-2 : ℝ)) (Wkp.iteratedGradient 1 (wW_k k) x)) := fun k ↦ by
    have hgk_grad_cont : ContinuousOn (G_map (wW_k k)) (closure Ω) := (hex_grad (wW_k k)).1
    have hgk_grad_bnd : ∀ x ∈ closure Ω, ‖G_map (wW_k k) x‖ ≤ C_M * ‖wW_k k‖ :=
      (hex_grad (wW_k k)).2.1
    have hgk_grad_ae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (wW_k k)) :
        EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω] G_map (wW_k k) :=
      (hex_grad (wW_k k)).2.2
    obtain ⟨hwk1, hwkB⟩ := hasWeakFDerivOn_rpow_chain_of_bounds_sb hΩo hs_gt1 hs_top hcw2 (-1)
      (wW_k k) (hw_cd k).continuous.continuousOn
      (fun x hx ↦ (hwk_bnd k x (subset_closure hx)).1) (hw_k_ae k) hgk_grad_cont hgk_grad_ae
    obtain ⟨u₀, u₁, u₂, hu₀_ae, hu₁_ae, hu₂_ae, -, -, -⟩ :=
      exists_lp_rpow_derivatives_of_bounds_sb hΩo hs_top hcw2 hCM_nn (-1) (wW_k k)
        (hw_cd k).continuous.continuousOn (fun x hx ↦ hwk_bnd k x (subset_closure hx))
        hgk_grad_cont hgk_grad_bnd hgk_grad_ae
    obtain ⟨gWk, hgWk_v, hgWk_g0, hgWk_g1, -⟩ := wkp2_of_lp_weak_chain_sb (Omega := Omega)
      u₀ u₁ u₂
      ((hwk1.congr_ae hu₀_ae.symm).congr_ae_deriv
        (by filter_upwards [hu₁_ae] with x hx; rw [hx]))
      ((hwkB.congr_ae hu₁_ae.symm).congr_ae_deriv hu₂_ae.symm)
    refine ⟨gWk, ?_, ?_, ?_⟩
    · filter_upwards [hgWk_v ▸ hu₀_ae] with x hx
      simpa [hrpow_neg1] using hx
    · filter_upwards [ae_restrict_mem hΩo.measurableSet, hgWk_g0 ▸ hu₁_ae] with x hx h1
      rw [hgrad_wk_eq k x (subset_closure hx)] at h1
      simpa only [show (-1 : ℝ) - 1 = -2 by ring] using h1
    · filter_upwards [ae_restrict_mem hΩo.measurableSet, hgWk_g1 ▸ hu₂_ae] with x hx h1
      rw [hgrad_wk_eq k x (subset_closure hx)] at h1
      simpa only [show (-1 : ℝ) - 2 = -3 by ring, show (-1 : ℝ) - 1 = -2 by ring] using h1
  choose gW_k hgW_k_val hgW_k_g0 hgW_k_g1 using hg_k_all
  have hgW_k_tend : Tendsto (fun k ↦ ‖gW_k k - gW‖) atTop (𝓝 0) :=
    smooth_approx_inv_tendsto_sb hΩo hs_top hcw hcC hCM_nn (norm_nonneg T₀) hB_w_nn
      w Dw hw_cont (fun x hx ↦ hw_bnd x hx) Dw_cont w_k hw_cd hwk_bnd hgk_bnd
      wW gW wW_k gW_k Dw_bnd (fun k x hx ↦ by
        rw [← hgrad_wk_eq k x (subset_closure hx)]
        exact ((hex_grad (wW_k k)).2.1 x (subset_closure hx)).trans
          ((mul_le_mul_of_nonneg_left (hwW_k_bnd k) hCM_nn).trans (le_max_right _ _)))
      hwW_tend hw_unif hgrad_unif hgW_v_ae
      (by filter_upwards [hgW_g0 ▸ hv₁_ae] with x hx
          simpa [show (-1 : ℝ) - 1 = -2 by ring] using hx)
      (by filter_upwards [hgW_g1 ▸ hv₂_ae] with x hx
          simpa [show (-1 : ℝ) - 2 = -3 by ring, show (-1 : ℝ) - 1 = -2 by ring] using hx)
      hgW_k_val hgW_k_g0 hgW_k_g1
  refine ⟨Dw, gW, w_k, wW_k, gW_k, B₁, hB1_nn, Dw_cont, Dw_ae, hgW_v_ae, hw_cd, hgk_cd,
    hw_k_ae, hgW_k_val, hwk_bnd, hgk_bnd, hB1_bnd, hwW_tend, hgW_k_tend, fun ε hε ↦ ?_⟩
  have hMmax_pos : 0 < ‖T₀‖ + C_M + 1 := by positivity
  rw [Metric.tendsto_atTop] at hwW_tend
  obtain ⟨K, hK⟩ := hwW_tend (ε / (‖T₀‖ + C_M + 1)) (by positivity)
  refine ⟨K, fun k hk x hx ↦ ?_⟩
  have hdk : ‖wW_k k - wW‖ < ε / (‖T₀‖ + C_M + 1) := by
    simpa [Real.dist_eq] using hK k hk
  refine ⟨(hw_unif k x hx).trans ?_, (hgrad_unif k x hx).trans ?_⟩
  · calc ‖T₀‖ * ‖wW_k k - wW‖
        ≤ (‖T₀‖ + C_M + 1) * (ε / (‖T₀‖ + C_M + 1)) :=
          mul_le_mul (by linarith [norm_nonneg T₀]) hdk.le (norm_nonneg _) hMmax_pos.le
      _ = ε := by field_simp [hMmax_pos.ne']
  · calc C_M * ‖wW_k k - wW‖ ≤ (‖T₀‖ + C_M + 1) * (ε / (‖T₀‖ + C_M + 1)) :=
          mul_le_mul (by linarith [norm_nonneg T₀]) hdk.le (norm_nonneg _) hMmax_pos.le
      _ = ε := by field_simp [hMmax_pos.ne']

/-- Lowering a `W^{2,s}(Ω)` function to `W^{2,r}(Ω)` for `1 ≤ r ≤ s` on a bounded open set
`Ω`, preserving both the value and the driftless strong non-divergence operator a.e. -/
theorem exists_wkp_lower_exponent_sb {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ r)] (hrs : r ≤ s)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) :
    ∃ wWr : Wkp volume ⟨Ω, hΩo⟩ r 2,
      (Wkp.value 2 wWr : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict Ω] Wkp.value 2 wW ∧
      strongNonDivergenceOp a 0 0 wWr =ᵐ[volume.restrict Ω] strongNonDivergenceOp a 0 0 wW := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  obtain ⟨G, hG0, hG1, hGs, hGtop⟩ := Wkp.exists_iteratedGradient_chain 1 wW
  obtain ⟨wWr, hwWr_val, hwWr_grad⟩ := Wkp.exists_value_iteratedGradient_ae_eq_of_chain
    (p := r) 1 ((Lp.memLp (Wkp.value 2 wW)).mono_exponent hrs) hG0 hG1
    (fun i hi ↦ (hGs i hi).mono_exponent hrs)
  refine ⟨wWr, hwWr_val, ?_⟩
  filter_upwards [hwWr_grad.trans hGtop] with x hx
  simp only [strongNonDivergenceOp_apply, Pi.zero_apply, inner_zero_left, zero_mul, add_zero, hx]

/-- Construct a `W^{2,s}(Ω)` representative for a `C³(Ω)` function `ψ` with derivatives up to
order `3` bounded by `Mψ`, together with an explicit uniform Sobolev norm bound. -/
theorem exists_wkp_of_contDiffOn_three_sb {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Mψ : ℝ} (hMψ : 0 ≤ Mψ)
    (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ) :
    ∃ ψW : Wkp volume ⟨Ω, hΩo⟩ s 2,
      (Wkp.value 2 ψW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] ψ ∧
      ‖ψW‖ ≤ 3 * Mψ * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  have hψ2 : ContDiffOn ℝ 2 ψ Ω := hψ_cd.of_le (by norm_num)
  have hmem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i ψ) s (volume.restrict Ω) := fun i hi ↦
    MemLp.of_bound ((ContinuousOn.continuousOn_iteratedFDeriv hψ2 hΩo
      (by exact_mod_cast hi)).aestronglyMeasurable hΩo.measurableSet) Mψ
      ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ hψ_bdd i (by omega) x hx)
  obtain ⟨ψW, hψW⟩ :=
    Wkp.exists_value_ae_eq_of_contDiffOn
      (mu := volume) (Omega := ⟨Ω, hΩo⟩) (p := s) 2 hψ2 hmem
  refine ⟨ψW, hψW, ?_⟩
  have hterm : ∀ i ∈ Finset.range 3,
      lpNorm (iteratedFDeriv ℝ i ψ) s (volume.restrict Ω) ≤
        Mψ * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal := fun i hi ↦ by
    have hi2 : i ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    obtain ⟨v, hv_ae, hv_n⟩ := lp_const_bound_of_ae_sb hs_top (iteratedFDeriv ℝ i ψ) hMψ
      (hmem i hi2).aestronglyMeasurable
      ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ hψ_bdd i (by omega) x hx)
    rw [Lp.norm_def, eLpNorm_congr_ae hv_ae] at hv_n; exact hv_n
  exact ((Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2 ψW hψ2 hψW).trans
    (Finset.sum_le_sum hterm)).trans_eq (by simp [Finset.sum_const]; ring)

end ChainRuleAndApprox

end TauCeti.PDE

end
