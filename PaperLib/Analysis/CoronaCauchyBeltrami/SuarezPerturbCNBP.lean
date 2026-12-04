module

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanTheorems
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRankTheorems

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.CarlesonBlaschke
import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaWolffTheorem
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezInterpolation
import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezPerturb
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Open-Ball Real-Symmetric CNBP Perturbation and Suárez's CNBP Perturbation Theorem

This module provides two core Carleson--Newman Blaschke product (CNBP) perturbation engines on
$H^\infty_b(B(0, 1))$ (`Complex.HInftyBanachAlg`) and $H^\infty_{\mathbb{R}}(B(0, 1))$
(`Complex.HInftyRealSubalg`):

1. **Open-ball real-symmetric CNBP perturbation** (`Complex.norm_mul_eq_of_isInnerElement`,
   `Complex.exists_cnbp_outer_isUnit_of_norm_sub_lt_real`,
   `Complex.exists_cnbp_mul_isUnit_perturbation_real`): isometry of inner multiplication
   $\|C \cdot v\| = \|v\|$, open-ball stability of Schwarz-symmetric CNBPs under
   $H^\infty_{\mathbb{R}}(B(0, 1))$ perturbations with outer unit factor positive on $(-1, 1)$
   and $\|v\| = \|R\|$, and its additive perturbation corollary for $B + \varepsilon f$.
2. **Suárez's Lemma 4.3 for CNBPs (complex and real-zero)**
   (`Complex.exists_isInvertiblePair_left_norm_sub_lt_of_cnbp`,
   `Complex.exists_isInvertiblePair_real_norm_sub_lt_of_realZero_cnbp`): given a CNBP $B$
   (respectively, a real-zero CNBP $p \in H^\infty_{\mathbb{R}}(B(0, 1))$) and a companion element
   $K$ (respectively, $g \in H^\infty_{\mathbb{R}}(B(0, 1))$), arbitrarily small perturbations of
   $K$ (respectively, $g$ within $H^\infty_{\mathbb{R}}(B(0, 1))$) produce an invertible pair
   keeping $B$ (respectively, $p$) fixed.

## Main declarations

- `Complex.norm_mul_eq_of_isInnerElement`,
  `Complex.exists_cnbp_outer_isUnit_of_norm_sub_lt_real`,
  `Complex.exists_cnbp_mul_isUnit_perturbation_real`
- `Complex.exists_isInvertiblePair_left_norm_sub_lt_of_cnbp`,
  `Complex.exists_isInvertiblePair_real_norm_sub_lt_of_realZero_cnbp`
-/

@[expose] public section

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate

namespace Complex

/-! ### 1. Open-Ball Real-Symmetric CNBP Perturbation -/

section OpenBallRealCNBPPerturbation

/-- Multiplication by any inner element $C \in H^\infty_b(B(0, 1))$ is an isometry:
$\|C \cdot v\| = \|v\|$. -/
theorem norm_mul_eq_of_isInnerElement {C : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hC : IsInnerElement C) (v : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖C * v‖ = ‖v‖ := by
  refine le_antisymm
    ((norm_mul_le C v).trans (by nlinarith [hC.norm_le_one, norm_nonneg v])) ?_
  refine norm_hInfty_le_of_ae_norm_radialBoundaryValue_le (norm_nonneg (C * v)) ?_
  filter_upwards [hC.2, fatouRadialLimitProperty v] with t ⟨LC, hLC, hLC_norm⟩ ⟨Lv, hLv⟩
  have hmul := (hLC.mul hLv).radialBoundaryValue_eq
  rw [hLv.radialBoundaryValue_eq]
  calc ‖Lv‖ = ‖LC‖ * ‖Lv‖ := by rw [hLC_norm, one_mul]
    _ = ‖LC * Lv‖ := (norm_mul LC Lv).symm
    _ = ‖radialBoundaryValue (C * v) t‖ := by rw [hmul]
    _ ≤ ‖C * v‖ := norm_radialBoundaryValue_le_norm (C * v) t

private lemma real_Ioo_constant_sign_of_ne_zero' {F : HInftyRealSubalg}
    (hF : ∀ z : ball (0 : ℂ) 1, F.1.1 z ≠ 0) :
    (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        0 < (F.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re) ∨
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        (F.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re < 0) := by
  let φ : ℝ → ℝ := fun x ↦ (bcfZeroExtend F.1.1 (x : ℂ)).re
  have hφ_cont : ContinuousOn φ (Ioo (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      (F.1.2.continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ hx ↦
        ofReal_mem_ball_of_mem_Ioo hx)
  have hφ_ne : ∀ x ∈ Ioo (-1 : ℝ) 1, φ x ≠ 0 := fun x hx h0 ↦ by
    have hxu := ofReal_mem_ball_of_mem_Ioo hx
    have hre : (F.1.1 ⟨(x : ℂ), hxu⟩).re = 0 := by simpa [φ, bcfZeroExtend_of_mem _ hxu] using h0
    have him : (F.1.1 ⟨(x : ℂ), hxu⟩).im = 0 :=
      isSchwarzSymmetric_iff_forall_Ioo_im_eq_zero.mp F.2 x hx
    exact hF ⟨(x : ℂ), hxu⟩ (Complex.ext hre him)
  have hpre : IsPreconnected (φ '' Ioo (-1 : ℝ) 1) := isPreconnected_Ioo.image φ hφ_cont
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases lt_or_gt_of_ne (hφ_ne 0 h0_mem) with hneg | hpos
  · right; intro x hx
    have hxu := ofReal_mem_ball_of_mem_Ioo hx
    rcases lt_or_gt_of_ne (hφ_ne x hx) with hxneg | hxpos
    · simpa [φ, bcfZeroExtend_of_mem _ hxu] using hxneg
    · exfalso
      obtain ⟨y, hy, hy0⟩ := hpre.Icc_subset ⟨0, h0_mem, rfl⟩ ⟨x, hx, rfl⟩ ⟨hneg.le, hxpos.le⟩
      exact hφ_ne y hy hy0
  · left; intro x hx
    have hxu := ofReal_mem_ball_of_mem_Ioo hx
    rcases lt_or_gt_of_ne (hφ_ne x hx) with hxneg | hxpos
    · exfalso
      obtain ⟨y, hy, hy0⟩ := hpre.Icc_subset ⟨x, hx, rfl⟩ ⟨0, h0_mem, rfl⟩ ⟨hxneg.le, hpos.le⟩
      exact hφ_ne y hy hy0
    · simpa [φ, bcfZeroExtend_of_mem _ hxu] using hxpos

private lemma isInnerElement_schwarzSymmHInfty {C : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hC : IsInnerElement C) : IsInnerElement (schwarzSymmHInfty C) := by
  refine ⟨by rw [norm_schwarzSymmHInfty]; exact hC.1, ?_⟩
  have hmp : MeasurePreserving (Neg.neg : UnitAddCircle → UnitAddCircle) volume volume :=
    Measure.measurePreserving_neg volume
  filter_upwards [hmp.quasiMeasurePreserving.ae hC.2] with t ⟨L, hL, hL_norm⟩
  refine ⟨conj L, ?_, by rwa [norm_conj]⟩
  rw [hasRadialBoundaryLimitAt_iff] at hL ⊢
  have heq : (fun r : ℝ ↦ bcfZeroExtend (schwarzSymmHInfty C).1
        ((r : ℂ) * (AddCircle.toCircle t : ℂ))) =
      fun r : ℝ ↦ conj (bcfZeroExtend C.1 ((r : ℂ) * (AddCircle.toCircle (-t) : ℂ))) := by
    ext r
    rw [schwarzSymmHInfty_def, bcfZeroExtend_schwarzSymm, map_mul, Complex.conj_ofReal]
    have hcirc : conj (AddCircle.toCircle t : ℂ) = (AddCircle.toCircle (-t) : ℂ) := by
      rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
    rw [hcirc]
  rw [heq]
  exact Complex.continuous_conj.continuousAt.tendsto.comp hL

private lemma isOuterElement_algebraMap_mul {c : ℂ} (hc : c ≠ 0)
    {v : HInftyBanachAlg (ball (0 : ℂ) 1)} (hv : IsOuterElement v) :
    IsOuterElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c * v) := by
  rcases hv with ⟨hv_ne, hv_rad, hv_bd_ne, hv_int, hv_jensen⟩
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hrad : ∀ᵐ t : UnitAddCircle ∂volume,
      ∃ L : ℂ, HasRadialBoundaryLimitAt (algebraMap ℂ _ c * v) t L := by
    filter_upwards [hv_rad] with t ⟨L, hL⟩
    exact ⟨c * L, (hasRadialBoundaryLimitAt_algebraMap c t).mul hL⟩
  have hbd_eq : ∀ᵐ t : UnitAddCircle ∂volume,
      radialBoundaryValue (algebraMap ℂ _ c * v) t = c * radialBoundaryValue v t := by
    filter_upwards [hv_rad] with t ⟨L, hL⟩
    rw [((hasRadialBoundaryLimitAt_algebraMap c t).mul hL).radialBoundaryValue_eq,
      hL.radialBoundaryValue_eq]
  have hbd_ne : ∀ᵐ t : UnitAddCircle ∂volume,
      radialBoundaryValue (algebraMap ℂ _ c * v) t ≠ 0 := by
    filter_upwards [hbd_eq, hv_bd_ne] with t heq hne
    rw [heq]; exact mul_ne_zero hc hne
  have hlog_eq : (fun t : UnitAddCircle ↦
        Real.log ‖radialBoundaryValue (algebraMap ℂ _ c * v) t‖) =ᵐ[volume]
      fun t : UnitAddCircle ↦ Real.log ‖c‖ + Real.log ‖radialBoundaryValue v t‖ := by
    filter_upwards [hbd_eq, hv_bd_ne] with t heq hne
    rw [heq, norm_mul, Real.log_mul hc_pos.ne' (norm_ne_zero_iff.mpr hne)]
  refine ⟨fun z ↦ mul_ne_zero hc (hv_ne z), hrad, hbd_ne,
    ((integrable_const (Real.log ‖c‖)).add hv_int).congr hlog_eq.symm, ?_⟩
  rw [integral_congr_ae hlog_eq, integral_add (integrable_const _) hv_int, integral_const,
    probReal_univ, one_smul, ← hv_jensen]
  change Real.log ‖c * v.1 ⟨0, mem_ball_self zero_lt_one⟩‖ = _
  rw [norm_mul, Real.log_mul hc_pos.ne' (norm_ne_zero_iff.mpr (hv_ne _))]

private lemma exists_const_of_norm_le_one_and_inv_norm_le_one
    (w : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ)
    (hw1 : ‖(w : HInftyBanachAlg (ball (0 : ℂ) 1))‖ ≤ 1)
    (hwi1 : ‖((w⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
      HInftyBanachAlg (ball (0 : ℂ) 1))‖ ≤ 1) :
    ∃ α : ℂ, ‖α‖ = 1 ∧
      (w : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) α := by
  have hnorm_eq : ∀ z : ball (0 : ℂ) 1, ‖(w : HInftyBanachAlg (ball (0 : ℂ) 1)).1 z‖ = 1 := by
    intro z
    have hle : ‖(w : HInftyBanachAlg (ball (0 : ℂ) 1)).1 z‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_coe_le_norm _ z).trans hw1
    have hle_i : ‖((w⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
        HInftyBanachAlg (ball (0 : ℂ) 1)).1 z‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_coe_le_norm _ z).trans hwi1
    have hmul : (w : HInftyBanachAlg (ball (0 : ℂ) 1)).1 z *
        ((w⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
          HInftyBanachAlg (ball (0 : ℂ) 1)).1 z = 1 :=
      congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.1 z) w.mul_inv
    have h1 : 1 = ‖(w : HInftyBanachAlg (ball (0 : ℂ) 1)).1 z‖ *
        ‖((w⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
          HInftyBanachAlg (ball (0 : ℂ) 1)).1 z‖ := by
      rw [← norm_mul, hmul, norm_one]
    nlinarith [norm_nonneg ((w : HInftyBanachAlg (ball (0 : ℂ) 1)).1 z)]
  let z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  let α : ℂ := (w : HInftyBanachAlg (ball (0 : ℂ) 1)).1 z₀
  have hmax : IsMaxOn (norm ∘ bcfZeroExtend (w : HInftyBanachAlg (ball (0 : ℂ) 1)).1)
      (ball (0 : ℂ) 1) z₀.1 := fun ζ hζ ↦ by
    change ‖bcfZeroExtend (w : HInftyBanachAlg (ball (0 : ℂ) 1)).1 ζ‖ ≤
      ‖bcfZeroExtend (w : HInftyBanachAlg (ball (0 : ℂ) 1)).1 z₀.1‖
    rw [bcfZeroExtend_of_mem _ hζ, bcfZeroExtend_of_mem _ z₀.2, hnorm_eq ⟨ζ, hζ⟩, hnorm_eq z₀]
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
    (w : HInftyBanachAlg (ball (0 : ℂ) 1)).2 z₀.2 hmax
  refine ⟨α, hnorm_eq z₀, Subtype.ext ?_⟩
  ext z
  have h1 := hconst z.2
  rw [bcfZeroExtend_of_mem _ z.2, bcfZeroExtend_of_mem _ z₀.2] at h1
  simpa [α, Algebra.algebraMap_eq_smul_one] using h1

/-- **Open-ball real-symmetric CNBP perturbation**: for every Schwarz-symmetric CNBP
$B \in H^\infty_{\mathbb{R}}(B(0, 1))$, there exists $\eta > 0$ such that every
$R \in H^\infty_{\mathbb{R}}(B(0, 1))$ with $\|R - B\| < \eta$ factors as $R = C \cdot v$ in
$H^\infty_{\mathbb{R}}(B(0, 1))$ with $C$ a CNBP, $v$ an outer unit satisfying
$\mathrm{Re}\, v(x) > 0$ for all $x \in (-1, 1)$, and $\|v\| = \|R\|$. -/
theorem exists_cnbp_outer_isUnit_of_norm_sub_lt_real
    (B : HInftyRealSubalg) (hB : IsCarlesonNewmanBlaschke B.1) :
    ∃ η : ℝ, 0 < η ∧ ∀ R : HInftyRealSubalg, ‖R - B‖ < η →
      ∃ C v : HInftyRealSubalg,
        IsCarlesonNewmanBlaschke C.1 ∧
        IsOuterElement v.1 ∧
        IsUnit v ∧
        (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
          0 < (v.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re) ∧
        R = C * v ∧
        ‖v‖ = ‖R‖ := by
  obtain ⟨η, hη_pos, hη_le⟩ := exists_pos_le_norm_trivialGleasonLocus_of_cnbp hB
  refine ⟨η, hη_pos, fun R hRB ↦ ?_⟩
  have hR_ne_triv : ∀ φ ∈ trivialGleasonLocus, φ R.1 ≠ 0 := fun φ hφ h0 ↦ by
    have hdiff : ‖φ B.1‖ ≤ ‖R.1 - B.1‖ := by
      rw [show φ B.1 = -(φ (R.1 - B.1)) by rw [map_sub, h0, zero_sub, neg_neg], norm_neg]
      exact norm_character_apply_le φ (R.1 - B.1)
    have hnorm_sub : ‖R.1 - B.1‖ < η := hRB
    linarith [hη_le φ hφ]
  obtain ⟨C₀, v₀, hC₀_in, hv₀_out, hv₀_unit, hC₀_ne, hR_fac⟩ :=
    exists_inner_outer_isUnit_of_forall_trivialGleasonLocus_ne_zero hR_ne_triv
  have hC₀_cnbp : IsCarlesonNewmanBlaschke C₀ :=
    (isCarlesonNewmanBlaschke_iff_forall_trivialGleasonLocus_ne_zero hC₀_in).mpr hC₀_ne
  rcases hv₀_unit with ⟨u₀, hu₀⟩
  let u₀s : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ :=
    Units.map schwarzSymmHInfty.toMonoidHom u₀
  let w : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ := u₀ * u₀s⁻¹
  have hCw : C₀ * (w : HInftyBanachAlg (ball (0 : ℂ) 1)) = schwarzSymmHInfty C₀ := by
    have hsym : C₀ * (u₀ : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        schwarzSymmHInfty C₀ * (u₀s : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
      have h1 := congrArg schwarzSymmHInfty hR_fac
      rw [isSchwarzSymmetric_iff.mp R.2, map_mul, ← hu₀] at h1
      simpa [u₀s, hu₀] using hR_fac.symm.trans h1
    calc C₀ * (w : HInftyBanachAlg (ball (0 : ℂ) 1))
        = (C₀ * (u₀ : HInftyBanachAlg (ball (0 : ℂ) 1))) *
            ((u₀s⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
              HInftyBanachAlg (ball (0 : ℂ) 1)) := by simp [w, mul_assoc]
      _ = schwarzSymmHInfty C₀ * ((u₀s : HInftyBanachAlg (ball (0 : ℂ) 1)) *
            ((u₀s⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
              HInftyBanachAlg (ball (0 : ℂ) 1))) := by rw [hsym, mul_assoc]
      _ = schwarzSymmHInfty C₀ := by rw [u₀s.mul_inv, mul_one]
  have hCs_in : IsInnerElement (schwarzSymmHInfty C₀) := isInnerElement_schwarzSymmHInfty hC₀_in
  have hw_norm : ‖(w : HInftyBanachAlg (ball (0 : ℂ) 1))‖ ≤ 1 := by
    rw [← norm_mul_eq_of_isInnerElement hC₀_in (w : HInftyBanachAlg (ball (0 : ℂ) 1)), hCw]
    exact hCs_in.norm_le_one
  have hwi_norm : ‖((w⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
      HInftyBanachAlg (ball (0 : ℂ) 1))‖ ≤ 1 := by
    have hmul : schwarzSymmHInfty C₀ *
        ((w⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) : HInftyBanachAlg (ball (0 : ℂ) 1)) = C₀ := by
      rw [← hCw, mul_assoc, w.mul_inv, mul_one]
    rw [← norm_mul_eq_of_isInnerElement hCs_in _, hmul]
    exact hC₀_in.norm_le_one
  obtain ⟨α, hα_norm, hw_eq⟩ :=
    exists_const_of_norm_le_one_and_inv_norm_le_one w hw_norm hwi_norm
  have hα_ne : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα_norm]; exact one_ne_zero)
  let β : ℂ := Complex.exp (-(Complex.log α) / 2)
  have hβ_norm : ‖β‖ = 1 := by
    dsimp only [β]
    rw [Complex.norm_exp, show (-(Complex.log α) / 2).re = 0 by
      rw [div_ofNat_re, neg_re, Complex.log_re, hα_norm, Real.log_one, neg_zero, zero_div],
      Real.exp_zero]
  have hβ_ne : β ≠ 0 := Complex.exp_ne_zero _
  have hβ_sq : β ^ 2 = α⁻¹ := by
    dsimp only [β]
    rw [sq, ← Complex.exp_add,
      show -(Complex.log α) / 2 + -(Complex.log α) / 2 = -(Complex.log α) by ring,
      Complex.exp_neg, Complex.exp_log hα_ne]
  have hβ_conj : conj β = β⁻¹ :=
    mul_left_cancel₀ hβ_ne ((by rw [Complex.mul_conj', hβ_norm, Complex.ofReal_one, one_pow] :
      β * conj β = 1).trans (mul_inv_cancel₀ hβ_ne).symm)
  let βc : Circle := ⟨β, mem_sphere_zero_iff_norm.mpr hβ_norm⟩
  let v₁ : HInftyBanachAlg (ball (0 : ℂ) 1) := algebraMap ℂ _ β * v₀
  let C₁ : HInftyBanachAlg (ball (0 : ℂ) 1) := algebraMap ℂ _ β⁻¹ * C₀
  have hv₀_eq_α : v₀ = algebraMap ℂ _ α * schwarzSymmHInfty v₀ := by
    have h1 : (w : HInftyBanachAlg (ball (0 : ℂ) 1)) *
        (u₀s : HInftyBanachAlg (ball (0 : ℂ) 1)) = (u₀ : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
      simp [w, mul_assoc]
    rw [hw_eq] at h1; simpa [u₀s, hu₀] using h1.symm
  have hv₁_symm : IsSchwarzSymmetric v₁ := by
    rw [isSchwarzSymmetric_iff]
    have hv₀s : schwarzSymmHInfty v₀ = algebraMap ℂ _ α⁻¹ * v₀ := by
      calc schwarzSymmHInfty v₀
          = algebraMap ℂ _ (α⁻¹ * α) * schwarzSymmHInfty v₀ := by
            rw [inv_mul_cancel₀ hα_ne, map_one, one_mul]
        _ = algebraMap ℂ _ α⁻¹ * (algebraMap ℂ _ α * schwarzSymmHInfty v₀) := by
            rw [map_mul, mul_assoc]
        _ = algebraMap ℂ _ α⁻¹ * v₀ := by rw [← hv₀_eq_α]
    have hmap_β : schwarzSymmHInfty (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) β) =
        algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (conj β) := by
      apply Subtype.ext; ext z; simp [Algebra.algebraMap_eq_smul_one]
    dsimp only [v₁]
    rw [map_mul, hmap_β, hv₀s, ← mul_assoc, ← map_mul, hβ_conj, ← hβ_sq, sq,
      inv_mul_cancel_left₀ hβ_ne]
  have hC₁v₁ : R.1 = C₁ * v₁ := by
    dsimp only [C₁, v₁]
    calc R.1 = C₀ * v₀ := hR_fac
      _ = algebraMap ℂ _ (β⁻¹ * β) * (C₀ * v₀) := by rw [inv_mul_cancel₀ hβ_ne, map_one, one_mul]
      _ = (algebraMap ℂ _ β⁻¹ * C₀) * (algebraMap ℂ _ β * v₀) := by rw [map_mul]; ring
  have hv₁_unit : IsUnit v₁ :=
    (IsUnit.map (algebraMap ℂ _) (isUnit_iff_ne_zero.mpr hβ_ne)).mul ⟨u₀, hu₀⟩
  have hC₁_symm : IsSchwarzSymmetric C₁ := by
    rcases hv₁_unit with ⟨u₁, hu₁⟩
    rw [isSchwarzSymmetric_iff]
    have hmul : C₁ * (u₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) = R.1 := hu₁ ▸ hC₁v₁.symm
    have hmap := congrArg schwarzSymmHInfty hmul
    rw [map_mul, isSchwarzSymmetric_iff.mp R.2, hu₁, isSchwarzSymmetric_iff.mp hv₁_symm,
      ← hu₁] at hmap
    calc schwarzSymmHInfty C₁
        = schwarzSymmHInfty C₁ * ((u₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) *
            ((u₁⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
              HInftyBanachAlg (ball (0 : ℂ) 1))) := by rw [u₁.mul_inv, mul_one]
      _ = (schwarzSymmHInfty C₁ * (u₁ : HInftyBanachAlg (ball (0 : ℂ) 1))) *
            ((u₁⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
              HInftyBanachAlg (ball (0 : ℂ) 1)) := by rw [mul_assoc]
      _ = (C₁ * (u₁ : HInftyBanachAlg (ball (0 : ℂ) 1))) *
            ((u₁⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
              HInftyBanachAlg (ball (0 : ℂ) 1)) := by rw [hmap, hmul]
      _ = C₁ := by rw [mul_assoc, u₁.mul_inv, mul_one]
  have hv₁_out : IsOuterElement v₁ := isOuterElement_algebraMap_mul hβ_ne hv₀_out
  have hC₁_cnbp : IsCarlesonNewmanBlaschke C₁ :=
    (isInterpolatingBlaschkeElement_algebraMap βc⁻¹).isCarlesonNewmanBlaschke.mul hC₀_cnbp
  let C_r : HInftyRealSubalg := ⟨C₁, hC₁_symm⟩
  let v_r : HInftyRealSubalg := ⟨v₁, hv₁_symm⟩
  have hvr_unit : IsUnit v_r := (isUnit_hInftyRealSubalg_iff v_r).mpr hv₁_unit
  rcases real_Ioo_constant_sign_of_ne_zero' (F := v_r) hv₁_out.apply_ne_zero with hpos | hneg
  · refine ⟨C_r, v_r, hC₁_cnbp, hv₁_out, hvr_unit, hpos, Subtype.ext hC₁v₁, ?_⟩
    change ‖v₁‖ = ‖R.1‖
    rw [hC₁v₁, norm_mul_eq_of_isInnerElement hC₁_cnbp.isInnerElement]
  · refine ⟨-C_r, -v_r, ?_, ?_, hvr_unit.neg, fun x hx ↦ ?_, Subtype.ext ?_, ?_⟩
    · have heq : (-C_r).1 = algebraMap ℂ _ ((-1 : Circle) : ℂ) * C₁ := by
        apply Subtype.ext; ext z; simp [C_r, Algebra.algebraMap_eq_smul_one]
      rw [heq]
      exact (isInterpolatingBlaschkeElement_algebraMap (-1)).isCarlesonNewmanBlaschke.mul hC₁_cnbp
    · have heq : (-v_r).1 = algebraMap ℂ _ (-1 : ℂ) * v₁ := by
        apply Subtype.ext; ext z; simp [v_r, Algebra.algebraMap_eq_smul_one]
      rw [heq]
      exact isOuterElement_algebraMap_mul (by norm_num) hv₁_out
    · have h : ((-v_r).1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re =
          -(v_r.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re := rfl
      rw [h]; linarith [hneg x hx]
    · change R.1 = (-C₁) * (-v₁); rw [neg_mul_neg]; exact hC₁v₁
    · change ‖-v₁‖ = ‖R.1‖
      rw [norm_neg, hC₁v₁, norm_mul_eq_of_isInnerElement hC₁_cnbp.isInnerElement]

/-- Real-symmetric additive perturbation corollary: for every Schwarz-symmetric CNBP
$B \in H^\infty_{\mathbb{R}}(B(0, 1))$ and every $f \in H^\infty_{\mathbb{R}}(B(0, 1))$,
sufficiently small real perturbations $B + \varepsilon f$ factor as $C \cdot v$ in
$H^\infty_{\mathbb{R}}(B(0, 1))$ with $C$ a CNBP, $v$ an outer unit positive on $(-1, 1)$, and
$\|v\| = \|B + \varepsilon f\|$. -/
theorem exists_cnbp_mul_isUnit_perturbation_real
    (B f : HInftyRealSubalg) (hB : IsCarlesonNewmanBlaschke B.1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| < ε₀ →
      ∃ C v : HInftyRealSubalg,
        IsCarlesonNewmanBlaschke C.1 ∧
        IsOuterElement v.1 ∧
        IsUnit v ∧
        (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
          0 < (v.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re) ∧
        B + ε • f = C * v ∧
        ‖v‖ = ‖B + ε • f‖ := by
  obtain ⟨η, hη_pos, hη⟩ := exists_cnbp_outer_isUnit_of_norm_sub_lt_real B hB
  have hden : 0 < ‖f‖ + 1 := by linarith [norm_nonneg f]
  refine ⟨η / (‖f‖ + 1), div_pos hη_pos hden, fun ε hε ↦ hη (B + ε • f) ?_⟩
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  calc |ε| * ‖f‖ ≤ |ε| * (‖f‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)
    _ < (η / (‖f‖ + 1)) * (‖f‖ + 1) := mul_lt_mul_of_pos_right hε hden
    _ = η := div_mul_cancel₀ η hden.ne'

end OpenBallRealCNBPPerturbation

/-! ### 2. Suárez's Lemma 4.3 for CNBPs (Complex and Real-Zero) -/

section SuarezCNBPPerturbation

private lemma norm_apply_sub_apply_le_of_hInfty (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    (z a : ball (0 : ℂ) 1) :
    ‖f.1 z - f.1 a‖ ≤ 2 * (‖f‖ + 1) * TauCeti.pseudoHyperbolicExpr z.1 a.1 := by
  let L : ℝ := ‖f‖ + 1
  have hL_pos : 0 < L := by dsimp only [L]; linarith [norm_nonneg f]
  let g : ℂ → ℂ := fun w ↦ (L : ℂ)⁻¹ * bcfZeroExtend f.1 w
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := f.2.const_mul _
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w _ ↦ by
    rw [mem_ball_zero_iff]; dsimp only [g]
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hL_pos.le, ← div_eq_inv_mul, div_lt_one hL_pos]
    exact (norm_bcfZeroExtend_le_norm f w).trans_lt (by dsimp only [L]; linarith)
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg_diff hg_maps z.2 a.2
  have hgz : ‖g z.1‖ < 1 := mem_ball_zero_iff.mp (hg_maps z.2)
  have hga : ‖g a.1‖ < 1 := mem_ball_zero_iff.mp (hg_maps a.2)
  have hden_pos :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hgz.le hga
  have hden_le : ‖1 - starRingEnd ℂ (g a.1) * g z.1‖ ≤ 2 :=
    (norm_sub_le 1 _).trans (by
      rw [norm_one, norm_mul, norm_conj]
      linarith [mul_le_mul hga.le hgz.le (norm_nonneg _) zero_le_one])
  have hg_diff_le : ‖g z.1 - g a.1‖ ≤ 2 * TauCeti.pseudoHyperbolicExpr z.1 a.1 := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_le_iff₀ hden_pos] at hsp
    calc ‖g z.1 - g a.1‖ ≤ TauCeti.pseudoHyperbolicExpr z.1 a.1 *
            ‖1 - starRingEnd ℂ (g a.1) * g z.1‖ := hsp
      _ ≤ TauCeti.pseudoHyperbolicExpr z.1 a.1 * 2 :=
          mul_le_mul_of_nonneg_left hden_le (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      _ = 2 * TauCeti.pseudoHyperbolicExpr z.1 a.1 := mul_comm _ _
  have hfg : ‖f.1 z - f.1 a‖ = L * ‖g z.1 - g a.1‖ := by
    dsimp only [g]
    rw [bcfZeroExtend_of_mem f.1 z.2, bcfZeroExtend_of_mem f.1 a.2, ← mul_sub, norm_mul,
      norm_inv, Complex.norm_of_nonneg hL_pos.le, ← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
  rw [hfg]
  calc L * ‖g z.1 - g a.1‖ ≤ L * (2 * TauCeti.pseudoHyperbolicExpr z.1 a.1) :=
        mul_le_mul_of_nonneg_left hg_diff_le hL_pos.le
    _ = 2 * L * TauCeti.pseudoHyperbolicExpr z.1 a.1 := by ring

private lemma exists_countable_uniformlySeparated_of_isInterpolatingBlaschke
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsInterpolatingBlaschkeElement B) :
    ∃ (ι : Type) (_ : Countable ι) (u : Circle) (z : ι → ℂ) (hz : IsUniformlySeparatedSeq z),
      B = blaschkeSeqHInfty u hz.isBlaschkeSeq := by
  rcases hB with ⟨u, s, hs, rfl⟩ | ⟨u, z, hz, rfl⟩
  · classical
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    let z : Fin (Fintype.card s) → ℂ := fun i ↦ (e i).1
    have hz_ball : ∀ i, z i ∈ ball (0 : ℂ) 1 := fun i ↦
      mem_ball_zero_iff.mpr (hs (e i).1 (Finset.mem_val.mpr (e i).2))
    have hz_inj : Function.Injective z := fun i j hij ↦ e.injective (Subtype.ext hij)
    have hz := isUniformlySeparatedSeq_of_finite_of_injective hz_ball hz_inj
    obtain ⟨u', hA', heq⟩ := blaschkeSeqHInfty_eq_finiteBlaschkeHInfty 1 hz.isBlaschkeSeq
    have hmap : Finset.univ.val.map z = s.val := by
      have himg : (Finset.univ.image z) = s := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, z]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
      have hval : (Finset.univ.image z).val = s.val := congrArg Finset.val himg
      rw [← hval, Finset.image_val, Multiset.dedup_eq_self.mpr (Finset.univ.nodup.map hz_inj)]
    let v : Circle := u * u'⁻¹
    refine ⟨Fin (Fintype.card s), inferInstance, v, z, hz, Subtype.ext ?_⟩
    ext w
    have h1 := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.1 w) heq
    simp only [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Circle.coe_one, one_mul,
      coe_finiteBlaschkeHInfty_apply, blaschkeProduct_def, hmap] at h1 ⊢
    rw [h1]
    have hcoe : (v : ℂ) * (u' : ℂ) = (u : ℂ) := by
      dsimp only [v]
      rw [Circle.coe_mul, mul_assoc, Circle.coe_inv_eq_conj, mul_comm (conj (u' : ℂ)),
        Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow, mul_one]
    calc (u : ℂ) * (Multiset.map (fun a ↦ blaschkeFactor a w.1) s.val).prod
        = ((v : ℂ) * (u' : ℂ)) * (Multiset.map (fun a ↦ blaschkeFactor a w.1) s.val).prod := by
          rw [hcoe]
      _ = (v : ℂ) * ((u' : ℂ) * (Multiset.map (fun a ↦ blaschkeFactor a w.1) s.val).prod) := by ring
  · exact ⟨ℕ, inferInstance, u, z, hz, rfl⟩

private lemma list_prod_eq_fin_prod {α : Type*} [CommMonoid α] (L : List α) :
    L.prod = ∏ j : Fin L.length, L.get j := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, ih]
    exact (Fin.prod_univ_succ (fun j : Fin (l.length + 1) ↦ (a :: l).get j)).symm

private lemma exists_cnbp_sep_family {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsCarlesonNewmanBlaschke B) :
    ∃ (M : ℕ) (S : Fin M → Set ℂ) (δ : ℝ) (hS : ∀ j : Fin M, S j ⊆ ball (0 : ℂ) 1),
      0 < δ ∧ δ ≤ 1 ∧
      (∀ (j : Fin M) (a : ℂ) (ha : a ∈ S j), B.1 ⟨a, hS j ha⟩ = 0) ∧
      (∀ j : Fin M, ∀ F : Finset ℂ, (↑F : Set ℂ) ⊆ S j → ∀ a ∈ F,
        δ ≤ ∏ b ∈ F.erase a, TauCeti.pseudoHyperbolicExpr b a) ∧
      (∀ r : ℝ, 0 < r → ∀ z : ball (0 : ℂ) 1,
        (∀ j : Fin M, ∀ a ∈ S j, r ≤ TauCeti.pseudoHyperbolicExpr z.1 a) →
        (Real.exp (-((8 + 232 * Real.log (1 / δ)) / r))) ^ M ≤ ‖B.1 z‖) := by
  classical
  rcases hB with ⟨L, hL_interp, hB_prod⟩
  let M : ℕ := L.length
  have hget : ∀ j : Fin M, IsInterpolatingBlaschkeElement (L.get j) :=
    fun j ↦ hL_interp (L.get j) (List.get_mem L j)
  choose ι hι u z hz hLj using fun j : Fin M ↦
    exists_countable_uniformlySeparated_of_isInterpolatingBlaschke (hget j)
  choose δj hδj_pos hsepj using fun j : Fin M ↦ (hz j).2
  let S : Fin M → Set ℂ := fun j ↦ Set.range (z j)
  have hS_ball : ∀ j : Fin M, S j ⊆ ball (0 : ℂ) 1 := by
    rintro j _ ⟨k, rfl⟩; exact (hz j).1 k
  have hB_finprod : ∀ w : ball (0 : ℂ) 1,
      B.1 w = ∏ j : Fin M, (blaschkeSeqHInfty (u j) (hz j).isBlaschkeSeq).1 w := by
    intro w
    rw [hB_prod, list_prod_eq_fin_prod L,
      Finset.prod_congr rfl fun j _ ↦ hLj j]
    induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty => rfl
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has]
      change (blaschkeSeqHInfty (u a) (hz a).isBlaschkeSeq).1 w *
        (∏ j ∈ s, blaschkeSeqHInfty (u j) (hz j).isBlaschkeSeq).1 w = _
      rw [ih]
  by_cases hM0 : M = 0
  · refine ⟨M, S, 1, hS_ball, zero_lt_one, le_rfl,
      fun j ↦ Fin.elim0 (hM0 ▸ j), fun j ↦ Fin.elim0 (hM0 ▸ j), fun r _ w _ ↦ ?_⟩
    rw [hM0, pow_zero, hB_finprod w]
    have hempty : IsEmpty (Fin M) := ⟨fun j ↦ Fin.elim0 (hM0 ▸ j)⟩
    rw [Fintype.prod_empty, norm_one]
  · have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hM0⟩⟩
    let δ : ℝ := Finset.univ.inf' hne (fun j : Fin M ↦ min (δj j) 1)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ lt_min (hδj_pos j) zero_lt_one
    have hδ_le1 : δ ≤ 1 := by
      obtain ⟨j₀, hj₀⟩ := hne
      exact (Finset.inf'_le (fun j : Fin M ↦ min (δj j) 1) hj₀).trans (min_le_right _ _)
    have hδ_le : ∀ j : Fin M, δ ≤ δj j := fun j ↦
      (Finset.inf'_le (fun j : Fin M ↦ min (δj j) 1) (Finset.mem_univ j)).trans (min_le_left _ _)
    refine ⟨M, S, δ, hS_ball, hδ_pos, hδ_le1, ?_, ?_, ?_⟩
    · intro j a ha
      rw [hB_finprod]; rcases ha with ⟨k, rfl⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        ((coe_blaschkeSeqHInfty_eq_zero_iff (u j) (hz j).isBlaschkeSeq _).mpr ⟨k, rfl⟩)
    · intro j F hFS a haF
      rcases hFS haF with ⟨k, hzk⟩
      obtain ⟨hm, hge⟩ := hsepj j k
      have hlift : ∀ b ∈ F.erase a, ∃ i : {i : ι j // i ≠ k}, z j i.1 = b := fun b hb ↦ by
        rcases hFS (Finset.mem_of_mem_erase hb) with ⟨i, rfl⟩
        exact ⟨⟨i, fun hik ↦ (Finset.ne_of_mem_erase hb) (by rw [hik, hzk])⟩, rfl⟩
      choose lift hlift_eq using fun b : F.erase a ↦ hlift b.1 b.2
      have hlift_inj : Function.Injective lift := fun b₁ b₂ h ↦ Subtype.ext (by
        rw [← hlift_eq b₁, ← hlift_eq b₂, h])
      let T : Finset {i : ι j // i ≠ k} := Finset.univ.image lift
      have hprod_eq : ∏ b ∈ F.erase a, TauCeti.pseudoHyperbolicExpr b a =
          ∏ i ∈ T, TauCeti.pseudoHyperbolicExpr (z j i.1) (z j k) := by
        rw [Finset.prod_image (fun x _ y _ h ↦ hlift_inj h), ← Finset.prod_coe_sort (F.erase a)]
        exact Finset.prod_congr rfl fun b _ ↦ by rw [hlift_eq b, hzk]
      rw [hprod_eq]
      have hle_T : ∏' i : {i : ι j // i ≠ k}, TauCeti.pseudoHyperbolicExpr (z j i.1) (z j k) ≤
          ∏ i ∈ T, TauCeti.pseudoHyperbolicExpr (z j i.1) (z j k) :=
        le_of_tendsto hm.hasProd <| by
          filter_upwards [Filter.eventually_ge_atTop T] with s hTs
          exact Finset.prod_le_prod_of_subset_of_le_one₀ hTs
            (fun i _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
            (fun i _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
              (mem_ball_zero_iff.mp ((hz j).1 i.1)) (mem_ball_zero_iff.mp ((hz j).1 k))).le)
      exact ((hδ_le j).trans hge).trans hle_T
    · intro r hr w hfar
      rw [hB_finprod w, norm_prod]
      have hfac : ∀ j ∈ (Finset.univ : Finset (Fin M)),
          Real.exp (-((8 + 232 * Real.log (1 / δ)) / r)) ≤
            ‖(blaschkeSeqHInfty (u j) (hz j).isBlaschkeSeq).1 w‖ := fun j _ ↦
        exp_le_norm_blaschkeSeqHInfty_of_sep (u j) hδ_pos hδ_le1 hr (hz j).1
          (fun k ↦ ⟨(hsepj j k).1, (hδ_le j).trans (hsepj j k).2⟩)
          (fun k ↦ hfar j (z j k) ⟨k, rfl⟩)
      calc (Real.exp (-((8 + 232 * Real.log (1 / δ)) / r))) ^ M
          = ∏ _j : Fin M, Real.exp (-((8 + 232 * Real.log (1 / δ)) / r)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ j : Fin M, ‖(blaschkeSeqHInfty (u j) (hz j).isBlaschkeSeq).1 w‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hfac

private lemma isInvertiblePair_of_cnbp_zero_lowerBound
    {B K₁ : HInftyBanachAlg (ball (0 : ℂ) 1)} {M : ℕ} {S : Fin M → Set ℂ} {δ c : ℝ}
    (hc : 0 < c) (hS : ∀ j : Fin M, S j ⊆ ball (0 : ℂ) 1)
    (hB_far : ∀ r : ℝ, 0 < r → ∀ z : ball (0 : ℂ) 1,
      (∀ j : Fin M, ∀ a ∈ S j, r ≤ TauCeti.pseudoHyperbolicExpr z.1 a) →
      (Real.exp (-((8 + 232 * Real.log (1 / δ)) / r))) ^ M ≤ ‖B.1 z‖)
    (hK₁_lo : ∀ (j : Fin M) (a : ℂ) (ha : a ∈ S j), c ≤ ‖K₁.1 ⟨a, hS j ha⟩‖) :
    Ring.IsInvertiblePair B K₁ := by
  let L : ℝ := ‖K₁‖ + 1
  have hL_pos : 0 < L := by dsimp only [L]; linarith [norm_nonneg K₁]
  let r : ℝ := min (1 / 2) (c / (4 * L))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  let τ : ℝ := min (c / 2) ((Real.exp (-((8 + 232 * Real.log (1 / δ)) / r))) ^ M)
  have hτ_pos : 0 < τ := lt_min (half_pos hc) (pow_pos (Real.exp_pos _) M)
  refine CoronaWolff.isInvertiblePair_of_coronaPair_lowerBound hτ_pos fun z ↦ ?_
  by_cases hnear : ∃ j : Fin M, ∃ a ∈ S j, TauCeti.pseudoHyperbolicExpr z.1 a < r
  · rcases hnear with ⟨j, a, ha, hdist⟩
    have hlip := norm_apply_sub_apply_le_of_hInfty K₁ z ⟨a, hS j ha⟩
    have h2Lr : 2 * L * r ≤ c / 2 := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (c / (4 * L)))
        (by positivity : 0 ≤ 2 * L)
      have hsimp : 2 * L * (c / (4 * L)) = c / 2 := by field_simp [hL_pos.ne']; ring
      linarith
    have hdiff_lt : ‖K₁.1 z - K₁.1 ⟨a, hS j ha⟩‖ < c / 2 :=
      hlip.trans_lt ((mul_lt_mul_of_pos_left hdist (by positivity)).trans_le h2Lr)
    have htri := norm_sub_norm_le (K₁.1 ⟨a, hS j ha⟩) (K₁.1 z)
    rw [norm_sub_rev] at htri
    exact (min_le_left _ _).trans (by linarith [hK₁_lo j a ha, norm_nonneg (B.1 z)])
  · push Not at hnear
    exact (min_le_right _ _).trans (by linarith [hB_far r hr_pos z hnear, norm_nonneg (K₁.1 z)])

/-- **Complex Suárez CNBP Perturbation (Lemma 4.3)**: for every Carleson--Newman Blaschke product
$B \in H^\infty_b(B(0, 1))$, every $K \in H^\infty_b(B(0, 1))$, and every $\varepsilon > 0$, there
exists $K_1 \in H^\infty_b(B(0, 1))$ with $\|K - K_1\| < \varepsilon$ such that $(B, K_1)$ is an
invertible pair in $H^\infty_b(B(0, 1))$. -/
theorem exists_isInvertiblePair_left_norm_sub_lt_of_cnbp
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsCarlesonNewmanBlaschke B)
    (K : HInftyBanachAlg (ball (0 : ℂ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₁ : HInftyBanachAlg (ball (0 : ℂ) 1),
      ‖K - K₁‖ < ε ∧ Ring.IsInvertiblePair B K₁ := by
  obtain ⟨M, S, δ, hS_ball, hδ0, _, _, hS_sep, hB_far⟩ := exists_cnbp_sep_family hB
  obtain ⟨K₁, hK₁_dist, hK₁_lo⟩ :=
    exists_perturb_explicit_lowerBound_on_iUnion hδ0 hS_ball hS_sep K hε
  refine ⟨K₁, by rwa [norm_sub_rev],
    isInvertiblePair_of_cnbp_zero_lowerBound (perturbLowerBound_pos M hδ0 hε)
      hS_ball hB_far hK₁_lo⟩

private lemma exists_real_perturb_lowerBound_on_iUnion {K : ℕ} {S : Fin K → Set ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hS : ∀ i, S i ⊆ ball (0 : ℂ) 1)
    (hS_real : ∀ i, ∀ a ∈ S i, a.im = 0)
    (hsep : ∀ i : Fin K, ∀ F : Finset ℂ, (↑F : Set ℂ) ⊆ S i → ∀ a ∈ F,
      δ ≤ ∏ b ∈ F.erase a, TauCeti.pseudoHyperbolicExpr b a)
    (g : HInftyRealSubalg) {η : ℝ} (hη : 0 < η) :
    ∃ G : HInftyRealSubalg,
      ‖G - g‖ < η ∧
      ∀ (i : Fin K) (a : ℂ) (ha : a ∈ S i),
        perturbLowerBound K δ η ≤ ‖G.1.1 ⟨a, hS i ha⟩‖ := by
  classical
  induction K generalizing g η with
  | zero => exact ⟨g, by simpa using hη, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨g₁, hg₁_dist, hg₁_lo⟩ := ih (S := fun i : Fin m ↦ S i.castSucc)
      (fun i ↦ hS i.castSucc) (fun i ↦ hS_real i.castSucc) (fun i ↦ hsep i.castSucc) g (half_pos hη)
    let c₁ : ℝ := perturbLowerBound m δ (η / 2)
    have hc₁ : 0 < c₁ := perturbLowerBound_pos m hδ (half_pos hη)
    let S_last := S (Fin.last m)
    let C_J : ℝ := 2 * Real.exp 2 / δ ^ 5
    have hCJ_pos : 0 < C_J := by dsimp only [C_J]; positivity
    let η₂ : ℝ := min (η / 2) (c₁ / 2)
    have hη₂ : 0 < η₂ := lt_min (half_pos hη) (half_pos hc₁)
    let M₂ : ℝ := η₂ / (2 * C_J)
    have hM₂ : 0 < M₂ := by dsimp only [M₂]; positivity
    let w : ℂ → ℂ := fun a ↦
      if ha : a ∈ ball (0 : ℂ) 1 then
        if ‖g₁.1.1 ⟨a, ha⟩‖ < M₂ / 2 then (M₂ : ℂ) else 0
      else 0
    have hw_bd : ∀ a ∈ S_last, ‖w a‖ ≤ M₂ := fun a ha ↦ by
      dsimp only [w]
      rw [dite_eq_left_of_eq_true (eq_true (hS (Fin.last m) ha))]
      split_ifs
      · rw [Complex.norm_of_nonneg hM₂.le]
      · rw [norm_zero]; exact hM₂.le
    have hw_real : ∀ a : ℂ, conj (w a) = w a := fun a ↦ by dsimp only [w]; split_ifs <;> simp
    obtain ⟨h, hh_eq, hh_norm⟩ := exists_hInfty_apply_eq_of_finset_prod_ge
      (hS (Fin.last m)) hδ hM₂.le (hsep (Fin.last m)) hw_bd
    let h_symm : HInftyRealSubalg :=
      ⟨(1 / 2 : ℝ) • (h + schwarzSymmHInfty h), by
        rw [mem_HInftyRealSubalg_iff, isSchwarzSymmetric_iff, map_smul, map_add,
          schwarzSymmHInfty_schwarzSymmHInfty, add_comm]⟩
    have hh_symm_norm : ‖h_symm‖ ≤ ‖h‖ := by
      change ‖(1 / 2 : ℝ) • (h + schwarzSymmHInfty h)‖ ≤ ‖h‖
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have htri := norm_add_le h (schwarzSymmHInfty h)
      rw [norm_schwarzSymmHInfty] at htri; linarith
    have hh_symm_lt : ‖h_symm‖ < η₂ := by
      have hCJ_M₂ : (2 * Real.exp 2 / δ ^ 5) * M₂ = η₂ / 2 := by
        dsimp only [M₂, C_J]; field_simp [hCJ_pos.ne']
      linarith
    have hh_symm_eq : ∀ (a : ℂ) (ha : a ∈ S_last),
        h_symm.1.1 ⟨a, hS (Fin.last m) ha⟩ = w a := fun a ha ↦ by
      have hpt : (⟨conj a, conj_mem_ball_zero_one (hS (Fin.last m) ha)⟩ : ball (0 : ℂ) 1) =
          ⟨a, hS (Fin.last m) ha⟩ :=
        Subtype.ext (Complex.conj_eq_iff_im.mpr (hS_real (Fin.last m) a ha))
      change (1 / 2 : ℝ) • (h.1 ⟨a, hS (Fin.last m) ha⟩ +
        (schwarzSymmHInfty h).1 ⟨a, hS (Fin.last m) ha⟩) = w a
      rw [coe_schwarzSymmHInfty_apply, hpt, hh_eq a ha, hw_real a, Complex.real_smul]
      push_cast; ring
    refine ⟨g₁ + h_symm, ?_, ?_⟩
    · calc ‖(g₁ + h_symm) - g‖
          = ‖(g₁ - g) + h_symm‖ := by congr 1; ring
        _ ≤ ‖g₁ - g‖ + ‖h_symm‖ := norm_add_le _ _
        _ < η / 2 + η / 2 := by linarith [min_le_left (η / 2) (c₁ / 2)]
        _ = η := add_halves η
    · intro i; rw [perturbLowerBound_succ]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · intro a ha
        change min (c₁ / 2) (M₂ / 2) ≤
          ‖g₁.1.1 ⟨a, hS (Fin.last m) ha⟩ + h_symm.1.1 ⟨a, hS (Fin.last m) ha⟩‖
        rw [hh_symm_eq a ha]; dsimp only [w]
        rw [dite_eq_left_of_eq_true (eq_true (hS (Fin.last m) ha))]
        split_ifs with hlt
        · have htri := norm_sub_le (g₁.1.1 ⟨a, hS (Fin.last m) ha⟩ + (M₂ : ℂ))
            (g₁.1.1 ⟨a, hS (Fin.last m) ha⟩)
          rw [add_sub_cancel_left, Complex.norm_of_nonneg hM₂.le] at htri
          exact (min_le_right _ _).trans (by linarith)
        · rw [add_zero]; exact (min_le_right _ _).trans (le_of_not_gt hlt)
      · intro a ha
        change min (c₁ / 2) (M₂ / 2) ≤
          ‖g₁.1.1 ⟨a, hS j.castSucc ha⟩ + h_symm.1.1 ⟨a, hS j.castSucc ha⟩‖
        have htri := norm_sub_le (g₁.1.1 ⟨a, hS j.castSucc ha⟩ + h_symm.1.1 ⟨a, hS j.castSucc ha⟩)
          (h_symm.1.1 ⟨a, hS j.castSucc ha⟩)
        rw [add_sub_cancel_right] at htri
        have hhb : ‖h_symm.1.1 ⟨a, hS j.castSucc ha⟩‖ ≤ ‖h_symm‖ :=
          BoundedContinuousFunction.norm_coe_le_norm h_symm.1.1 _
        exact (min_le_left _ _).trans (by linarith [hg₁_lo j a ha, min_le_right (η / 2) (c₁ / 2)])

/-- **Real-Zero Suárez CNBP Perturbation**: for every real-zero Carleson--Newman Blaschke product
$p \in H^\infty_{\mathbb{R}}(B(0, 1))$, every $g \in H^\infty_{\mathbb{R}}(B(0, 1))$, and every
$\varepsilon > 0$, there exists $G \in H^\infty_{\mathbb{R}}(B(0, 1))$ with
$\|G - g\| < \varepsilon$ such that $(G, p)$ is an invertible pair in
$H^\infty_{\mathbb{R}}(B(0, 1))$ (keeping $p$ fixed). -/
theorem exists_isInvertiblePair_real_norm_sub_lt_of_realZero_cnbp
    (p : HInftyRealSubalg) (hp : IsCarlesonNewmanBlaschke p.1)
    (hreal : ∀ z : ball (0 : ℂ) 1, p.1.1 z = 0 → z.1.im = 0)
    (g : HInftyRealSubalg) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : HInftyRealSubalg, ‖G - g‖ < ε ∧ Ring.IsInvertiblePair G p := by
  obtain ⟨M, S, δ, hS_ball, hδ0, _, hS_zero, hS_sep, hp_far⟩ := exists_cnbp_sep_family hp
  have hS_real : ∀ j : Fin M, ∀ a ∈ S j, a.im = 0 := fun j a ha ↦
    hreal ⟨a, hS_ball j ha⟩ (hS_zero j a ha)
  obtain ⟨G, hG_dist, hG_lo⟩ :=
    exists_real_perturb_lowerBound_on_iUnion hδ0 hS_ball hS_real hS_sep g hε
  have hinv_pG : Ring.IsInvertiblePair p.1 G.1 :=
    isInvertiblePair_of_cnbp_zero_lowerBound (perturbLowerBound_pos M hδ0 hε)
      hS_ball hp_far hG_lo
  have hinv_Gp : Ring.IsInvertiblePair G.1 p.1 := by
    rcases hinv_pG with ⟨a, b, hab⟩
    exact ⟨b, a, by rw [add_comm]; exact hab⟩
  exact ⟨G, hG_dist, isInvertiblePair_hInftyRealSubalg_iff.mpr hinv_Gp⟩

end SuarezCNBPPerturbation

end Complex
