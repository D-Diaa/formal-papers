/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.PlanarHomogeneousPoincare
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Unit-Square Poincaré–Sobolev Estimates and Polar Sector Charts on Planar Annuli

This module establishes the reference $(r', r)$ Poincaré–Sobolev inequality ($r' = 2r/(2-r)$ for
$1 < r < 2$) on the open unit square $Q(0, 1) \subseteq \mathbb{R}^2$
(`PaperLib.Analysis.Sobolev.Planar`), isometric Sobolev pullback bridges between `Planar` and
`WithLp 2 (ℝ × ℝ)`, and the four-quadrant rotated open sector cover and explicit polar
diffeomorphism atlas on the normalized annulus $A(0, 1, \rho) = \{1 < \|z\| < \rho\}$. All
definitions and theorems in this file are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Analysis.Sobolev.w1p_pullback_planarEquiv`,
  `PaperLib.Analysis.Sobolev.norm_w1p_gradient_eq_homogeneousW1qSeminorm`: isometric $W^{1,p}$
  pullback across `PaperLib.Analysis.Sobolev.planarEquiv` and identification of the $W^{1,q}$
  gradient norm with `homogeneousW1qSeminorm`.
* `PaperLib.Analysis.Sobolev.exists_unitSquare_poincare_sobolev`,
  `PaperLib.Analysis.Sobolev.integrableOn_rpow_sub_of_inHomogeneousW1q_unitSquare`: reference
  $(r', r)$ Poincaré–Sobolev inequality and $L^{r'}$ integrability on $Q(0, 1)$ for $1 < r < 2$.
* `PaperLib.Analysis.Sobolev.annulusSector₀`, `PaperLib.Analysis.Sobolev.rotQuad`,
  `PaperLib.Analysis.Sobolev.annulusSectorQuad`, `PaperLib.Analysis.Sobolev.annulusOverlapBall`:
  four-quadrant rotated open sector cover of $A(0, 1, \rho)$ and overlap discs of uniform radius
  $(c_0 - 1)/16$.
* `PaperLib.Analysis.Sobolev.polarChart`, `PaperLib.Analysis.Sobolev.polarInv`,
  `PaperLib.Analysis.Sobolev.inHomogeneousW1q_comp_polarChart`,
  `PaperLib.Analysis.Sobolev.inHomogeneousW1q_comp_rotQuad`: polar diffeomorphism chart
  $Q(0, 1) \to S_0$, uniform Jacobian and inverse Lipschitz bounds for $1 < c_0 \le \rho \le C_0$,
  and $L^{1,q}$ pullback invariance.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations* (1994),
  Springer New York, DOI `10.1007/978-1-4757-3866-7` (`galdi1994`).
* W. P. Ziemer, *Weakly Differentiable Functions* (1989), Springer New York,
  DOI `10.1007/978-1-4612-1015-3` (`ziemer1989`).
* J. Nečas, *Direct Methods in the Theory of Elliptic Equations* (2011), Springer Berlin
  Heidelberg, DOI `10.1007/978-3-642-10455-8` (`necas2011`).
* L. Evans, *Partial Differential Equations* (2010), American Mathematical Society,
  DOI `10.1090/gsm/019` (`evans2010`).
* G. Leoni, *A First Course in Sobolev Spaces* (2017), American Mathematical Society,
  DOI `10.1090/gsm/181` (`leoni2017`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.Sobolev

/-! ### Section 1: Isometric Planar Pullback and Unit-Square Poincaré–Sobolev Bounds -/

section ReferenceUnitSquare

open TauCeti
open scoped Distributions

private abbrev ProdPlane := WithLp 2 (ℝ × ℝ)

private theorem finrank_prodPlane : finrank ℝ ProdPlane = 2 :=
  planarEquiv.toLinearEquiv.finrank_eq.symm.trans (by rw [finrank_euclideanSpace, Fintype.card_fin])

private theorem memLp_norm_of_integrableOn_rpow {F : Type*} [NormedAddCommGroup F]
    {E : Set Planar} {p : ℝ} (hp : 0 < p)
    {f : Planar → F} (hf_meas : AEStronglyMeasurable f (volume.restrict E))
    (hf_int : IntegrableOn (fun x => ‖f x‖ ^ p) E volume) :
    MemLp f (ENNReal.ofReal p) (volume.restrict E) := by
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hf_meas,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp.le) ?_
  have hfin := hf_int.2.ne
  have heq : (fun x => ‖‖f x‖ ^ p‖ₑ) = fun x => ‖f x‖ₑ ^ p := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (f x)) p),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) hp.le, ofReal_norm]
  rwa [heq] at hfin

private theorem memLp_of_integrableOn_rpow {E : Set Planar} {p : ℝ} (hp : 0 < p)
    {f : Planar → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict E))
    (hf_int : IntegrableOn (fun x => |f x| ^ p) E volume) :
    MemLp f (ENNReal.ofReal p) (volume.restrict E) :=
  memLp_norm_of_integrableOn_rpow hp hf_meas (by simpa [Real.norm_eq_abs] using hf_int)

private theorem w1p_sub_const_exists {V : Opens ProdPlane} (hVb : IsBounded (V : Set ProdPlane))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : TauCeti.W1p volume V p) (c : ℝ) :
    ∃ v : TauCeti.W1p volume V p,
      (TauCeti.W1p.value v =ᵐ[volume.restrict (V : Set ProdPlane)]
        fun x => TauCeti.W1p.value u x - c) ∧
      TauCeti.W1p.gradient v = TauCeti.W1p.gradient u := by
  have hfin : IsFiniteMeasure (volume.restrict (V : Set ProdPlane)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  let u₀ : Lp ℝ p (volume.restrict (V : Set ProdPlane)) :=
    TauCeti.W1p.value u - Lp.const p (volume.restrict (V : Set ProdPlane)) c
  have hweak : TauCeti.HasWeakFDerivOn volume V u₀
      (fun x => innerSL ℝ (TauCeti.W1p.gradient u x)) := by
    have hconst : TauCeti.HasWeakFDerivOn volume V (fun _ : ProdPlane => c) 0 :=
      TauCeti.hasWeakFDerivOn_iff.2 fun _ => TauCeti.hasWeakLineDerivOn_const c
    have hsub := (TauCeti.W1p.hasWeakFDerivOn u).sub
      (hconst.congr_ae (Lp.coeFn_const p (volume.restrict (V : Set ProdPlane)) c).symm)
    refine hsub.congr_ae (Lp.coeFn_sub _ _).symm |>.congr_ae_deriv ?_
    filter_upwards with x
    simp
  refine ⟨TauCeti.W1p.mk u₀ (TauCeti.W1p.gradient u) hweak, ?_, TauCeti.W1p.gradient_mk _ _ _⟩
  rw [TauCeti.W1p.value_mk]
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value u)
    (Lp.const p (volume.restrict (V : Set ProdPlane)) c),
    Lp.coeFn_const p (volume.restrict (V : Set ProdPlane)) c] with x hx1 hx2
  rw [hx1, Pi.sub_apply, hx2, Function.const_apply]

private theorem exists_lipschitz_convex_poincare_sobolev {V : Opens ProdPlane} {L : ℝ≥0}
    (hVlip : (V : Set ProdPlane).IsLipschitzDomainWith L) (hVb : IsBounded (V : Set ProdPlane))
    (hVc : Convex ℝ (V : Set ProdPlane)) (hVne : (V : Set ProdPlane).Nonempty)
    {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) [Fact (1 ≤ ENNReal.ofReal r)] :
    ∃ C > 0, ∀ (u : TauCeti.W1p volume V (ENNReal.ofReal r)),
      let r' := 2 * r / (2 - r)
      let m := ⨍ y in (V : Set ProdPlane), TauCeti.W1p.value u y
      (∫ x in (V : Set ProdPlane), |TauCeti.W1p.value u x - m| ^ r') ^ (1 / r') ≤
        C * ‖TauCeti.W1p.gradient u‖ := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr_ne_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  set r' : ℝ := 2 * r / (2 - r)
  have hr'2 : 2 < r' := by
    dsimp [r']; rw [lt_div_iff₀ (by linarith)]; linarith
  have hr'0 : 0 < r' := by linarith
  have hr'1 : 1 ≤ r' := by linarith
  have hfact' : Fact (1 ≤ ENNReal.ofReal r') := ⟨ENNReal.one_le_ofReal.2 hr'1⟩
  have hexp : (ENNReal.ofReal r')⁻¹ + (finrank ℝ ProdPlane : ℝ≥0∞)⁻¹ =
      (ENNReal.ofReal r)⁻¹ := by
    rw [finrank_prodPlane, Nat.cast_ofNat]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_inv_of_pos hr'0,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_inv_of_pos hr0,
      ← ENNReal.ofReal_add (inv_nonneg.2 hr'0.le) (by positivity)]
    congr 1; dsimp [r']; field_simp; ring
  obtain ⟨Csob, hCsob⟩ := TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith
    (p := ENNReal.ofReal r) (pstar := ENNReal.ofReal r') ENNReal.ofReal_ne_top hexp hVlip hVb le_rfl
  set Cpw : ℝ := volume.real (ball (0 : ProdPlane) 1) *
    Metric.diam (V : Set ProdPlane) ^ (finrank ℝ ProdPlane + 1) /
    volume.real (V : Set ProdPlane)
  have hVpos : volume (V : Set ProdPlane) ≠ 0 := (V.isOpen.measure_pos volume hVne).ne'
  have hCpw0 : 0 ≤ Cpw := by dsimp [Cpw]; positivity
  refine ⟨(Csob : ℝ) * (Cpw + 1) + 1, by positivity, fun u => ?_⟩
  dsimp only
  set m : ℝ := ⨍ y in (V : Set ProdPlane), TauCeti.W1p.value u y
  obtain ⟨v, hv_val, hv_grad⟩ := w1p_sub_const_exists hVb u m
  have hpw := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex hr_ne_top hVc hVb
    V.isOpen.measurableSet.nullMeasurableSet subset_rfl hVpos u
  have hval_norm : ‖TauCeti.W1p.value v‖ ≤ Cpw * ‖TauCeti.W1p.gradient u‖ := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ENNReal.ofReal_mul hCpw0, ofReal_norm]
    calc eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal r) (volume.restrict (V : Set ProdPlane))
        = eLpNorm (fun x => TauCeti.W1p.value u x - m) (ENNReal.ofReal r)
            (volume.restrict (V : Set ProdPlane)) := eLpNorm_congr_ae hv_val
      _ ≤ ENNReal.ofReal Cpw * ‖TauCeti.W1p.gradient u‖ₑ := hpw
  have hv_norm : ‖v‖ ≤ (Cpw + 1) * ‖TauCeti.W1p.gradient u‖ := by
    calc ‖v‖ ≤ ‖TauCeti.W1p.value v‖ + ‖TauCeti.W1p.gradient v‖ :=
          TauCeti.W1p.norm_le_norm_value_add_norm_gradient v
      _ = ‖TauCeti.W1p.value v‖ + ‖TauCeti.W1p.gradient u‖ := by rw [hv_grad]
      _ ≤ Cpw * ‖TauCeti.W1p.gradient u‖ + ‖TauCeti.W1p.gradient u‖ := by linarith
      _ = (Cpw + 1) * ‖TauCeti.W1p.gradient u‖ := by ring
  have hsob_v : eLpNorm (fun x => TauCeti.W1p.value u x - m) (ENNReal.ofReal r')
      (volume.restrict (V : Set ProdPlane)) ≤ ENNReal.ofReal ((Csob : ℝ) * ‖v‖) := by
    rw [← eLpNorm_congr_ae hv_val, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, ofReal_norm]
    exact hCsob v
  have hae_sub : AEStronglyMeasurable (fun x => TauCeti.W1p.value u x - m)
      (volume.restrict (V : Set ProdPlane)) :=
    (Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const
  have hint_eq : (∫ x in (V : Set ProdPlane), |TauCeti.W1p.value u x - m| ^ r') ^ (1 / r') =
      (eLpNorm (fun x => TauCeti.W1p.value u x - m) (ENNReal.ofReal r')
        (volume.restrict (V : Set ProdPlane))).toReal := by
    have hnorm_rpow : (fun x => ‖TauCeti.W1p.value u x - m‖ₑ ^ r') =
        fun x => ‖|TauCeti.W1p.value u x - m| ^ r'‖ₑ := by
      ext x
      have hnn : 0 ≤ |TauCeti.W1p.value u x - m| ^ r' := Real.rpow_nonneg (abs_nonneg _) _
      simp [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr'0.le,
        abs_of_nonneg hnn]
    have hmeas_rpow : AEStronglyMeasurable (fun x => |TauCeti.W1p.value u x - m| ^ r')
        (volume.restrict (V : Set ProdPlane)) :=
      ((hae_sub.norm).aemeasurable.pow_const r').aestronglyMeasurable
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hr'0).ne' ENNReal.ofReal_ne_top hae_sub,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hr'0.le, ← ENNReal.toReal_rpow]
    congr 1
    simp_rw [hnorm_rpow]
    rw [← integral_norm_eq_lintegral_eNorm hmeas_rpow]
    refine setIntegral_congr_ae V.isOpen.measurableSet ?_
    filter_upwards with x _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [hint_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine hsob_v.trans (ENNReal.ofReal_le_ofReal ?_)
  calc (Csob : ℝ) * ‖v‖ ≤ (Csob : ℝ) * ((Cpw + 1) * ‖TauCeti.W1p.gradient u‖) := by gcongr
    _ ≤ ((Csob : ℝ) * (Cpw + 1) + 1) * ‖TauCeti.W1p.gradient u‖ := by
        nlinarith [norm_nonneg (TauCeti.W1p.gradient u)]

private theorem measurePreserving_planarEquiv_symm {V : Opens ProdPlane} {U : Opens Planar}
    (hUV : (U : Set Planar) = planarEquiv ⁻¹' (V : Set ProdPlane)) :
    MeasurePreserving planarEquiv.symm
      (volume.restrict (V : Set ProdPlane)) (volume.restrict (U : Set Planar)) := by
  have hmp : MeasurePreserving planarEquiv.symm volume volume :=
    planarEquiv.symm.measurePreserving
  refine ⟨planarEquiv.symm.continuous.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply planarEquiv.symm.continuous.measurable hA,
    Measure.restrict_apply (planarEquiv.symm.continuous.measurable hA), Measure.restrict_apply hA]
  have hpre : planarEquiv.symm ⁻¹' (A ∩ U) = (planarEquiv.symm ⁻¹' A) ∩ V := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe, hUV,
      LinearIsometryEquiv.apply_symm_apply]
  rw [← hpre, ← Measure.map_apply planarEquiv.symm.continuous.measurable
    (hA.inter U.isOpen.measurableSet), hmp.map_eq]

private theorem unitSquareProd_eq_image :
    (unitSquareProd : Set ProdPlane) = planarEquiv '' (openSquare 0 1 : Set Planar) := by
  ext y
  simp only [Set.mem_image, ← preimage_unitSquareProd_eq_openSquare, Set.mem_preimage]
  exact ⟨fun hy => ⟨planarEquiv.symm y, by simpa using hy, by simp⟩,
    by rintro ⟨x, hx, rfl⟩; exact hx⟩

private theorem unitSquareProd_nonempty : (unitSquareProd : Set ProdPlane).Nonempty := by
  rw [unitSquareProd_eq_image]
  refine ⟨planarEquiv 0, 0, ?_, rfl⟩
  simp only [SetLike.mem_coe, mem_openSquare_iff]; norm_num

private theorem isBounded_unitSquareProd : IsBounded (unitSquareProd : Set ProdPlane) := by
  rw [unitSquareProd_eq_image]
  exact planarEquiv.lipschitzWith.isBounded_image (isBounded_openSquare 0 1)

private theorem convex_unitSquareProd : Convex ℝ (unitSquareProd : Set ProdPlane) := by
  rw [unitSquareProd_eq_image]
  exact (convex_openSquare 0 1).linear_image planarEquiv.toLinearMap

/-- Isometric pullback of a $W^{1,p}(U)$ function ($U \subseteq \mathbb{R}^2$) along
`PaperLib.Analysis.Sobolev.planarEquiv` to `WithLp 2 (ℝ × ℝ)` preserving the weak gradient $L^p$
norm. -/
theorem w1p_pullback_planarEquiv {V : Opens (WithLp 2 (ℝ × ℝ))} {U : Opens Planar}
    (hVb : IsBounded (V : Set (WithLp 2 (ℝ × ℝ))))
    (hUV : (U : Set Planar) = planarEquiv ⁻¹' (V : Set (WithLp 2 (ℝ × ℝ))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : W1p volume U p) :
    ∃ u : W1p volume V p,
      (W1p.value u =ᵐ[volume.restrict (V : Set (WithLp 2 (ℝ × ℝ)))]
        fun y => W1p.value w (planarEquiv.symm y)) ∧
      (W1p.gradient u =ᵐ[volume.restrict (V : Set (WithLp 2 (ℝ × ℝ)))]
        fun y => planarEquiv (W1p.gradient w (planarEquiv.symm y))) ∧
      ‖W1p.gradient u‖ = ‖W1p.gradient w‖ := by
  have hfin : IsFiniteMeasure (volume.restrict (V : Set ProdPlane)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  have hmp := measurePreserving_planarEquiv_symm hUV
  have hval_mem : MemLp (fun y => W1p.value w (planarEquiv.symm y)) p
      (volume.restrict (V : Set ProdPlane)) :=
    (Lp.memLp (W1p.value w)).comp_measurePreserving hmp
  let gFun : ProdPlane → ProdPlane :=
    fun y => planarEquiv (W1p.gradient w (planarEquiv.symm y))
  have hgrad_mem : MemLp gFun p (volume.restrict (V : Set ProdPlane)) :=
    planarEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      ((Lp.memLp (W1p.gradient w)).comp_measurePreserving hmp)
  have hweak_raw : HasWeakFDerivOn volume V
      (fun y => W1p.value w (planarEquiv.symm y)) (fun y => innerSL ℝ (gFun y)) := by
    refine hasWeakFDerivOn_iff.2 fun v => ?_
    refine hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance,
        fun _ hx => ⟨V, nhdsWithin_le_nhds (V.isOpen.mem_nhds hx), hval_mem.integrable Fact.out⟩,
        fun _ hx => ⟨V, nhdsWithin_le_nhds (V.isOpen.mem_nhds hx),
          (((ContinuousLinearMap.apply ℝ ℝ v).comp
            (innerSL ℝ (E := ProdPlane))).comp_memLp' hgrad_mem).integrable Fact.out⟩,
        fun φ => ?_⟩
    let ψ : 𝓓(U, ℝ) :=
      { toFun := fun x => φ (planarEquiv x)
        contDiff' := φ.contDiff.comp planarEquiv.toContinuousLinearEquiv.contDiff
        hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph planarEquiv.toHomeomorph
        tsupport_subset' := by
          have hsupp : Function.support (fun x => φ (planarEquiv x)) =
              planarEquiv ⁻¹' Function.support φ := by ext x; simp
          have hcl : closure (planarEquiv ⁻¹' Function.support φ) =
              planarEquiv ⁻¹' closure (Function.support φ) :=
            (planarEquiv.toHomeomorph.preimage_closure (Function.support φ)).symm
          rw [tsupport, hsupp, hcl, hUV]
          exact Set.preimage_mono φ.tsupport_subset }
    have hld : ∀ x : Planar,
        lineDeriv ℝ (ψ : Planar → ℝ) x (planarEquiv.symm v) =
          lineDeriv ℝ (φ : ProdPlane → ℝ) (planarEquiv x) v := fun x => by
      have hφdiff : DifferentiableAt ℝ (φ : ProdPlane → ℝ) (planarEquiv x) :=
        (φ.contDiff.differentiable (by simp)).differentiableAt
      have hcomp : HasFDerivAt (ψ : Planar → ℝ)
          ((fderiv ℝ (φ : ProdPlane → ℝ) (planarEquiv x)).comp
            (planarEquiv.toContinuousLinearEquiv : Planar →L[ℝ] ProdPlane)) x :=
        hφdiff.hasFDerivAt.comp x planarEquiv.toContinuousLinearEquiv.hasFDerivAt
      rw [hcomp.hasLineDerivAt (planarEquiv.symm v) |>.lineDeriv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.apply_symm_apply, hφdiff.lineDeriv_eq_fderiv]
    have hweak_w := ((hasWeakFDerivOn_iff.1 (W1p.hasWeakFDerivOn w))
      (planarEquiv.symm v)).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hemb := planarEquiv.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding
    have hint1 : ∫ y : ProdPlane,
        lineDeriv ℝ (φ : ProdPlane → ℝ) y v • W1p.value w (planarEquiv.symm y) =
        ∫ x : Planar, lineDeriv ℝ (ψ : Planar → ℝ) x (planarEquiv.symm v) •
          W1p.value w x := by
      have h1 := (planarEquiv.symm.measurePreserving).integral_comp hemb
        fun x : Planar => lineDeriv ℝ (ψ : Planar → ℝ) x (planarEquiv.symm v) •
          W1p.value w x
      simpa only [hld, LinearIsometryEquiv.apply_symm_apply] using h1
    have hint2 : ∫ y : ProdPlane,
        (φ : ProdPlane → ℝ) y • innerSL ℝ (gFun y) v =
        ∫ x : Planar, (ψ : Planar → ℝ) x •
          innerSL ℝ (W1p.gradient w x) (planarEquiv.symm v) := by
      have h1 := (planarEquiv.symm.measurePreserving).integral_comp hemb
        fun x : Planar => (ψ : Planar → ℝ) x •
          innerSL ℝ (W1p.gradient w x) (planarEquiv.symm v)
      have hψy : ∀ y : ProdPlane, (ψ : Planar → ℝ) (planarEquiv.symm y) =
          (φ : ProdPlane → ℝ) y := fun _ => rfl
      convert h1 using 2
      ext y
      rw [hψy]
      simp only [gFun, innerSL_apply_apply, LinearIsometryEquiv.inner_map_eq_flip]
    rw [hint1, hint2, hweak_w]
  have hweak : HasWeakFDerivOn volume V (hval_mem.toLp _)
      (fun y => innerSL ℝ (hgrad_mem.toLp gFun y)) := by
    refine (hweak_raw.congr_ae hval_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hgrad_mem.coeFn_toLp] with y hy; rw [hy]
  refine ⟨W1p.mk (hval_mem.toLp _) (hgrad_mem.toLp gFun) hweak, ?_, ?_, ?_⟩
  · rw [W1p.value_mk]; exact hval_mem.coeFn_toLp
  · rw [W1p.gradient_mk]; exact hgrad_mem.coeFn_toLp
  · rw [W1p.gradient_mk, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgrad_mem.coeFn_toLp]
    congr 1
    have hae_m : AEStronglyMeasurable (W1p.gradient w)
        ((volume.restrict (V : Set ProdPlane)).map planarEquiv.symm) := by
      rw [hmp.map_eq]; exact Lp.aestronglyMeasurable _
    calc eLpNorm gFun p (volume.restrict (V : Set ProdPlane))
        = eLpNorm (fun y => W1p.gradient w (planarEquiv.symm y)) p
            (volume.restrict (V : Set ProdPlane)) := by
          refine eLpNorm_congr_norm_ae hgrad_mem.aestronglyMeasurable
            ((Lp.aestronglyMeasurable _).comp_measurePreserving hmp) ?_
          filter_upwards with y; simp [gFun]
      _ = eLpNorm (W1p.gradient w) p
            ((volume.restrict (V : Set ProdPlane)).map planarEquiv.symm) :=
          (eLpNorm_map_measure hae_m planarEquiv.symm.continuous.aemeasurable).symm
      _ = eLpNorm (W1p.gradient w) p (volume.restrict (U : Set Planar)) := by rw [hmp.map_eq]

/-- Identification of the $L^q(\Omega)$ norm of `W1p.gradient w` with
`homogeneousW1qSeminorm Ω q F` whenever `w` represents `F ∈ InHomogeneousW1q Ω q F`. -/
theorem norm_w1p_gradient_eq_homogeneousW1qSeminorm {Ω : Opens Planar} {q : ℝ}
    (hq : 1 ≤ q) {F : Planar → ℝ} (hF : InHomogeneousW1q Ω q F)
    [Fact (1 ≤ ENNReal.ofReal q)] (w : W1p volume Ω (ENNReal.ofReal q))
    (hwv : W1p.value w =ᵐ[volume.restrict (Ω : Set Planar)] F) :
    ‖W1p.gradient w‖ = homogeneousW1qSeminorm Ω q F := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hsem := homogeneousW1qSeminorm_eq_of_ae_eq hF (g := W1p.gradient w)
    fun U hUΩ _ => by
      have hUle : U ≤ Ω := hUΩ
      refine ⟨inferInstance, W1p.restrictL hUle w, ?_, ?_⟩
      · exact (W1p.value_restrictL_ae hUle w).trans
          (ae_restrict_of_ae_restrict_of_subset hUΩ hwv)
      · exact W1p.gradient_restrictL_ae hUle w
  rw [hsem, Lp.norm_def,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable _),
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq0.le, ← ENNReal.toReal_rpow]
  congr 1
  have hmeas : AEStronglyMeasurable (fun x => ‖W1p.gradient w x‖ ^ q)
      (volume.restrict (Ω : Set Planar)) :=
    (((Lp.aestronglyMeasurable _).norm).aemeasurable.pow_const q).aestronglyMeasurable
  have hnorm_eq : (fun x => ‖W1p.gradient w x‖ₑ ^ q) =
      fun x => ‖‖W1p.gradient w x‖ ^ q‖ₑ := by
    ext x
    have hnn : 0 ≤ ‖W1p.gradient w x‖ ^ q := Real.rpow_nonneg (norm_nonneg _) q
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
      Real.eNorm_eq_ofReal hnn]
  simp_rw [hnorm_eq]
  rw [← integral_norm_eq_lintegral_eNorm hmeas]
  refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
  filter_upwards with x _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]

/-- Scale-invariant $(r', r)$ Poincaré–Sobolev inequality ($r' = 2r/(2-r)$) on the open unit
square $Q(0, 1) \subseteq \mathbb{R}^2$ for $1 < r < 2$. -/
theorem exists_unitSquare_poincare_sobolev {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    ∃ C > 0, ∀ (F : Planar → ℝ),
      InHomogeneousW1q (openSquare 0 1) r F →
      let r' := 2 * r / (2 - r)
      let m := ⨍ x in (openSquare 0 1 : Set Planar), F x
      (∫ x in (openSquare 0 1 : Set Planar), |F x - m| ^ r') ^ (1 / r') ≤
        C * homogeneousW1qSeminorm (openSquare 0 1) r F := by
  have hr1' : 1 ≤ r := hr1.le
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr1'⟩
  obtain ⟨C, hC0, hC⟩ := exists_lipschitz_convex_poincare_sobolev
    isLipschitzDomainWith_unitSquareProd isBounded_unitSquareProd
    convex_unitSquareProd unitSquareProd_nonempty hr1 hr2
  refine ⟨C, hC0, fun F hF => ?_⟩
  dsimp only
  obtain ⟨_, w, hwv, _⟩ := hF.exists_w1p (openSquare 0 1) subset_rfl (isBounded_openSquare 0 1)
  obtain ⟨u, huv, _, hgrad_norm⟩ :=
    w1p_pullback_planarEquiv isBounded_unitSquareProd preimage_unitSquareProd_eq_openSquare.symm w
  have hmp := measurePreserving_planarEquiv_symm preimage_unitSquareProd_eq_openSquare.symm
  have hemb := planarEquiv.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding
  have hm_w : ⨍ x in (openSquare 0 1 : Set Planar), W1p.value w x =
      ⨍ x in (openSquare 0 1 : Set Planar), F x := by
    rw [setAverage_eq, setAverage_eq, integral_congr_ae hwv]
  have hm_eq : ⨍ y in (unitSquareProd : Set ProdPlane), W1p.value u y =
      ⨍ x in (openSquare 0 1 : Set Planar), F x := by
    rw [← hm_w, setAverage_eq, setAverage_eq, integral_congr_ae huv,
      hmp.integral_comp hemb (W1p.value w)]
    congr 2
    have h2 := congrArg (fun μ : Measure Planar => μ Set.univ) hmp.map_eq
    simp only [Measure.map_apply planarEquiv.symm.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ] at h2
    rw [Measure.real, Measure.real, h2]
  set r' := 2 * r / (2 - r)
  set m := ⨍ x in (openSquare 0 1 : Set Planar), F x
  have hint_eq : ∫ y in (unitSquareProd : Set ProdPlane), |W1p.value u y - m| ^ r' =
      ∫ x in (openSquare 0 1 : Set Planar), |F x - m| ^ r' := by
    have hae : (fun y => |W1p.value u y - m| ^ r') =ᵐ[
        volume.restrict (unitSquareProd : Set ProdPlane)]
        fun y => |W1p.value w (planarEquiv.symm y) - m| ^ r' := by
      filter_upwards [huv] with y hy; rw [hy]
    rw [integral_congr_ae hae,
      hmp.integral_comp hemb (fun x => |W1p.value w x - m| ^ r')]
    refine integral_congr_ae ?_
    filter_upwards [hwv] with x hx; rw [hx]
  have hu_bound := hC u
  dsimp only at hu_bound
  rw [hm_eq, hint_eq, hgrad_norm,
    norm_w1p_gradient_eq_homogeneousW1qSeminorm hr1' hF w hwv] at hu_bound
  exact hu_bound

/-- Integrability of $|F - \fint_{Q(0,1)} F|^{2r/(2-r)}$ on $Q(0, 1)$ for
$F \in L^{1,r}(Q(0, 1))$ with $1 < r < 2$. -/
theorem integrableOn_rpow_sub_of_inHomogeneousW1q_unitSquare {r : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) {F : Planar → ℝ}
    (hF : InHomogeneousW1q (openSquare 0 1) r F) :
    let r' := 2 * r / (2 - r)
    let m := ⨍ x in (openSquare 0 1 : Set Planar), F x
    IntegrableOn (fun x => |F x - m| ^ r') (openSquare 0 1 : Set Planar) volume := by
  dsimp only
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr1' : 1 ≤ r := hr1.le
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr1'⟩
  set r' : ℝ := 2 * r / (2 - r)
  have hr'2 : 2 < r' := by dsimp [r']; rw [lt_div_iff₀ (by linarith)]; linarith
  have hr'0 : 0 < r' := by linarith
  have hfact' : Fact (1 ≤ ENNReal.ofReal r') := ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
  have hexp : (ENNReal.ofReal r')⁻¹ + (finrank ℝ ProdPlane : ℝ≥0∞)⁻¹ =
      (ENNReal.ofReal r)⁻¹ := by
    rw [finrank_prodPlane, Nat.cast_ofNat]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_inv_of_pos hr'0,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_inv_of_pos hr0,
      ← ENNReal.ofReal_add (inv_nonneg.2 hr'0.le) (by positivity)]
    congr 1; dsimp [r']; field_simp; ring
  obtain ⟨_, w, hwv, _⟩ := hF.exists_w1p (openSquare 0 1) subset_rfl (isBounded_openSquare 0 1)
  obtain ⟨u, huv, _, _⟩ :=
    w1p_pullback_planarEquiv isBounded_unitSquareProd preimage_unitSquareProd_eq_openSquare.symm w
  obtain ⟨Csob, hCsob⟩ := W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith
    (p := ENNReal.ofReal r) (pstar := ENNReal.ofReal r') ENNReal.ofReal_ne_top hexp
    isLipschitzDomainWith_unitSquareProd isBounded_unitSquareProd le_rfl
  have hu_mem : MemLp (W1p.value u) (ENNReal.ofReal r')
      (volume.restrict (unitSquareProd : Set ProdPlane)) :=
    (hCsob u).trans_lt (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := Csob)) eNorm_lt_top)
  have hmp := measurePreserving_planarEquiv_symm preimage_unitSquareProd_eq_openSquare.symm
  have hemb := planarEquiv.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding
  have hpre_eq : planarEquiv.symm ⁻¹' (openSquare 0 1 : Set Planar) =
      (unitSquareProd : Set ProdPlane) := by
    ext y; simp [← preimage_unitSquareProd_eq_openSquare]
  have hw_rpow : IntegrableOn (fun x => |W1p.value w x| ^ r')
      (openSquare 0 1 : Set Planar) volume := by
    have hu_rpow : IntegrableOn (fun y => |W1p.value u y| ^ r')
        (unitSquareProd : Set ProdPlane) volume := by
      simpa [IntegrableOn, Real.norm_eq_abs, ENNReal.toReal_ofReal hr'0.le] using
        hu_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr'0).ne' ENNReal.ofReal_ne_top
    have hu_rpow' : IntegrableOn ((fun x => |W1p.value w x| ^ r') ∘ planarEquiv.symm)
        (planarEquiv.symm ⁻¹' (openSquare 0 1 : Set Planar))
        (volume.restrict (unitSquareProd : Set ProdPlane)) := by
      rw [hpre_eq]
      dsimp only [IntegrableOn]
      rw [Measure.restrict_restrict_of_subset subset_rfl]
      refine hu_rpow.congr_fun_ae ?_
      filter_upwards [huv] with y hy; simp [hy]
    have hback := (hmp.integrableOn_comp_preimage hemb).1 hu_rpow'
    dsimp only [IntegrableOn] at hback ⊢
    rwa [Measure.restrict_restrict_of_subset subset_rfl] at hback
  have hw_mem : MemLp (W1p.value w) (ENNReal.ofReal r')
      (volume.restrict (openSquare 0 1 : Set Planar)) :=
    memLp_of_integrableOn_rpow hr'0 (Lp.aestronglyMeasurable _) hw_rpow
  have hfin_sq : IsFiniteMeasure (volume.restrict (openSquare 0 1 : Set Planar)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_openSquare 0 1).measure_lt_top⟩
  set m := ⨍ x in (openSquare 0 1 : Set Planar), F x
  have hsub_mem : MemLp (fun x => F x - m) (ENNReal.ofReal r')
      (volume.restrict (openSquare 0 1 : Set Planar)) :=
    (hw_mem.ae_eq hwv).sub (memLp_const m)
  simpa [IntegrableOn, ENNReal.toReal_ofReal hr'0.le] using
    hsub_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr'0).ne' ENNReal.ofReal_ne_top

end ReferenceUnitSquare

/-! ### Section 2: Annulus Sector Cover, Overlap Discs, and Polar Diffeomorphism Chart -/

section AnnulusCharts

/-- The reference open sector $\{z \in \mathbb{R}^2 : 1 < \|z\| < \rho,\, \|z\|/2 < z_1\}$
of opening angle $2\pi/3$ inside the normalized annulus $A(0, 1, \rho)$. -/
@[expose] def annulusSector₀ (ρ : ℝ) : Opens Planar where
  carrier := {z : Planar | 1 < ‖z‖ ∧ ‖z‖ < ρ ∧ ‖z‖ / 2 < z 0}
  is_open' := by
    have hnorm : Continuous fun z : Planar => ‖z‖ := continuous_norm
    have h0 : Continuous fun z : Planar => z 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
    have heq : {z : Planar | 1 < ‖z‖ ∧ ‖z‖ < ρ ∧ ‖z‖ / 2 < z 0} =
        ({z : Planar | 1 < ‖z‖} ∩ {z : Planar | ‖z‖ < ρ}) ∩
          {z : Planar | ‖z‖ / 2 < z 0} := by
      ext z; simp [and_assoc]
    rw [heq]
    exact ((isOpen_lt continuous_const hnorm).inter (isOpen_lt hnorm continuous_const)).inter
      (isOpen_lt (hnorm.div_const 2) h0)

theorem mem_annulusSector₀_iff {ρ : ℝ} {z : Planar} :
    z ∈ annulusSector₀ ρ ↔ 1 < ‖z‖ ∧ ‖z‖ < ρ ∧ ‖z‖ / 2 < z 0 :=
  Iff.rfl

/-- Counterclockwise quarter-turn linear isometries $R_{\pi k / 2}$ ($k \in \mathrm{Fin}\,4$) on
$\mathbb{R}^2$. -/
@[expose] def rotQuad (k : Fin 4) : Planar ≃ₗᵢ[ℝ] Planar where
  toLinearEquiv :=
    { toFun := fun z => match k with
        | 0 => z
        | 1 => !₂[-z 1, z 0]
        | 2 => !₂[-z 0, -z 1]
        | 3 => !₂[z 1, -z 0]
      map_add' := fun x y => by fin_cases k <;> ext i <;> fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by fin_cases k <;> ext i <;> fin_cases i <;> simp
      invFun := fun z => match k with
        | 0 => z
        | 1 => !₂[z 1, -z 0]
        | 2 => !₂[-z 0, -z 1]
        | 3 => !₂[-z 1, z 0]
      left_inv := fun z => by fin_cases k <;> ext i <;> fin_cases i <;> simp
      right_inv := fun z => by fin_cases k <;> ext i <;> fin_cases i <;> simp }
  norm_map' := fun z => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases k <;> simp <;> ring

theorem rotQuad_succ (k : Fin 4) (z : Planar) :
    rotQuad (k + 1) z = rotQuad k (rotQuad 1 z) := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [rotQuad]

/-- The $k$-th rotated open sector $R_{\pi k/2}(\mathrm{annulusSector}_0(\rho))$ covering the
normalized annulus $A(0, 1, \rho)$. -/
@[expose] def annulusSectorQuad (ρ : ℝ) (k : Fin 4) : Opens Planar :=
  ⟨(rotQuad k) '' (annulusSector₀ ρ : Set Planar),
    (rotQuad k).toHomeomorph.isOpenMap _ (annulusSector₀ ρ).isOpen⟩

@[simp]
theorem mem_annulusSectorQuad_iff {ρ : ℝ} {k : Fin 4} {z : Planar} :
    z ∈ annulusSectorQuad ρ k ↔ (rotQuad k).symm z ∈ annulusSector₀ ρ := by
  simp only [annulusSectorQuad]
  exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw,
    fun hz => ⟨(rotQuad k).symm z, hz, (rotQuad k).apply_symm_apply z⟩⟩

theorem annulusSectorQuad_le_openAnnulus {ρ : ℝ} (k : Fin 4) :
    annulusSectorQuad ρ k ≤ openAnnulus 0 1 ρ := by
  intro z hz
  rw [mem_annulusSectorQuad_iff, mem_annulusSector₀_iff, LinearIsometryEquiv.norm_map] at hz
  simp only [mem_openAnnulus_iff, sub_zero]
  exact ⟨hz.1, hz.2.1⟩

private theorem rotQuad_symm_apply_zero (k : Fin 4) (z : Planar) :
    (rotQuad k).symm z 0 = match k with
      | 0 => z 0
      | 1 => z 1
      | 2 => -z 0
      | 3 => -z 1 := by
  fin_cases k <;> rfl

theorem openAnnulus_subset_iUnion_annulusSectorQuad (ρ : ℝ) :
    (openAnnulus (0 : Planar) 1 ρ : Set Planar) ⊆
      ⋃ k : Fin 4, (annulusSectorQuad ρ k : Set Planar) := by
  intro z hz
  simp only [SetLike.mem_coe, mem_openAnnulus_iff, sub_zero] at hz
  rw [Set.mem_iUnion]
  by_cases h0 : ‖z‖ / 2 < z 0
  · exact ⟨0, by
      simp [mem_annulusSectorQuad_iff, mem_annulusSector₀_iff, rotQuad_symm_apply_zero,
        hz.1, hz.2, h0]⟩
  · by_cases h1 : ‖z‖ / 2 < z 1
    · exact ⟨1, by
        simp [mem_annulusSectorQuad_iff, mem_annulusSector₀_iff, rotQuad_symm_apply_zero,
          hz.1, hz.2, h1]⟩
    · by_cases h2 : ‖z‖ / 2 < -z 0
      · exact ⟨2, by
          simp [mem_annulusSectorQuad_iff, mem_annulusSector₀_iff, rotQuad_symm_apply_zero,
            hz.1, hz.2, h2]⟩
      · by_cases h3 : ‖z‖ / 2 < -z 1
        · exact ⟨3, by
            simp [mem_annulusSectorQuad_iff, mem_annulusSector₀_iff, rotQuad_symm_apply_zero,
              hz.1, hz.2, h3]⟩
        · exfalso
          push Not at h0 h1 h2 h3
          have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]
          have h0sq : (z 0) ^ 2 ≤ (‖z‖ / 2) ^ 2 := by nlinarith
          have h1sq : (z 1) ^ 2 ≤ (‖z‖ / 2) ^ 2 := by nlinarith
          nlinarith [hz.1]

/-- Mid-radial bisector center $\frac{1+\rho}{2\sqrt{2}}(1, 1)$ in the overlap of sectors $0$ and
$1$. -/
@[expose] def annulusOverlapCenter (ρ : ℝ) : Planar :=
  ((1 + ρ) / (2 * Real.sqrt 2)) • !₂[1, 1]

private theorem norm_annulusOverlapCenter {ρ : ℝ} (hρ : 1 < ρ) :
    ‖annulusOverlapCenter ρ‖ = (1 + ρ) / 2 := by
  dsimp [annulusOverlapCenter]
  have h11 : ‖(!₂[(1 : ℝ), 1] : Planar)‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp; norm_num
  rw [norm_smul, Real.norm_of_nonneg (by positivity), h11]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  field_simp

private theorem openBall_overlap_le_sector₀ {c₀ ρ : ℝ} (hc₀ : 1 < c₀) (hρ : c₀ ≤ ρ) :
    (⟨Metric.ball (annulusOverlapCenter ρ) ((c₀ - 1) / 16), Metric.isOpen_ball⟩ : Opens Planar) ≤
      annulusSector₀ ρ := by
  intro w hw
  simp only [Opens.mem_mk, Metric.mem_ball, dist_eq_norm] at hw
  have hρ1 : 1 < ρ := hc₀.trans_le hρ
  have hδ : (c₀ - 1) / 16 ≤ (ρ - 1) / 16 := by linarith
  have hpc : ‖annulusOverlapCenter ρ‖ = (1 + ρ) / 2 := norm_annulusOverlapCenter hρ1
  have hlow : 1 < ‖w‖ := by
    have htri : ‖annulusOverlapCenter ρ‖ ≤ ‖w‖ + ‖w - annulusOverlapCenter ρ‖ := by
      have h1 := norm_add_le (annulusOverlapCenter ρ - w) w
      rw [sub_add_cancel, add_comm, norm_sub_rev] at h1
      exact h1
    linarith
  have htri_bound : ‖w‖ < (1 + ρ) / 2 + (ρ - 1) / 16 := by
    have htri : ‖w‖ ≤ ‖annulusOverlapCenter ρ‖ + ‖w - annulusOverlapCenter ρ‖ :=
      norm_le_insert' w (annulusOverlapCenter ρ)
    linarith
  have hcoord : |w 0 - annulusOverlapCenter ρ 0| ≤ ‖w - annulusOverlapCenter ρ‖ :=
    PiLp.norm_apply_le (w - annulusOverlapCenter ρ) 0
  have hs2_lt : 14 * Real.sqrt 2 < 20 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  have hs2_pos : 0 < 2 * Real.sqrt 2 := by positivity
  have hc0_eq : annulusOverlapCenter ρ 0 = (1 + ρ) / (2 * Real.sqrt 2) := by
    simp [annulusOverlapCenter]
  have hfrac : 7 * (1 + ρ) / 20 < (1 + ρ) / (2 * Real.sqrt 2) := by
    rw [div_lt_div_iff₀ (by norm_num) hs2_pos]
    nlinarith
  have hw0 : ‖w‖ / 2 < w 0 := by
    have hw0_low : annulusOverlapCenter ρ 0 - (ρ - 1) / 16 < w 0 := by
      linarith [(abs_le.1 hcoord).1]
    linarith [htri_bound, hc0_eq, hfrac]
  exact ⟨hlow, by linarith, hw0⟩

private theorem openBall_overlap_le_sector₁ {c₀ ρ : ℝ} (hc₀ : 1 < c₀) (hρ : c₀ ≤ ρ) :
    (⟨Metric.ball (annulusOverlapCenter ρ) ((c₀ - 1) / 16), Metric.isOpen_ball⟩ : Opens Planar) ≤
      annulusSectorQuad ρ 1 := by
  intro w hw
  simp only [Opens.mem_mk, Metric.mem_ball, dist_eq_norm] at hw
  have hρ1 : 1 < ρ := hc₀.trans_le hρ
  have hδ : (c₀ - 1) / 16 ≤ (ρ - 1) / 16 := by linarith
  have hpc : ‖annulusOverlapCenter ρ‖ = (1 + ρ) / 2 := norm_annulusOverlapCenter hρ1
  have hlow : 1 < ‖w‖ := by
    have htri : ‖annulusOverlapCenter ρ‖ ≤ ‖w‖ + ‖w - annulusOverlapCenter ρ‖ := by
      have h1 := norm_add_le (annulusOverlapCenter ρ - w) w
      rw [sub_add_cancel, add_comm, norm_sub_rev] at h1
      exact h1
    linarith
  have htri_bound : ‖w‖ < (1 + ρ) / 2 + (ρ - 1) / 16 := by
    have htri : ‖w‖ ≤ ‖annulusOverlapCenter ρ‖ + ‖w - annulusOverlapCenter ρ‖ :=
      norm_le_insert' w (annulusOverlapCenter ρ)
    linarith
  have hcoord : |w 1 - annulusOverlapCenter ρ 1| ≤ ‖w - annulusOverlapCenter ρ‖ :=
    PiLp.norm_apply_le (w - annulusOverlapCenter ρ) 1
  have hs2_lt : 14 * Real.sqrt 2 < 20 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  have hs2_pos : 0 < 2 * Real.sqrt 2 := by positivity
  have hc1_eq : annulusOverlapCenter ρ 1 = (1 + ρ) / (2 * Real.sqrt 2) := by
    simp [annulusOverlapCenter]
  have hfrac : 7 * (1 + ρ) / 20 < (1 + ρ) / (2 * Real.sqrt 2) := by
    rw [div_lt_div_iff₀ (by norm_num) hs2_pos]
    nlinarith
  have hw1 : ‖w‖ / 2 < w 1 := by
    have hw1_low : annulusOverlapCenter ρ 1 - (ρ - 1) / 16 < w 1 := by
      linarith [(abs_le.1 hcoord).1]
    linarith [htri_bound, hc1_eq, hfrac]
  rw [mem_annulusSectorQuad_iff, mem_annulusSector₀_iff, LinearIsometryEquiv.norm_map,
    rotQuad_symm_apply_zero]
  exact ⟨hlow, by linarith, hw1⟩

/-- The $k$-th overlap disc $B(R_{\pi k/2}(p_\rho), (c_0 - 1)/16)$ sitting inside the intersection
of `annulusSectorQuad ρ k` and `annulusSectorQuad ρ (k + 1)`. -/
@[expose] def annulusOverlapBall (ρ c₀ : ℝ) (k : Fin 4) : Opens Planar :=
  ⟨Metric.ball (rotQuad k (annulusOverlapCenter ρ)) ((c₀ - 1) / 16), Metric.isOpen_ball⟩

theorem annulusOverlapBall_le_left {c₀ ρ : ℝ} (hc₀ : 1 < c₀) (hρ : c₀ ≤ ρ) (k : Fin 4) :
    annulusOverlapBall ρ c₀ k ≤ annulusSectorQuad ρ k := by
  intro w hw
  rw [mem_annulusSectorQuad_iff]
  apply openBall_overlap_le_sector₀ hc₀ hρ
  rw [annulusOverlapBall, Opens.mem_mk, Metric.mem_ball] at hw
  rw [Opens.mem_mk, Metric.mem_ball]
  have hdist : dist ((rotQuad k).symm w) (annulusOverlapCenter ρ) =
      dist w (rotQuad k (annulusOverlapCenter ρ)) := by
    rw [dist_eq_norm, dist_eq_norm,
      ← (rotQuad k).norm_map ((rotQuad k).symm w - annulusOverlapCenter ρ),
      map_sub, (rotQuad k).apply_symm_apply]
  rwa [hdist]

theorem annulusOverlapBall_le_right {c₀ ρ : ℝ} (hc₀ : 1 < c₀) (hρ : c₀ ≤ ρ) (k : Fin 4) :
    annulusOverlapBall ρ c₀ k ≤ annulusSectorQuad ρ (k + 1) := by
  intro w hw
  rw [mem_annulusSectorQuad_iff]
  have hmem1 : (rotQuad k).symm w ∈ annulusSectorQuad ρ 1 := by
    apply openBall_overlap_le_sector₁ hc₀ hρ
    rw [annulusOverlapBall, Opens.mem_mk, Metric.mem_ball] at hw
    rw [Opens.mem_mk, Metric.mem_ball]
    have hdist : dist ((rotQuad k).symm w) (annulusOverlapCenter ρ) =
        dist w (rotQuad k (annulusOverlapCenter ρ)) := by
      rw [dist_eq_norm, dist_eq_norm,
        ← (rotQuad k).norm_map ((rotQuad k).symm w - annulusOverlapCenter ρ),
        map_sub, (rotQuad k).apply_symm_apply]
    rwa [hdist]
  rw [mem_annulusSectorQuad_iff] at hmem1
  have hsymm : (rotQuad (k + 1)).symm w = (rotQuad 1).symm ((rotQuad k).symm w) := by
    apply (rotQuad (k + 1)).injective
    rw [(rotQuad (k + 1)).apply_symm_apply, rotQuad_succ, (rotQuad 1).apply_symm_apply,
      (rotQuad k).apply_symm_apply]
  rwa [hsymm]

theorem volume_real_annulusOverlapBall (ρ c₀ : ℝ) (k : Fin 4) :
    volume.real (annulusOverlapBall ρ c₀ k : Set Planar) =
      volume.real (Metric.ball (0 : Planar) ((c₀ - 1) / 16)) := by
  let x₀ := rotQuad k (annulusOverlapCenter ρ)
  have hmp : MeasurePreserving (fun z : Planar => x₀ + z) volume volume :=
    measurePreserving_add_left volume x₀
  have hpre : (fun z : Planar => x₀ + z) ⁻¹' (annulusOverlapBall ρ c₀ k : Set Planar) =
      Metric.ball (0 : Planar) ((c₀ - 1) / 16) := by
    ext z; simp [annulusOverlapBall, dist_eq_norm, x₀]
  rw [Measure.real, Measure.real]
  congr 1
  rw [← hpre,
    ← Measure.map_apply (measurable_const_add x₀) (annulusOverlapBall ρ c₀ k).isOpen.measurableSet,
    hmp.map_eq]

/-- Polar diffeomorphism chart $\Psi_\rho \colon Q(0, 1) \to \mathrm{annulusSector}_0(\rho)$
given by $\Psi_\rho(u_1, u_2) = (1 + (\rho - 1)(u_1 + \frac{1}{2}))(\cos(\frac{2\pi}{3} u_2),
\sin(\frac{2\pi}{3} u_2))$. -/
def polarChart (ρ : ℝ) (z : Planar) : Planar :=
  !₂[(1 + (ρ - 1) * (z 0 + 1 / 2)) * Real.cos ((2 * Real.pi / 3) * z 1),
     (1 + (ρ - 1) * (z 0 + 1 / 2)) * Real.sin ((2 * Real.pi / 3) * z 1)]

/-- Explicit inverse polar chart $\Psi_\rho^{-1} \colon \mathrm{annulusSector}_0(\rho) \to
Q(0, 1)$. -/
def polarInv (ρ : ℝ) (w : Planar) : Planar :=
  !₂[(‖w‖ - 1) / (ρ - 1) - 1 / 2, (3 / (2 * Real.pi)) * Real.arctan (w 1 / w 0)]

private theorem norm_polarChart {ρ : ℝ} (hρ : 1 < ρ) {z : Planar} (hz : z ∈ openSquare 0 1) :
    ‖polarChart ρ z‖ = 1 + (ρ - 1) * (z 0 + 1 / 2) := by
  simp only [mem_openSquare_iff, WithLp.ofLp_zero, Pi.zero_apply] at hz
  have hrad : 0 < 1 + (ρ - 1) * (z 0 + 1 / 2) := by nlinarith [hz.1]
  rw [← sq_eq_sq₀ (norm_nonneg _) hrad.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [polarChart, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  calc ((1 + (ρ - 1) * (z 0 + 1 / 2)) * Real.cos ((2 * Real.pi / 3) * z 1)) ^ 2 +
        ((1 + (ρ - 1) * (z 0 + 1 / 2)) * Real.sin ((2 * Real.pi / 3) * z 1)) ^ 2
      = (1 + (ρ - 1) * (z 0 + 1 / 2)) ^ 2 *
          (Real.cos ((2 * Real.pi / 3) * z 1) ^ 2 + Real.sin ((2 * Real.pi / 3) * z 1) ^ 2) := by
        ring
    _ = (1 + (ρ - 1) * (z 0 + 1 / 2)) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

theorem polarChart_mapsTo {ρ : ℝ} (hρ : 1 < ρ) :
    MapsTo (polarChart ρ) (openSquare 0 1) (annulusSector₀ ρ) := by
  intro z hz
  have hnorm := norm_polarChart hρ hz
  simp only [SetLike.mem_coe, mem_openSquare_iff, WithLp.ofLp_zero, Pi.zero_apply] at hz
  rw [SetLike.mem_coe, mem_annulusSector₀_iff, hnorm]
  have hlow : 1 < 1 + (ρ - 1) * (z 0 + 1 / 2) := by nlinarith [hz.1]
  have hhigh : 1 + (ρ - 1) * (z 0 + 1 / 2) < ρ := by nlinarith [hz.2.1]
  have hθ_abs : |(2 * Real.pi / 3) * z 1| < Real.pi / 3 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hz1 : |z 1| < 1 / 2 := abs_lt.2 ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
    nlinarith [Real.pi_pos]
  have hcos : 1 / 2 < Real.cos ((2 * Real.pi / 3) * z 1) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs ((2 * Real.pi / 3) * z 1)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hθ_abs
  have hc0 : (polarChart ρ z) 0 =
      (1 + (ρ - 1) * (z 0 + 1 / 2)) * Real.cos ((2 * Real.pi / 3) * z 1) := rfl
  refine ⟨hlow, hhigh, ?_⟩
  rw [hc0]; nlinarith

theorem polarInv_polarChart {ρ : ℝ} (hρ : 1 < ρ) {z : Planar} (hz : z ∈ openSquare 0 1) :
    polarInv ρ (polarChart ρ z) = z := by
  have hnorm := norm_polarChart hρ hz
  simp only [mem_openSquare_iff, WithLp.ofLp_zero, Pi.zero_apply] at hz
  have hrad : 0 < 1 + (ρ - 1) * (z 0 + 1 / 2) := by nlinarith [hz.1]
  have hθ_abs : |(2 * Real.pi / 3) * z 1| < Real.pi / 3 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hz1 : |z 1| < 1 / 2 := abs_lt.2 ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
    nlinarith [Real.pi_pos]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, polarInv, hnorm, Matrix.cons_val_zero]
    have hρ0 : ρ - 1 ≠ 0 := by linarith
    field_simp; ring
  · simp only [Fin.mk_one, polarInv, polarChart, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hdiv : (1 + (ρ - 1) * (z 0 + 1 / 2)) * Real.sin ((2 * Real.pi / 3) * z 1) /
        ((1 + (ρ - 1) * (z 0 + 1 / 2)) * Real.cos ((2 * Real.pi / 3) * z 1)) =
        Real.tan ((2 * Real.pi / 3) * z 1) := by
      rw [mul_div_mul_left _ _ hrad.ne', Real.tan_eq_sin_div_cos]
    rw [hdiv, Real.arctan_tan (by linarith [(abs_lt.1 hθ_abs).1, Real.pi_pos])
      (by linarith [(abs_lt.1 hθ_abs).2, Real.pi_pos])]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp

theorem polarChart_polarInv {ρ : ℝ} (hρ : 1 < ρ) {w : Planar} (hw : w ∈ annulusSector₀ ρ) :
    polarChart ρ (polarInv ρ w) = w := by
  rw [mem_annulusSector₀_iff] at hw
  have hw0_pos : 0 < w 0 := by linarith [hw.1]
  have hnorm_sq : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]
  have hrad_eq : 1 + (ρ - 1) * (((‖w‖ - 1) / (ρ - 1) - 1 / 2) + 1 / 2) = ‖w‖ := by
    have hρ0 : ρ - 1 ≠ 0 := sub_ne_zero.2 hρ.ne'
    field_simp; ring
  have hang_eq : (2 * Real.pi / 3) * ((3 / (2 * Real.pi)) * Real.arctan (w 1 / w 0)) =
      Real.arctan (w 1 / w 0) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  have hsqrt_eq : Real.sqrt (1 + (w 1 / w 0) ^ 2) = ‖w‖ / w 0 := by
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity),
      div_pow, div_pow, hnorm_sq]
    have hw0_ne : w 0 ≠ 0 := hw0_pos.ne'
    field_simp
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, polarChart, polarInv, Matrix.cons_val_zero, Matrix.cons_val_one,
      hrad_eq, hang_eq, Real.cos_arctan, hsqrt_eq]
    have hw0_ne : w 0 ≠ 0 := hw0_pos.ne'
    have hnorm_ne : ‖w‖ ≠ 0 := by linarith [hw.1]
    field_simp
  · simp only [Fin.mk_one, polarChart, polarInv, Matrix.cons_val_zero, Matrix.cons_val_one,
      hrad_eq, hang_eq, Real.sin_arctan, hsqrt_eq]
    have hw0_ne : w 0 ≠ 0 := hw0_pos.ne'
    have hnorm_ne : ‖w‖ ≠ 0 := by linarith [hw.1]
    field_simp

theorem polarInv_mapsTo {ρ : ℝ} (_hρ : 1 < ρ) :
    MapsTo (polarInv ρ) (annulusSector₀ ρ) (openSquare 0 1) := by
  intro w hw
  rw [SetLike.mem_coe, mem_annulusSector₀_iff] at hw
  have hw0_pos : 0 < w 0 := by linarith [hw.1]
  have hnorm_sq : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]
  have hw1_sq : (w 1) ^ 2 < 3 * (w 0) ^ 2 := by nlinarith [hw.2.2]
  have hratio_abs : |w 1 / w 0| < Real.sqrt 3 := by
    rw [abs_div, abs_of_pos hw0_pos, div_lt_iff₀ hw0_pos]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)
    have hsq_lt : |w 1| ^ 2 < (Real.sqrt 3 * w 0) ^ 2 := by
      rw [sq_abs, mul_pow, hsq3]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have harctan_lt : Real.arctan (w 1 / w 0) < Real.pi / 3 := by
    rw [← Real.arctan_tan (x := Real.pi / 3) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]),
      Real.tan_pi_div_three]
    exact Real.arctan_strictMono (abs_lt.1 hratio_abs).2
  have harctan_gt : -(Real.pi / 3) < Real.arctan (w 1 / w 0) := by
    have h1 : Real.arctan (-Real.sqrt 3) < Real.arctan (w 1 / w 0) :=
      Real.arctan_strictMono (abs_lt.1 hratio_abs).1
    rwa [Real.arctan_neg, ← Real.tan_pi_div_three,
      Real.arctan_tan (x := Real.pi / 3) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])] at h1
  simp only [SetLike.mem_coe, mem_openSquare_iff, WithLp.ofLp_zero, Pi.zero_apply,
    polarInv, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hρ0 : 0 < ρ - 1 := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  have hprod_lt : 3 * Real.arctan (w 1 / w 0) < Real.pi := by linarith
  have hprod_gt : -Real.pi < 3 * Real.arctan (w 1 / w 0) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 < (‖w‖ - 1) / (ρ - 1) := div_pos (by linarith [hw.1]) hρ0
    linarith
  · have : (‖w‖ - 1) / (ρ - 1) < 1 := (div_lt_one hρ0).2 (by linarith [hw.2.1])
    linarith
  · have hlow_ang : -1 / 2 < 3 * Real.arctan (w 1 / w 0) / (2 * Real.pi) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith [hprod_gt]
    rw [div_mul_eq_mul_div]; linarith
  · have hhigh_ang : 3 * Real.arctan (w 1 / w 0) / (2 * Real.pi) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [hprod_lt]
    rw [div_mul_eq_mul_div]; linarith

theorem polarChart_injOn {ρ : ℝ} (hρ : 1 < ρ) :
    Set.InjOn (polarChart ρ) (openSquare 0 1) :=
  fun _ hz₁ _ hz₂ h => by
    rw [← polarInv_polarChart hρ hz₁, ← polarInv_polarChart hρ hz₂, h]

theorem polarChart_image_eq {ρ : ℝ} (hρ : 1 < ρ) :
    polarChart ρ '' (openSquare 0 1 : Set Planar) = (annulusSector₀ ρ : Set Planar) := by
  ext w
  refine ⟨?_, fun hw => ⟨polarInv ρ w, polarInv_mapsTo hρ hw, polarChart_polarInv hρ hw⟩⟩
  rintro ⟨z, hz, rfl⟩
  exact polarChart_mapsTo hρ hz

private def polarChartDeriv (ρ : ℝ) (z : Planar) : Planar →L[ℝ] Planar :=
  let r := 1 + (ρ - 1) * (z 0 + 1 / 2)
  let θ := (2 * Real.pi / 3) * z 1
  (((ρ - 1) * Real.cos θ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) -
    ((2 * Real.pi / 3) * r * Real.sin θ) •
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)).smulRight
        (EuclideanSpace.single 0 1) +
  (((ρ - 1) * Real.sin θ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) +
    ((2 * Real.pi / 3) * r * Real.cos θ) •
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)).smulRight
        (EuclideanSpace.single 1 1)

private theorem polarChartDeriv_apply (ρ : ℝ) (z h : Planar) :
    polarChartDeriv ρ z h =
      !₂[(ρ - 1) * h 0 * Real.cos ((2 * Real.pi / 3) * z 1) -
          (2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) * h 1 *
            Real.sin ((2 * Real.pi / 3) * z 1),
         (ρ - 1) * h 0 * Real.sin ((2 * Real.pi / 3) * z 1) +
          (2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) * h 1 *
            Real.cos ((2 * Real.pi / 3) * z 1)] := by
  ext i
  fin_cases i <;>
    simp [polarChartDeriv, ContinuousLinearMap.smulRight_apply] <;> ring

private theorem hasFDerivAt_polarChart (ρ : ℝ) (z : Planar) :
    HasFDerivAt (polarChart ρ) (polarChartDeriv ρ z) z := by
  have hp0 : HasFDerivAt (fun x : Planar => x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Planar => x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hr : HasFDerivAt (fun x : Planar => 1 + (ρ - 1) * (x 0 + 1 / 2))
      ((ρ - 1) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) z := by
    convert ((hp0.add_const (1 / 2)).const_mul (ρ - 1)).const_add (1 : ℝ) using 1
  have hθ : HasFDerivAt (fun x : Planar => (2 * Real.pi / 3) * x 1)
      ((2 * Real.pi / 3) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) z :=
    hp1.const_mul (2 * Real.pi / 3)
  have hcos : HasFDerivAt (fun x : Planar => Real.cos ((2 * Real.pi / 3) * x 1))
      ((-Real.sin ((2 * Real.pi / 3) * z 1)) •
        ((2 * Real.pi / 3) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1))) z :=
    (Real.hasDerivAt_cos _).comp_hasFDerivAt z hθ
  have hsin : HasFDerivAt (fun x : Planar => Real.sin ((2 * Real.pi / 3) * x 1))
      ((Real.cos ((2 * Real.pi / 3) * z 1)) •
        ((2 * Real.pi / 3) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1))) z :=
    (Real.hasDerivAt_sin _).comp_hasFDerivAt z hθ
  let e0 : Planar := EuclideanSpace.single 0 1
  let e1 : Planar := EuclideanSpace.single 1 1
  have hcomb := ((hr.mul hcos).smul_const e0).add ((hr.mul hsin).smul_const e1)
  have hfun : (fun y : Planar =>
      ((1 + (ρ - 1) * (y 0 + 1 / 2)) * Real.cos ((2 * Real.pi / 3) * y 1)) • e0 +
      ((1 + (ρ - 1) * (y 0 + 1 / 2)) * Real.sin ((2 * Real.pi / 3) * y 1)) • e1) =
      polarChart ρ := by
    ext x i; fin_cases i <;> simp [polarChart, e0, e1]
  have hder : ContinuousLinearMap.smulRight
        ((1 + (ρ - 1) * (z 0 + 1 / 2)) •
          ((-Real.sin ((2 * Real.pi / 3) * z 1)) •
            ((2 * Real.pi / 3) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1))) +
          Real.cos ((2 * Real.pi / 3) * z 1) •
            ((ρ - 1) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)))
        e0 +
      ContinuousLinearMap.smulRight
        ((1 + (ρ - 1) * (z 0 + 1 / 2)) •
          ((Real.cos ((2 * Real.pi / 3) * z 1)) •
            ((2 * Real.pi / 3) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1))) +
          Real.sin ((2 * Real.pi / 3) * z 1) •
            ((ρ - 1) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)))
        e1 = polarChartDeriv ρ z := by
    ext h i
    fin_cases i <;>
      simp [polarChartDeriv, ContinuousLinearMap.smulRight_apply, e0, e1] <;> ring
  rw [← hfun, ← hder]
  exact hcomb

private theorem differentiable_polarChart (ρ : ℝ) : Differentiable ℝ (polarChart ρ) :=
  fun z => (hasFDerivAt_polarChart ρ z).differentiableAt

private theorem fderiv_polarChart (ρ : ℝ) (z : Planar) :
    fderiv ℝ (polarChart ρ) z = polarChartDeriv ρ z :=
  (hasFDerivAt_polarChart ρ z).fderiv

theorem norm_fderiv_polarChart_le {c₀ C₀ ρ : ℝ} (hc₀ : 1 < c₀) (hρ1 : c₀ ≤ ρ)
    (hρ2 : ρ ≤ C₀) {z : Planar} (hz : z ∈ openSquare 0 1) :
    ‖fderiv ℝ (polarChart ρ) z‖ ≤ C₀ * (1 + 2 * Real.pi / 3) := by
  have hC₀ : 0 < C₀ := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [fderiv_polarChart]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  simp only [mem_openSquare_iff, WithLp.ofLp_zero, Pi.zero_apply] at hz
  have hrad_nn : 0 ≤ 1 + (ρ - 1) * (z 0 + 1 / 2) := by nlinarith [hz.1]
  have hrad_le : 1 + (ρ - 1) * (z 0 + 1 / 2) ≤ C₀ := by nlinarith [hz.2.1]
  have hρ_nn : 0 ≤ ρ - 1 := by linarith
  have hρ_le : ρ - 1 ≤ C₀ * (1 + 2 * Real.pi / 3) := by nlinarith
  have hnorm_sq : ‖polarChartDeriv ρ z h‖ ^ 2 =
      ((ρ - 1) * h 0) ^ 2 + ((2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) * h 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, polarChartDeriv_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq ((2 * Real.pi / 3) * z 1)
    calc ((ρ - 1) * h 0 * Real.cos ((2 * Real.pi / 3) * z 1) -
            (2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) * h 1 *
              Real.sin ((2 * Real.pi / 3) * z 1)) ^ 2 +
          ((ρ - 1) * h 0 * Real.sin ((2 * Real.pi / 3) * z 1) +
            (2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) * h 1 *
              Real.cos ((2 * Real.pi / 3) * z 1)) ^ 2
        = (((ρ - 1) * h 0) ^ 2 +
            ((2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) * h 1) ^ 2) *
          (Real.cos ((2 * Real.pi / 3) * z 1) ^ 2 +
            Real.sin ((2 * Real.pi / 3) * z 1) ^ 2) := by ring
      _ = ((ρ - 1) * h 0) ^ 2 +
            ((2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) * h 1) ^ 2 := by rw [hcs, mul_one]
  have hh_sq : ‖h‖ ^ 2 = (h 0) ^ 2 + (h 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]
  have ha_le : ((ρ - 1) * h 0) ^ 2 ≤ (C₀ * (1 + 2 * Real.pi / 3)) ^ 2 * (h 0) ^ 2 := by
    have : (ρ - 1) ^ 2 ≤ (C₀ * (1 + 2 * Real.pi / 3)) ^ 2 :=
      ((sq_le_sq₀ hρ_nn (by positivity)).2 hρ_le)
    nlinarith [sq_nonneg (h 0)]
  have hb_le : ((2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) * h 1) ^ 2 ≤
      (C₀ * (1 + 2 * Real.pi / 3)) ^ 2 * (h 1) ^ 2 := by
    have h1 : (2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) ≤ C₀ * (1 + 2 * Real.pi / 3) := by
      nlinarith
    have h2 : ((2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2))) ^ 2 ≤
        (C₀ * (1 + 2 * Real.pi / 3)) ^ 2 :=
      ((sq_le_sq₀ (mul_nonneg (by positivity) hrad_nn) (by positivity)).2 h1)
    nlinarith [sq_nonneg (h 1)]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [hnorm_sq]
  calc ((ρ - 1) * h 0) ^ 2 +
        ((2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) * h 1) ^ 2
      ≤ (C₀ * (1 + 2 * Real.pi / 3)) ^ 2 * (h 0) ^ 2 +
          (C₀ * (1 + 2 * Real.pi / 3)) ^ 2 * (h 1) ^ 2 := add_le_add ha_le hb_le
    _ = (C₀ * (1 + 2 * Real.pi / 3)) ^ 2 * ((h 0) ^ 2 + (h 1) ^ 2) := by ring
    _ = (C₀ * (1 + 2 * Real.pi / 3) * ‖h‖) ^ 2 := by rw [← hh_sq]; ring

private theorem det_fderiv_polarChart (ρ : ℝ) (z : Planar) :
    (fderiv ℝ (polarChart ρ) z).det =
      (ρ - 1) * (2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hmat := LinearMap.det_toMatrix b
    ((fderiv ℝ (polarChart ρ) z : Planar →L[ℝ] Planar) : Planar →ₗ[ℝ] Planar)
  rw [ContinuousLinearMap.det, ← hmat]
  simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe,
    fderiv_polarChart, polarChartDeriv_apply, PiLp.single_apply]
  have hcs := Real.cos_sq_add_sin_sq ((2 * Real.pi / 3) * z 1)
  calc ((ρ - 1) * 1 * Real.cos ((2 * Real.pi / 3) * z 1) -
          (2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) * 0 *
            Real.sin ((2 * Real.pi / 3) * z 1)) *
        ((ρ - 1) * 0 * Real.sin ((2 * Real.pi / 3) * z 1) +
          (2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) * 1 *
            Real.cos ((2 * Real.pi / 3) * z 1)) -
        ((ρ - 1) * 0 * Real.cos ((2 * Real.pi / 3) * z 1) -
          (2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) * 1 *
            Real.sin ((2 * Real.pi / 3) * z 1)) *
        ((ρ - 1) * 1 * Real.sin ((2 * Real.pi / 3) * z 1) +
          (2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) * 0 *
            Real.cos ((2 * Real.pi / 3) * z 1))
      = (ρ - 1) * (2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) *
          (Real.cos ((2 * Real.pi / 3) * z 1) ^ 2 +
            Real.sin ((2 * Real.pi / 3) * z 1) ^ 2) := by ring
    _ = (ρ - 1) * (2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) := by rw [hcs, mul_one]

theorem abs_det_fderiv_polarChart_bounds {c₀ C₀ ρ : ℝ} (hc₀ : 1 < c₀) (hρ1 : c₀ ≤ ρ)
    (hρ2 : ρ ≤ C₀) {z : Planar} (hz : z ∈ openSquare 0 1) :
    (c₀ - 1) * (2 * Real.pi / 3) ≤ |(fderiv ℝ (polarChart ρ) z).det| ∧
      |(fderiv ℝ (polarChart ρ) z).det| ≤ C₀ ^ 2 * (2 * Real.pi / 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  simp only [mem_openSquare_iff, WithLp.ofLp_zero, Pi.zero_apply] at hz
  rw [det_fderiv_polarChart]
  have hrad_gt : 1 < 1 + (ρ - 1) * (z 0 + 1 / 2) := by nlinarith [hz.1]
  have hrad_le : 1 + (ρ - 1) * (z 0 + 1 / 2) ≤ C₀ := by nlinarith [hz.2.1]
  have hdet_pos : 0 < (ρ - 1) * (2 * Real.pi / 3) * (1 + (ρ - 1) * (z 0 + 1 / 2)) := by
    have : 0 < (ρ - 1) * (2 * Real.pi / 3) := by nlinarith
    nlinarith
  rw [abs_of_pos hdet_pos]
  refine ⟨?_, ?_⟩
  · have : (c₀ - 1) * (2 * Real.pi / 3) ≤ (ρ - 1) * (2 * Real.pi / 3) := by nlinarith
    nlinarith
  · have : (ρ - 1) * (1 + (ρ - 1) * (z 0 + 1 / 2)) ≤ C₀ ^ 2 := by nlinarith
    nlinarith

private theorem lipschitzWith_arctan_one : LipschitzWith 1 Real.arctan := by
  refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun x => ?_
  simp only [Real.deriv_arctan, one_div, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)))]
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])

theorem dist_polarInv_le {c₀ C₀ ρ : ℝ} (hc₀ : 1 < c₀) (hρ1 : c₀ ≤ ρ)
    (hρ2 : ρ ≤ C₀) {w₁ w₂ : Planar} (hw₁ : w₁ ∈ annulusSector₀ ρ) (hw₂ : w₂ ∈ annulusSector₀ ρ) :
    dist (polarInv ρ w₁) (polarInv ρ w₂) ≤
      (1 / (c₀ - 1) + 12 * C₀ / Real.pi) * dist w₁ w₂ := by
  have hC₀ : 0 ≤ C₀ := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [mem_annulusSector₀_iff] at hw₁ hw₂
  have hw₁0 : 1 / 2 < w₁ 0 := by linarith [hw₁.1, hw₁.2.2]
  have hw₂0 : 1 / 2 < w₂ 0 := by linarith [hw₂.1, hw₂.2.2]
  have hw₁0_pos : 0 < w₁ 0 := by linarith
  have hw₂0_pos : 0 < w₂ 0 := by linarith
  have hw₂0_le : |w₂ 0| ≤ C₀ := (PiLp.norm_apply_le w₂ 0).trans (by linarith [hw₂.2.1])
  have hw₂1_le : |w₂ 1| ≤ C₀ := (PiLp.norm_apply_le w₂ 1).trans (by linarith [hw₂.2.1])
  have hd0 : |w₁ 0 - w₂ 0| ≤ dist w₁ w₂ := by
    rw [dist_eq_norm]; exact PiLp.norm_apply_le (w₁ - w₂) 0
  have hd1 : |w₁ 1 - w₂ 1| ≤ dist w₁ w₂ := by
    rw [dist_eq_norm]; exact PiLp.norm_apply_le (w₁ - w₂) 1
  have hc0_bound : |(polarInv ρ w₁) 0 - (polarInv ρ w₂) 0| ≤ (1 / (c₀ - 1)) * dist w₁ w₂ := by
    simp only [polarInv, Matrix.cons_val_zero]
    have hsub : ((‖w₁‖ - 1) / (ρ - 1) - 1 / 2) - ((‖w₂‖ - 1) / (ρ - 1) - 1 / 2) =
        (‖w₁‖ - ‖w₂‖) / (ρ - 1) := by ring
    rw [hsub, abs_div, abs_of_pos (by linarith : 0 < ρ - 1), div_eq_inv_mul, one_div]
    exact mul_le_mul (inv_anti₀ (by linarith) (by linarith))
      ((abs_norm_sub_norm_le w₁ w₂).trans (by rw [dist_eq_norm])) (abs_nonneg _) (by positivity)
  have hrat_bound : |w₁ 1 / w₁ 0 - w₂ 1 / w₂ 0| ≤ 8 * C₀ * dist w₁ w₂ := by
    have hw₁0_ne : w₁ 0 ≠ 0 := hw₁0_pos.ne'
    have hw₂0_ne : w₂ 0 ≠ 0 := hw₂0_pos.ne'
    have hdiff : w₁ 1 / w₁ 0 - w₂ 1 / w₂ 0 =
        ((w₁ 1 - w₂ 1) * w₂ 0 + w₂ 1 * (w₂ 0 - w₁ 0)) / (w₁ 0 * w₂ 0) := by field_simp; ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos hw₁0_pos hw₂0_pos)]
    have hnum : |(w₁ 1 - w₂ 1) * w₂ 0 + w₂ 1 * (w₂ 0 - w₁ 0)| ≤ 2 * C₀ * dist w₁ w₂ := by
      calc |(w₁ 1 - w₂ 1) * w₂ 0 + w₂ 1 * (w₂ 0 - w₁ 0)|
          ≤ |(w₁ 1 - w₂ 1) * w₂ 0| + |w₂ 1 * (w₂ 0 - w₁ 0)| := abs_add_le _ _
        _ = |w₁ 1 - w₂ 1| * |w₂ 0| + |w₂ 1| * |w₁ 0 - w₂ 0| := by
            rw [abs_mul, abs_mul, abs_sub_comm (w₂ 0) (w₁ 0)]
        _ ≤ dist w₁ w₂ * C₀ + C₀ * dist w₁ w₂ := by gcongr
        _ = 2 * C₀ * dist w₁ w₂ := by ring
    have hden : (1 : ℝ) / 4 ≤ w₁ 0 * w₂ 0 := by nlinarith
    calc |(w₁ 1 - w₂ 1) * w₂ 0 + w₂ 1 * (w₂ 0 - w₁ 0)| / (w₁ 0 * w₂ 0)
        ≤ (2 * C₀ * dist w₁ w₂) / (w₁ 0 * w₂ 0) :=
          div_le_div_of_nonneg_right hnum (mul_pos hw₁0_pos hw₂0_pos).le
      _ ≤ (2 * C₀ * dist w₁ w₂) / (1 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = 8 * C₀ * dist w₁ w₂ := by ring
  have hc1_bound : |(polarInv ρ w₁) 1 - (polarInv ρ w₂) 1| ≤ (12 * C₀ / Real.pi) * dist w₁ w₂ := by
    simp only [polarInv, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have hat : |Real.arctan (w₁ 1 / w₁ 0) - Real.arctan (w₂ 1 / w₂ 0)| ≤
        |w₁ 1 / w₁ 0 - w₂ 1 / w₂ 0| := by
      simpa [Real.dist_eq] using lipschitzWith_arctan_one.dist_le_mul (w₁ 1 / w₁ 0) (w₂ 1 / w₂ 0)
    calc (3 / (2 * Real.pi)) * |Real.arctan (w₁ 1 / w₁ 0) - Real.arctan (w₂ 1 / w₂ 0)|
        ≤ (3 / (2 * Real.pi)) * (8 * C₀ * dist w₁ w₂) :=
          mul_le_mul_of_nonneg_left (hat.trans hrat_bound) (by positivity)
      _ = (12 * C₀ / Real.pi) * dist w₁ w₂ := by field_simp; ring
  have hnorm_sum : dist (polarInv ρ w₁) (polarInv ρ w₂) ≤
      |(polarInv ρ w₁) 0 - (polarInv ρ w₂) 0| + |(polarInv ρ w₁) 1 - (polarInv ρ w₂) 1| := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
    have ha : 0 ≤ |(polarInv ρ w₁) 0 - (polarInv ρ w₂) 0| := abs_nonneg _
    have hb : 0 ≤ |(polarInv ρ w₁) 1 - (polarInv ρ w₂) 1| := abs_nonneg _
    calc Real.sqrt (|(polarInv ρ w₁) 0 - (polarInv ρ w₂) 0| ^ 2 +
            |(polarInv ρ w₁) 1 - (polarInv ρ w₂) 1| ^ 2)
        ≤ Real.sqrt ((|(polarInv ρ w₁) 0 - (polarInv ρ w₂) 0| +
            |(polarInv ρ w₁) 1 - (polarInv ρ w₂) 1|) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = |(polarInv ρ w₁) 0 - (polarInv ρ w₂) 0| + |(polarInv ρ w₁) 1 - (polarInv ρ w₂) 1| :=
          Real.sqrt_sq (by linarith)
  linarith

theorem lintegral_polarChart_le {c₀ C₀ ρ : ℝ} (hc₀ : 1 < c₀) (hρ1 : c₀ ≤ ρ)
    (hρ2 : ρ ≤ C₀) (f : Planar → ℝ≥0∞) :
    ∫⁻ w in (annulusSector₀ ρ : Set Planar), f w ≤
      ENNReal.ofReal (C₀ ^ 2 * (2 * Real.pi / 3)) *
        ∫⁻ z in (openSquare 0 1 : Set Planar), f (polarChart ρ z) := by
  have hρ_gt1 : 1 < ρ := hc₀.trans_le hρ1
  have hlin := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (openSquare 0 1).isOpen.measurableSet
    (fun z _ => (hasFDerivAt_polarChart ρ z).hasFDerivWithinAt)
    (polarChart_injOn hρ_gt1) f
  rw [polarChart_image_eq hρ_gt1] at hlin
  rw [hlin, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (openSquare 0 1).isOpen.measurableSet fun z hz => ?_
  rw [← fderiv_polarChart]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal
      (abs_det_fderiv_polarChart_bounds hc₀ hρ1 hρ2 (SetLike.mem_coe.1 hz)).2)
    zero_le

private theorem lintegral_polarChart_ge {c₀ C₀ ρ : ℝ} (hc₀ : 1 < c₀) (hρ1 : c₀ ≤ ρ)
    (hρ2 : ρ ≤ C₀) (f : Planar → ℝ≥0∞) :
    ENNReal.ofReal ((c₀ - 1) * (2 * Real.pi / 3)) *
        ∫⁻ z in (openSquare 0 1 : Set Planar), f (polarChart ρ z) ≤
      ∫⁻ w in (annulusSector₀ ρ : Set Planar), f w := by
  have hρ_gt1 : 1 < ρ := hc₀.trans_le hρ1
  have hlin := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (openSquare 0 1).isOpen.measurableSet
    (fun z _ => (hasFDerivAt_polarChart ρ z).hasFDerivWithinAt)
    (polarChart_injOn hρ_gt1) f
  rw [polarChart_image_eq hρ_gt1] at hlin
  rw [hlin, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (openSquare 0 1).isOpen.measurableSet fun z hz => ?_
  rw [← fderiv_polarChart]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal
      (abs_det_fderiv_polarChart_bounds hc₀ hρ1 hρ2 (SetLike.mem_coe.1 hz)).1)
    zero_le

private theorem abs_det_rotQuad (k : Fin 4) :
    |(rotQuad k : Planar →L[ℝ] Planar).det| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hmat := LinearMap.det_toMatrix b
    ((rotQuad k : Planar →L[ℝ] Planar) : Planar →ₗ[ℝ] Planar)
  rw [ContinuousLinearMap.det, ← hmat, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
  fin_cases k <;> simp [rotQuad]

private theorem preimage_annulusSectorQuad_rotQuad (ρ : ℝ) (k : Fin 4) :
    (rotQuad k) ⁻¹' (annulusSectorQuad ρ k : Set Planar) = (annulusSector₀ ρ : Set Planar) := by
  ext z
  simp only [Set.mem_preimage, annulusSectorQuad]
  exact ⟨fun ⟨w, hw, h⟩ => (rotQuad k).injective h ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩

private theorem measurePreserving_rotQuad (ρ : ℝ) (k : Fin 4) :
    MeasurePreserving (rotQuad k)
      (volume.restrict (annulusSector₀ ρ : Set Planar))
      (volume.restrict (annulusSectorQuad ρ k : Set Planar)) := by
  have hmp0 := (rotQuad k).measurePreserving
  refine ⟨(rotQuad k).continuous.measurable, ?_⟩
  ext A hA
  have hpre : (rotQuad k) ⁻¹' A ∩ (annulusSector₀ ρ : Set Planar) =
      (rotQuad k) ⁻¹' (A ∩ (annulusSectorQuad ρ k : Set Planar)) := by
    rw [Set.preimage_inter, preimage_annulusSectorQuad_rotQuad]
  rw [Measure.map_apply (rotQuad k).continuous.measurable hA,
    Measure.restrict_apply ((rotQuad k).continuous.measurable hA),
    Measure.restrict_apply hA, hpre,
    ← Measure.map_apply (rotQuad k).continuous.measurable
      (hA.inter (annulusSectorQuad ρ k).isOpen.measurableSet),
    hmp0.map_eq]

section PullbackInvariance

open TauCeti

/-- Pullback of $L^{1,q}(\mathrm{annulusSector}_0(\rho))$ along `polarChart ρ` lies in
$L^{1,q}(Q(0, 1))$ with seminorm controlled uniformly for $1 < c_0 \le \rho \le C_0$. -/
theorem inHomogeneousW1q_comp_polarChart {c₀ C₀ ρ q : ℝ} (hc₀ : 1 < c₀)
    (hρ1 : c₀ ≤ ρ) (hρ2 : ρ ≤ C₀) (hq : 1 ≤ q) {F : Planar → ℝ}
    (hF : InHomogeneousW1q (annulusSector₀ ρ) q F) :
    InHomogeneousW1q (openSquare 0 1) q (fun z => F (polarChart ρ z)) ∧
      homogeneousW1qSeminorm (openSquare 0 1) q (fun z => F (polarChart ρ z)) ≤
        (C₀ * (1 + 2 * Real.pi / 3)) *
          ((c₀ - 1) * (2 * Real.pi / 3)) ^ (-1 / q) *
          homogeneousW1qSeminorm (annulusSector₀ ρ) q F := by
  have hρ_gt1 : 1 < ρ := hc₀.trans_le hρ1
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hC₀ : 0 < C₀ := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfact : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq⟩
  have hsec_b : Bornology.IsBounded (annulusSector₀ ρ : Set Planar) :=
    (isBounded_openAnnulus 0 1 ρ).subset fun _ hw =>
      mem_openAnnulus_iff.2 ⟨by simpa using hw.1, by simpa using hw.2.1⟩
  obtain ⟨_, u, huv, _⟩ := hF.exists_w1p (annulusSector₀ ρ) subset_rfl hsec_b
  let L₁ : ℝ := C₀ * (1 + 2 * Real.pi / 3)
  let J_min : ℝ := (c₀ - 1) * (2 * Real.pi / 3)
  have hL₁_pos : 0 < L₁ := by positivity
  have hJ_pos : 0 < J_min := by positivity
  let C_comp := W1p.compL (mu := volume) (U := openSquare 0 1) (V := annulusSector₀ ρ)
    (p := ENNReal.ofReal q) (polarChart ρ) hq_top
    (differentiable_polarChart ρ).differentiableOn (polarChart_injOn hρ_gt1)
    (polarChart_mapsTo hρ_gt1) (fun z hz => norm_fderiv_polarChart_le hc₀ hρ1 hρ2 hz)
    hJ_pos (fun z hz => (abs_det_fderiv_polarChart_bounds hc₀ hρ1 hρ2 hz).1)
  have hqmp : QuasiMeasurePreserving (polarChart ρ)
      (volume.restrict (openSquare 0 1 : Set Planar))
      (volume.restrict (annulusSector₀ ρ : Set Planar)) :=
    ⟨(differentiable_polarChart ρ).continuous.measurable.aemeasurable,
      Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn volume (openSquare 0 1).isOpen
          (differentiable_polarChart ρ).differentiableOn (polarChart_injOn hρ_gt1)
          (polarChart_mapsTo hρ_gt1) hJ_pos
          (fun z hz => (abs_det_fderiv_polarChart_bounds hc₀ hρ1 hρ2 hz).1))⟩
  let w₀ := C_comp u
  have hw₀v : W1p.value w₀ =ᵐ[volume.restrict (openSquare 0 1 : Set Planar)]
      fun z => F (polarChart ρ z) :=
    (W1p.value_compL_ae (polarChart ρ) hq_top
      (differentiable_polarChart ρ).differentiableOn (polarChart_injOn hρ_gt1)
      (polarChart_mapsTo hρ_gt1) (fun z hz => norm_fderiv_polarChart_le hc₀ hρ1 hρ2 hz)
      hJ_pos (fun z hz => (abs_det_fderiv_polarChart_bounds hc₀ hρ1 hρ2 hz).1) u).trans
      (hqmp.ae huv)
  have hW1q' : InHomogeneousW1q (openSquare 0 1) q (fun z => F (polarChart ρ z)) :=
    ⟨hq, hF.continuousOn.comp (differentiable_polarChart ρ).continuous.continuousOn
      (polarChart_mapsTo hρ_gt1), W1p.gradient w₀, Lp.memLp _, fun U' hU' _ => by
        have hUle : U' ≤ openSquare 0 1 := hU'
        refine ⟨W1p.restrictL (p := ENNReal.ofReal q) hUle w₀, ?_, ?_⟩
        · exact (W1p.value_restrictL_ae hUle w₀).trans
            (ae_restrict_of_ae_restrict_of_subset hU' hw₀v)
        · exact W1p.gradient_restrictL_ae hUle w₀⟩
  refine ⟨hW1q', ?_⟩
  rw [← norm_w1p_gradient_eq_homogeneousW1qSeminorm hq hW1q' w₀ hw₀v,
    ← norm_w1p_gradient_eq_homogeneousW1qSeminorm hq hF u huv]
  have hg_ae := W1p.gradient_compL_ae (polarChart ρ) hq_top
    (differentiable_polarChart ρ).differentiableOn (polarChart_injOn hρ_gt1)
    (polarChart_mapsTo hρ_gt1) (fun z hz => norm_fderiv_polarChart_le hc₀ hρ1 hρ2 hz)
    hJ_pos (fun z hz => (abs_det_fderiv_polarChart_bounds hc₀ hρ1 hρ2 hz).1) u
  have hgrad_pt : ∀ᵐ z ∂volume.restrict (openSquare 0 1 : Set Planar),
      ‖W1p.gradient w₀ z‖ ≤ L₁ * ‖W1p.gradient u (polarChart ρ z)‖ := by
    filter_upwards [hg_ae, ae_restrict_mem (openSquare 0 1).isOpen.measurableSet] with z hz hz_sq
    rw [hz]
    calc ‖(fderiv ℝ (polarChart ρ) z).adjoint (W1p.gradient u (polarChart ρ z))‖
        ≤ ‖(fderiv ℝ (polarChart ρ) z).adjoint‖ *
            ‖W1p.gradient u (polarChart ρ z)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (polarChart ρ) z‖ * ‖W1p.gradient u (polarChart ρ z)‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ L₁ * ‖W1p.gradient u (polarChart ρ z)‖ :=
          mul_le_mul_of_nonneg_right (norm_fderiv_polarChart_le hc₀ hρ1 hρ2 hz_sq) (norm_nonneg _)
  have hae_m : AEStronglyMeasurable (fun z => W1p.gradient u (polarChart ρ z))
      (volume.restrict (openSquare 0 1 : Set Planar)) :=
    (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving hqmp
  have h_elp : eLpNorm (W1p.gradient w₀) (ENNReal.ofReal q)
      (volume.restrict (openSquare 0 1 : Set Planar)) ≤
      ENNReal.ofReal (L₁ * J_min ^ (-1 / q)) *
        eLpNorm (W1p.gradient u) (ENNReal.ofReal q)
          (volume.restrict (annulusSector₀ ρ : Set Planar)) := by
    have h1 : eLpNorm (W1p.gradient w₀) (ENNReal.ofReal q)
        (volume.restrict (openSquare 0 1 : Set Planar)) ≤
        ENNReal.ofReal L₁ *
          eLpNorm (fun z => W1p.gradient u (polarChart ρ z)) (ENNReal.ofReal q)
            (volume.restrict (openSquare 0 1 : Set Planar)) := by
      calc eLpNorm (W1p.gradient w₀) (ENNReal.ofReal q)
              (volume.restrict (openSquare 0 1 : Set Planar))
          ≤ eLpNorm (fun z => L₁ • ‖W1p.gradient u (polarChart ρ z)‖) (ENNReal.ofReal q)
              (volume.restrict (openSquare 0 1 : Set Planar)) :=
            eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hgrad_pt.mono fun z hz => by
              simpa [smul_eq_mul,
                Real.norm_of_nonneg (mul_nonneg hL₁_pos.le (norm_nonneg _))] using hz)
        _ = ‖L₁‖ₑ *
              eLpNorm (fun z => ‖W1p.gradient u (polarChart ρ z)‖) (ENNReal.ofReal q)
                (volume.restrict (openSquare 0 1 : Set Planar)) :=
            eLpNorm_const_smul L₁ (fun z => ‖W1p.gradient u (polarChart ρ z)‖)
              (ENNReal.ofReal q) (volume.restrict (openSquare 0 1 : Set Planar))
        _ = ENNReal.ofReal L₁ *
              eLpNorm (fun z => W1p.gradient u (polarChart ρ z)) (ENNReal.ofReal q)
                (volume.restrict (openSquare 0 1 : Set Planar)) := by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hL₁_pos, eLpNorm_norm _ hae_m]
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul hL₁_pos.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
    rw [eLpNorm_eq_eLpNorm' hq_ne hq_top hae_m, eLpNorm'_eq_lintegral_eNorm,
      eLpNorm_eq_eLpNorm' hq_ne hq_top (Lp.aestronglyMeasurable _), eLpNorm'_eq_lintegral_eNorm,
      ENNReal.toReal_ofReal hq0.le]
    have hlin := lintegral_polarChart_ge hc₀ hρ1 hρ2 (fun w => ‖W1p.gradient u w‖ₑ ^ q)
    have hpow := ENNReal.rpow_le_rpow hlin (one_div_nonneg.2 hq0.le)
    have hJ_rpow : ENNReal.ofReal J_min ^ (1 / q) = ENNReal.ofReal (J_min ^ (1 / q)) :=
      ENNReal.ofReal_rpow_of_pos hJ_pos
    rw [ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal J_min)
        (∫⁻ z in (openSquare 0 1 : Set Planar), ‖W1p.gradient u (polarChart ρ z)‖ₑ ^ q)
        (one_div_nonneg.2 hq0.le),
      hJ_rpow] at hpow
    have hcancel : J_min ^ (1 / q) * J_min ^ (-1 / q) = 1 := by
      rw [← Real.rpow_add hJ_pos]
      have : 1 / q + -1 / q = 0 := by ring
      rw [this, Real.rpow_zero]
    calc (∫⁻ z in (openSquare 0 1 : Set Planar),
            ‖W1p.gradient u (polarChart ρ z)‖ₑ ^ q) ^ (1 / q)
        = ENNReal.ofReal (J_min ^ (-1 / q)) *
            (ENNReal.ofReal (J_min ^ (1 / q)) *
              (∫⁻ z in (openSquare 0 1 : Set Planar),
                ‖W1p.gradient u (polarChart ρ z)‖ₑ ^ q) ^ (1 / q)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hJ_pos.le _),
            mul_comm (J_min ^ (-1 / q)), hcancel, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (J_min ^ (-1 / q)) *
            (∫⁻ w in (annulusSector₀ ρ : Set Planar), ‖W1p.gradient u w‖ₑ ^ q) ^ (1 / q) :=
          mul_le_mul_of_nonneg_left hpow zero_le
  rw [Lp.norm_def, Lp.norm_def]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) h_elp
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal

/-- Orthogonal pullback of $L^{1,q}(\mathrm{annulusSectorQuad}\,\rho\,k)$ along `rotQuad k`
preserves $L^{1,q}$ membership and the $L^q$ gradient seminorm. -/
theorem inHomogeneousW1q_comp_rotQuad {ρ q : ℝ} (k : Fin 4) {F : Planar → ℝ}
    (hF : InHomogeneousW1q (annulusSectorQuad ρ k) q F) :
    InHomogeneousW1q (annulusSector₀ ρ) q (fun z => F (rotQuad k z)) ∧
      homogeneousW1qSeminorm (annulusSector₀ ρ) q (fun z => F (rotQuad k z)) =
        homogeneousW1qSeminorm (annulusSectorQuad ρ k) q F := by
  have hq : 1 ≤ q := hF.one_le
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfact : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq⟩
  have hsec_b : Bornology.IsBounded (annulusSectorQuad ρ k : Set Planar) :=
    (isBounded_openAnnulus 0 1 ρ).subset (annulusSectorQuad_le_openAnnulus k)
  obtain ⟨_, u, huv, _⟩ := hF.exists_w1p (annulusSectorQuad ρ k) subset_rfl hsec_b
  have he_diff : Differentiable ℝ (rotQuad k) :=
    (rotQuad k).toContinuousLinearEquiv.differentiable
  have he_inj : Function.Injective (rotQuad k) := (rotQuad k).injective
  have he_maps : MapsTo (rotQuad k) (annulusSector₀ ρ) (annulusSectorQuad ρ k) :=
    fun z hz => ⟨z, hz, rfl⟩
  have hfderiv_eq : ∀ z : Planar,
      fderiv ℝ (rotQuad k) z = (rotQuad k : Planar →L[ℝ] Planar) := fun z =>
    (rotQuad k).toContinuousLinearEquiv.fderiv
  have he_norm : ∀ z ∈ (annulusSector₀ ρ : Set Planar),
      ‖fderiv ℝ (rotQuad k) z‖ ≤ 1 := fun z _ => by
    rw [hfderiv_eq]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have he_det : ∀ z ∈ (annulusSector₀ ρ : Set Planar),
      1 ≤ |(fderiv ℝ (rotQuad k) z).det| := fun z _ => by
    rw [hfderiv_eq, abs_det_rotQuad k]
  let C_comp := W1p.compL (mu := volume) (U := annulusSector₀ ρ) (V := annulusSectorQuad ρ k)
    (p := ENNReal.ofReal q) (rotQuad k) hq_top he_diff.differentiableOn he_inj.injOn
    he_maps he_norm zero_lt_one he_det
  have hmp_rot := measurePreserving_rotQuad ρ k
  have hqmp := hmp_rot.quasiMeasurePreserving
  let w₀ := C_comp u
  have hw₀v : W1p.value w₀ =ᵐ[volume.restrict (annulusSector₀ ρ : Set Planar)]
      fun z => F (rotQuad k z) :=
    (W1p.value_compL_ae (rotQuad k) hq_top he_diff.differentiableOn he_inj.injOn
      he_maps he_norm zero_lt_one he_det u).trans (hqmp.ae huv)
  have hW1q' : InHomogeneousW1q (annulusSector₀ ρ) q (fun z => F (rotQuad k z)) :=
    ⟨hq, hF.continuousOn.comp (rotQuad k).continuous.continuousOn he_maps,
      W1p.gradient w₀, Lp.memLp _, fun U' hU' _ => by
        have hUle : U' ≤ annulusSector₀ ρ := hU'
        refine ⟨W1p.restrictL (p := ENNReal.ofReal q) hUle w₀, ?_, ?_⟩
        · exact (W1p.value_restrictL_ae hUle w₀).trans
            (ae_restrict_of_ae_restrict_of_subset hU' hw₀v)
        · exact W1p.gradient_restrictL_ae hUle w₀⟩
  refine ⟨hW1q', ?_⟩
  rw [← norm_w1p_gradient_eq_homogeneousW1qSeminorm hq hW1q' w₀ hw₀v,
    ← norm_w1p_gradient_eq_homogeneousW1qSeminorm hq hF u huv]
  have hg_ae := W1p.gradient_compL_ae (rotQuad k) hq_top he_diff.differentiableOn
    he_inj.injOn he_maps he_norm zero_lt_one he_det u
  have hgrad_norm_ae : ∀ᵐ z ∂volume.restrict (annulusSector₀ ρ : Set Planar),
      ‖W1p.gradient w₀ z‖ = ‖W1p.gradient u (rotQuad k z)‖ := by
    filter_upwards [hg_ae] with z hz
    rw [hz, hfderiv_eq]
    have hadj : ((rotQuad k : Planar →L[ℝ] Planar).adjoint : Planar →L[ℝ] Planar) =
        ((rotQuad k).symm : Planar →L[ℝ] Planar) := by
      refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      simpa using (rotQuad k).inner_map_map ((rotQuad k).symm v) y
    rw [hadj]
    exact (rotQuad k).symm.norm_map _
  have hae_u_meas : AEStronglyMeasurable (fun z => W1p.gradient u (rotQuad k z))
      (volume.restrict (annulusSector₀ ρ : Set Planar)) :=
    (Lp.aestronglyMeasurable (W1p.gradient u)).comp_measurePreserving hmp_rot
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  calc eLpNorm (W1p.gradient w₀) (ENNReal.ofReal q)
          (volume.restrict (annulusSector₀ ρ : Set Planar))
      = eLpNorm (fun z => ‖W1p.gradient w₀ z‖) (ENNReal.ofReal q)
          (volume.restrict (annulusSector₀ ρ : Set Planar)) :=
        (eLpNorm_norm _ (Lp.aestronglyMeasurable _)).symm
    _ = eLpNorm (fun z => ‖W1p.gradient u (rotQuad k z)‖) (ENNReal.ofReal q)
          (volume.restrict (annulusSector₀ ρ : Set Planar)) :=
        eLpNorm_congr_ae hgrad_norm_ae
    _ = eLpNorm (fun z => W1p.gradient u (rotQuad k z)) (ENNReal.ofReal q)
          (volume.restrict (annulusSector₀ ρ : Set Planar)) :=
        eLpNorm_norm _ hae_u_meas
    _ = eLpNorm (W1p.gradient u) (ENNReal.ofReal q)
          (volume.restrict (annulusSectorQuad ρ k : Set Planar)) :=
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp_rot

end PullbackInvariance

end AnnulusCharts

end PaperLib.Analysis.Sobolev

end
