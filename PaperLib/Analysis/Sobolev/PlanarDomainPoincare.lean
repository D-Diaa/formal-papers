/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.PlanarHomogeneousPoincare

import PaperLib.Analysis.Sobolev.PlanarAnnulusPoincare
import PaperLib.Analysis.Sobolev.PlanarAnnulusSharpness
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Disc
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Poincaré–Sobolev, Morrey–Hölder, and Taylor Estimates on Planar Domains

This module establishes scale-invariant Poincaré–Sobolev inequalities, Morrey–Hölder estimates,
first-order Taylor approximation bounds, and a thin-annulus sharpness counterexample on open planar
squares, open Euclidean discs, and open annuli of bounded aspect ratio in
`PaperLib.Analysis.Sobolev.Planar` (`EuclideanSpace ℝ (Fin 2)`), together with the generalized
domain-averaged first-order Taylor polynomial `PaperLib.Analysis.Sobolev.taylorFirstOrder` on
finite-dimensional real inner product spaces. All definitions and theorems in this file are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Analysis.Sobolev.taylorFirstOrder`: first-order Taylor polynomial with
  domain-averaged gradient on open subsets of a finite-dimensional real inner product space.
* `PaperLib.Analysis.Sobolev.setIntegral_grad_sub_setAverage_rpow_le_openSquare`,
  `PaperLib.Analysis.Sobolev.setIntegral_grad_sub_setAverage_rpow_le_ball`,
  `PaperLib.Analysis.Sobolev.setIntegral_grad_sub_setAverage_rpow_le_openAnnulus`: scale-invariant
  $L^{r'}(\Omega)$ Poincaré–Sobolev inequalities ($r' = 2r/(2-r)$) for the gradient of
  $F \in L^{2,r}(\Omega)$ when $1 < r < 2$, on open squares, open discs, and bounded-aspect-ratio
  open annuli.
* `PaperLib.Analysis.Sobolev.norm_sub_le_of_inHomogeneousW1q_openSquare`,
  `PaperLib.Analysis.Sobolev.norm_sub_le_of_inHomogeneousW1q_ball`,
  `PaperLib.Analysis.Sobolev.norm_sub_le_of_inHomogeneousW1q_openAnnulus`: scale-invariant
  Morrey–Hölder estimates $|F(x) - F(y)| \le C \|x - y\|^{1 - 2/q} \|\nabla F\|_{L^q(\Omega)}$
  for $2 < q$ on open squares, open discs, and bounded-aspect-ratio open annuli.
* `PaperLib.Analysis.Sobolev.norm_taylorFirstOrder_sub_le_openSquare`,
  `PaperLib.Analysis.Sobolev.norm_sub_taylorFirstOrder_le_openSquare`,
  `PaperLib.Analysis.Sobolev.norm_taylorFirstOrder_sub_le_ball`,
  `PaperLib.Analysis.Sobolev.norm_sub_taylorFirstOrder_le_ball`,
  `PaperLib.Analysis.Sobolev.norm_taylorFirstOrder_sub_le_openAnnulus`,
  `PaperLib.Analysis.Sobolev.norm_sub_taylorFirstOrder_le_openAnnulus`: scale-invariant base-point
  Hölder continuity and $O(\|x - y\|^{2 - 2/r})$ remainder bounds for `taylorFirstOrder` when
  $F \in L^{2,r}(\Omega)$ ($1 < r < 2$).
* `PaperLib.Analysis.Sobolev.not_morrey_uniform_thin_annulus`: sharpness counterexample showing that
  the Morrey constant degenerates on thin annuli $\{1 < \|x\| < R\}$ as $R \to 1^+$.

## References

* L. Evans, *Partial Differential Equations* (2010), American Mathematical Society,
  DOI `10.1090/gsm/019` (`evans2010`).
* J. Nečas, *Direct Methods in the Theory of Elliptic Equations* (2011), Springer Berlin
  Heidelberg, DOI `10.1007/978-3-642-10455-8` (`necas2011`).
* M. S. Agranovich, *Sobolev Spaces, Their Generalizations and Elliptic Problems in Smooth and
  Lipschitz Domains* (2015), Springer International Publishing,
  DOI `10.1007/978-3-319-14648-5` (`agranovich2015`).
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations* (1994),
  Springer New York, DOI `10.1007/978-1-4757-3866-7` (`galdi1994`).
* W. P. Ziemer, *Weakly Differentiable Functions* (1989), Springer New York,
  DOI `10.1007/978-1-4612-1015-3` (`ziemer1989`).
* V. Maz'ya, *Sobolev Spaces* (2011), Springer Berlin Heidelberg,
  DOI `10.1007/978-3-642-15564-2` (`mazya2011`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.Sobolev

/-! ### Section 1: Reference Convex Lipschitz Domain Bounds and Planar Transfer -/

section ReferenceConvexBounds

private abbrev ProdPlane := WithLp 2 (ℝ × ℝ)

private theorem finrank_prodPlane : finrank ℝ ProdPlane = 2 :=
  planarEquiv.toLinearEquiv.finrank_eq.symm.trans (by rw [finrank_euclideanSpace_fin])

private theorem memLp_norm_of_integrableOn_rpow {F : Type*} [NormedAddCommGroup F]
    {E : Set Planar} {p : ℝ} (hp : 0 < p)
    {f : Planar → F} (hf_meas : AEStronglyMeasurable f (volume.restrict E))
    (hf_int : IntegrableOn (fun x => ‖f x‖ ^ p) E volume) :
    MemLp f (ENNReal.ofReal p) (volume.restrict E) := by
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hf_meas,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp.le) ?_
  have hfin := hf_int.hasFiniteIntegral.ne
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

private theorem add_rpow_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  let ⟨_, hconv⟩ := convexOn_rpow hp
  have hcv := hconv (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hcv
  have h1 : ((a + b) / 2) ^ p ≤ (a ^ p + b ^ p) / 2 := by
    have heq1 : (a + b) / 2 = 1 / 2 * a + 1 / 2 * b := by ring
    have heq2 : (a ^ p + b ^ p) / 2 = 1 / 2 * a ^ p + 1 / 2 * b ^ p := by ring
    rw [heq1, heq2]; exact hcv
  rw [Real.div_rpow (add_nonneg ha hb) (by norm_num : (0 : ℝ) ≤ 2)] at h1
  have h2p : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have h2 : (a + b) ^ p ≤ 2 ^ p * ((a ^ p + b ^ p) / 2) :=
    ((div_le_iff₀ h2p).1 h1).trans_eq (mul_comm _ _)
  calc (a + b) ^ p ≤ 2 ^ p * ((a ^ p + b ^ p) / 2) := h2
    _ = (2 ^ p * 2 ^ (-1 : ℝ)) * (a ^ p + b ^ p) := by rw [Real.rpow_neg_one]; ring
    _ = 2 ^ (p - 1) * (a ^ p + b ^ p) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← sub_eq_add_neg]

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
    filter_upwards with x; simp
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
  have hpw := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex ENNReal.ofReal_ne_top hVc hVb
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
    congr 1; simp_rw [hnorm_rpow]; rw [← integral_norm_eq_lintegral_eNorm hmeas_rpow]
    refine setIntegral_congr_ae V.isOpen.measurableSet ?_
    filter_upwards with x _; rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [hint_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hsob_v.trans (ENNReal.ofReal_le_ofReal ?_))
  calc (Csob : ℝ) * ‖v‖ ≤ (Csob : ℝ) * ((Cpw + 1) * ‖TauCeti.W1p.gradient u‖) := by gcongr
    _ ≤ ((Csob : ℝ) * (Cpw + 1) + 1) * ‖TauCeti.W1p.gradient u‖ := by
        nlinarith [norm_nonneg (TauCeti.W1p.gradient u)]

private theorem eqOn_of_ae_eq_on_open {V : Opens ProdPlane} {g h : ProdPlane → ℝ}
    (hg : ContinuousOn g (V : Set ProdPlane)) (hh : ContinuousOn h (V : Set ProdPlane))
    (hae : g =ᵐ[volume.restrict (V : Set ProdPlane)] h) :
    Set.EqOn g h (V : Set ProdPlane) := by
  have h1 : Continuous fun z : ↥(V : Set ProdPlane) => g z :=
    continuousOn_iff_continuous_domRestrict.1 hg
  have h2 : Continuous fun z : ↥(V : Set ProdPlane) => h z :=
    continuousOn_iff_continuous_domRestrict.1 hh
  have hae_sub : (fun z : ↥(V : Set ProdPlane) => g z) =ᵐ[volume.comap Subtype.val]
      fun z : ↥(V : Set ProdPlane) => h z := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : Subtype.val '' {z : ↥(V : Set ProdPlane) | g z ≠ h z} ⊆
        {z : ProdPlane | g z ≠ h z} ∩ (V : Set ProdPlane) := by
      rintro _ ⟨⟨z, hzV⟩, hz, rfl⟩; exact ⟨hz, hzV⟩
    rw [V.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply]
    refine measure_mono_null hsub ?_
    rw [← Measure.restrict_apply' V.isOpen.measurableSet]; exact ae_iff.1 hae
  intro z hz
  have hpos_open : ∀ {U : Set ↥(V : Set ProdPlane)}, IsOpen U → U.Nonempty →
      volume.comap Subtype.val U ≠ 0 := fun hUo hUne => by
    rw [V.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply]
    exact ((V.isOpen.isOpenMap_subtype_val _ hUo).measure_pos volume
      (hUne.image Subtype.val)).ne'
  have hdense : Dense {z : ↥(V : Set ProdPlane) | g z = h z} := by
    rw [dense_iff_inter_open]; intro U hUo hUne
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hUsub : U ⊆ {z : ↥(V : Set ProdPlane) | g z ≠ h z} := fun w hwU hw =>
      Set.eq_empty_iff_forall_notMem.1 hempty w ⟨hwU, hw⟩
    exact hpos_open hUo hUne (measure_mono_null hUsub (ae_iff.1 hae_sub))
  exact congr_fun (h1.ext_on hdense h2 fun w hw => hw) ⟨z, hz⟩

private theorem exists_lipschitz_convex_morrey {V : Opens ProdPlane} {L : ℝ≥0}
    (hVlip : (V : Set ProdPlane).IsLipschitzDomainWith L) (hVb : IsBounded (V : Set ProdPlane))
    (hVc : Convex ℝ (V : Set ProdPlane)) (hVne : (V : Set ProdPlane).Nonempty)
    {qnn : ℝ≥0} (hq : (2 : ℝ≥0) < qnn) [Fact (1 ≤ (qnn : ℝ≥0∞))] :
    ∃ C > 0, ∀ (f : ProdPlane → ℝ) (u : TauCeti.W1p volume V (qnn : ℝ≥0∞)),
      ContinuousOn f (V : Set ProdPlane) →
      (TauCeti.W1p.value u =ᵐ[volume.restrict (V : Set ProdPlane)] f) →
      ∀ x ∈ V, ∀ y ∈ V,
        |f x - f y| ≤ C * dist x y ^ (1 - 2 / (qnn : ℝ)) * ‖TauCeti.W1p.gradient u‖ := by
  have hq_gt_dim : (finrank ℝ ProdPlane : ℝ≥0) < qnn := by
    rw [finrank_prodPlane]; exact_mod_cast hq
  obtain ⟨T, hT⟩ := TauCeti.W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith
    (p := qnn) hq_gt_dim hVlip hVb
  obtain ⟨Cpw, hCpw_def⟩ : ∃ Cpw : ℝ, Cpw = volume.real (ball (0 : ProdPlane) 1) *
      Metric.diam (V : Set ProdPlane) ^ (finrank ℝ ProdPlane + 1) /
      volume.real (V : Set ProdPlane) := ⟨_, rfl⟩
  have hVpos : volume (V : Set ProdPlane) ≠ 0 := (V.isOpen.measure_pos volume hVne).ne'
  have hCpw0 : 0 ≤ Cpw := by rw [hCpw_def]; positivity
  refine ⟨‖T‖ * (Cpw + 1) + 1, by positivity, fun f u hfc huv x hx y hy => ?_⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = ⨍ z in (V : Set ProdPlane), TauCeti.W1p.value u z := ⟨_, rfl⟩
  obtain ⟨v, hv_val, hv_grad⟩ := w1p_sub_const_exists hVb u m
  have hpw : eLpNorm (fun z => TauCeti.W1p.value u z - m) (qnn : ℝ≥0∞)
      (volume.restrict (V : Set ProdPlane)) ≤
      ENNReal.ofReal Cpw * ‖TauCeti.W1p.gradient u‖ₑ := by
    rw [hm_def, hCpw_def]
    exact TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex ENNReal.coe_ne_top hVc hVb
      V.isOpen.measurableSet.nullMeasurableSet subset_rfl hVpos u
  have hval_norm : ‖TauCeti.W1p.value v‖ ≤ Cpw * ‖TauCeti.W1p.gradient u‖ := by
    rw [Lp.norm_def]; refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ENNReal.ofReal_mul hCpw0, ofReal_norm]
    calc eLpNorm (TauCeti.W1p.value v) (qnn : ℝ≥0∞) (volume.restrict (V : Set ProdPlane))
        = eLpNorm (fun z => TauCeti.W1p.value u z - m) (qnn : ℝ≥0∞)
            (volume.restrict (V : Set ProdPlane)) := eLpNorm_congr_ae hv_val
      _ ≤ ENNReal.ofReal Cpw * ‖TauCeti.W1p.gradient u‖ₑ := hpw
  have hv_norm : ‖v‖ ≤ (Cpw + 1) * ‖TauCeti.W1p.gradient u‖ := by
    calc ‖v‖ ≤ ‖TauCeti.W1p.value v‖ + ‖TauCeti.W1p.gradient v‖ :=
          TauCeti.W1p.norm_le_norm_value_add_norm_gradient v
      _ = ‖TauCeti.W1p.value v‖ + ‖TauCeti.W1p.gradient u‖ := by rw [hv_grad]
      _ ≤ Cpw * ‖TauCeti.W1p.gradient u‖ + ‖TauCeti.W1p.gradient u‖ := by linarith
      _ = (Cpw + 1) * ‖TauCeti.W1p.gradient u‖ := by ring
  classical
  let g : ProdPlane → ℝ := fun z =>
    if hz : z ∈ closure (V : Set ProdPlane) then T v ⟨z, hz⟩ else 0
  have hg_cont : ContinuousOn g (V : Set ProdPlane) := by
    have hcl : ContinuousOn g (closure (V : Set ProdPlane)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert (T v).continuous using 1; ext z; exact dite_eq_left z.property
    exact hcl.mono subset_closure
  have hae_fg : ∀ᵐ z ∂volume.restrict (V : Set ProdPlane), g z = f z - m := by
    rw [ae_restrict_iff' V.isOpen.measurableSet]
    have h1 := (ae_restrict_iff' V.isOpen.measurableSet).1 hv_val
    have h2 := (ae_restrict_iff' V.isOpen.measurableSet).1 huv
    filter_upwards [h1, h2, hT v] with z hz1 hz2 hz3 hzV
    dsimp [g]; rw [dite_eq_left (subset_closure hzV), hz3 hzV, hz1 hzV, hz2 hzV]
  have heq_on : Set.EqOn g (fun z => f z - m) (V : Set ProdPlane) :=
    eqOn_of_ae_eq_on_open hg_cont (hfc.sub continuousOn_const) hae_fg
  have hfx : f x - m = T v ⟨x, subset_closure hx⟩ := by
    have hgx := heq_on hx; dsimp [g] at hgx; rw [dite_eq_left (subset_closure hx)] at hgx
    exact hgx.symm
  have hfy : f y - m = T v ⟨y, subset_closure hy⟩ := by
    have hgy := heq_on hy; dsimp [g] at hgy; rw [dite_eq_left (subset_closure hy)] at hgy
    exact hgy.symm
  have hexp_eq : ((1 - (finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ≥0) / qnn : ℝ≥0) : ℝ) =
      1 - 2 / (qnn : ℝ) := by
    have hle : (finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ≥0) / qnn ≤ 1 :=
      (div_le_one (zero_lt_two.trans hq)).2 hq_gt_dim.le
    rw [NNReal.coe_sub hle, NNReal.coe_one, NNReal.coe_div, finrank_prodPlane]; norm_num
  have hholder : edist (T v ⟨x, subset_closure hx⟩) (T v ⟨y, subset_closure hy⟩) ≤
      ‖T v‖₊ * edist (⟨x, subset_closure hx⟩ : ↥(closure (V : Set ProdPlane)))
        ⟨y, subset_closure hy⟩ ^
          ((1 - (finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ≥0) / qnn : ℝ≥0) : ℝ) := by
    simpa only [TauCeti.HolderSpace.coe_toBoundedContinuousFunction] using
      ((T v).memHolder.holderWith.mono (T v).nnHolderNorm_le)
        ⟨x, subset_closure hx⟩ ⟨y, subset_closure hy⟩
  have hdist_real : dist (T v ⟨x, subset_closure hx⟩) (T v ⟨y, subset_closure hy⟩) ≤
      ‖T v‖ * dist x y ^ (1 - 2 / (qnn : ℝ)) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← edist_dist]
    refine hholder.trans ?_; rw [hexp_eq]
    have hexp_nn : 0 ≤ 1 - 2 / (qnn : ℝ) := by rw [← hexp_eq]; exact NNReal.coe_nonneg _
    have hed : edist (⟨x, subset_closure hx⟩ : ↥(closure (V : Set ProdPlane)))
        ⟨y, subset_closure hy⟩ ≤ ENNReal.ofReal (dist x y) := by
      rw [Subtype.edist_eq, edist_dist]
    have hpow_le : edist (⟨x, subset_closure hx⟩ : ↥(closure (V : Set ProdPlane)))
        ⟨y, subset_closure hy⟩ ^ (1 - 2 / (qnn : ℝ)) ≤
        ENNReal.ofReal (dist x y) ^ (1 - 2 / (qnn : ℝ)) := ENNReal.rpow_le_rpow hed hexp_nn
    have hcoe_nn : (‖T v‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖T v‖ :=
      (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (T v))).symm
    rw [hcoe_nn, ENNReal.ofReal_mul (norm_nonneg (T v)),
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hexp_nn]
    exact mul_le_mul_of_nonneg_left hpow_le zero_le
  have htv : ‖T v‖ ≤ ‖T‖ * ((Cpw + 1) * ‖TauCeti.W1p.gradient u‖) :=
    (ContinuousLinearMap.le_opNorm T v).trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
  have hstep1 : |f x - f y| ≤ ‖T‖ * ((Cpw + 1) * ‖TauCeti.W1p.gradient u‖) *
      dist x y ^ (1 - 2 / (qnn : ℝ)) := by
    have hdiff_eq : |(f x - m) - (f y - m)| =
        dist (T v ⟨x, subset_closure hx⟩) (T v ⟨y, subset_closure hy⟩) :=
      (congrArg abs (congrArg₂ (· - ·) hfx hfy)).trans
        (Real.dist_eq (T v ⟨x, subset_closure hx⟩) (T v ⟨y, subset_closure hy⟩)).symm
    calc |f x - f y| = |(f x - m) - (f y - m)| :=
          congrArg abs (by ring : f x - f y = (f x - m) - (f y - m))
      _ = dist (T v ⟨x, subset_closure hx⟩) (T v ⟨y, subset_closure hy⟩) := hdiff_eq
      _ ≤ ‖T v‖ * dist x y ^ (1 - 2 / (qnn : ℝ)) := hdist_real
      _ ≤ ‖T‖ * ((Cpw + 1) * ‖TauCeti.W1p.gradient u‖) * dist x y ^ (1 - 2 / (qnn : ℝ)) :=
          mul_le_mul_of_nonneg_right htv (Real.rpow_nonneg dist_nonneg _)
  obtain ⟨opT, hopT⟩ : ∃ opT : ℝ, opT = ‖T‖ := ⟨_, rfl⟩
  obtain ⟨gnorm, hgnorm⟩ : ∃ gnorm : ℝ, gnorm = ‖TauCeti.W1p.gradient u‖ := ⟨_, rfl⟩
  obtain ⟨dpow, hdpow⟩ : ∃ dpow : ℝ, dpow = dist x y ^ (1 - 2 / (qnn : ℝ)) := ⟨_, rfl⟩
  have hgnorm0 : 0 ≤ gnorm := hgnorm ▸ norm_nonneg _
  have hdpow0 : 0 ≤ dpow := hdpow ▸ Real.rpow_nonneg dist_nonneg _
  rw [← hopT, ← hgnorm, ← hdpow] at hstep1 ⊢
  calc |f x - f y| ≤ opT * ((Cpw + 1) * gnorm) * dpow := hstep1
    _ = (opT * (Cpw + 1)) * (dpow * gnorm) := by ring
    _ ≤ (opT * (Cpw + 1) + 1) * (dpow * gnorm) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg hdpow0 hgnorm0)
    _ = (opT * (Cpw + 1) + 1) * dpow * gnorm := by ring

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
    ext y; simp only [Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe, hUV,
      LinearIsometryEquiv.apply_symm_apply]
  rw [← hpre, ← Measure.map_apply planarEquiv.symm.continuous.measurable
    (hA.inter U.isOpen.measurableSet), hmp.map_eq]

private theorem unitSquareProd_eq_image :
    (unitSquareProd : Set ProdPlane) = planarEquiv '' (openSquare (0 : Planar) 1 : Set Planar) := by
  ext y; simp only [Set.mem_image, ← preimage_unitSquareProd_eq_openSquare, Set.mem_preimage]
  exact ⟨fun hy => ⟨planarEquiv.symm y, by simpa using hy, by simp⟩,
    by rintro ⟨x, hx, rfl⟩; exact hx⟩

private theorem unitSquareProd_nonempty : (unitSquareProd : Set ProdPlane).Nonempty := by
  rw [unitSquareProd_eq_image]
  refine ⟨planarEquiv (0 : Planar), 0, ?_, rfl⟩
  simp only [SetLike.mem_coe, mem_openSquare_iff]; norm_num

private theorem isBounded_unitSquareProd : IsBounded (unitSquareProd : Set ProdPlane) := by
  rw [unitSquareProd_eq_image]
  exact planarEquiv.lipschitzWith.isBounded_image (isBounded_openSquare 0 1)

private theorem convex_unitSquareProd : Convex ℝ (unitSquareProd : Set ProdPlane) := by
  rw [unitSquareProd_eq_image]
  exact (convex_openSquare 0 1).linear_image planarEquiv.toLinearMap

private theorem convex_unitDisc : Convex ℝ (TauCeti.unitDisc : Set ProdPlane) := by
  rw [TauCeti.coe_unitDisc]; exact convex_ball 0 1

private theorem unitDisc_nonempty : (TauCeti.unitDisc : Set ProdPlane).Nonempty := by
  refine ⟨0, ?_⟩; rw [TauCeti.coe_unitDisc]; exact Metric.mem_ball_self zero_lt_one

private theorem exists_unitBall_poincare_sobolev {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2)
    [Fact (1 ≤ ENNReal.ofReal r)] :
    ∃ C > 0, ∀ (w : TauCeti.W1p volume ⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩
        (ENNReal.ofReal r)),
      let r' := 2 * r / (2 - r)
      let m := ⨍ x in Metric.ball (0 : Planar) 1, TauCeti.W1p.value w x
      (∫ x in Metric.ball (0 : Planar) 1, |TauCeti.W1p.value w x - m| ^ r') ^ (1 / r') ≤
        C * ‖TauCeti.W1p.gradient w‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_lipschitz_convex_poincare_sobolev
    (TauCeti.isLipschitzDomainWith_unitDisc one_pos) TauCeti.isBounded_unitDisc
    convex_unitDisc unitDisc_nonempty hr1 hr2
  refine ⟨C, hC0, fun w => ?_⟩
  dsimp only
  obtain ⟨u, huv, _, hgrad_norm⟩ := w1p_pullback_planarEquiv
    TauCeti.isBounded_unitDisc preimage_unitDisc_eq_ball.symm w
  have hmp := measurePreserving_planarEquiv_symm
    (V := TauCeti.unitDisc) (U := ⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩)
    preimage_unitDisc_eq_ball.symm
  have hemb := planarEquiv.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding
  have hm_eq : ⨍ y in (TauCeti.unitDisc : Set ProdPlane), TauCeti.W1p.value u y =
      ⨍ x in Metric.ball (0 : Planar) 1, TauCeti.W1p.value w x := by
    rw [setAverage_eq, setAverage_eq, integral_congr_ae huv,
      hmp.integral_comp hemb (TauCeti.W1p.value w)]
    change (volume.real (TauCeti.unitDisc : Set ProdPlane))⁻¹ •
        ∫ x in ((⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩ : Opens Planar) : Set Planar),
          TauCeti.W1p.value w x =
      (volume.real (Metric.ball (0 : Planar) 1))⁻¹ •
        ∫ x in Metric.ball (0 : Planar) 1, TauCeti.W1p.value w x
    have h2 := congrArg (fun μ : Measure Planar => μ Set.univ) hmp.map_eq
    simp only [Measure.map_apply planarEquiv.symm.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ] at h2
    simp only [Opens.coe_mk, Measure.real, h2]
  set r' := 2 * r / (2 - r)
  set m := ⨍ x in Metric.ball (0 : Planar) 1, TauCeti.W1p.value w x
  have hint_eq : ∫ y in (TauCeti.unitDisc : Set ProdPlane), |TauCeti.W1p.value u y - m| ^ r' =
      ∫ x in Metric.ball (0 : Planar) 1, |TauCeti.W1p.value w x - m| ^ r' := by
    have hae : (fun y => |TauCeti.W1p.value u y - m| ^ r') =ᵐ[
        volume.restrict (TauCeti.unitDisc : Set ProdPlane)]
        fun y => |TauCeti.W1p.value w (planarEquiv.symm y) - m| ^ r' := by
      filter_upwards [huv] with y hy; rw [hy]
    rw [integral_congr_ae hae,
      hmp.integral_comp hemb (fun x => |TauCeti.W1p.value w x - m| ^ r')]
    rfl
  have hu_bound := hC u; dsimp only at hu_bound
  rw [hm_eq, hint_eq, hgrad_norm] at hu_bound; exact hu_bound

private theorem integrableOn_rpow_sub_of_inHomogeneousW1q_unitBall {r : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) {F : Planar → ℝ}
    (hF : InHomogeneousW1q ⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩ r F) :
    let r' := 2 * r / (2 - r)
    let m := ⨍ x in Metric.ball (0 : Planar) 1, F x
    IntegrableOn (fun x => |F x - m| ^ r') (Metric.ball (0 : Planar) 1) volume := by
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
  obtain ⟨_, w, hwv, _⟩ := hF.exists_w1p
    ⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩ subset_rfl Metric.isBounded_ball
  obtain ⟨u, huv, _, _⟩ :=
    w1p_pullback_planarEquiv TauCeti.isBounded_unitDisc preimage_unitDisc_eq_ball.symm w
  obtain ⟨Csob, hCsob⟩ := TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith
    (p := ENNReal.ofReal r) (pstar := ENNReal.ofReal r') ENNReal.ofReal_ne_top hexp
    (TauCeti.isLipschitzDomainWith_unitDisc one_pos) TauCeti.isBounded_unitDisc le_rfl
  have hu_mem : MemLp (TauCeti.W1p.value u) (ENNReal.ofReal r')
      (volume.restrict (TauCeti.unitDisc : Set ProdPlane)) :=
    (hCsob u).trans_lt (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := Csob)) eNorm_lt_top)
  have hmp := measurePreserving_planarEquiv_symm
    (V := TauCeti.unitDisc) (U := ⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩)
    preimage_unitDisc_eq_ball.symm
  have hemb := planarEquiv.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding
  have hpre_eq : planarEquiv.symm ⁻¹' Metric.ball (0 : Planar) 1 =
      (TauCeti.unitDisc : Set ProdPlane) := by
    ext y; simp only [Set.mem_preimage, ← preimage_unitDisc_eq_ball,
      LinearIsometryEquiv.apply_symm_apply]
  have hw_rpow : IntegrableOn (fun x => |TauCeti.W1p.value w x| ^ r')
      (Metric.ball (0 : Planar) 1) volume := by
    have hu_rpow : IntegrableOn (fun y => |TauCeti.W1p.value u y| ^ r')
        (TauCeti.unitDisc : Set ProdPlane) volume := by
      simpa [IntegrableOn, Real.norm_eq_abs, ENNReal.toReal_ofReal hr'0.le] using
        hu_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr'0).ne' ENNReal.ofReal_ne_top
    have hu_rpow' : IntegrableOn ((fun x => |TauCeti.W1p.value w x| ^ r') ∘ planarEquiv.symm)
        (planarEquiv.symm ⁻¹' Metric.ball (0 : Planar) 1)
        (volume.restrict (TauCeti.unitDisc : Set ProdPlane)) := by
      rw [hpre_eq]
      dsimp only [IntegrableOn]
      rw [Measure.restrict_restrict_of_subset subset_rfl]
      refine hu_rpow.congr_fun_ae ?_
      filter_upwards [huv] with y hy; simp [hy]
    have hback := (hmp.integrableOn_comp_preimage hemb).1 hu_rpow'
    change Integrable (fun x => |TauCeti.W1p.value w x| ^ r')
      ((volume.restrict (Metric.ball (0 : Planar) 1)).restrict (Metric.ball (0 : Planar) 1))
      at hback
    dsimp only [IntegrableOn]
    rwa [Measure.restrict_restrict_of_subset subset_rfl] at hback
  have hw_mem : MemLp (TauCeti.W1p.value w) (ENNReal.ofReal r')
      (volume.restrict (Metric.ball (0 : Planar) 1)) :=
    memLp_of_integrableOn_rpow hr'0 (Lp.aestronglyMeasurable _) hw_rpow
  have hfin_ball : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Planar) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  set m := ⨍ x in Metric.ball (0 : Planar) 1, F x
  have hsub_mem : MemLp (fun x => F x - m) (ENNReal.ofReal r')
      (volume.restrict (Metric.ball (0 : Planar) 1)) :=
    (hw_mem.ae_eq hwv).sub (memLp_const m)
  simpa [IntegrableOn, ENNReal.toReal_ofReal hr'0.le] using
    hsub_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr'0).ne' ENNReal.ofReal_ne_top

private theorem exists_unitBall_inHomogeneousW1q_poincare_sobolev {r : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) :
    ∃ C > 0, ∀ (F : Planar → ℝ),
      InHomogeneousW1q ⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩ r F →
      let r' := 2 * r / (2 - r)
      let m := ⨍ x in Metric.ball (0 : Planar) 1, F x
      IntegrableOn (fun x => |F x - m| ^ r') (Metric.ball (0 : Planar) 1) volume ∧
      (∫ x in Metric.ball (0 : Planar) 1, |F x - m| ^ r') ^ (1 / r') ≤
        C * homogeneousW1qSeminorm ⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩ r F := by
  have hr1' : 1 ≤ r := hr1.le
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr1'⟩
  obtain ⟨C, hC0, hC⟩ := exists_unitBall_poincare_sobolev hr1 hr2
  refine ⟨C, hC0, fun F hF => ⟨integrableOn_rpow_sub_of_inHomogeneousW1q_unitBall hr1 hr2 hF, ?_⟩⟩
  obtain ⟨_, w, hwv, _⟩ := hF.exists_w1p
    ⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩ subset_rfl Metric.isBounded_ball
  have hwv' : TauCeti.W1p.value w =ᵐ[volume.restrict (Metric.ball (0 : Planar) 1)] F := hwv
  have hm_eq : ⨍ x in Metric.ball (0 : Planar) 1, TauCeti.W1p.value w x =
      ⨍ x in Metric.ball (0 : Planar) 1, F x := by
    rw [setAverage_eq, setAverage_eq, integral_congr_ae hwv']
  let r' := 2 * r / (2 - r)
  let m := ⨍ x in Metric.ball (0 : Planar) 1, F x
  have hint_eq : ∫ x in Metric.ball (0 : Planar) 1, |TauCeti.W1p.value w x - m| ^ r' =
      ∫ x in Metric.ball (0 : Planar) 1, |F x - m| ^ r' := by
    refine integral_congr_ae ?_; filter_upwards [hwv'] with x hx; rw [hx]
  have hw_bound := hC w; dsimp only at hw_bound
  rw [hm_eq, hint_eq, norm_w1p_gradient_eq_homogeneousW1qSeminorm hr1' hF w hwv] at hw_bound
  exact hw_bound

private theorem transfer_planarEquiv_morrey {V : Opens ProdPlane} {U : Opens Planar}
    (hVb : IsBounded (V : Set ProdPlane))
    (hUV : (U : Set Planar) = planarEquiv ⁻¹' (V : Set ProdPlane))
    {q : ℝ} (hq : 2 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (hC_V : ∀ {qnn : ℝ≥0} (_hqnn : (2 : ℝ≥0) < qnn) [Fact (1 ≤ (qnn : ℝ≥0∞))],
      ∃ C > 0, ∀ (f : ProdPlane → ℝ) (u : TauCeti.W1p volume V (qnn : ℝ≥0∞)),
        ContinuousOn f (V : Set ProdPlane) →
        (TauCeti.W1p.value u =ᵐ[volume.restrict (V : Set ProdPlane)] f) →
        ∀ x ∈ V, ∀ y ∈ V,
          |f x - f y| ≤ C * dist x y ^ (1 - 2 / (qnn : ℝ)) * ‖TauCeti.W1p.gradient u‖) :
    ∃ C > 0, ∀ (f : Planar → ℝ) (w : TauCeti.W1p volume U (ENNReal.ofReal q)),
      ContinuousOn f (U : Set Planar) →
      (TauCeti.W1p.value w =ᵐ[volume.restrict (U : Set Planar)] f) →
      ∀ x ∈ U, ∀ y ∈ U,
        |f x - f y| ≤ C * dist x y ^ (1 - 2 / q) * ‖TauCeti.W1p.gradient w‖ := by
  have hq0 : 0 < q := by linarith
  have hqnn_coe : (Real.toNNReal q : ℝ) = q := Real.coe_toNNReal q hq0.le
  have hq1 : (1 : ℝ≥0) ≤ Real.toNNReal q := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, hqnn_coe]; linarith
  have hfact_qnn : Fact (1 ≤ ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)) :=
    ⟨ENNReal.one_le_coe_iff.2 hq1⟩
  obtain ⟨C, hC0, hC⟩ :=
    hC_V (qnn := Real.toNNReal q) (by rw [← NNReal.coe_lt_coe, hqnn_coe]; norm_num; exact hq)
  rw [hqnn_coe] at hC
  refine ⟨C, hC0, fun f w hfc hwf x hx y hy => ?_⟩
  obtain ⟨u, huv, _, hgrad_norm⟩ := w1p_pullback_planarEquiv hVb hUV w
  have hmp := measurePreserving_planarEquiv_symm hUV
  have hmaps : MapsTo planarEquiv.symm (V : Set ProdPlane) (U : Set Planar) := by
    intro z hz; rw [hUV]; simpa using hz
  have hfc' : ContinuousOn (fun z => f (planarEquiv.symm z)) (V : Set ProdPlane) :=
    hfc.comp planarEquiv.symm.continuous.continuousOn hmaps
  have hu_ae : TauCeti.W1p.value u =ᵐ[volume.restrict (V : Set ProdPlane)]
      fun z => f (planarEquiv.symm z) := huv.trans (hmp.quasiMeasurePreserving.ae hwf)
  have hx' : planarEquiv x ∈ V := by change x ∈ planarEquiv ⁻¹' (V : Set ProdPlane); rwa [← hUV]
  have hy' : planarEquiv y ∈ V := by change y ∈ planarEquiv ⁻¹' (V : Set ProdPlane); rwa [← hUV]
  have hb := hC (fun z => f (planarEquiv.symm z)) u hfc' hu_ae
    (planarEquiv x) hx' (planarEquiv y) hy'
  change _ ≤ _ * ‖TauCeti.W1p.gradient u‖ at hb
  rw [hgrad_norm] at hb
  simpa only [LinearIsometryEquiv.symm_apply_apply, planarEquiv.dist_map] using hb

private theorem exists_unitSquare_inHomogeneousW1q_morrey {q : ℝ} (hq : 2 < q) :
    ∃ C > 0, ∀ (F : Planar → ℝ),
      InHomogeneousW1q (openSquare (0 : Planar) 1) q F →
      ∀ x ∈ openSquare (0 : Planar) 1, ∀ y ∈ openSquare (0 : Planar) 1,
        |F x - F y| ≤ C * dist x y ^ (1 - 2 / q) *
          homogeneousW1qSeminorm (openSquare (0 : Planar) 1) q F := by
  have hq1 : 1 ≤ q := by linarith
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq1⟩
  obtain ⟨C, hC0, hC⟩ := transfer_planarEquiv_morrey isBounded_unitSquareProd
    preimage_unitSquareProd_eq_openSquare.symm hq
    (exists_lipschitz_convex_morrey isLipschitzDomainWith_unitSquareProd
      isBounded_unitSquareProd convex_unitSquareProd unitSquareProd_nonempty)
  refine ⟨C, hC0, fun F hF x hx y hy => ?_⟩
  obtain ⟨_, w, hwv, _⟩ :=
    hF.exists_w1p (openSquare (0 : Planar) 1) subset_rfl (isBounded_openSquare 0 1)
  have hb := hC F w hF.continuousOn hwv x hx y hy
  rwa [norm_w1p_gradient_eq_homogeneousW1qSeminorm hq1 hF w hwv] at hb

private theorem exists_unitBall_inHomogeneousW1q_morrey {q : ℝ} (hq : 2 < q) :
    ∃ C > 0, ∀ (F : Planar → ℝ),
      InHomogeneousW1q ⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩ q F →
      ∀ x ∈ Metric.ball (0 : Planar) 1, ∀ y ∈ Metric.ball (0 : Planar) 1,
        |F x - F y| ≤ C * dist x y ^ (1 - 2 / q) *
          homogeneousW1qSeminorm ⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩ q F := by
  have hq1 : 1 ≤ q := by linarith
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq1⟩
  obtain ⟨C, hC0, hC⟩ := transfer_planarEquiv_morrey
    (V := TauCeti.unitDisc) (U := ⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩)
    TauCeti.isBounded_unitDisc preimage_unitDisc_eq_ball.symm hq
    (exists_lipschitz_convex_morrey (TauCeti.isLipschitzDomainWith_unitDisc one_pos)
      TauCeti.isBounded_unitDisc convex_unitDisc unitDisc_nonempty)
  refine ⟨C, hC0, fun F hF x hx y hy => ?_⟩
  obtain ⟨_, w, hwv, _⟩ := hF.exists_w1p
    ⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩ subset_rfl Metric.isBounded_ball
  have hb := hC F w hF.continuousOn hwv x hx y hy
  rwa [norm_w1p_gradient_eq_homogeneousW1qSeminorm hq1 hF w hwv] at hb

end ReferenceConvexBounds

/-! ### Section 2: Affine Rescaling on Open Squares and Open Discs -/

section ScaleInvariantDomains

private theorem preimage_openSquare_affineScale (x₀ : Planar) {δ : ℝ} (hδ : 0 < δ) :
    (openSquare (0 : Planar) 1 : Set Planar) =
      (fun z => x₀ + δ • z) ⁻¹' (openSquare x₀ δ : Set Planar) := by
  ext z
  simp only [SetLike.mem_coe, mem_openSquare_iff, Set.mem_preimage, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : δ * (0 - 1 / 2) < δ * z 0 := mul_lt_mul_of_pos_left h1 hδ; linarith
    · have : δ * z 0 < δ * (0 + 1 / 2) := mul_lt_mul_of_pos_left h2 hδ; linarith
    · have : δ * (0 - 1 / 2) < δ * z 1 := mul_lt_mul_of_pos_left h3 hδ; linarith
    · have : δ * z 1 < δ * (0 + 1 / 2) := mul_lt_mul_of_pos_left h4 hδ; linarith
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem preimage_ball_affineScale (x₀ : Planar) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ((⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩ : Opens Planar) : Set Planar) =
      (fun z => x₀ + r₀ • z) ⁻¹'
        ((⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ : Opens Planar) : Set Planar) := by
  ext z
  simp only [Opens.coe_mk, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₀.le]
  exact ⟨fun hz => by nlinarith, fun hz => by nlinarith⟩

private theorem measurePreserving_affineScale_local (x₀ : Planar) {s : ℝ} (hs : 0 < s)
    (Ω Ω' : Opens Planar)
    (hΩ' : (Ω' : Set Planar) = (fun z => x₀ + s • z) ⁻¹' (Ω : Set Planar)) :
    MeasurePreserving (fun z : Planar => x₀ + s • z)
      (volume.restrict (Ω' : Set Planar))
      ((ENNReal.ofReal (s⁻¹ ^ 2) • (volume : Measure Planar)).restrict (Ω : Set Planar)) := by
  have hT : Measurable (fun z : Planar => x₀ + s • z) := by fun_prop
  have hmap : (volume : Measure Planar).map (fun z : Planar => x₀ + s • z) =
      ENNReal.ofReal (s⁻¹ ^ 2) • (volume : Measure Planar) := by
    change (volume : Measure Planar).map ((fun y : Planar => x₀ + y) ∘ (fun z => s • z)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_addHaar_smul volume hs.ne', Measure.map_smul _ (by fun_prop),
      (measurePreserving_add_left volume x₀).map_eq,
      finrank_euclideanSpace_fin, inv_pow, abs_of_pos (by positivity)]
  refine ⟨hT, ?_⟩
  ext A hA
  rw [Measure.map_apply hT hA, Measure.restrict_apply (hT hA),
    Measure.restrict_apply hA, hΩ', ← Set.preimage_inter,
    ← Measure.map_apply hT (hA.inter Ω.isOpen.measurableSet), hmap, smul_apply, smul_eq_mul]

private theorem affineScale_measurableEmbedding (x₀ : Planar) {s : ℝ} (hs : 0 < s) :
    MeasurableEmbedding (fun z : Planar => x₀ + s • z) :=
  (((LinearEquiv.smulOfNeZero ℝ Planar s hs.ne').toContinuousLinearEquiv.toHomeomorph).trans
    (Homeomorph.addLeft x₀)).measurableEmbedding

private theorem setIntegral_affineScale_local (x₀ : Planar) {s : ℝ} (hs : 0 < s)
    (Ω Ω' : Opens Planar)
    (hΩ' : (Ω' : Set Planar) = (fun z => x₀ + s • z) ⁻¹' (Ω : Set Planar))
    (f : Planar → ℝ) :
    ∫ z in (Ω' : Set Planar), f (x₀ + s • z) = s⁻¹ ^ 2 * ∫ y in (Ω : Set Planar), f y := by
  have h1 := (measurePreserving_affineScale_local x₀ hs Ω Ω' hΩ').integral_comp
    (affineScale_measurableEmbedding x₀ hs) f
  rwa [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at h1

private theorem setAverage_affineScale_local (x₀ : Planar) {s : ℝ} (hs : 0 < s)
    (Ω Ω' : Opens Planar)
    (hΩ' : (Ω' : Set Planar) = (fun z => x₀ + s • z) ⁻¹' (Ω : Set Planar))
    (f : Planar → ℝ) :
    ⨍ z in (Ω' : Set Planar), f (x₀ + s • z) = ⨍ y in (Ω : Set Planar), f y := by
  rw [setAverage_eq, setAverage_eq, setIntegral_affineScale_local x₀ hs Ω Ω' hΩ' f]
  have hvol : volume.real (Ω' : Set Planar) = s⁻¹ ^ 2 * volume.real (Ω : Set Planar) := by
    have h1 := setIntegral_affineScale_local x₀ hs Ω Ω' hΩ' (fun _ => (1 : ℝ))
    simpa [Measure.real, integral_const] using h1
  rw [hvol, smul_eq_mul, smul_eq_mul]
  have hs2 : s⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hs.ne')
  field_simp

private theorem rpow_integral_affineScale_local (x₀ : Planar) {s : ℝ} (hs : 0 < s)
    (Ω Ω' : Opens Planar)
    (hΩ' : (Ω' : Set Planar) = (fun z => x₀ + s • z) ⁻¹' (Ω : Set Planar))
    (g : Planar → ℝ) (p : ℝ) :
    (∫ z in (Ω' : Set Planar), |g (x₀ + s • z)| ^ p) ^ (1 / p) =
      s ^ (-2 / p) * (∫ y in (Ω : Set Planar), |g y| ^ p) ^ (1 / p) := by
  rw [setIntegral_affineScale_local x₀ hs Ω Ω' hΩ' (fun y => |g y| ^ p),
    Real.mul_rpow (sq_nonneg _)
      (setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ => Real.rpow_nonneg (abs_nonneg _) p)]
  congr 1
  rw [inv_pow, ← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le, ← Real.rpow_mul hs.le]
  congr 1; norm_num; ring

private theorem rescale_integrableOn_rpow_sub {r : ℝ} {Ω₀ : Opens Planar}
    (h_unit : ∀ (G : Planar → ℝ), InHomogeneousW1q Ω₀ r G →
      let r' := 2 * r / (2 - r)
      let m := ⨍ x in (Ω₀ : Set Planar), G x
      IntegrableOn (fun x => |G x - m| ^ r') (Ω₀ : Set Planar) volume)
    (x₀ : Planar) {s : ℝ} (hs : 0 < s) {Ω : Opens Planar}
    (hpre : (Ω₀ : Set Planar) = (fun z => x₀ + s • z) ⁻¹' (Ω : Set Planar))
    (F : Planar → ℝ) (hF : InHomogeneousW1q Ω r F) :
    let r' := 2 * r / (2 - r)
    let m := ⨍ x in (Ω : Set Planar), F x
    IntegrableOn (fun x => |F x - m| ^ r') (Ω : Set Planar) volume := by
  dsimp only
  obtain ⟨hF', _⟩ := InHomogeneousW1q.comp_add_smul hF x₀ hs hpre
  set r' := 2 * r / (2 - r)
  set m := ⨍ x in (Ω : Set Planar), F x
  have hint' := h_unit (fun z => F (x₀ + s • z)) hF'
  dsimp only at hint'
  rw [setAverage_affineScale_local x₀ hs Ω Ω₀ hpre F] at hint'
  have hmp := measurePreserving_affineScale_local x₀ hs Ω Ω₀ hpre
  have hemb := affineScale_measurableEmbedding x₀ hs
  have hint_pre : IntegrableOn ((fun y => |F y - m| ^ r') ∘ fun z => x₀ + s • z)
      ((fun z => x₀ + s • z) ⁻¹' (Ω : Set Planar))
      (volume.restrict (Ω₀ : Set Planar)) := by
    rw [← hpre]; dsimp only [IntegrableOn]; rwa [Measure.restrict_restrict_of_subset subset_rfl]
  have hback := (hmp.integrableOn_comp_preimage hemb).1 hint_pre
  dsimp only [IntegrableOn] at hback
  rw [Measure.restrict_restrict_of_subset subset_rfl, Measure.restrict_smul] at hback
  exact (integrable_smul_measure (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top).1 hback

private theorem rescale_poincare_sobolev {r : ℝ} (_hr1 : 1 < r) (_hr2 : r < 2)
    {C : ℝ} {Ω₀ : Opens Planar}
    (hC₀ : ∀ (F : Planar → ℝ), InHomogeneousW1q Ω₀ r F →
      let r' := 2 * r / (2 - r)
      let m := ⨍ x in (Ω₀ : Set Planar), F x
      (∫ x in (Ω₀ : Set Planar), |F x - m| ^ r') ^ (1 / r') ≤
        C * homogeneousW1qSeminorm Ω₀ r F)
    (x₀ : Planar) {s : ℝ} (hs : 0 < s) {Ω : Opens Planar}
    (hpre : (Ω₀ : Set Planar) = (fun z => x₀ + s • z) ⁻¹' (Ω : Set Planar))
    (F : Planar → ℝ) (hF : InHomogeneousW1q Ω r F) :
    let r' := 2 * r / (2 - r)
    let m := ⨍ x in (Ω : Set Planar), F x
    (∫ x in (Ω : Set Planar), |F x - m| ^ r') ^ (1 / r') ≤
      C * homogeneousW1qSeminorm Ω r F := by
  dsimp only
  obtain ⟨hF', hsem'⟩ := InHomogeneousW1q.comp_add_smul hF x₀ hs hpre
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hsem'
  let r' := 2 * r / (2 - r)
  have hm_eq := setAverage_affineScale_local x₀ hs Ω Ω₀ hpre F
  let m := ⨍ x in (Ω : Set Planar), F x
  have hb := hC₀ (fun z => F (x₀ + s • z)) hF'
  dsimp only at hb
  rw [hm_eq, hsem', rpow_integral_affineScale_local x₀ hs Ω Ω₀ hpre (fun y => F y - m) r'] at hb
  have hexp : -2 / r' = 1 - 2 / r := by dsimp [r']; field_simp; ring
  rw [hexp] at hb
  have hspos : 0 < s ^ (1 - 2 / r) := Real.rpow_pos_of_pos hs _
  have hmul : s ^ (1 - 2 / r) * (∫ x in (Ω : Set Planar), |F x - m| ^ r') ^ (1 / r') ≤
      s ^ (1 - 2 / r) * (C * homogeneousW1qSeminorm Ω r F) := by
    calc s ^ (1 - 2 / r) * (∫ x in (Ω : Set Planar), |F x - m| ^ r') ^ (1 / r')
        ≤ C * (s ^ (1 - 2 / r) * homogeneousW1qSeminorm Ω r F) := hb
      _ = s ^ (1 - 2 / r) * (C * homogeneousW1qSeminorm Ω r F) := by ring
  exact le_of_mul_le_mul_left hmul hspos

private theorem rescale_morrey {q C : ℝ} {Ω₀ : Opens Planar}
    (hC₀ : ∀ (F : Planar → ℝ), InHomogeneousW1q Ω₀ q F →
      ∀ x ∈ Ω₀, ∀ y ∈ Ω₀,
        |F x - F y| ≤ C * dist x y ^ (1 - 2 / q) * homogeneousW1qSeminorm Ω₀ q F)
    (x₀ : Planar) {s : ℝ} (hs : 0 < s) {Ω : Opens Planar}
    (hpre : (Ω₀ : Set Planar) = (fun z => x₀ + s • z) ⁻¹' (Ω : Set Planar))
    (F : Planar → ℝ) (hF : InHomogeneousW1q Ω q F)
    {x y : Planar} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    |F x - F y| ≤ C * dist x y ^ (1 - 2 / q) * homogeneousW1qSeminorm Ω q F := by
  obtain ⟨hF', hsem'⟩ := InHomogeneousW1q.comp_add_smul hF x₀ hs hpre
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hsem'
  let pt : Planar → Planar := fun u => s⁻¹ • (u - x₀)
  have hpt_id : ∀ u : Planar, x₀ + s • pt u = u := fun u => by
    simp [pt, smul_smul, mul_inv_cancel₀ hs.ne']
  have hpt_mem : ∀ {u : Planar}, u ∈ Ω → pt u ∈ Ω₀ := fun {u} hu => by
    change pt u ∈ (Ω₀ : Set Planar); rw [hpre, Set.mem_preimage, hpt_id]; exact hu
  have hdist : dist (pt x) (pt y) = s⁻¹ * dist x y := by
    dsimp [pt]; rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
      ← dist_eq_norm, dist_sub_right]
  have hb := hC₀ (fun z => F (x₀ + s • z)) hF' (pt x) (hpt_mem hx) (pt y) (hpt_mem hy)
  rw [hpt_id, hpt_id, hsem', hdist, Real.mul_rpow (inv_nonneg.2 hs.le) dist_nonneg] at hb
  have hcancel : (s⁻¹) ^ (1 - 2 / q) * s ^ (1 - 2 / q) = 1 := by
    rw [← Real.mul_rpow (inv_nonneg.2 hs.le) hs.le, inv_mul_cancel₀ hs.ne', Real.one_rpow]
  calc |F x - F y|
      ≤ C * ((s⁻¹) ^ (1 - 2 / q) * dist x y ^ (1 - 2 / q)) *
          (s ^ (1 - 2 / q) * homogeneousW1qSeminorm Ω q F) := hb
    _ = C * dist x y ^ (1 - 2 / q) * homogeneousW1qSeminorm Ω q F *
          ((s⁻¹) ^ (1 - 2 / q) * s ^ (1 - 2 / q)) := by ring
    _ = C * dist x y ^ (1 - 2 / q) * homogeneousW1qSeminorm Ω q F := by
        rw [hcancel, mul_one]

private theorem exists_openSquare_poincare_sobolev {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    ∃ C > 0, ∀ (x₀ : Planar) {δ : ℝ}, 0 < δ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW1q (openSquare x₀ δ) r F →
        let r' := 2 * r / (2 - r)
        let m := ⨍ x in (openSquare x₀ δ : Set Planar), F x
        IntegrableOn (fun x => |F x - m| ^ r') (openSquare x₀ δ : Set Planar) volume ∧
        (∫ x in (openSquare x₀ δ : Set Planar), |F x - m| ^ r') ^ (1 / r') ≤
          C * homogeneousW1qSeminorm (openSquare x₀ δ) r F := by
  obtain ⟨C, hC0, hC⟩ := exists_unitSquare_poincare_sobolev hr1 hr2
  refine ⟨C, hC0, fun x₀ {δ} hδ F hF => ?_⟩
  have hpre := preimage_openSquare_affineScale x₀ hδ
  refine ⟨rescale_integrableOn_rpow_sub
      (fun G hG => integrableOn_rpow_sub_of_inHomogeneousW1q_unitSquare hr1 hr2 hG)
      x₀ hδ hpre F hF,
    rescale_poincare_sobolev hr1 hr2 hC x₀ hδ hpre F hF⟩

private theorem exists_ball_poincare_sobolev {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    ∃ C > 0, ∀ (x₀ : Planar) {r₀ : ℝ}, 0 < r₀ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW1q ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ r F →
        let r' := 2 * r / (2 - r)
        let m := ⨍ x in Metric.ball x₀ r₀, F x
        IntegrableOn (fun x => |F x - m| ^ r') (Metric.ball x₀ r₀) volume ∧
        (∫ x in Metric.ball x₀ r₀, |F x - m| ^ r') ^ (1 / r') ≤
          C * homogeneousW1qSeminorm ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ r F := by
  obtain ⟨C, hC0, hC⟩ := exists_unitBall_inHomogeneousW1q_poincare_sobolev hr1 hr2
  refine ⟨C, hC0, fun x₀ {r₀} hr₀ F hF => ?_⟩
  have hpre := preimage_ball_affineScale x₀ hr₀
  refine ⟨rescale_integrableOn_rpow_sub (fun G hG => (hC G hG).1) x₀ hr₀ hpre F hF,
    rescale_poincare_sobolev hr1 hr2 (fun G hG => (hC G hG).2) x₀ hr₀ hpre F hF⟩

end ScaleInvariantDomains

/-! ### Section 3: General Domain-Parametric Second-Order and Taylor Reduction -/

section DomainParametricReduction

/-- First-order Taylor polynomial of `F` at base point `y` with domain-averaged gradient on `Ω`:
$T_{y,\Omega}(F)(x) =
  F(y) + \left\langle \fint_\Omega \nabla_\Omega F(z)\,dz,\, x - y \right\rangle$. -/
@[expose] def taylorFirstOrder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (Ω : Opens E) (F : E → ℝ) (y x : E) : ℝ :=
  F y + inner ℝ (⨍ z in (Ω : Set E), homogeneousW2pGrad Ω F z) (x - y)

private theorem setIntegral_grad_sub_setAverage_rpow_le_of_poincare
    {r C₁ : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (hC₁0 : 0 < C₁)
    {Ω : Opens Planar} (hΩ_b : Bornology.IsBounded (Ω : Set Planar))
    (hPS : ∀ (G : Planar → ℝ), InHomogeneousW1q Ω r G →
      let r' := 2 * r / (2 - r)
      let m := ⨍ y in (Ω : Set Planar), G y
      IntegrableOn (fun x => |G x - m| ^ r') (Ω : Set Planar) volume ∧
      (∫ x in (Ω : Set Planar), |G x - m| ^ r') ^ (1 / r') ≤
        C₁ * homogeneousW1qSeminorm Ω r G)
    {F : Planar → ℝ} (hF : InHomogeneousW2p Ω r F) :
    let r' := 2 * r / (2 - r)
    let m := ⨍ y in (Ω : Set Planar), homogeneousW2pGrad Ω F y
    IntegrableOn (fun x => ‖homogeneousW2pGrad Ω F x - m‖ ^ r') (Ω : Set Planar) volume ∧
    (∫ x in (Ω : Set Planar), ‖homogeneousW2pGrad Ω F x - m‖ ^ r') ^ (1 / r') ≤
      (4 * C₁) * homogeneousW2pSeminorm Ω r F := by
  dsimp only
  set r' : ℝ := 2 * r / (2 - r)
  have hr'2 : 2 < r' := by dsimp [r']; rw [lt_div_iff₀ (by linarith)]; linarith
  have hr'0 : 0 < r' := by linarith
  have hr'1 : 1 ≤ r' := by linarith
  set g := homogeneousW2pGrad Ω F
  set m := ⨍ y in (Ω : Set Planar), g y
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set Planar)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_b.measure_lt_top⟩
  have hF_copy : InHomogeneousW2p Ω r F := hF
  obtain ⟨_, _, ⟨gradF, hessF⟩, hgc, _, hu⟩ := hF_copy
  have hgrad_eq : Set.EqOn g gradF Ω :=
    homogeneousW2pGrad_eqOn hF hgc fun U hUΩ hUb => by
      obtain ⟨hfact, u, hv, hg, _⟩ := hu U hUΩ hUb
      exact ⟨hfact, u, hv, hg⟩
  have hgc' : ContinuousOn g Ω := hgc.congr hgrad_eq
  have hg_int1 : Integrable g (volume.restrict (Ω : Set Planar)) := by
    obtain ⟨_, u, _, hg_ae, _⟩ := hu Ω subset_rfl hΩ_b
    have hmem_r : MemLp g (ENNReal.ofReal r) (volume.restrict (Ω : Set Planar)) := by
      refine (Lp.memLp (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u))).ae_eq ?_
      filter_upwards [hg_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [hx, hgrad_eq hxΩ]
    exact (hmem_r.mono_exponent (ENNReal.one_le_ofReal.2 hr1.le)).integrable le_rfl
  have hcomp_data : ∀ i : Fin 2,
      IntegrableOn (fun x => |(g x - m) i| ^ r') (Ω : Set Planar) volume ∧
      (∫ x in (Ω : Set Planar), |(g x - m) i| ^ r') ^ (1 / r') ≤
        C₁ * homogeneousW2pSeminorm Ω r F := by
    intro i
    let e_i : Planar := EuclideanSpace.single i 1
    obtain ⟨hGi, hsem_Gi⟩ := hF.inner_grad_inHomogeneousW1q e_i
    have he_norm : ‖e_i‖ = 1 := by simp [e_i, PiLp.norm_single]
    rw [he_norm, one_mul] at hsem_Gi
    have hm_i : (⨍ y in (Ω : Set Planar), inner ℝ (g y) e_i) = inner ℝ m e_i := by
      have hcomm := (innerSL ℝ e_i).integral_comp_comm hg_int1
      have h1 : (fun y => innerSL ℝ e_i (g y)) = fun y => inner ℝ (g y) e_i := by
        ext y; exact (innerSL_apply_apply ℝ e_i (g y)).trans (real_inner_comm _ _)
      dsimp only [m]
      rw [setAverage_eq, setAverage_eq, ← h1, hcomm, innerSL_apply_apply, real_inner_comm,
        smul_eq_mul, ← real_inner_smul_left]
    have hcoord_eq : ∀ x, inner ℝ (g x) e_i - inner ℝ m e_i = (g x - m) i := fun x => by
      rw [PiLp.sub_apply]; simp [e_i, PiLp.inner_apply, PiLp.single_apply]
    have hfun : (fun x => |inner ℝ (g x) e_i - inner ℝ m e_i| ^ r') =
        fun x => |(g x - m) i| ^ r' := by ext x; rw [hcoord_eq]
    obtain ⟨hint_i, hb⟩ := hPS (fun x => inner ℝ (g x) e_i) hGi
    rw [hm_i, hfun] at hint_i hb
    exact ⟨hint_i, hb.trans (mul_le_mul_of_nonneg_left hsem_Gi hC₁0.le)⟩
  obtain ⟨hint0, hbd0⟩ := hcomp_data 0
  obtain ⟨hint1, hbd1⟩ := hcomp_data 1
  have hpt : ∀ x, ‖g x - m‖ ^ r' ≤ 2 ^ r' * (|(g x - m) 0| ^ r' + |(g x - m) 1| ^ r') := fun x => by
    have hnorm_sum : ‖g x - m‖ ≤ |(g x - m) 0| + |(g x - m) 1| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      have ha := abs_nonneg ((g x - m) 0)
      have hb := abs_nonneg ((g x - m) 1)
      calc Real.sqrt (|(g x - m) 0| ^ 2 + |(g x - m) 1| ^ 2)
          ≤ Real.sqrt ((|(g x - m) 0| + |(g x - m) 1|) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = |(g x - m) 0| + |(g x - m) 1| := Real.sqrt_sq (by linarith)
    calc ‖g x - m‖ ^ r' ≤ (|(g x - m) 0| + |(g x - m) 1|) ^ r' :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm_sum hr'0.le
      _ ≤ 2 ^ (r' - 1) * (|(g x - m) 0| ^ r' + |(g x - m) 1| ^ r') :=
          add_rpow_le_two_rpow (abs_nonneg _) (abs_nonneg _) hr'1
      _ ≤ 2 ^ r' * (|(g x - m) 0| ^ r' + |(g x - m) 1| ^ r') := by gcongr <;> linarith
  have hint_total : IntegrableOn (fun x => ‖g x - m‖ ^ r') (Ω : Set Planar) volume := by
    refine (((hint0.add hint1).const_mul (2 ^ r')).mono'
      (((hgc'.sub continuousOn_const).aestronglyMeasurable
        Ω.isOpen.measurableSet).norm.aemeasurable.pow_const r').aestronglyMeasurable
      (.of_forall fun x => ?_))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r')]; exact hpt x
  refine ⟨hint_total, ?_⟩
  have hint_le : ∫ x in (Ω : Set Planar), ‖g x - m‖ ^ r' ≤
      2 ^ r' * ((∫ x in (Ω : Set Planar), |(g x - m) 0| ^ r') +
        ∫ x in (Ω : Set Planar), |(g x - m) 1| ^ r') := by
    calc ∫ x in (Ω : Set Planar), ‖g x - m‖ ^ r'
        ≤ ∫ x in (Ω : Set Planar), 2 ^ r' * (|(g x - m) 0| ^ r' + |(g x - m) 1| ^ r') :=
          setIntegral_mono_on hint_total ((hint0.add hint1).const_mul _)
            Ω.isOpen.measurableSet fun x _ => hpt x
      _ = 2 ^ r' * ((∫ x in (Ω : Set Planar), |(g x - m) 0| ^ r') +
            ∫ x in (Ω : Set Planar), |(g x - m) 1| ^ r') := by
          rw [integral_const_mul, integral_add hint0 hint1]
  have hI0 : 0 ≤ ∫ x in (Ω : Set Planar), |(g x - m) 0| ^ r' :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ => Real.rpow_nonneg (abs_nonneg _) r'
  have hI1 : 0 ≤ ∫ x in (Ω : Set Planar), |(g x - m) 1| ^ r' :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ => Real.rpow_nonneg (abs_nonneg _) r'
  have hrpow_sub : ((∫ x in (Ω : Set Planar), |(g x - m) 0| ^ r') +
      ∫ x in (Ω : Set Planar), |(g x - m) 1| ^ r') ^ (1 / r') ≤
      (∫ x in (Ω : Set Planar), |(g x - m) 0| ^ r') ^ (1 / r') +
      (∫ x in (Ω : Set Planar), |(g x - m) 1| ^ r') ^ (1 / r') :=
    Real.rpow_add_le_add_rpow hI0 hI1 (one_div_nonneg.2 hr'0.le) ((div_le_one hr'0).2 hr'1)
  calc (∫ x in (Ω : Set Planar), ‖g x - m‖ ^ r') ^ (1 / r')
      ≤ (2 ^ r' * ((∫ x in (Ω : Set Planar), |(g x - m) 0| ^ r') +
          ∫ x in (Ω : Set Planar), |(g x - m) 1| ^ r')) ^ (1 / r') :=
        Real.rpow_le_rpow
          (setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ => Real.rpow_nonneg (norm_nonneg _) r')
          hint_le (one_div_nonneg.2 hr'0.le)
    _ = (2 ^ r') ^ (1 / r') * ((∫ x in (Ω : Set Planar), |(g x - m) 0| ^ r') +
          ∫ x in (Ω : Set Planar), |(g x - m) 1| ^ r') ^ (1 / r') :=
        Real.mul_rpow (by positivity) (add_nonneg hI0 hI1)
    _ ≤ 2 * ((∫ x in (Ω : Set Planar), |(g x - m) 0| ^ r') ^ (1 / r') +
          (∫ x in (Ω : Set Planar), |(g x - m) 1| ^ r') ^ (1 / r')) := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hr'0.ne', Real.rpow_one]
        exact mul_le_mul_of_nonneg_left hrpow_sub (by norm_num)
    _ ≤ 2 * (C₁ * homogeneousW2pSeminorm Ω r F + C₁ * homogeneousW2pSeminorm Ω r F) := by
        linarith [hbd0, hbd1]
    _ = (4 * C₁) * homogeneousW2pSeminorm Ω r F := by ring

private theorem taylorFirstOrder_inHomogeneousW1q_of_poincare
    {r C₁ : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (hC₁0 : 0 < C₁)
    {Ω : Opens Planar} (hΩ_b : Bornology.IsBounded (Ω : Set Planar))
    (hPS : ∀ (G : Planar → ℝ), InHomogeneousW1q Ω r G →
      let r' := 2 * r / (2 - r)
      let m := ⨍ y in (Ω : Set Planar), G y
      IntegrableOn (fun x => |G x - m| ^ r') (Ω : Set Planar) volume ∧
      (∫ x in (Ω : Set Planar), |G x - m| ^ r') ^ (1 / r') ≤
        C₁ * homogeneousW1qSeminorm Ω r G)
    {F : Planar → ℝ} (hF : InHomogeneousW2p Ω r F) (x : Planar) :
    let r' := 2 * r / (2 - r)
    InHomogeneousW1q Ω r' (fun y => taylorFirstOrder Ω F y x) ∧
      homogeneousW1qSeminorm Ω r' (fun y => taylorFirstOrder Ω F y x) =
        (∫ y in (Ω : Set Planar),
          ‖homogeneousW2pGrad Ω F y -
            ⨍ z in (Ω : Set Planar), homogeneousW2pGrad Ω F z‖ ^ r') ^ (1 / r') := by
  dsimp only
  set r' : ℝ := 2 * r / (2 - r)
  have hr'2 : 2 < r' := by dsimp [r']; rw [lt_div_iff₀ (by linarith)]; linarith
  have hr'0 : 0 < r' := by linarith
  have hr'1 : 1 ≤ r' := by linarith
  have hfact' : Fact (1 ≤ ENNReal.ofReal r') := ⟨ENNReal.one_le_ofReal.2 hr'1⟩
  have hfact_r : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr1.le⟩
  obtain ⟨hgrad_rpow_int, _⟩ :=
    setIntegral_grad_sub_setAverage_rpow_le_of_poincare hr1 hr2 hC₁0 hΩ_b hPS hF
  have hF_copy : InHomogeneousW2p Ω r F := hF
  obtain ⟨_, hcF, ⟨gradF, hessF⟩, hgc, _, hu⟩ := hF_copy
  set g := homogeneousW2pGrad Ω F
  set m := ⨍ z in (Ω : Set Planar), g z
  have hgrad_eq : Set.EqOn g gradF Ω :=
    homogeneousW2pGrad_eqOn hF hgc fun U hUΩ hUb => by
      obtain ⟨hfact, u, hv, hg, _⟩ := hu U hUΩ hUb; exact ⟨hfact, u, hv, hg⟩
  have hgc' : ContinuousOn g Ω := hgc.congr hgrad_eq
  let H : Planar → ℝ := fun y => taylorFirstOrder Ω F y x
  let gH : Planar → Planar := fun y => g y - m
  have hH_cont : ContinuousOn H Ω :=
    hcF.add ((continuous_const.inner (continuous_const.sub continuous_id)).continuousOn)
  have hgH_mem : MemLp gH (ENNReal.ofReal r') (volume.restrict (Ω : Set Planar)) :=
    memLp_norm_of_integrableOn_rpow hr'0
      ((hgc'.sub continuousOn_const).aestronglyMeasurable Ω.isOpen.measurableSet) hgrad_rpow_int
  have hF_W1r : InHomogeneousW1q Ω r F := by
    refine ⟨hr1.le, hcF, g, ?_, fun U hUΩ hUb => ?_⟩
    · obtain ⟨_, u, _, hg_ae, _⟩ := hu Ω subset_rfl hΩ_b
      refine (Lp.memLp (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u))).ae_eq ?_
      filter_upwards [hg_ae, ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
      rw [hy, hgrad_eq hyΩ]
    · obtain ⟨_, u, hv, hg_ae, _⟩ := hu U hUΩ hUb
      have hfinU : IsFiniteMeasure (volume.restrict (U : Set Planar)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
      have hweak := TauCeti.Wkp.hasWeakFDerivOn_value (TauCeti.Wkp.lowerOrder 1 u)
      rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_lowerOrder_one] at hweak
      have hd_U : TauCeti.HasWeakFDerivOn volume U F (fun y => innerSL ℝ (g y)) := by
        refine (hweak.congr_ae hv).congr_ae_deriv ?_
        filter_upwards [hg_ae, ae_restrict_mem U.isOpen.measurableSet] with y hy hyU
        rw [hy, hgrad_eq (hUΩ hyU)]
      have hF_memU : MemLp F (ENNReal.ofReal r) (volume.restrict (U : Set Planar)) :=
        (Lp.memLp (TauCeti.Wkp.value 2 u)).ae_eq hv
      obtain ⟨w, hwv, hwg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
        hF_memU ((innerSL ℝ (E := Planar)).comp_memLp'
          ((Lp.memLp (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u))).ae_eq
            (by filter_upwards [hg_ae, ae_restrict_mem U.isOpen.measurableSet] with y hy hyU
                rw [hy, hgrad_eq (hUΩ hyU)]))) hd_U
      refine ⟨w, hwv, ?_⟩
      filter_upwards [hwg] with y hy; rw [hy]; exact LinearIsometryEquiv.symm_apply_apply _ _
  have hF_mem_r' : MemLp F (ENNReal.ofReal r') (volume.restrict (Ω : Set Planar)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Ω : Set Planar)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_b.measure_lt_top⟩
    obtain ⟨hint_sub, _⟩ := hPS F hF_W1r
    set mF := ⨍ y in (Ω : Set Planar), F y
    have h1 : MemLp (fun y => F y - mF) (ENNReal.ofReal r')
        (volume.restrict (Ω : Set Planar)) :=
      memLp_of_integrableOn_rpow hr'0
        ((hcF.aestronglyMeasurable Ω.isOpen.measurableSet).sub aestronglyMeasurable_const)
        hint_sub
    convert h1.add (memLp_const mF) using 1; ext y; simp only [Pi.add_apply]; ring
  have h_all : ∀ (U : Opens Planar),
      (U : Set Planar) ⊆ Ω → Bornology.IsBounded (U : Set Planar) →
      ∃ _ : Fact (1 ≤ ENNReal.ofReal r'), ∃ w : TauCeti.W1p volume U (ENNReal.ofReal r'),
        (TauCeti.W1p.value w =ᵐ[volume.restrict (U : Set Planar)] H) ∧
        (TauCeti.W1p.gradient w =ᵐ[volume.restrict (U : Set Planar)] gH) := by
    intro U hUΩ hUb
    have hfinU : IsFiniteMeasure (volume.restrict (U : Set Planar)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
    obtain ⟨_, u, hv, hg_ae, _⟩ := hu U hUΩ hUb
    have hd_F : TauCeti.HasWeakFDerivOn volume U F (fun y => innerSL ℝ (g y)) := by
      have hweak := TauCeti.Wkp.hasWeakFDerivOn_value (TauCeti.Wkp.lowerOrder 1 u)
      rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_lowerOrder_one] at hweak
      refine (hweak.congr_ae hv).congr_ae_deriv ?_
      filter_upwards [hg_ae, ae_restrict_mem U.isOpen.measurableSet] with y hy hyU
      rw [hy, hgrad_eq (hUΩ hyU)]
    have haff_cd : ContDiff ℝ 1 (fun y : Planar => inner ℝ m (x - y)) :=
      ((innerSL ℝ m).contDiff.comp (contDiff_const.sub contDiff_id)).of_le le_top
    obtain ⟨w_aff, hw_aff_v, hw_aff_g⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
        (mu := volume) (p := ENNReal.ofReal r')
        isOpen_univ haff_cd.contDiffOn hUb.isCompact_closure subset_closure (Set.subset_univ _)
    have hgrad_aff : ∀ y : Planar, ∇ (fun z : Planar => inner ℝ m (x - z)) y = -m := by
      intro y
      have hder : HasFDerivAt (fun z : Planar => inner ℝ m (x - z)) (-(innerSL ℝ m)) y := by
        have h1 : HasFDerivAt (fun z : Planar => x - z) (-ContinuousLinearMap.id ℝ Planar) y :=
          (hasFDerivAt_id y).const_sub x
        change HasFDerivAt ((fun w => innerSL ℝ m w) ∘ fun z => x - z) (-(innerSL ℝ m)) y
        simpa using (innerSL ℝ m).hasFDerivAt.comp y h1
      have hdual : InnerProductSpace.toDual ℝ Planar (-m) = -(innerSL ℝ m) := by
        ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_comm]
      have hga : HasGradientAt (fun z : Planar => inner ℝ m (x - z)) (-m) y := by
        rw [hasGradientAt_iff_hasFDerivAt, hdual]; exact hder
      exact hga.gradient
    have hd_lin : TauCeti.HasWeakFDerivOn volume U
        (fun y => inner ℝ m (x - y)) (fun _ => -(innerSL ℝ m)) := by
      refine ((TauCeti.W1p.hasWeakFDerivOn w_aff).congr_ae hw_aff_v).congr_ae_deriv ?_
      filter_upwards [hw_aff_g] with y hy
      rw [hy, hgrad_aff]; ext w; simp [innerSL_apply_apply]
    have hd_H : TauCeti.HasWeakFDerivOn volume U H (fun y => innerSL ℝ (gH y)) := by
      refine (hd_F.add hd_lin).congr_ae_deriv ?_
      filter_upwards with y; ext w; simp [gH, innerSL_apply_apply, sub_eq_add_neg]
    have hH_memU : MemLp H (ENNReal.ofReal r') (volume.restrict (U : Set Planar)) :=
      (hF_mem_r'.mono_measure (Measure.restrict_mono hUΩ le_rfl)).add
        ((Lp.memLp (TauCeti.W1p.value w_aff)).ae_eq hw_aff_v)
    obtain ⟨w, hwv, hwg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hH_memU ((innerSL ℝ (E := Planar)).comp_memLp'
        (hgH_mem.mono_measure (Measure.restrict_mono hUΩ le_rfl))) hd_H
    refine ⟨hfact', w, hwv, ?_⟩
    filter_upwards [hwg] with y hy; rw [hy]; exact LinearIsometryEquiv.symm_apply_apply _ _
  have hW1q_H : InHomogeneousW1q Ω r' H :=
    ⟨hr'1, hH_cont, gH, hgH_mem, fun U hUΩ hUb => by
      obtain ⟨_, w, hwv, hwg⟩ := h_all U hUΩ hUb; exact ⟨w, hwv, hwg⟩⟩
  exact ⟨hW1q_H, homogeneousW1qSeminorm_eq_of_ae_eq hW1q_H h_all⟩

private theorem norm_taylorFirstOrder_sub_le_of_bounds
    {r C_PS C_M : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (hC_PS0 : 0 < C_PS) (hC_M0 : 0 < C_M)
    {Ω : Opens Planar} (hΩ_b : Bornology.IsBounded (Ω : Set Planar))
    (hPS : ∀ (G : Planar → ℝ), InHomogeneousW1q Ω r G →
      let r' := 2 * r / (2 - r)
      let m := ⨍ y in (Ω : Set Planar), G y
      IntegrableOn (fun x => |G x - m| ^ r') (Ω : Set Planar) volume ∧
      (∫ x in (Ω : Set Planar), |G x - m| ^ r') ^ (1 / r') ≤
        C_PS * homogeneousW1qSeminorm Ω r G)
    (hM : ∀ (H : Planar → ℝ),
      InHomogeneousW1q Ω (2 * r / (2 - r)) H →
      ∀ y₁ ∈ Ω, ∀ y₂ ∈ Ω,
        |H y₁ - H y₂| ≤ C_M * dist y₁ y₂ ^ (1 - 2 / (2 * r / (2 - r))) *
          homogeneousW1qSeminorm Ω (2 * r / (2 - r)) H)
    {F : Planar → ℝ} (hF : InHomogeneousW2p Ω r F)
    {y₁ y₂ : Planar} (hy₁ : y₁ ∈ Ω) (hy₂ : y₂ ∈ Ω) (x : Planar) :
    |taylorFirstOrder Ω F y₁ x - taylorFirstOrder Ω F y₂ x| ≤
      (C_M * (4 * C_PS)) * dist y₁ y₂ ^ (2 - 2 / r) * homogeneousW2pSeminorm Ω r F := by
  set r' : ℝ := 2 * r / (2 - r)
  have hexp : 1 - 2 / r' = 2 - 2 / r := by
    dsimp [r']
    have hr0 : r ≠ 0 := by linarith
    have hr2' : 2 - r ≠ 0 := by linarith
    field_simp; ring
  obtain ⟨hH, hsemH⟩ := taylorFirstOrder_inHomogeneousW1q_of_poincare hr1 hr2 hC_PS0 hΩ_b hPS hF x
  obtain ⟨_, hps⟩ := setIntegral_grad_sub_setAverage_rpow_le_of_poincare hr1 hr2 hC_PS0 hΩ_b hPS hF
  have hb := hM (fun y => taylorFirstOrder Ω F y x) hH y₁ hy₁ y₂ hy₂
  rw [hexp, hsemH] at hb
  calc |taylorFirstOrder Ω F y₁ x - taylorFirstOrder Ω F y₂ x|
      ≤ C_M * dist y₁ y₂ ^ (2 - 2 / r) *
          (∫ y in (Ω : Set Planar),
            ‖homogeneousW2pGrad Ω F y -
              ⨍ z in (Ω : Set Planar), homogeneousW2pGrad Ω F z‖ ^ r') ^ (1 / r') := hb
    _ ≤ C_M * dist y₁ y₂ ^ (2 - 2 / r) * ((4 * C_PS) * homogeneousW2pSeminorm Ω r F) := by gcongr
    _ = (C_M * (4 * C_PS)) * dist y₁ y₂ ^ (2 - 2 / r) * homogeneousW2pSeminorm Ω r F := by ring

end DomainParametricReduction

/-! ### Section 4: Public Poincaré–Sobolev, Morrey–Hölder, Taylor, and Sharpness Theorems -/

section PublicEstimates

/-! #### Open Squares -/

/-- Scale-invariant $L^{r'}(Q(x_0, \delta))$ Poincaré–Sobolev inequality ($r' = 2r/(2-r)$) for
the gradient of $F \in L^{2,r}(Q(x_0, \delta))$ on any open planar square $Q(x_0, \delta)$
($\delta > 0$) when $1 < r < 2$. -/
theorem setIntegral_grad_sub_setAverage_rpow_le_openSquare {r : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) :
    ∃ C > 0, ∀ (x₀ : Planar) {δ : ℝ}, 0 < δ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW2p (openSquare x₀ δ) r F →
        let r' := 2 * r / (2 - r)
        let m := ⨍ y in (openSquare x₀ δ : Set Planar),
          homogeneousW2pGrad (openSquare x₀ δ) F y
        (∫ x in (openSquare x₀ δ : Set Planar),
          ‖homogeneousW2pGrad (openSquare x₀ δ) F x - m‖ ^ r') ^ (1 / r') ≤
          C * homogeneousW2pSeminorm (openSquare x₀ δ) r F := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_openSquare_poincare_sobolev hr1 hr2
  refine ⟨4 * C₁, by positivity, fun x₀ {δ} hδ F hF => ?_⟩
  exact (setIntegral_grad_sub_setAverage_rpow_le_of_poincare hr1 hr2 hC₁0
    (isBounded_openSquare x₀ δ) (hC₁ x₀ hδ) hF).2

/-- Scale-invariant Morrey–Hölder continuity estimate on open planar squares $Q(x_0, \delta)$
($\delta > 0$): for $2 < q$, every $F \in L^{1,q}(Q(x_0, \delta))$ satisfies
$|F(x) - F(y)| \le C \|x - y\|^{1 - 2/q} \|\nabla F\|_{L^q(Q(x_0, \delta))}$ for all
$x, y \in Q(x_0, \delta)$, with $C > 0$ depending only on $q$. -/
theorem norm_sub_le_of_inHomogeneousW1q_openSquare {q : ℝ} (hq : 2 < q) :
    ∃ C > 0, ∀ (x₀ : Planar) {δ : ℝ}, 0 < δ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW1q (openSquare x₀ δ) q F →
        ∀ x ∈ openSquare x₀ δ, ∀ y ∈ openSquare x₀ δ,
          |F x - F y| ≤ C * dist x y ^ (1 - 2 / q) *
            homogeneousW1qSeminorm (openSquare x₀ δ) q F := by
  obtain ⟨C, hC0, hC⟩ := exists_unitSquare_inHomogeneousW1q_morrey hq
  refine ⟨C, hC0, fun x₀ {δ} hδ F hF x hx y hy => ?_⟩
  exact rescale_morrey hC x₀ hδ (preimage_openSquare_affineScale x₀ hδ) F hF hx hy

/-- Scale-invariant Hölder continuity of the first-order Taylor polynomial
$y \mapsto T_{y, Q(x_0, \delta)}(F)(x)$ with respect to the base point $y \in Q(x_0, \delta)$ for
$F \in L^{2,r}(Q(x_0, \delta))$ ($1 < r < 2$, $\delta > 0$). -/
theorem norm_taylorFirstOrder_sub_le_openSquare {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    ∃ C > 0, ∀ (x₀ : Planar) {δ : ℝ}, 0 < δ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW2p (openSquare x₀ δ) r F →
        ∀ y₁ ∈ openSquare x₀ δ, ∀ y₂ ∈ openSquare x₀ δ, ∀ x : Planar,
          |taylorFirstOrder (openSquare x₀ δ) F y₁ x -
              taylorFirstOrder (openSquare x₀ δ) F y₂ x| ≤
            C * dist y₁ y₂ ^ (2 - 2 / r) * homogeneousW2pSeminorm (openSquare x₀ δ) r F := by
  set r' : ℝ := 2 * r / (2 - r)
  have hr'2 : 2 < r' := by dsimp [r']; rw [lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨C_PS, hC_PS0, hC_PS⟩ := exists_openSquare_poincare_sobolev hr1 hr2
  obtain ⟨C_M, hC_M0, hC_M⟩ := norm_sub_le_of_inHomogeneousW1q_openSquare (q := r') hr'2
  refine ⟨C_M * (4 * C_PS), by positivity, fun x₀ {δ} hδ F hF y₁ hy₁ y₂ hy₂ x => ?_⟩
  exact norm_taylorFirstOrder_sub_le_of_bounds hr1 hr2 hC_PS0 hC_M0
    (isBounded_openSquare x₀ δ) (hC_PS x₀ hδ) (hC_M x₀ hδ) hF hy₁ hy₂ x

/-- Scale-invariant first-order Taylor remainder estimate
$|F(x) - T_{y, Q(x_0, \delta)}(F)(x)| \le C \|x - y\|^{2 - 2/r} \|D^2 F\|_{L^r(Q(x_0, \delta))}$
for $F \in L^{2,r}(Q(x_0, \delta))$ ($1 < r < 2$) on any open planar square $Q(x_0, \delta)$
($\delta > 0$). -/
theorem norm_sub_taylorFirstOrder_le_openSquare {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    ∃ C > 0, ∀ (x₀ : Planar) {δ : ℝ}, 0 < δ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW2p (openSquare x₀ δ) r F →
        ∀ x ∈ openSquare x₀ δ, ∀ y ∈ openSquare x₀ δ,
          |F x - taylorFirstOrder (openSquare x₀ δ) F y x| ≤
            C * dist x y ^ (2 - 2 / r) * homogeneousW2pSeminorm (openSquare x₀ δ) r F := by
  obtain ⟨C, hC0, hC⟩ := norm_taylorFirstOrder_sub_le_openSquare hr1 hr2
  refine ⟨C, hC0, fun x₀ {δ} hδ F hF x hx y hy => ?_⟩
  have hself : taylorFirstOrder (openSquare x₀ δ) F x x = F x := by simp [taylorFirstOrder]
  rw [← hself]; exact hC x₀ hδ F hF x hx y hy x

/-! #### Open Discs -/

/-- Scale-invariant $L^{r'}(B(x_0, r_0))$ Poincaré–Sobolev inequality ($r' = 2r/(2-r)$) for
the gradient of $F \in L^{2,r}(B(x_0, r_0))$ on any open Euclidean disc $B(x_0, r_0)$
($r_0 > 0$) when $1 < r < 2$. -/
theorem setIntegral_grad_sub_setAverage_rpow_le_ball {r : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) :
    ∃ C > 0, ∀ (x₀ : Planar) {r₀ : ℝ}, 0 < r₀ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW2p ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ r F →
        let r' := 2 * r / (2 - r)
        let m := ⨍ y in Metric.ball x₀ r₀,
          homogeneousW2pGrad ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ F y
        (∫ x in Metric.ball x₀ r₀,
          ‖homogeneousW2pGrad ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ F x - m‖ ^ r') ^
            (1 / r') ≤
          C * homogeneousW2pSeminorm ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ r F := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_ball_poincare_sobolev hr1 hr2
  refine ⟨4 * C₁, by positivity, fun x₀ {r₀} hr₀ F hF => ?_⟩
  exact (setIntegral_grad_sub_setAverage_rpow_le_of_poincare hr1 hr2 hC₁0
    Metric.isBounded_ball (hC₁ x₀ hr₀) hF).2

/-- Scale-invariant Morrey–Hölder continuity estimate on open Euclidean discs $B(x_0, r_0)$
($r_0 > 0$): for $2 < q$, every $F \in L^{1,q}(B(x_0, r_0))$ satisfies
$|F(x) - F(y)| \le C \|x - y\|^{1 - 2/q} \|\nabla F\|_{L^q(B(x_0, r_0))}$ for all
$x, y \in B(x_0, r_0)$, with $C > 0$ depending only on $q$. -/
theorem norm_sub_le_of_inHomogeneousW1q_ball {q : ℝ} (hq : 2 < q) :
    ∃ C > 0, ∀ (x₀ : Planar) {r₀ : ℝ}, 0 < r₀ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW1q ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ q F →
        ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀,
          |F x - F y| ≤ C * dist x y ^ (1 - 2 / q) *
            homogeneousW1qSeminorm ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ q F := by
  obtain ⟨C, hC0, hC⟩ := exists_unitBall_inHomogeneousW1q_morrey hq
  refine ⟨C, hC0, fun x₀ {r₀} hr₀ F hF x hx y hy => ?_⟩
  exact rescale_morrey hC x₀ hr₀ (preimage_ball_affineScale x₀ hr₀) F hF hx hy

/-- Scale-invariant Hölder continuity of the first-order Taylor polynomial
$y \mapsto T_{y, B(x_0, r_0)}(F)(x)$ with respect to the base point $y \in B(x_0, r_0)$ for
$F \in L^{2,r}(B(x_0, r_0))$ ($1 < r < 2$, $r_0 > 0$). -/
theorem norm_taylorFirstOrder_sub_le_ball {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    ∃ C > 0, ∀ (x₀ : Planar) {r₀ : ℝ}, 0 < r₀ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW2p ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ r F →
        ∀ y₁ ∈ Metric.ball x₀ r₀, ∀ y₂ ∈ Metric.ball x₀ r₀, ∀ x : Planar,
          |taylorFirstOrder ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ F y₁ x -
              taylorFirstOrder ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ F y₂ x| ≤
            C * dist y₁ y₂ ^ (2 - 2 / r) *
              homogeneousW2pSeminorm ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ r F := by
  set r' : ℝ := 2 * r / (2 - r)
  have hr'2 : 2 < r' := by dsimp [r']; rw [lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨C_PS, hC_PS0, hC_PS⟩ := exists_ball_poincare_sobolev hr1 hr2
  obtain ⟨C_M, hC_M0, hC_M⟩ := norm_sub_le_of_inHomogeneousW1q_ball (q := r') hr'2
  refine ⟨C_M * (4 * C_PS), by positivity, fun x₀ {r₀} hr₀ F hF y₁ hy₁ y₂ hy₂ x => ?_⟩
  exact norm_taylorFirstOrder_sub_le_of_bounds hr1 hr2 hC_PS0 hC_M0
    Metric.isBounded_ball (hC_PS x₀ hr₀) (hC_M x₀ hr₀) hF hy₁ hy₂ x

/-- Scale-invariant first-order Taylor remainder estimate
$|F(x) - T_{y, B(x_0, r_0)}(F)(x)| \le C \|x - y\|^{2 - 2/r} \|D^2 F\|_{L^r(B(x_0, r_0))}$
for $F \in L^{2,r}(B(x_0, r_0))$ ($1 < r < 2$) on any open Euclidean disc $B(x_0, r_0)$
($r_0 > 0$). -/
theorem norm_sub_taylorFirstOrder_le_ball {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    ∃ C > 0, ∀ (x₀ : Planar) {r₀ : ℝ}, 0 < r₀ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW2p ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ r F →
        ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀,
          |F x - taylorFirstOrder ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ F y x| ≤
            C * dist x y ^ (2 - 2 / r) *
              homogeneousW2pSeminorm ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ r F := by
  obtain ⟨C, hC0, hC⟩ := norm_taylorFirstOrder_sub_le_ball hr1 hr2
  refine ⟨C, hC0, fun x₀ {r₀} hr₀ F hF x hx y hy => ?_⟩
  have hself :
      taylorFirstOrder ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ F x x = F x := by
    simp [taylorFirstOrder]
  rw [← hself]; exact hC x₀ hr₀ F hF x hx y hy x

/-! #### Bounded-Aspect-Ratio Open Annuli -/

/-- Scale-invariant $L^{r'}(A(x_0, r_1, R_1))$ Poincaré–Sobolev inequality ($r' = 2r/(2-r)$) for
the gradient of $F \in L^{2,r}(A(x_0, r_1, R_1))$ on any open planar annulus $A(x_0, r_1, R_1)$
with $r_1 > 0$ and $1 < c_0 \le R_1 / r_1 \le C_0$ when $1 < r < 2$. -/
theorem setIntegral_grad_sub_setAverage_rpow_le_openAnnulus {r c₀ C₀ : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) (hc₀ : 1 < c₀) (hC₀ : c₀ ≤ C₀) :
    ∃ C > 0, ∀ (x₀ : Planar) {r₁ R₁ : ℝ}, 0 < r₁ → c₀ ≤ R₁ / r₁ → R₁ / r₁ ≤ C₀ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW2p (openAnnulus x₀ r₁ R₁) r F →
        let r' := 2 * r / (2 - r)
        let m := ⨍ y in (openAnnulus x₀ r₁ R₁ : Set Planar),
          homogeneousW2pGrad (openAnnulus x₀ r₁ R₁) F y
        (∫ x in (openAnnulus x₀ r₁ R₁ : Set Planar),
          ‖homogeneousW2pGrad (openAnnulus x₀ r₁ R₁) F x - m‖ ^ r') ^ (1 / r') ≤
          C * homogeneousW2pSeminorm (openAnnulus x₀ r₁ R₁) r F := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_openAnnulus_poincare_sobolev hr1 hr2 hc₀ hC₀
  refine ⟨4 * C₁, by positivity, fun x₀ {r₁ R₁} hr₁ hρ1 hρ2 F hF => ?_⟩
  exact (setIntegral_grad_sub_setAverage_rpow_le_of_poincare hr1 hr2 hC₁0
    (isBounded_openAnnulus x₀ r₁ R₁) (hC₁ x₀ hr₁ hρ1 hρ2) hF).2

/-- Scale-invariant Morrey–Hölder continuity estimate on bounded-aspect-ratio open planar annuli
$A(x_0, r_1, R_1)$ ($r_1 > 0$, $1 < c_0 \le R_1 / r_1 \le C_0$): for $2 < q$, every
$F \in L^{1,q}(A(x_0, r_1, R_1))$ satisfies
$|F(x) - F(y)| \le C \|x - y\|^{1 - 2/q} \|\nabla F\|_{L^q(A(x_0, r_1, R_1))}$ for all
$x, y \in A(x_0, r_1, R_1)$, with $C > 0$ depending only on $q, c_0, C_0$. -/
theorem norm_sub_le_of_inHomogeneousW1q_openAnnulus {q c₀ C₀ : ℝ}
    (hq : 2 < q) (hc₀ : 1 < c₀) (hC₀ : c₀ ≤ C₀) :
    ∃ C > 0, ∀ (x₀ : Planar) {r₁ R₁ : ℝ}, 0 < r₁ → c₀ ≤ R₁ / r₁ → R₁ / r₁ ≤ C₀ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW1q (openAnnulus x₀ r₁ R₁) q F →
        ∀ x ∈ openAnnulus x₀ r₁ R₁, ∀ y ∈ openAnnulus x₀ r₁ R₁,
          |F x - F y| ≤ C * dist x y ^ (1 - 2 / q) *
            homogeneousW1qSeminorm (openAnnulus x₀ r₁ R₁) q F := by
  obtain ⟨C_sq, hC_sq0, hC_sq⟩ := exists_unitSquare_inHomogeneousW1q_morrey hq
  exact exists_openAnnulus_morrey_of_unitSquare hq hc₀ hC₀ hC_sq0 hC_sq

/-- Scale-invariant Hölder continuity of the first-order Taylor polynomial
$y \mapsto T_{y, A(x_0, r_1, R_1)}(F)(x)$ with respect to the base point $y \in A(x_0, r_1, R_1)$
for $F \in L^{2,r}(A(x_0, r_1, R_1))$ ($1 < r < 2$, $r_1 > 0$, $1 < c_0 \le R_1 / r_1 \le C_0$). -/
theorem norm_taylorFirstOrder_sub_le_openAnnulus {r c₀ C₀ : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) (hc₀ : 1 < c₀) (hC₀ : c₀ ≤ C₀) :
    ∃ C > 0, ∀ (x₀ : Planar) {r₁ R₁ : ℝ}, 0 < r₁ → c₀ ≤ R₁ / r₁ → R₁ / r₁ ≤ C₀ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW2p (openAnnulus x₀ r₁ R₁) r F →
        ∀ y₁ ∈ openAnnulus x₀ r₁ R₁, ∀ y₂ ∈ openAnnulus x₀ r₁ R₁, ∀ x : Planar,
          |taylorFirstOrder (openAnnulus x₀ r₁ R₁) F y₁ x -
              taylorFirstOrder (openAnnulus x₀ r₁ R₁) F y₂ x| ≤
            C * dist y₁ y₂ ^ (2 - 2 / r) *
              homogeneousW2pSeminorm (openAnnulus x₀ r₁ R₁) r F := by
  set r' : ℝ := 2 * r / (2 - r)
  have hr'2 : 2 < r' := by dsimp [r']; rw [lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨C_PS, hC_PS0, hC_PS⟩ := exists_openAnnulus_poincare_sobolev hr1 hr2 hc₀ hC₀
  obtain ⟨C_M, hC_M0, hC_M⟩ := norm_sub_le_of_inHomogeneousW1q_openAnnulus (q := r') hr'2 hc₀ hC₀
  refine ⟨C_M * (4 * C_PS), by positivity, fun x₀ {r₁ R₁} hr₁ hρ1 hρ2 F hF y₁ hy₁ y₂ hy₂ x => ?_⟩
  exact norm_taylorFirstOrder_sub_le_of_bounds hr1 hr2 hC_PS0 hC_M0
    (isBounded_openAnnulus x₀ r₁ R₁) (hC_PS x₀ hr₁ hρ1 hρ2) (hC_M x₀ hr₁ hρ1 hρ2) hF hy₁ hy₂ x

/-- Scale-invariant first-order Taylor remainder estimate
$|F(x) - T_{y, A(x_0, r_1, R_1)}(F)(x)| \le C \|x - y\|^{2 - 2/r} \|D^2 F\|_{L^r(A(x_0, r_1, R_1))}$
for $F \in L^{2,r}(A(x_0, r_1, R_1))$ ($1 < r < 2$) on any bounded-aspect-ratio open annulus
$A(x_0, r_1, R_1)$ ($r_1 > 0$, $1 < c_0 \le R_1 / r_1 \le C_0$). -/
theorem norm_sub_taylorFirstOrder_le_openAnnulus {r c₀ C₀ : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) (hc₀ : 1 < c₀) (hC₀ : c₀ ≤ C₀) :
    ∃ C > 0, ∀ (x₀ : Planar) {r₁ R₁ : ℝ}, 0 < r₁ → c₀ ≤ R₁ / r₁ → R₁ / r₁ ≤ C₀ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW2p (openAnnulus x₀ r₁ R₁) r F →
        ∀ x ∈ openAnnulus x₀ r₁ R₁, ∀ y ∈ openAnnulus x₀ r₁ R₁,
          |F x - taylorFirstOrder (openAnnulus x₀ r₁ R₁) F y x| ≤
            C * dist x y ^ (2 - 2 / r) *
              homogeneousW2pSeminorm (openAnnulus x₀ r₁ R₁) r F := by
  obtain ⟨C, hC0, hC⟩ := norm_taylorFirstOrder_sub_le_openAnnulus hr1 hr2 hc₀ hC₀
  refine ⟨C, hC0, fun x₀ {r₁ R₁} hr₁ hρ1 hρ2 F hF x hx y hy => ?_⟩
  have hself : taylorFirstOrder (openAnnulus x₀ r₁ R₁) F x x = F x := by simp [taylorFirstOrder]
  rw [← hself]; exact hC x₀ hr₁ hρ1 hρ2 F hF x hx y hy x

/-! #### Thin-Annulus Sharpness -/

/-- Sharpness of the bounded-aspect-ratio assumption in
`norm_sub_le_of_inHomogeneousW1q_openAnnulus`: for every $q > 2$, no uniform Morrey–Hölder
constant holds across all thin annuli $\{1 < \|x\| < R\}$ as $R \to 1^+$. -/
theorem not_morrey_uniform_thin_annulus {q : ℝ} (hq : 2 < q) :
    ¬ ∃ C > 0, ∀ {R : ℝ}, 1 < R →
      ∀ (F : Planar → ℝ),
        InHomogeneousW1q (openAnnulus (0 : Planar) 1 R) q F →
        ContinuousOn F (openAnnulus (0 : Planar) 1 R) →
        ∀ x ∈ openAnnulus (0 : Planar) 1 R, ∀ y ∈ openAnnulus (0 : Planar) 1 R,
          |F x - F y| ≤ C * dist x y ^ (1 - 2 / q) *
            homogeneousW1qSeminorm (openAnnulus (0 : Planar) 1 R) q F := by
  rintro ⟨C, hC0, hC⟩
  have hq0 : 0 < q := by linarith
  let V₁ : ℝ := volume.real (Metric.ball (0 : Planar) 1)
  have hV₁_pos : 0 < V₁ := by
    dsimp [V₁]; rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.isOpen_ball.measure_pos volume ⟨(0 : Planar), Metric.mem_ball_self zero_lt_one⟩,
      Metric.isBounded_ball.measure_lt_top⟩
  let ε : ℝ := min 1 (1 / (3 * V₁ * (C + 1) ^ q))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  let R : ℝ := 1 + ε
  have hR1 : 1 < R := by dsimp [R]; linarith
  have hlow := thinAnnulus_morrey_constant_ge hq hR1 hC0.le (hC hR1)
  have h1R_ge : 1 ≤ (1 + R) ^ (2 / q) :=
    Real.one_le_rpow (by linarith) (div_nonneg (by norm_num) hq0.le)
  have hW_pos : 0 < (R ^ 2 - 1) * V₁ := mul_pos (by nlinarith) hV₁_pos
  have hW_small : (R ^ 2 - 1) * V₁ ≤ 1 / (C + 1) ^ q := by
    have h1 : R ^ 2 - 1 ≤ 3 * ε := by
      dsimp [R]; nlinarith [min_le_left (1 : ℝ) (1 / (3 * V₁ * (C + 1) ^ q))]
    have h2 : ε ≤ 1 / (3 * V₁ * (C + 1) ^ q) := min_le_right _ _
    calc (R ^ 2 - 1) * V₁ ≤ (3 * ε) * V₁ := mul_le_mul_of_nonneg_right h1 hV₁_pos.le
      _ ≤ (3 * (1 / (3 * V₁ * (C + 1) ^ q))) * V₁ := by gcongr
      _ = 1 / (C + 1) ^ q := by field_simp
  have hW_rpow : ((R ^ 2 - 1) * V₁) ^ (-1 / q) ≥ C + 1 := by
    have hpow := Real.rpow_le_rpow hW_pos.le hW_small (by positivity : 0 ≤ 1 / q)
    have hrhs : (1 / (C + 1) ^ q) ^ (1 / q) = (C + 1)⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hq0.ne', Real.rpow_one]
    rw [hrhs, le_inv_comm₀ (Real.rpow_pos_of_pos hW_pos _) (by positivity),
      ← Real.rpow_neg hW_pos.le] at hpow
    convert hpow using 2; ring
  have hprod : ((R ^ 2 - 1) * V₁) ^ (-1 / q) ≤
      (1 + R) ^ (2 / q) * ((R ^ 2 - 1) * V₁) ^ (-1 / q) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right h1R_ge (Real.rpow_nonneg hW_pos.le _)
  linarith

end PublicEstimates

end PaperLib.Analysis.Sobolev

end
