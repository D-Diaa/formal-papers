/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.MeasureTheory.Function.Lp.Norm

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Morrey Embeddings and Smooth `W^{2,s}` (`s > n`) Approximation on Bounded Open Convex Domains

For any bounded open convex domain `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) and any supercritical
Sobolev exponent `s ∈ [1, ∞)` with `n < s < ∞`, this module proves two foundational results under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main results

* `PaperLib.Sobolev.exists_wkp2_holder_embeddings_of_convex`: constructs continuous linear
  Morrey–Hölder embeddings on `W^{2,s}(Ω)` for both the function value and every first-order
  coordinate partial derivative into `HolderSpace αM (closure Ω) ℝ` for some `0 < αM < 1`.
* `PaperLib.Sobolev.exists_smooth_w2s_approx_of_bounds`: given a bounded continuous function
  `g₀ : EuclideanSpace ℝ (Fin n) → ℝ` with `lam ≤ g₀ x ≤ Lam` on `Ω` (`0 < lam`) represented by
  `gW : Wkp volume ⟨Ω, hΩo⟩ s 2` with `‖gW‖ ≤ Mg`, constructs global `C^∞` approximations `g k`
  having uniform `[lam / 2, Lam + lam / 2]` pointwise bounds on `closure Ω`, uniform
  `C^{1,αM}(closure Ω)` bounds, uniform `L^s(Ω)` Hessian bounds, uniform `C^1(closure Ω)`
  convergence to the continuous extensions `(g_cl, Dg_cl)` on `closure Ω`, and `L^s(Ω)` Cauchy
  convergence of `D²(g k)`.

## References

* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Classics in Applied Mathematics, Vol. 69,
  SIAM, 2011, `doi:10.1137/1.9781611972030`.
* H. Brezis and S. Wainger, *A note on limiting cases of Sobolev embeddings and convolution
  inequalities*, Comm. Partial Differential Equations 5 (1980), no. 7, 773–789,
  `doi:10.1080/03605308008820154`.
* P. Hajłasz, P. Koskela, and H. Tuominen, *Sobolev embeddings, extensions and measure density
  condition*, J. Funct. Anal. 254 (2008), no. 5, 1217–1234,
  `doi:10.1016/j.jfa.2007.11.020`.
-/

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti Topology
  TopologicalSpace
open TauCeti.PDE (euclideanSplitEquiv measurePreserving_restrict_of_lie value_wkpCompLIE_symm_ae
  wkpCompLIE)
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Sobolev

private lemma finrank_split_eq_lp {n : ℕ} (hn : 0 < n) :
    finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) = n := by
  rw [(euclideanSplitEquiv hn).toLinearEquiv.finrank_eq.symm, finrank_euclideanSpace_fin]

private lemma exists_w1p_morreyEmbeddingL_of_convex_lp
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤) :
    ∃ (α : ℝ≥0), 0 < α ∧ α < 1 ∧
      ∃ T : W1p volume ⟨Ω, hΩo⟩ s →L[ℝ] HolderSpace α (closure Ω) ℝ,
        ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  obtain ⟨p, rfl⟩ : ∃ p : ℝ≥0, (p : ℝ≥0∞) = s := ⟨s.toNNReal, ENNReal.coe_toNNReal hs_top⟩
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
  have hp_gt : (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) < p := by
    rw [finrank_split_eq_lp hn]
    exact ENNReal.coe_lt_coe.mp (by simpa using hs)
  obtain ⟨M', hM'⟩ := W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith (Ω := Omega')
    (p := p) hp_gt hΩ'L hΩ'b
  have hcl_eq : closure Ω' = e '' closure Ω := (e.toHomeomorph.image_closure Ω).symm
  let ι : closure Ω → closure Ω' := fun x ↦ ⟨e x.1, hcl_eq ▸ mem_image_of_mem e x.2⟩
  have hι_lip : LipschitzWith 1 ι := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [ι, NNReal.coe_one, one_mul, Subtype.dist_eq] using (e.dist_map x.1 y.1).le
  let trCLM : W1p volume Omega (p : ℝ≥0∞) →L[ℝ] W1p volume Omega' (p : ℝ≥0∞) :=
    (wkpCompLIE (p := (p : ℝ≥0∞)) e hpre 1).symm.toLinearIsometry.toContinuousLinearMap
  let α : ℝ≥0 := 1 - (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) / p
  have hp_pos : (0 : ℝ≥0) < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp_gt
  have hdiv_pos : (0 : ℝ≥0) <
      (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) / p := by
    rw [finrank_split_eq_lp hn]
    exact div_pos (Nat.cast_pos.mpr hn) hp_pos
  have hdiv_lt : (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) / p < 1 :=
    (div_lt_one hp_pos).mpr hp_gt
  have hα_pos : 0 < α := tsub_pos_of_lt hdiv_lt
  have hα_lt : α < 1 := tsub_lt_self zero_lt_one hdiv_pos
  let T : W1p volume Omega (p : ℝ≥0∞) →L[ℝ] HolderSpace α (closure Ω) ℝ :=
    (HolderSpace.compLipschitzL ι hι_lip).comp (M'.comp trCLM)
  refine ⟨α, hα_pos, hα_lt, T, fun u ↦ ?_⟩
  have h1 := e.measurePreserving.quasiMeasurePreserving.ae (hM' (trCLM u))
  have h2 := (measurePreserving_restrict_of_lie e hpre).quasiMeasurePreserving.ae_eq_comp
    (value_wkpCompLIE_symm_ae (p := (p : ℝ≥0∞)) e hpre 1 u)
  filter_upwards [h1, (ae_restrict_iff' hΩo.measurableSet).mp h2] with x hx1 hx2 hxΩ
  have hx2' : W1p.value (trCLM u) (e x) = W1p.value u x := by
    have htr : trCLM u = (wkpCompLIE (p := (p : ℝ≥0∞)) e hpre 1).symm u := rfl
    have hval := hx2 hxΩ
    simp only [Function.comp_apply, e.symm_apply_apply] at hval
    have hv1 : Wkp.value 1 ((wkpCompLIE (p := (p : ℝ≥0∞)) e hpre 1).symm u) =
        W1p.value (trCLM u) := by rw [Wkp.value_one, htr]
    have hv2 : Wkp.value 1 (u : Wkp volume Omega (p : ℝ≥0∞) 1) = W1p.value u :=
      Wkp.value_one (u : Wkp volume Omega (p : ℝ≥0∞) 1)
    rwa [hv1, hv2] at hval
  simpa only [T, ContinuousLinearMap.comp_apply, HolderSpace.compLipschitzL_apply, ι] using
    (hx1 (mem_image_of_mem e hxΩ)).trans hx2'

private def wkp2CoordPi {n : ℕ} (i : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i 1)

private def wkp2CoordRi {n : ℕ} (i : Fin n) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ℝ (wkp2CoordPi i))

private lemma norm_wkp2CoordPi_le {n : ℕ} (i : Fin n) :
    ‖wkp2CoordPi i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [wkp2CoordPi, PiLp.norm_single] using
      abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) v

private lemma norm_wkp2CoordRi_le {n : ℕ} (i : Fin n) :
    ‖wkp2CoordRi i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
    simp only [wkp2CoordRi, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.norm_map, one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
    change |⟪EuclideanSpace.single i (1 : ℝ), A v⟫_ℝ| ≤ ‖A‖ * ‖v‖
    exact (abs_real_inner_le_norm _ _).trans
      (by simpa [wkp2CoordPi, PiLp.norm_single] using A.le_opNorm v)

private def wkp2CoordValOp
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (i : Fin n) :
    Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] Lp ℝ s (volume.restrict Ω) :=
  ((wkp2CoordPi i).compLpL s (volume.restrict Ω)).comp
    ((Wkp.iteratedGradientL 0).comp (Wkp.lowerOrderL 1))

private def wkp2CoordGradOp
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (i : Fin n) :
    Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) s (volume.restrict Ω) :=
  ((wkp2CoordRi i).compLpL s (volume.restrict Ω)).comp
    (Wkp.iteratedGradientL 1)

private lemma wkp2CoordValOp_norm_le
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (i : Fin n)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) :
    ‖wkp2CoordValOp hΩo i wW‖ ≤ ‖wW‖ := by
  have hpi := norm_wkp2CoordPi_le i
  have hG : ((Wkp.iteratedGradientL 0).comp (Wkp.lowerOrderL 1)) wW =
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) := by
    change Wkp.iteratedGradientL 0 (Wkp.lowerOrderL 1 wW) =
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW)
    rw [Wkp.iteratedGradientL_apply, Wkp.lowerOrderL_apply]
  have hGn : ‖((Wkp.iteratedGradientL 0).comp (Wkp.lowerOrderL 1)) wW‖ ≤ ‖wW‖ := by
    rw [hG]
    exact (Wkp.norm_iteratedGradient_le 0 (Wkp.lowerOrder 1 wW)).trans
      (Wkp.norm_lowerOrder_le 1 wW)
  change ‖(wkp2CoordPi i).compLp (((Wkp.iteratedGradientL 0).comp
    (Wkp.lowerOrderL 1)) wW)‖ ≤ ‖wW‖
  calc ‖(wkp2CoordPi i).compLp (((Wkp.iteratedGradientL 0).comp
        (Wkp.lowerOrderL 1)) wW)‖
      ≤ ‖wkp2CoordPi i‖ *
        ‖((Wkp.iteratedGradientL 0).comp (Wkp.lowerOrderL 1)) wW‖ :=
        (wkp2CoordPi i).norm_compLp_le _
    _ ≤ 1 * ‖wW‖ := mul_le_mul hpi hGn (norm_nonneg _) zero_le_one
    _ = ‖wW‖ := one_mul _

private lemma wkp2CoordGradOp_norm_le
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (i : Fin n)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) :
    ‖wkp2CoordGradOp hΩo i wW‖ ≤ ‖wW‖ := by
  have hri := norm_wkp2CoordRi_le i
  have hGn : ‖(Wkp.iteratedGradientL 1 :
      Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] _) wW‖ ≤ ‖wW‖ := by
    rw [Wkp.iteratedGradientL_apply]
    exact Wkp.norm_iteratedGradient_le 1 wW
  change ‖(wkp2CoordRi i).compLp (Wkp.iteratedGradientL 1 wW)‖ ≤ ‖wW‖
  calc ‖(wkp2CoordRi i).compLp (Wkp.iteratedGradientL 1 wW)‖
      ≤ ‖wkp2CoordRi i‖ * ‖(Wkp.iteratedGradientL 1 :
          Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] _) wW‖ :=
        (wkp2CoordRi i).norm_compLp_le _
    _ ≤ 1 * ‖wW‖ := mul_le_mul hri hGn (norm_nonneg _) zero_le_one
    _ = ‖wW‖ := one_mul _

private lemma wkp2CoordWeak
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (i : Fin n)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) :
    HasWeakFDerivOn volume ⟨Ω, hΩo⟩
      (wkp2CoordValOp hΩo i wW : EuclideanSpace ℝ (Fin n) → ℝ)
      (fun x ↦ innerSL ℝ (wkp2CoordGradOp hΩo i wW x)) := by
  have hG_weak : HasWeakFDerivOn volume ⟨Ω, hΩo⟩
      (((Wkp.iteratedGradientL 0).comp (Wkp.lowerOrderL 1) wW :
        Lp (EuclideanSpace ℝ (Fin n)) s (volume.restrict Ω)) :
        EuclideanSpace ℝ (Fin n) → _)
      (Wkp.iteratedGradientL 1 wW) := by
    change HasWeakFDerivOn volume ⟨Ω, hΩo⟩
      (Wkp.iteratedGradientL 0 (Wkp.lowerOrderL 1 wW) :
        EuclideanSpace ℝ (Fin n) → _)
      (Wkp.iteratedGradientL 1 wW)
    rw [Wkp.iteratedGradientL_apply, Wkp.lowerOrderL_apply,
      Wkp.iteratedGradientL_apply]
    exact Wkp.hasWeakFDerivOn_iteratedGradient 0 wW
  have hgrad_ae :
      (fun x ↦ innerSL ℝ (wkp2CoordGradOp hΩo i wW x)) =ᵐ[volume.restrict Ω]
      fun x ↦ (wkp2CoordPi i).comp (Wkp.iteratedGradientL 1 wW x) := by
    filter_upwards [(wkp2CoordRi i).coeFn_compLpL
      (Wkp.iteratedGradientL 1 wW)] with x hx
    change innerSL ℝ (((wkp2CoordRi i).compLpL s
      (volume.restrict (⟨Ω, hΩo⟩ : Opens _))) (Wkp.iteratedGradientL 1 wW) x) =
      (wkp2CoordPi i).comp (Wkp.iteratedGradientL 1 wW x)
    rw [hx]
    ext v
    simp [wkp2CoordRi, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
  have hval_ae :
      (wkp2CoordValOp hΩo i wW : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict Ω]
      fun x ↦ wkp2CoordPi i
        (((Wkp.iteratedGradientL 0).comp (Wkp.lowerOrderL 1)) wW x) :=
    (wkp2CoordPi i).coeFn_compLpL _
  exact ((hG_weak.clm_comp (wkp2CoordPi i)).congr_ae
    hval_ae.symm).congr_ae_deriv hgrad_ae.symm

private def wkp2CoordW1pFun
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (i : Fin n)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) : W1p volume ⟨Ω, hΩo⟩ s :=
  W1p.mk (wkp2CoordValOp hΩo i wW) (wkp2CoordGradOp hΩo i wW)
    (wkp2CoordWeak hΩo i wW)

private lemma wkp2CoordW1pFun_add
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (i : Fin n)
    (u v : Wkp volume ⟨Ω, hΩo⟩ s 2) :
    wkp2CoordW1pFun hΩo i (u + v) =
      wkp2CoordW1pFun hΩo i u + wkp2CoordW1pFun hΩo i v := by
  let vL : W1p volume ⟨Ω, hΩo⟩ s →L[ℝ] Lp ℝ s (volume.restrict Ω) := W1p.valueL
  let gL : W1p volume ⟨Ω, hΩo⟩ s →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) s (volume.restrict Ω) := W1p.gradientL
  refine W1p.ext ?_ ?_
  · calc W1p.value (wkp2CoordW1pFun hΩo i (u + v))
        = wkp2CoordValOp hΩo i (u + v) := W1p.value_mk _ _ _
      _ = wkp2CoordValOp hΩo i u + wkp2CoordValOp hΩo i v :=
          (wkp2CoordValOp hΩo i).map_add u v
      _ = vL (wkp2CoordW1pFun hΩo i u) + vL (wkp2CoordW1pFun hΩo i v) := by
          dsimp only [vL, wkp2CoordW1pFun]
          rw [W1p.valueL_apply, W1p.valueL_apply, W1p.value_mk, W1p.value_mk]
      _ = vL (wkp2CoordW1pFun hΩo i u + wkp2CoordW1pFun hΩo i v) :=
          (vL.map_add _ _).symm
      _ = W1p.value (wkp2CoordW1pFun hΩo i u + wkp2CoordW1pFun hΩo i v) :=
          W1p.valueL_apply _
  · calc W1p.gradient (wkp2CoordW1pFun hΩo i (u + v))
        = wkp2CoordGradOp hΩo i (u + v) := W1p.gradient_mk _ _ _
      _ = wkp2CoordGradOp hΩo i u + wkp2CoordGradOp hΩo i v :=
          (wkp2CoordGradOp hΩo i).map_add u v
      _ = gL (wkp2CoordW1pFun hΩo i u) + gL (wkp2CoordW1pFun hΩo i v) := by
          dsimp only [gL, wkp2CoordW1pFun]
          rw [W1p.gradientL_apply, W1p.gradientL_apply,
            W1p.gradient_mk, W1p.gradient_mk]
      _ = gL (wkp2CoordW1pFun hΩo i u + wkp2CoordW1pFun hΩo i v) :=
          (gL.map_add _ _).symm
      _ = W1p.gradient (wkp2CoordW1pFun hΩo i u + wkp2CoordW1pFun hΩo i v) :=
          W1p.gradientL_apply _

private lemma wkp2CoordW1pFun_smul
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (i : Fin n)
    (c : ℝ) (u : Wkp volume ⟨Ω, hΩo⟩ s 2) :
    wkp2CoordW1pFun hΩo i (c • u) = c • wkp2CoordW1pFun hΩo i u := by
  let vL : W1p volume ⟨Ω, hΩo⟩ s →L[ℝ] Lp ℝ s (volume.restrict Ω) := W1p.valueL
  let gL : W1p volume ⟨Ω, hΩo⟩ s →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) s (volume.restrict Ω) := W1p.gradientL
  refine W1p.ext ?_ ?_
  · calc W1p.value (wkp2CoordW1pFun hΩo i (c • u))
        = wkp2CoordValOp hΩo i (c • u) := W1p.value_mk _ _ _
      _ = c • wkp2CoordValOp hΩo i u := (wkp2CoordValOp hΩo i).map_smul c u
      _ = c • vL (wkp2CoordW1pFun hΩo i u) := by
          dsimp only [vL, wkp2CoordW1pFun]
          rw [W1p.valueL_apply, W1p.value_mk]
      _ = vL (c • wkp2CoordW1pFun hΩo i u) := (vL.map_smul c _).symm
      _ = W1p.value (c • wkp2CoordW1pFun hΩo i u) := W1p.valueL_apply _
  · calc W1p.gradient (wkp2CoordW1pFun hΩo i (c • u))
        = wkp2CoordGradOp hΩo i (c • u) := W1p.gradient_mk _ _ _
      _ = c • wkp2CoordGradOp hΩo i u := (wkp2CoordGradOp hΩo i).map_smul c u
      _ = c • gL (wkp2CoordW1pFun hΩo i u) := by
          dsimp only [gL, wkp2CoordW1pFun]
          rw [W1p.gradientL_apply, W1p.gradient_mk]
      _ = gL (c • wkp2CoordW1pFun hΩo i u) := (gL.map_smul c _).symm
      _ = W1p.gradient (c • wkp2CoordW1pFun hΩo i u) := W1p.gradientL_apply _

private lemma exists_wkp2_coordW1p
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (i : Fin n) :
    ∃ coord : Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] W1p volume ⟨Ω, hΩo⟩ s,
      ‖coord‖ ≤ 2 ∧
      ∀ wW : Wkp volume ⟨Ω, hΩo⟩ s 2,
        ∀ᵐ x ∂volume, x ∈ Ω →
          W1p.value (coord wW) x =
            Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) x i := by
  let V : Wkp volume ⟨Ω, hΩo⟩ s 2 →ₗ[ℝ] W1p volume ⟨Ω, hΩo⟩ s :=
    { toFun := wkp2CoordW1pFun hΩo i
      map_add' := wkp2CoordW1pFun_add hΩo i
      map_smul' := wkp2CoordW1pFun_smul hΩo i }
  have hV_le : ∀ wW : Wkp volume ⟨Ω, hΩo⟩ s 2, ‖V wW‖ ≤ 2 * ‖wW‖ := fun wW ↦ by
    have hsum := W1p.norm_le_norm_value_add_norm_gradient (V wW)
    have h1 : W1p.value (V wW) = wkp2CoordValOp hΩo i wW := W1p.value_mk _ _ _
    have h2 : W1p.gradient (V wW) = wkp2CoordGradOp hΩo i wW :=
      W1p.gradient_mk _ _ _
    rw [h1, h2] at hsum
    have hv := wkp2CoordValOp_norm_le hΩo i wW
    have hg := wkp2CoordGradOp_norm_le hΩo i wW
    linarith
  refine ⟨V.mkContinuous 2 hV_le,
    LinearMap.mkContinuous_norm_le _ zero_le_two _, fun wW ↦ ?_⟩
  filter_upwards [(ae_restrict_iff' hΩo.measurableSet).mp
    ((wkp2CoordPi i).coeFn_compLpL
      (((Wkp.iteratedGradientL 0).comp (Wkp.lowerOrderL 1)) wW))] with x hx hxΩ
  have hmk : W1p.value (V.mkContinuous 2 hV_le wW) =
      wkp2CoordValOp hΩo i wW :=
    W1p.value_mk _ _ _
  have hG : ((Wkp.iteratedGradientL 0).comp (Wkp.lowerOrderL 1)) wW =
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) := by
    change Wkp.iteratedGradientL 0 (Wkp.lowerOrderL 1 wW) =
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW)
    rw [Wkp.iteratedGradientL_apply, Wkp.lowerOrderL_apply]
  rw [hmk]
  change ((wkp2CoordPi i).compLpL s (volume.restrict (⟨Ω, hΩo⟩ : Opens _)))
    (((Wkp.iteratedGradientL 0).comp (Wkp.lowerOrderL 1)) wW) x = _
  rw [hx hxΩ, hG]
  simp only [wkp2CoordPi, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  simp

/-- Continuous linear Morrey embeddings on `W^{2,s}(Ω)` (`n < s < ∞`) for the value and every
coordinate first derivative into `HolderSpace αM (closure Ω) ℝ` on a bounded open convex domain
`Ω ⊆ EuclideanSpace ℝ (Fin n)`. -/
public theorem exists_wkp2_holder_embeddings_of_convex
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤) :
    ∃ (αM : ℝ≥0) (C_M : ℝ), 0 < αM ∧ αM < 1 ∧ 0 < C_M ∧
      ∃ (M₀ : Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] HolderSpace αM (closure Ω) ℝ)
        (Mgrad : Fin n → Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] HolderSpace αM (closure Ω) ℝ),
        ‖M₀‖ ≤ C_M ∧ (∀ i, ‖Mgrad i‖ ≤ C_M) ∧
        (∀ wW, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
          M₀ wW ⟨x, subset_closure hx⟩ = Wkp.value 2 wW x) ∧
        (∀ wW i, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
          Mgrad i wW ⟨x, subset_closure hx⟩ =
            Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) x i) := by
  classical
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  obtain ⟨αM, hα_pos, hα_lt, M₁, hM₁⟩ :=
    exists_w1p_morreyEmbeddingL_of_convex_lp hn hΩo hΩb hΩc hs hs_top
  let C_M : ℝ := 2 * ‖M₁‖ + 1
  have hCM_pos : 0 < C_M := by positivity
  let L0 : Wkp volume Omega s 2 →L[ℝ] Wkp volume Omega s 1 := Wkp.lowerOrderL 1
  have hL0_norm : ‖L0‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun wW ↦ by
      dsimp only [L0]; rw [Wkp.lowerOrderL_apply]
      simpa only [one_mul] using Wkp.norm_lowerOrder_le 1 wW
  let M₀ : Wkp volume Omega s 2 →L[ℝ] HolderSpace αM (closure Ω) ℝ := M₁.comp L0
  have hM₀_norm : ‖M₀‖ ≤ C_M :=
    (M₁.opNorm_comp_le L0).trans <|
      (mul_le_mul_of_nonneg_left hL0_norm (norm_nonneg M₁)).trans
        (by dsimp [C_M]; linarith [norm_nonneg M₁])
  have hM₀_ae : ∀ wW, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      M₀ wW ⟨x, subset_closure hx⟩ = Wkp.value 2 wW x := fun wW ↦ by
    filter_upwards [hM₁ (Wkp.lowerOrder 1 wW)] with x hx hxΩ
    have hM : M₀ wW = M₁ (Wkp.lowerOrder 1 wW) := by
      change M₁ (L0 wW) = M₁ (Wkp.lowerOrder 1 wW)
      dsimp only [L0]; rw [Wkp.lowerOrderL_apply]
    rw [hM, hx hxΩ, Wkp.value_lowerOrder_one wW]
  choose coordW1p hcoord_le hcoord_ae using fun i : Fin n ↦
    exists_wkp2_coordW1p (s := s) hΩo i
  let Mgrad : Fin n → Wkp volume Omega s 2 →L[ℝ] HolderSpace αM (closure Ω) ℝ :=
    fun i ↦ M₁.comp (coordW1p i)
  refine ⟨αM, C_M, hα_pos, hα_lt, hCM_pos, M₀, Mgrad, hM₀_norm, fun i ↦ ?_, hM₀_ae, fun wW i ↦ ?_⟩
  · calc ‖Mgrad i‖ ≤ ‖M₁‖ * ‖coordW1p i‖ := M₁.opNorm_comp_le (coordW1p i)
      _ ≤ ‖M₁‖ * 2 := mul_le_mul_of_nonneg_left (hcoord_le i) (norm_nonneg M₁)
      _ = 2 * ‖M₁‖ := by ring
      _ ≤ C_M := by dsimp [C_M]; linarith
  · filter_upwards [hM₁ (coordW1p i wW), hcoord_ae i wW] with x hx1 hx2 hxΩ
    change M₁ (coordW1p i wW) ⟨x, subset_closure hxΩ⟩ =
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) x i
    rw [hx1 hxΩ, hx2 hxΩ]

private lemma norm_fderiv_le_of_coord_le {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hcoord : ∀ i : Fin n, |L (EuclideanSpace.single i 1)| ≤ B) :
    ‖L‖ ≤ Real.sqrt (n : ℝ) * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hB) fun v ↦ ?_
  have hexp : L v = ∑ i : Fin n, v i * L (EuclideanSpace.single i 1) := by
    have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      change v j = (∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ)) j
      simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, hexp]
  have hsum : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc (∑ i : Fin n, |v i|) ^ 2
        = (∑ i : Fin n, (1 : ℝ) * |v i|) ^ 2 := by simp
      _ ≤ (∑ _i : Fin n, (1 : ℝ) ^ 2) * (∑ i : Fin n, |v i| ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 := by simp [Real.norm_eq_abs]
  have hcs : ∑ i : Fin n, |v i| ≤ Real.sqrt (n : ℝ) * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc |∑ i : Fin n, v i * L (EuclideanSpace.single i 1)|
      ≤ ∑ i : Fin n, |v i * L (EuclideanSpace.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |v i| * |L (EuclideanSpace.single i 1)| :=
        Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin n, |v i| * B :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
    _ = (∑ i : Fin n, |v i|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.sqrt (n : ℝ) * ‖v‖) * B := mul_le_mul_of_nonneg_right hcs hB
    _ = Real.sqrt (n : ℝ) * B * ‖v‖ := by ring

private lemma holderSpace_eval_eq_of_ae_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {γ : ℝ≥0} (h : HolderSpace γ (closure Ω) ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closure Ω))
    (hae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, h ⟨x, subset_closure hx⟩ = g x)
    (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ closure Ω) :
    h ⟨z, hz⟩ = g z :=
  congrFun (hΩo.ext_closure_of_ae_eq (μ := volume) h.continuous
    (continuousOn_iff_continuous_domRestrict.mp hg) hae) ⟨z, hz⟩

private lemma exists_dense_testFunction_approx_wkp2
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤) (gW : Wkp volume ⟨Ω, hΩo⟩ s 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (G : Wkp volume ⟨Ω, hΩo⟩ s 2),
      ContDiff ℝ ∞ g ∧
      (Wkp.value 2 G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] g ∧
      ‖G - gW‖ < ε := by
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
  let iso := wkpCompLIE (p := s) e hpre 2
  let gW' : Wkp volume Omega' s 2 := iso.symm gW
  have hdense := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (mu := volume) (Ω := Omega') (p := s) hs_top hΩ'L hΩ'b 2
  obtain ⟨_, ⟨ψ', rfl⟩, hψ'_ball⟩ :=
    Metric.mem_closure_iff.mp (hdense.closure_eq ▸ mem_univ gW') ε hε
  let G' : Wkp volume Omega' s 2 :=
    Wkp.restrictL (le_top : Omega' ≤ ⊤) 2 (Wkp.ofTestFunctionₗ (mu := volume) (p := s) 2 ψ')
  let G : Wkp volume Omega s 2 := iso G'
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ψ' (e x)
  refine ⟨g, G, ψ'.contDiff.comp e.toContinuousLinearMap.contDiff, ?_, ?_⟩
  · have h1 := Wkp.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := s)
        (le_top : Omega' ≤ ⊤) 2 ψ'
    have h2 : (Wkp.value 2 (iso.symm G) : _ → ℝ) =ᵐ[volume.restrict Ω']
        (fun y ↦ Wkp.value 2 G (e.symm y)) :=
      value_wkpCompLIE_symm_ae e hpre 2 G
    have hG'_eq : iso.symm G = G' := iso.symm_apply_apply G'
    have hcomp_Ω' : (fun y ↦ Wkp.value 2 G (e.symm y)) =ᵐ[volume.restrict Ω'] ψ' := by
      filter_upwards [h2, h1] with y hy2 hy1
      rw [← hy2, hG'_eq, hy1]
    have hm := (measurePreserving_restrict_of_lie e hpre).quasiMeasurePreserving.ae_eq_comp
      hcomp_Ω'
    filter_upwards [hm] with x hx
    simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.coe_coe, g] using hx
  · have hdiff : G - gW = iso (G' - gW') := by
      simp only [G, gW', map_sub, LinearIsometryEquiv.apply_symm_apply]
    rw [hdiff, iso.norm_map, ← dist_eq_norm, dist_comm]
    exact hψ'_ball

/-- **Smooth `C^∞ ∩ C^{1,αM} ∩ W^{2,s}` approximation of `gW ∈ W^{2,s}(Ω)` (`s > n`).**
Given a bounded continuous function `g₀ : EuclideanSpace ℝ (Fin n) → ℝ` with `lam ≤ g₀ x ≤ Lam`
on a bounded open convex domain `Ω` (`0 < lam`) represented by `gW : Wkp volume ⟨Ω, hΩo⟩ s 2`
with `‖gW‖ ≤ Mg`, constructs global `C^∞` approximations `g k` with uniform
`[lam / 2, Lam + lam / 2]` bounds on `closure Ω`, uniform `C^{1,αM}(closure Ω)` bounds, uniform
`L^s(Ω)` Hessian bounds, uniform `C^1` convergence on `closure Ω`, and `L^s(Ω)` Cauchy convergence
of `D²(g k)`. -/
public theorem exists_smooth_w2s_approx_of_bounds
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {lam Lam Mg : ℝ} (hlam : 0 < lam) (hMg : 0 ≤ Mg) :
    ∃ (αM : ℝ≥0) (K_g1 K_g1_hol K_g2Lp : ℝ),
      0 < αM ∧ αM < 1 ∧ 0 ≤ K_g1 ∧ 0 ≤ K_g1_hol ∧ 0 ≤ K_g2Lp ∧
      ∀ {g₀ : EuclideanSpace ℝ (Fin n) → ℝ} (gW : Wkp volume ⟨Ω, hΩo⟩ s 2),
        ContinuousOn g₀ Ω →
        (∀ x ∈ Ω, lam ≤ g₀ x ∧ g₀ x ≤ Lam) →
        (Wkp.value 2 gW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] g₀ →
        ‖gW‖ ≤ Mg →
        ∃ (g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
          (g_cl : EuclideanSpace ℝ (Fin n) → ℝ)
          (Dg_cl : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)),
          ContinuousOn g_cl (closure Ω) ∧ EqOn g_cl g₀ Ω ∧
          (∀ x ∈ closure Ω, lam ≤ g_cl x ∧ g_cl x ≤ Lam) ∧
          ContinuousOn Dg_cl (closure Ω) ∧
          (∀ k, ContDiff ℝ ∞ (g k)) ∧
          (∀ k, ∀ x ∈ closure Ω, lam / 2 ≤ g k x ∧ g k x ≤ Lam + lam / 2) ∧
          (∀ k, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ 1 (g k) x‖ ≤ K_g1) ∧
          (∀ k, HolderOnWith K_g1_hol.toNNReal αM (iteratedFDeriv ℝ 1 (g k)) (closure Ω)) ∧
          (∀ k, lpNorm (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict Ω) ≤ K_g2Lp) ∧
          (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x ∈ closure Ω,
            |g k x - g_cl x| ≤ ε ∧ ‖fderiv ℝ (g k) x - Dg_cl x‖ ≤ ε) ∧
          (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
            lpNorm (iteratedFDeriv ℝ 2 (g k - g j)) s (volume.restrict Ω) ≤ ε) := by
  classical
  obtain ⟨αM, C_M, hα_pos, hα_lt, hCM_pos, M₀, Mgrad, hM₀_norm, hMg_norm, hM₀_ae, hMg_ae⟩ :=
    exists_wkp2_holder_embeddings_of_convex hn hΩo hΩb hΩc hs hs_top
  let K_g1 : ℝ := Real.sqrt (n : ℝ) * (C_M * (Mg + 1))
  let K_g1_hol : ℝ := Real.sqrt (n : ℝ) * (C_M * (Mg + 1))
  let K_g2Lp : ℝ := Mg + 1
  have hKg1_nn : 0 ≤ K_g1 := by positivity
  have hKg2_nn : 0 ≤ K_g2Lp := by positivity
  refine ⟨αM, K_g1, K_g1_hol, K_g2Lp, hα_pos, hα_lt, hKg1_nn, hKg1_nn, hKg2_nn,
    fun {g₀} gW hg0_cont hg0_bnd hgW_ae hgW_norm ↦ ?_⟩
  let g_cl : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if hx : x ∈ closure Ω then M₀ gW ⟨x, hx⟩ else 0
  have hg_cl_cont : ContinuousOn g_cl (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (M₀ gW).continuous using 1
    ext x
    simp only [Set.domRestrict_apply, g_cl, x.2, ↓reduceDIte]
  have hg_cl_eq : EqOn g_cl g₀ Ω := fun x hx ↦ by
    have hcont_g : ContinuousOn (fun y ↦ g_cl y - g₀ y) Ω :=
      (hg_cl_cont.mono subset_closure).sub hg0_cont
    have hae0 : ∀ᵐ y ∂volume.restrict Ω, g_cl y - g₀ y = 0 := by
      have hM_sub := (ae_restrict_iff' hΩo.measurableSet).mpr
        ((hM₀_ae gW).mono fun y hy hyΩ ↦ show g_cl y = Wkp.value 2 gW y by
          simp only [g_cl, subset_closure hyΩ, ↓reduceDIte]; exact hy hyΩ)
      filter_upwards [hM_sub, hgW_ae] with y hy1 hy2
      rw [hy1, hy2, sub_self]
    by_contra hne
    let U : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ (fun y ↦ g_cl y - g₀ y) ⁻¹' ({(0 : ℝ)}ᶜ)
    have hU_open : IsOpen U :=
      hcont_g.isOpen_inter_preimage hΩo isOpen_compl_singleton
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hx, sub_ne_zero.mpr hne⟩
    have hnull : volume U = 0 := by
      have hsub := measure_mono_null (fun y (hy : y ∈ U) ↦ hy.2) (ae_iff.mp hae0)
      rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr inter_subset_left] at hsub
      exact hsub
    exact hU_pos.ne' hnull
  have hg_cl_bnd : ∀ x ∈ closure Ω, lam ≤ g_cl x ∧ g_cl x ≤ Lam := fun x hx ↦ by
    have hne : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have htend : Tendsto g_cl (𝓝[Ω] x) (𝓝 (g_cl x)) :=
      (hg_cl_cont x hx).tendsto.mono_left (nhdsWithin_mono x subset_closure)
    refine ⟨ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun y hy ↦ ?_),
      le_of_tendsto htend (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)⟩
    · rw [hg_cl_eq hy]; exact (hg0_bnd y hy).1
    · rw [hg_cl_eq hy]; exact (hg0_bnd y hy).2
  let Dg_cl : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun x ↦
    if hx : x ∈ closure Ω then
      ∑ i : Fin n, (Mgrad i gW ⟨x, hx⟩) • EuclideanSpace.proj i
    else 0
  have hDg_cl_cont : ContinuousOn Dg_cl (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun z : closure Ω ↦
        ∑ i : Fin n, (Mgrad i gW z) • (EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) := by
      have hs : ∀ s : Finset (Fin n), Continuous (fun z : closure Ω ↦
          ∑ i ∈ s, (Mgrad i gW z) • (EuclideanSpace.proj i :
            EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((Mgrad a gW).continuous.smul continuous_const).add ih
      exact hs Finset.univ
    refine hc.congr fun z ↦ ?_
    change (∑ i : Fin n, (Mgrad i gW z) • EuclideanSpace.proj i) = Dg_cl z.1
    cases z with
    | mk x hx => simp only [Dg_cl, hx, ↓reduceDIte]
  let δ_k : ℕ → ℝ := fun k ↦ (1 / ((k : ℝ) + 1)) * min (lam / (4 * C_M)) 1
  have hδ_pos : ∀ k, 0 < δ_k k := fun k ↦ by positivity
  have hex : ∀ k : ℕ, ∃ (gk : EuclideanSpace ℝ (Fin n) → ℝ) (Gk : Wkp volume ⟨Ω, hΩo⟩ s 2),
      ContDiff ℝ ∞ gk ∧
      (Wkp.value 2 Gk : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] gk ∧
      ‖Gk - gW‖ < δ_k k := fun k ↦
    exists_dense_testFunction_approx_wkp2 hn hΩo hΩb hΩc hs_top gW (δ_k k) (hδ_pos k)
  choose g G hg_cd hG_ae hG_close using hex
  have hG_norm : ∀ k, ‖G k‖ ≤ Mg + 1 := fun k ↦ by
    have hδ1 : δ_k k ≤ 1 := by
      dsimp only [δ_k]
      calc (1 / ((k : ℝ) + 1)) * min (lam / (4 * C_M)) 1
          ≤ 1 * 1 := mul_le_mul (div_le_one_of_le₀ (by linarith) (by positivity))
              (min_le_right _ _) (by positivity) zero_le_one
        _ = 1 := one_mul 1
    calc ‖G k‖ ≤ ‖G k - gW‖ + ‖gW‖ := by simpa [sub_add_cancel] using norm_add_le (G k - gW) gW
      _ ≤ 1 + Mg := add_le_add ((hG_close k).le.trans hδ1) hgW_norm
      _ = Mg + 1 := add_comm 1 Mg
  have hM₀_g : ∀ k, ∀ x (hx : x ∈ closure Ω), M₀ (G k) ⟨x, hx⟩ = g k x := fun k x hx ↦
    holderSpace_eval_eq_of_ae_eq hΩo (M₀ (G k)) (hg_cd k).continuous.continuousOn
      (by filter_upwards [hM₀_ae (G k), (ae_restrict_iff' hΩo.measurableSet).mp (hG_ae k)]
            with y hy1 hy2 hyΩ; exact (hy1 hyΩ).trans (hy2 hyΩ))
      x hx
  have hMg_g : ∀ k i, ∀ x (hx : x ∈ closure Ω),
      Mgrad i (G k) ⟨x, hx⟩ = fderiv ℝ (g k) x (EuclideanSpace.single i 1) := fun k i x hx ↦ by
    have hcont_i : ContinuousOn (fun y ↦ fderiv ℝ (g k) y (EuclideanSpace.single i 1))
        (closure Ω) :=
      (((hg_cd k).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    refine holderSpace_eval_eq_of_ae_eq hΩo (Mgrad i (G k)) hcont_i ?_ x hx
    have hval1 : (Wkp.value 1 (Wkp.lowerOrder 1 (G k)) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict (⟨Ω, hΩo⟩ : Opens _)] g k := by
      rw [Wkp.value_one, Wkp.value_lowerOrder_one]
      exact hG_ae k
    have hgrad_ae := Wkp.iteratedGradient_ae_eq_of_contDiffOn (mu := volume)
      (Omega := ⟨Ω, hΩo⟩) (p := s) 0 (Wkp.lowerOrder 1 (G k))
      ((hg_cd k).of_le (by simp)).contDiffOn hval1
    filter_upwards [hMg_ae (G k) i,
      (ae_restrict_iff' hΩo.measurableSet).mp hgrad_ae] with y hy1 hy2 hyΩ
    rw [hy1 hyΩ, hy2 hyΩ, iteratedGradientChain_zero]
    have hgi : (gradient (g k) y) i =
        ⟪gradient (g k) y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
    change (gradient (g k) y) i = fderiv ℝ (g k) y (EuclideanSpace.single i 1)
    rw [hgi, gradient, InnerProductSpace.toDual_symm_apply]
  refine ⟨g, g_cl, Dg_cl, hg_cl_cont, hg_cl_eq, hg_cl_bnd, hDg_cl_cont, hg_cd, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro k x hx
    have hdiff : |g k x - g_cl x| ≤ lam / 4 := by
      have hM0_sub : g k x - g_cl x = M₀ (G k - gW) ⟨x, hx⟩ := by
        simp only [g_cl, hx, ↓reduceDIte, map_sub, HolderSpace.sub_apply, hM₀_g k x hx]
      rw [hM0_sub, ← Real.norm_eq_abs]
      calc ‖M₀ (G k - gW) ⟨x, hx⟩‖ ≤ ‖M₀ (G k - gW)‖ := HolderSpace.norm_apply_le _ _
        _ ≤ ‖M₀‖ * ‖G k - gW‖ := M₀.le_opNorm _
        _ ≤ C_M * δ_k k := mul_le_mul hM₀_norm (hG_close k).le (norm_nonneg _) hCM_pos.le
        _ ≤ C_M * (1 * (lam / (4 * C_M))) := by
            gcongr
            dsimp only [δ_k]
            exact mul_le_mul (div_le_one_of_le₀ (by linarith) (by positivity))
              (min_le_left _ _) (by positivity) zero_le_one
        _ = lam / 4 := by field_simp [hCM_pos.ne']
    have hb := hg_cl_bnd x hx
    rw [abs_le] at hdiff
    constructor <;> linarith
  · intro k x hx
    rw [norm_iteratedFDeriv_one]
    refine norm_fderiv_le_of_coord_le (mul_nonneg hCM_pos.le (by positivity)) fun i ↦ ?_
    rw [← hMg_g k i x hx, ← Real.norm_eq_abs]
    calc ‖Mgrad i (G k) ⟨x, hx⟩‖ ≤ ‖Mgrad i (G k)‖ := HolderSpace.norm_apply_le _ _
      _ ≤ ‖Mgrad i‖ * ‖G k‖ := (Mgrad i).le_opNorm _
      _ ≤ C_M * (Mg + 1) := mul_le_mul (hMg_norm i) (hG_norm k) (norm_nonneg _) hCM_pos.le
  · intro k
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, Real.coe_toNNReal K_g1_hol hKg1_nn]
    have hdiff_one : ‖iteratedFDeriv ℝ 1 (g k) x - iteratedFDeriv ℝ 1 (g k) y‖ =
        ‖fderiv ℝ (g k) x - fderiv ℝ (g k) y‖ := by
      have h1 : iteratedFDeriv ℝ 1 (g k) x =
          (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm
            (fderiv ℝ (g k) x) := by ext v; simp [iteratedFDeriv_one_apply]
      have h2 : iteratedFDeriv ℝ 1 (g k) y =
          (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm
            (fderiv ℝ (g k) y) := by ext v; simp [iteratedFDeriv_one_apply]
      rw [h1, h2, ← map_sub]
      exact (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm.norm_map _
    rw [hdiff_one]
    refine (norm_fderiv_le_of_coord_le (B := C_M * (Mg + 1) * dist x y ^ (αM : ℝ))
        (mul_nonneg (mul_nonneg hCM_pos.le (by positivity)) (Real.rpow_nonneg dist_nonneg _))
        fun i ↦ ?_).trans_eq (by dsimp [K_g1_hol]; ring)
    simp only [sub_apply, ← hMg_g k i x hx, ← hMg_g k i y hy]
    have hhol := (Mgrad i (G k)).holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩
    rw [Real.dist_eq, Subtype.dist_eq, coe_nnNorm] at hhol
    have hmn : ‖Mgrad i (G k)‖ ≤ C_M * (Mg + 1) :=
      ((Mgrad i).le_opNorm _).trans
        (mul_le_mul (hMg_norm i) (hG_norm k) (norm_nonneg _) hCM_pos.le)
    calc |(Mgrad i (G k)) ⟨x, hx⟩ - (Mgrad i (G k)) ⟨y, hy⟩|
        ≤ ‖Mgrad i (G k)‖ * dist x y ^ (αM : ℝ) := hhol
      _ ≤ (C_M * (Mg + 1)) * dist x y ^ (αM : ℝ) :=
          mul_le_mul_of_nonneg_right hmn (Real.rpow_nonneg dist_nonneg _)
      _ = C_M * (Mg + 1) * dist x y ^ (αM : ℝ) := by ring
  · intro k
    exact (Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 2 (G k)
      ((hg_cd k).of_le (by simp)).contDiffOn (hG_ae k) 2 le_rfl).trans (hG_norm k)
  · intro ε hε
    obtain ⟨N, hN⟩ :=
      exists_nat_gt (max C_M 1 * (Real.sqrt (n : ℝ) * C_M + C_M + 1) / ε + 1)
    refine ⟨N, fun k hk x hx ↦ ?_⟩
    have hδk : δ_k k ≤ 1 / ((k : ℝ) + 1) := by
      dsimp only [δ_k]
      exact mul_le_of_le_one_right (by positivity) (min_le_right _ _)
    have hk_big : (max C_M 1 * (Real.sqrt (n : ℝ) * C_M + C_M + 1)) / ε < (k : ℝ) + 1 := by
      have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have herr : C_M * δ_k k ≤ ε := by
      have hstep : C_M * δ_k k ≤
          (max C_M 1 * (Real.sqrt (n : ℝ) * C_M + C_M + 1)) / ((k : ℝ) + 1) := by
        calc C_M * δ_k k ≤ C_M * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hδk hCM_pos.le
          _ ≤ max C_M 1 * (1 / ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ (max C_M 1 * (Real.sqrt (n : ℝ) * C_M + C_M + 1)) * (1 / ((k : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc max C_M 1 = max C_M 1 * 1 := (mul_one _).symm
                _ ≤ max C_M 1 * (Real.sqrt (n : ℝ) * C_M + C_M + 1) :=
                    mul_le_mul_of_nonneg_left
                      (by nlinarith [Real.sqrt_nonneg n, hCM_pos, le_max_left C_M 1])
                      (by positivity)
          _ = (max C_M 1 * (Real.sqrt (n : ℝ) * C_M + C_M + 1)) / ((k : ℝ) + 1) := by ring
      refine hstep.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hk_big
      linarith
    have hdiff_val : |g k x - g_cl x| ≤ ε := by
      have hM0_sub : g k x - g_cl x = M₀ (G k - gW) ⟨x, hx⟩ := by
        simp only [g_cl, hx, ↓reduceDIte, map_sub, HolderSpace.sub_apply, hM₀_g k x hx]
      rw [hM0_sub, ← Real.norm_eq_abs]
      calc ‖M₀ (G k - gW) ⟨x, hx⟩‖ ≤ ‖M₀ (G k - gW)‖ := HolderSpace.norm_apply_le _ _
        _ ≤ ‖M₀‖ * ‖G k - gW‖ := M₀.le_opNorm _
        _ ≤ C_M * δ_k k := mul_le_mul hM₀_norm (hG_close k).le (norm_nonneg _) hCM_pos.le
        _ ≤ ε := herr
    have hdiff_grad : ‖fderiv ℝ (g k) x - Dg_cl x‖ ≤ ε := by
      refine (norm_fderiv_le_of_coord_le (B := C_M * δ_k k) (mul_nonneg hCM_pos.le (by positivity))
        (fun i ↦ ?_)).trans ?_
      · refine show |fderiv ℝ (g k) x (EuclideanSpace.single i 1) -
            Dg_cl x (EuclideanSpace.single i 1)| ≤ C_M * δ_k k from ?_
        have hproj : Dg_cl x (EuclideanSpace.single i 1) = Mgrad i gW ⟨x, hx⟩ := by
          simp only [Dg_cl, hx, ↓reduceDIte, FunLike.coe_sum, Finset.sum_apply,
            smul_apply, smul_eq_mul]
          have hsingle : ∀ j : Fin n,
              (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
                (EuclideanSpace.single i (1 : ℝ)) = if j = i then 1 else 0 := fun j ↦ by
            simp [EuclideanSpace.single]
          simp_rw [hsingle]
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
            (fun h ↦ False.elim (h (Finset.mem_univ i)))]
          simp
        rw [hproj, ← hMg_g k i x hx]
        have hsub : Mgrad i (G k) ⟨x, hx⟩ - Mgrad i gW ⟨x, hx⟩ =
            Mgrad i (G k - gW) ⟨x, hx⟩ := by simp [map_sub, HolderSpace.sub_apply]
        rw [hsub, ← Real.norm_eq_abs]
        exact (HolderSpace.norm_apply_le _ _).trans <| ((Mgrad i).le_opNorm _).trans
          (mul_le_mul (hMg_norm i) (hG_close k).le (norm_nonneg _) hCM_pos.le)
      · calc Real.sqrt (n : ℝ) * (C_M * δ_k k)
            ≤ Real.sqrt (n : ℝ) * (C_M * (1 / ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hδk hCM_pos.le) (Real.sqrt_nonneg _)
          _ = (Real.sqrt (n : ℝ) * C_M) / ((k : ℝ) + 1) := by ring
          _ ≤ (max C_M 1 * (Real.sqrt (n : ℝ) * C_M + C_M + 1)) / ((k : ℝ) + 1) := by
              rw [div_le_div_iff_of_pos_right (by positivity)]
              calc Real.sqrt (n : ℝ) * C_M = 1 * (Real.sqrt (n : ℝ) * C_M) := (one_mul _).symm
                _ ≤ max C_M 1 * (Real.sqrt (n : ℝ) * C_M + C_M + 1) :=
                    mul_le_mul (le_max_right _ _)
                      (by linarith [Real.sqrt_nonneg n, hCM_pos])
                      (mul_nonneg (Real.sqrt_nonneg n) hCM_pos.le) (by positivity)
          _ ≤ ε := by
              rw [div_le_iff₀ (by positivity)]
              have := (div_lt_iff₀ hε).mp hk_big
              linarith
    exact ⟨hdiff_val, hdiff_grad⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε + 1)
    refine ⟨N, fun k hk j hj ↦ ?_⟩
    have hGk_ae : (Wkp.value 2 (G k - G j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        g k - g j := by
      have hv : Wkp.value 2 (G k - G j) = Wkp.value 2 (G k) - Wkp.value 2 (G j) := by
        rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
      filter_upwards [hv ▸ Lp.coeFn_sub (Wkp.value 2 (G k)) (Wkp.value 2 (G j)),
        hG_ae k, hG_ae j] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; rfl
    have hcd_sub : ContDiffOn ℝ 2 (g k - g j) Ω :=
      ((hg_cd k).sub (hg_cd j)).of_le (by simp) |>.contDiffOn
    have hnorm_sub : ‖G k - G j‖ ≤ 2 / ((N : ℝ) + 1) := by
      have hδk : δ_k k ≤ 1 / ((N : ℝ) + 1) := by
        dsimp only [δ_k]
        calc (1 / ((k : ℝ) + 1)) * min (lam / (4 * C_M)) 1
            ≤ (1 / ((N : ℝ) + 1)) * 1 := mul_le_mul
                (one_div_le_one_div_of_le (by positivity)
                  (by exact_mod_cast Nat.add_le_add_right hk 1))
                (min_le_right _ _) (by positivity) (by positivity)
          _ = 1 / ((N : ℝ) + 1) := mul_one _
      have hδj : δ_k j ≤ 1 / ((N : ℝ) + 1) := by
        dsimp only [δ_k]
        calc (1 / ((j : ℝ) + 1)) * min (lam / (4 * C_M)) 1
            ≤ (1 / ((N : ℝ) + 1)) * 1 := mul_le_mul
                (one_div_le_one_div_of_le (by positivity)
                  (by exact_mod_cast Nat.add_le_add_right hj 1))
                (min_le_right _ _) (by positivity) (by positivity)
          _ = 1 / ((N : ℝ) + 1) := mul_one _
      calc ‖G k - G j‖ = ‖(G k - gW) - (G j - gW)‖ := congrArg norm (by abel)
        _ ≤ ‖G k - gW‖ + ‖G j - gW‖ := norm_sub_le _ _
        _ ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_le_add ((hG_close k).le.trans hδk)
            ((hG_close j).le.trans hδj)
        _ = 2 / ((N : ℝ) + 1) := by ring
    refine (Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 2 (G k - G j)
      hcd_sub hGk_ae 2 le_rfl).trans ?_
    refine hnorm_sub.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp (by linarith : 2 / ε < (N : ℝ) + 1)
    linarith

end PaperLib.Sobolev
