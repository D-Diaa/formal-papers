/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticPDE.BoundaryCalderonZygmund
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SobolevGlobal
public import TauCeti.Analysis.Holder.Normed

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey

/-!
# Morrey Embeddings and Gradient Representative Tools (under standard Lean axioms)

Standard Lean axioms Morrey embeddings for `W^{1,s}(Ω)` and `W^{2,s}(Ω)` (`s > n`) on bounded open
convex
domains, boundary trace vanishing on `frontier Ω`, and linear Morrey gradient representatives
(`exists_wkp_holderEmbeddingL_sb`, `wkp_holderEmbeddingL_eq_zero_frontier_sb`,
`exists_wkp2_gradMorrey_sb`).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti.PDE

private lemma finrank_split_eq_sb {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) = n := by
  rw [(euclideanSplitEquiv hn).toLinearEquiv.finrank_eq.symm, finrank_euclideanSpace_fin]

private lemma exists_w1p_morreyEmbeddingL_sb
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤) :
    ∃ (α : ℝ≥0) (T : W1p volume ⟨Ω, hΩo⟩ s →L[ℝ] HolderSpace α (closure Ω) ℝ),
      0 < α ∧
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        T u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  obtain ⟨p, rfl⟩ : ∃ p : ℝ≥0, (p : ℝ≥0∞) = s :=
    ⟨s.toNNReal, ENNReal.coe_toNNReal hs_top⟩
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
  have hp_gt :
      (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) < p := by
    rw [finrank_split_eq_sb hn]
    exact ENNReal.coe_lt_coe.mp (by simpa using hs)
  obtain ⟨M', hM'⟩ := W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith (Ω := Omega')
    (p := p) hp_gt hΩ'L hΩ'b
  have hcl_eq : closure Ω' = e '' closure Ω := (e.toHomeomorph.image_closure Ω).symm
  let ι : closure Ω → closure Ω' := fun x ↦ ⟨e x.1, hcl_eq ▸ mem_image_of_mem e x.2⟩
  have hι_lip : LipschitzWith 1 ι := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [ι, NNReal.coe_one, one_mul, Subtype.dist_eq] using (e.dist_map x.1 y.1).le
  let trCLM : W1p volume Omega (p : ℝ≥0∞) →L[ℝ] W1p volume Omega' (p : ℝ≥0∞) :=
    (wkpCompLIE (p := (p : ℝ≥0∞)) e hpre 1).symm.toLinearIsometry.toContinuousLinearMap
  let α : ℝ≥0 :=
    1 - (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) / p
  have hα_pos : 0 < α :=
    tsub_pos_of_lt ((div_lt_one (lt_of_le_of_lt zero_le hp_gt)).2 hp_gt)
  let T : W1p volume Omega (p : ℝ≥0∞) →L[ℝ] HolderSpace α (closure Ω) ℝ :=
    (HolderSpace.compLipschitzL ι hι_lip).comp (M'.comp trCLM)
  refine ⟨α, T, hα_pos, fun u ↦ ?_⟩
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

/-- Pointwise identification on `closure Ω` between an element of `HolderSpace γ (closure Ω) ℝ`
and a function continuous on `closure Ω` that agrees with it a.e. on the open set `Ω`. -/
theorem holderSpace_apply_eq_of_ae_eq_sb
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {γ : ℝ≥0} (h : HolderSpace γ (closure Ω) ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closure Ω))
    (hae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, h ⟨x, subset_closure hx⟩ = g x)
    (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ closure Ω) :
    h ⟨z, hz⟩ = g z :=
  congrFun (hΩo.ext_closure_of_ae_eq (μ := volume) h.continuous
    (continuousOn_iff_continuous_domRestrict.mp hg) hae) ⟨z, hz⟩

/-- **Standard Lean axioms compact Morrey embedding `W^{2,s}(Ω) →L[ℝ] C^{0,γ}(closure Ω)` on bounded
  open
convex domains (`s > n`, `0 ≤ γ < 1`).** -/
theorem exists_wkp_holderEmbeddingL_sb
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {γ : ℝ≥0} (hγ1 : γ < 1) :
    ∃ T : Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] HolderSpace γ (closure Ω) ℝ,
      IsCompactOperator T ∧
        ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
          T u ⟨x, subset_closure hx⟩ = Wkp.value 2 u x := by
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
  have h1γ : 0 < (1 : ℝ≥0) - γ := tsub_pos_of_lt hγ1
  set q : ℝ≥0 := max s.toNNReal ((n : ℝ≥0) / (1 - γ) + 1)
  have hsq : s ≤ (q : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hs_top]
    exact ENNReal.coe_le_coe.mpr (le_max_left _ _)
  have hq_gt_n :
      (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) < q := by
    rw [finrank_split_eq_sb hn]
    exact ENNReal.coe_lt_coe.mp (lt_of_lt_of_le hs hsq)
  have hq1 :
      s⁻¹ ≤ (q : ℝ≥0∞)⁻¹ +
        (1 : ℕ) * (Module.finrank ℝ
          (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0∞)⁻¹ := by
    rw [finrank_split_eq_sb hn, Nat.cast_one, one_mul]
    exact (ENNReal.inv_le_inv.mpr hs.le).trans le_add_self
  have hq2 : (q : ℝ≥0∞)⁻¹ ≤ s⁻¹ := ENNReal.inv_le_inv.mpr hsq
  have hγ_lt :
      γ < 1 - (Module.finrank ℝ
        (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) / q := by
    rw [finrank_split_eq_sb hn]
    have hq_big : (n : ℝ≥0) / (1 - γ) < q :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hq_pos : 0 < q := lt_of_le_of_lt zero_le hq_big
    have hdiv_lt : (n : ℝ≥0) / q < 1 - γ := by
      rw [div_lt_iff₀ hq_pos]
      have := (div_lt_iff₀ h1γ).mp hq_big
      rwa [mul_comm]
    have h1 : γ + (n : ℝ≥0) / q < 1 := by
      have := add_lt_add_left hdiv_lt γ
      rwa [add_comm, tsub_add_cancel_of_le hγ1.le] at this
    exact lt_tsub_iff_right.mpr h1
  obtain ⟨K', hK'_comp, hK'_ae⟩ :=
    Wkp.exists_isCompactOperator_morrey_of_isLipschitzDomainWith (Ω := Omega') (p := s) 1
      hq_gt_n hq1 hq2 hΩ'L hΩ'b hγ_lt
  have hcl_eq : closure Ω' = e '' closure Ω := (e.toHomeomorph.image_closure Ω).symm
  let ι : closure Ω → closure Ω' := fun x ↦ ⟨e x.1, hcl_eq ▸ mem_image_of_mem e x.2⟩
  have hι_lip : LipschitzWith 1 ι := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [ι, NNReal.coe_one, one_mul, Subtype.dist_eq] using (e.dist_map x.1 y.1).le
  let trCLM : Wkp volume Omega s 2 →L[ℝ] Wkp volume Omega' s 2 :=
    (wkpCompLIE e hpre 2).symm.toLinearIsometry.toContinuousLinearMap
  let T : Wkp volume Omega s 2 →L[ℝ] HolderSpace γ (closure Ω) ℝ :=
    (HolderSpace.compLipschitzL ι hι_lip).comp (K'.comp trCLM)
  refine ⟨T, ?_, fun u ↦ ?_⟩
  · exact (hK'_comp.comp_clm trCLM).clm_comp (HolderSpace.compLipschitzL ι hι_lip)
  have h1 := e.measurePreserving.quasiMeasurePreserving.ae (hK'_ae (trCLM u))
  have h2 := (measurePreserving_restrict_of_lie e hpre).quasiMeasurePreserving.ae_eq_comp
    (value_wkpCompLIE_symm_ae e hpre 2 u)
  filter_upwards [h1, (ae_restrict_iff' hΩo.measurableSet).mp h2] with x hx1 hx2 hxΩ
  simpa only [T, trCLM, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.coe_toContinuousLinearMap, HolderSpace.compLipschitzL_apply, ι,
    Function.comp_apply, e.symm_apply_apply] using (hx1 (mem_image_of_mem e hxΩ)).trans (hx2 hxΩ)

private lemma testFunction_frontier_vanish_sb {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω)
    (phi : 𝓓(⟨Ω, hΩo⟩, ℝ)) :
    ∃ φf : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn φf (closure Ω) ∧ φf z = 0 ∧
      ∀ s : ℝ≥0∞, [Fact (1 ≤ s)] →
        (W1p.value (W1p.ofTestFunctionₗ volume ⟨Ω, hΩo⟩ s phi) :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] φf := by
  refine ⟨fun x ↦ phi x, phi.continuous.continuousOn, ?_, fun s _ ↦
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⟨Ω, hΩo⟩) (p := s) phi⟩
  by_contra hne
  have hz_supp : z ∈ tsupport (phi : EuclideanSpace ℝ (Fin n) → ℝ) :=
    subset_tsupport _ (Function.mem_support.mpr hne)
  exact hz.2 (hΩo.interior_eq.symm ▸ phi.tsupport_subset hz_supp)

private lemma w1p_morrey_eq_zero_of_mem_w1p0_sb {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) {s : ℝ≥0∞} [Fact (1 ≤ s)] {α : ℝ≥0}
    (M : W1p volume ⟨Ω, hΩo⟩ s →L[ℝ] HolderSpace α (closure Ω) ℝ)
    (hM : ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      M u ⟨x, subset_closure hx⟩ = W1p.value u x)
    {v : W1p volume ⟨Ω, hΩo⟩ s} (hv : v ∈ w1p0Submodule volume ⟨Ω, hΩo⟩ s)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω) :
    M v ⟨z, frontier_subset_closure hz⟩ = 0 := by
  let L : W1p volume ⟨Ω, hΩo⟩ s →L[ℝ] ℝ :=
    (HolderSpace.evalCLM ⟨z, frontier_subset_closure hz⟩).comp M
  refine (HolderSpace.evalCLM_apply _ _).symm.trans
    (w1p0Submodule_subset_of_isClosed (s := {w | L w = 0})
      (isClosed_eq L.continuous continuous_const) (fun phi ↦ ?_) hv)
  obtain ⟨φf, hφ_cont, hphi_fr, hφ_ae⟩ := testFunction_frontier_vanish_sb hΩo hz phi
  refine (HolderSpace.evalCLM_apply _ _).trans ((holderSpace_apply_eq_of_ae_eq_sb hΩo _ hφ_cont
    ?_ z (frontier_subset_closure hz)).trans hphi_fr)
  filter_upwards [hM (W1p.ofTestFunctionₗ volume ⟨Ω, hΩo⟩ s phi),
    (ae_restrict_iff' hΩo.measurableSet).mp (hφ_ae s)] with x h1 h2 hx
  exact (h1 hx).trans (h2 hx)

/-- **Standard Lean axioms pointwise boundary vanishing for `HasZeroDirichletTrace` in `W^{2,s}(Ω)`
(`s > n`).** -/
theorem wkp_holderEmbeddingL_eq_zero_frontier_sb
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {γ : ℝ≥0} (T : Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] HolderSpace γ (closure Ω) ℝ)
    (hT : ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      T u ⟨x, subset_closure hx⟩ = Wkp.value 2 u x)
    {u : Wkp volume ⟨Ω, hΩo⟩ s 2} (hu0 : HasZeroDirichletTrace u) :
    ∀ z (hz : z ∈ frontier Ω), T u ⟨z, frontier_subset_closure hz⟩ = 0 := by
  intro z hz
  obtain ⟨α, M, -, hM⟩ := exists_w1p_morreyEmbeddingL_sb hn hΩo hΩb hΩc hs hs_top
  have hae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      (T u) ⟨x, subset_closure hx⟩ = (M (Wkp.firstOrder 1 u)) ⟨x, subset_closure hx⟩ := by
    filter_upwards [hT u, hM (Wkp.firstOrder 1 u)] with x hx1 hx2 hxΩ
    rw [hx1 hxΩ, hx2 hxΩ, Wkp.value_firstOrder 1 u]
  exact (congrFun (hΩo.ext_closure_of_ae_eq (μ := volume) (T u).continuous
    (M (Wkp.firstOrder 1 u)).continuous hae) ⟨z, frontier_subset_closure hz⟩).trans
    (w1p_morrey_eq_zero_of_mem_w1p0_sb hΩo M hM (hasZeroDirichletTrace_iff.mp hu0) hz)

private def coordW1p_pi_sb {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i 1)

private lemma coordW1p_pi_norm_le_sb {n : ℕ} (i : Fin n) :
    ‖coordW1p_pi_sb i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
  simpa [coordW1p_pi_sb, PiLp.norm_single] using
    abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) v

private def coordW1p_ri_sb {n : ℕ} (i : Fin n) :
    IteratedGradient (EuclideanSpace ℝ (Fin n)) 1 →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let dualSymm : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  let compPi : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ℝ (coordW1p_pi_sb i)
  dualSymm.comp compPi

private lemma coordW1p_ri_norm_le_sb {n : ℕ} (i : Fin n) :
    ‖coordW1p_ri_sb i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  rw [one_mul]
  change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    ((coordW1p_pi_sb i).comp A)‖ ≤ ‖A‖
  rw [LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (coordW1p_pi_norm_le_sb i) (norm_nonneg A))

private def coordW1p_valOp_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n) :
    Wkp volume Omega s 2 →L[ℝ]
      Lp ℝ s (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
  ((coordW1p_pi_sb i).compLpL s
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))).comp
    ((W1p.gradientL (mu := volume) (Omega := Omega) (p := s)).comp
      (Wkp.firstOrderL (mu := volume) (Omega := Omega) (p := s) 1))

private def coordW1p_gradOp_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n) :
    Wkp volume Omega s 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) s
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
  ((coordW1p_ri_sb i).compLpL s
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))).comp
    (Wkp.iteratedGradientL (mu := volume) (Omega := Omega) (p := s) 1)

private lemma coordW1p_weak_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n)
    (wW : Wkp volume Omega s 2) :
    HasWeakFDerivOn volume Omega
      (coordW1p_valOp_sb Omega s i wW : EuclideanSpace ℝ (Fin n) → ℝ)
      (fun x ↦ innerSL ℝ (coordW1p_gradOp_sb Omega s i wW x)) := by
  let pi := coordW1p_pi_sb i
  let ri := coordW1p_ri_sb i
  have hG₀_weak : HasWeakFDerivOn volume Omega
      (W1p.gradient (Wkp.firstOrder 1 wW) : EuclideanSpace ℝ (Fin n) → _)
      (Wkp.iteratedGradient 1 wW) := by
    rw [Wkp.gradient_firstOrder_one]
    exact Wkp.hasWeakFDerivOn_iteratedGradient 0 wW
  have hgrad_ae :
      (fun x ↦ innerSL ℝ (coordW1p_gradOp_sb Omega s i wW x)) =ᵐ[volume.restrict
          (Omega : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ pi.comp (Wkp.iteratedGradient 1 wW x) := by
    filter_upwards [ri.coeFn_compLpL (Wkp.iteratedGradient 1 wW)] with x hx
    have hgop : coordW1p_gradOp_sb Omega s i wW = ri.compLpL s
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))
        (Wkp.iteratedGradient 1 wW) := by
      dsimp only [coordW1p_gradOp_sb, ContinuousLinearMap.comp_apply]
      rw [Wkp.iteratedGradientL_apply]
    rw [hgop, hx]; ext v
    change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((coordW1p_pi_sb i).comp (Wkp.iteratedGradient 1 wW x)), v⟫_ℝ =
      coordW1p_pi_sb i (Wkp.iteratedGradient 1 wW x v)
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
  have hvop_ae :
      (coordW1p_valOp_sb Omega s i wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
          (Omega : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ pi (W1p.gradient (Wkp.firstOrder 1 wW) x) := by
    filter_upwards [pi.coeFn_compLpL (W1p.gradient (Wkp.firstOrder 1 wW))] with x hx
    have hvop : coordW1p_valOp_sb Omega s i wW = pi.compLpL s
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.gradient (Wkp.firstOrder 1 wW)) := by
      dsimp only [coordW1p_valOp_sb, ContinuousLinearMap.comp_apply]
      rw [W1p.gradientL_apply, Wkp.firstOrderL_apply]
    rw [hvop, hx]
  exact ((hG₀_weak.clm_comp pi).congr_ae hvop_ae.symm).congr_ae_deriv hgrad_ae.symm

private lemma coordW1p_norm_le_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n)
    (wW : Wkp volume Omega s 2) :
    ‖W1p.mk (coordW1p_valOp_sb Omega s i wW) (coordW1p_gradOp_sb Omega s i wW)
      (coordW1p_weak_sb Omega s i wW)‖ ≤ 2 * ‖wW‖ := by
  have hv_le : ‖coordW1p_valOp_sb Omega s i wW‖ ≤ ‖wW‖ := by
    have hg0 : ‖W1p.gradient (Wkp.firstOrder 1 wW)‖ ≤ ‖wW‖ := by
      rw [Wkp.gradient_firstOrder_one]
      exact (Wkp.norm_iteratedGradient_le 0 _).trans (Wkp.norm_lowerOrder_le 1 wW)
    have hcomp : ‖(coordW1p_pi_sb i).compLpL s (volume.restrict
        (Omega : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.gradient (Wkp.firstOrder 1 wW))‖ ≤
        ‖W1p.gradient (Wkp.firstOrder 1 wW)‖ :=
      (((coordW1p_pi_sb i).compLpL s _).le_opNorm _).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((coordW1p_pi_sb i).norm_compLpL_le.trans (coordW1p_pi_norm_le_sb i))
          (norm_nonneg (W1p.gradient (Wkp.firstOrder 1 wW))))
    dsimp only [coordW1p_valOp_sb, ContinuousLinearMap.comp_apply]
    rw [W1p.gradientL_apply, Wkp.firstOrderL_apply]
    exact hcomp.trans hg0
  have hg_le : ‖coordW1p_gradOp_sb Omega s i wW‖ ≤ ‖wW‖ := by
    have hcomp : ‖(coordW1p_ri_sb i).compLpL s (volume.restrict
        (Omega : Set (EuclideanSpace ℝ (Fin n))))
        (Wkp.iteratedGradient 1 wW)‖ ≤ ‖Wkp.iteratedGradient 1 wW‖ :=
      (((coordW1p_ri_sb i).compLpL s _).le_opNorm _).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((coordW1p_ri_sb i).norm_compLpL_le.trans (coordW1p_ri_norm_le_sb i))
          (norm_nonneg (Wkp.iteratedGradient 1 wW)))
    dsimp only [coordW1p_gradOp_sb, ContinuousLinearMap.comp_apply]
    rw [Wkp.iteratedGradientL_apply]
    exact hcomp.trans (Wkp.norm_iteratedGradient_le 1 wW)
  have hsum := W1p.norm_le_norm_value_add_norm_gradient
    (W1p.mk (coordW1p_valOp_sb Omega s i wW) (coordW1p_gradOp_sb Omega s i wW)
      (coordW1p_weak_sb Omega s i wW))
  rw [W1p.value_mk, W1p.gradient_mk] at hsum
  linarith

private def coordW1pCLM_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n) :
    Wkp volume Omega s 2 →L[ℝ] W1p volume Omega s :=
  LinearMap.mkContinuous
    { toFun := fun wW ↦ W1p.mk (coordW1p_valOp_sb Omega s i wW)
        (coordW1p_gradOp_sb Omega s i wW) (coordW1p_weak_sb Omega s i wW)
      map_add' := fun u v ↦ by
        apply W1p.ext
        · simp only [W1p.value_mk]
          rw [map_add, ← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply,
            W1p.value_mk, W1p.value_mk]
        · simp only [W1p.gradient_mk, W1p.gradient_add, map_add]
      map_smul' := fun c u ↦ by
        apply W1p.ext
        · simp only [W1p.value_mk, RingHom.id_apply]
          rw [map_smul, ← W1p.valueL_apply, map_smul, W1p.valueL_apply, W1p.value_mk]
        · simp only [W1p.gradient_mk, RingHom.id_apply]
          rw [map_smul, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply,
            W1p.gradient_mk] }
    2 (coordW1p_norm_le_sb Omega s i)

private lemma coordW1pCLM_opNorm_le_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n) :
    ‖coordW1pCLM_sb Omega s i‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ zero_le_two (coordW1p_norm_le_sb Omega s i)

private lemma coordW1pCLM_value_ae_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n)
    (wW : Wkp volume Omega s 2) :
    (W1p.value (coordW1pCLM_sb Omega s i wW) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) x i := by
  have hv : W1p.value (coordW1pCLM_sb Omega s i wW) = coordW1p_valOp_sb Omega s i wW :=
    W1p.value_mk _ _ _
  rw [hv, coordW1p_valOp_sb, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Wkp.firstOrderL_apply, W1p.gradientL_apply, Wkp.gradient_firstOrder_one]
  filter_upwards [(coordW1p_pi_sb i).coeFn_compLpL
    (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW))] with x hx
  rw [hx]; simp [coordW1p_pi_sb, EuclideanSpace.inner_single_left]

/-- Linear Morrey gradient representative on `closure Ω` for `W^{2,s}(Ω)` (`s > n`).
Assigns to `wW : W^{2,s}(Ω)` a continuous vector field `G_map wW` on `closure Ω` agreeing a.e.
with `Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW)` on `Ω` and depending linearly and boundedly
on `wW` in the uniform norm on `closure Ω`. -/
theorem exists_wkp2_gradMorrey_sb
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤) :
    ∃ (C_M : ℝ) (G_map : Wkp volume ⟨Ω, hΩo⟩ s 2 →
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 ≤ C_M ∧
      (∀ wW₁ wW₂, ∀ x ∈ closure Ω,
        G_map (wW₁ - wW₂) x = G_map wW₁ x - G_map wW₂ x) ∧
      ∀ wW : Wkp volume ⟨Ω, hΩo⟩ s 2,
        ContinuousOn (G_map wW) (closure Ω) ∧
        (∀ x ∈ closure Ω, ‖G_map wW x‖ ≤ C_M * ‖wW‖) ∧
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) : EuclideanSpace ℝ (Fin n) → _)
          =ᵐ[volume.restrict Ω] G_map wW := by
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  obtain ⟨αM, M₁, -, hM₁⟩ := exists_w1p_morreyEmbeddingL_sb hn hΩo hΩb hΩc hs hs_top
  let coordCLM : Fin n → Wkp volume Omega s 2 →L[ℝ] W1p volume Omega s :=
    coordW1pCLM_sb Omega s
  set C_grad : ℝ := 2 * ‖M₁‖
  set C_M : ℝ := Real.sqrt (n : ℝ) * C_grad
  let G_map : Wkp volume Omega s 2 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun wW x ↦ WithLp.toLp 2 fun i : Fin n ↦
      Function.extend Subtype.val
        (fun y : closure Ω ↦ M₁ (coordCLM i wW) y) (fun _ ↦ (0 : ℝ)) x
  have hG_eq : ∀ wW i (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closure Ω),
      G_map wW x i = M₁ (coordCLM i wW) ⟨x, hx⟩ := fun wW i x hx ↦ by
    change Function.extend Subtype.val
      (fun y : closure Ω ↦ M₁ (coordCLM i wW) y) (fun _ ↦ (0 : ℝ)) x = _
    exact Subtype.val_injective.extend_apply _ (fun _ ↦ (0 : ℝ)) ⟨x, hx⟩
  refine ⟨C_M, G_map, by positivity, fun wW₁ wW₂ x hx ↦ ?_, fun wW ↦ ?_⟩
  · ext i
    simp only [PiLp.sub_apply, hG_eq _ i x hx, map_sub, HolderSpace.sub_apply]
  · have hg_cont : ContinuousOn (G_map wW) (closure Ω) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      convert (M₁ (coordCLM i wW)).continuous using 1
      ext x; exact hG_eq wW i x.1 x.2
    have hg_bnd : ∀ x ∈ closure Ω, ‖G_map wW x‖ ≤ C_M * ‖wW‖ := fun x hx ↦ by
      have hsq : ‖G_map wW x‖ ^ 2 ≤ (n : ℝ) * (C_grad * ‖wW‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_le_sum (g := fun _ ↦ (C_grad * ‖wW‖) ^ 2) fun i _ ↦ ?_).trans_eq
          (by simp)
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        have h3 : ‖M₁‖ * ‖coordCLM i wW‖ ≤ C_grad * ‖wW‖ := by
          have hc_le : ‖coordCLM i wW‖ ≤ 2 * ‖wW‖ :=
            ((coordCLM i).le_opNorm wW).trans
              (mul_le_mul_of_nonneg_right (coordW1pCLM_opNorm_le_sb Omega s i) (norm_nonneg wW))
          calc ‖M₁‖ * ‖coordCLM i wW‖ ≤ ‖M₁‖ * (2 * ‖wW‖) :=
                mul_le_mul_of_nonneg_left hc_le (norm_nonneg M₁)
            _ = C_grad * ‖wW‖ := by dsimp only [C_grad]; ring
        simpa only [hG_eq wW i x hx] using
          ((M₁ (coordCLM i wW)).norm_apply_le ⟨x, hx⟩).trans
            ((M₁.le_opNorm (coordCLM i wW)).trans h3)
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, show C_M ^ 2 = (n : ℝ) * C_grad ^ 2 by
        dsimp only [C_M]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]]
      linarith
    have hg_ae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) : EuclideanSpace ℝ (Fin n) → _)
        =ᵐ[volume.restrict Ω] G_map wW := by
      have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin n,
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) x i = G_map wW x i := by
        rw [ae_all_iff]; intro i
        filter_upwards [(ae_restrict_iff' hΩo.measurableSet).mpr
            ((hM₁ (coordCLM i wW)).mono fun x hx hxΩ ↦
              (hG_eq wW i x (subset_closure hxΩ)).trans (hx hxΩ)),
          coordW1pCLM_value_ae_sb Omega s i wW] with x hx1 hx2
        exact hx2.symm.trans hx1.symm
      filter_upwards [hall] with x hx; ext i; exact hx i
    exact ⟨hg_cont, hg_bnd, hg_ae⟩

end TauCeti.PDE

end
