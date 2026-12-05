/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TruncatedStokes.BoundaryStripCutoff
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.BentNeumann
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.RotatedChart
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.DomainBridge
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Boundary-Chart Flattening Diffeomorphism and Weak Chain Rule

This module constructs the measure-preserving $C^{1,1}$ boundary-flattening diffeomorphism
`chartF` / `chartFinv` associated to a rotated boundary graph `(z, Q, ψ)`, together with its
weak-gradient pullback and pushforward rules via `TauCeti.HasWeakFDerivOn.comp_measurePreserving`
and `TauCeti.HasWeakFDerivOn.sup`.

## Main declarations

* `PaperLib.Analysis.PDE.chartF`, `PaperLib.Analysis.PDE.chartFinv`: boundary flattening
  diffeomorphism and inverse.
* `TauCeti.PDE.measurePreserving_chartF`, `TauCeti.PDE.measurePreserving_chartFinv`.
* `TauCeti.PDE.hasWeakGrad_pullback_chartF`, `TauCeti.PDE.hasWeakGrad_pushforward_chartFinv`.
* `TauCeti.PDE.chartF_memLp_pullback`, `TauCeti.PDE.chartF_integral_eq`,
  `TauCeti.PDE.orthogonal_dot_complex`, `TauCeti.PDE.smooth_lipschitz_bound`,
  `TauCeti.PDE.bentSlope_lipschitz`.
-/

public section

namespace TauCeti.PDE

open PaperLib.Analysis.PDE
open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal ContDiff

section ChartDiffeo

private noncomputable abbrev μ₃ : Measure Euclid3 := volume

private noncomputable abbrev μHs : Measure Euclid3 := volume.restrict halfSpace3

private noncomputable abbrev pQ (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private noncomputable abbrev e3 (k : Fin 3) : Euclid3 := EuclideanSpace.single k (1 : ℝ)

private noncomputable abbrev e2 (α : Fin 2) : Euc2 := EuclideanSpace.single α (1 : ℝ)

private noncomputable def tanCLM : Euclid3 →L[ℝ] Euc2 :=
  (WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap

private lemma tanCLM_apply (x : Euclid3) : tanCLM x = tangentialCoord x := rfl

private lemma fact_pQ_ge_one {q : ℝ} (hq : 1 ≤ q) : Fact (1 ≤ pQ q) :=
  ⟨by simpa [pQ] using ENNReal.ofReal_le_ofReal hq⟩

private lemma memLp_piLp_apply {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {q : ℝ}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f (pQ q) μ) (i : ι) :
    MemLp (fun x ↦ f x i) (pQ q) μ :=
  (EuclideanSpace.proj (𝕜 := ℂ) i : EuclideanSpace ℂ ι →L[ℂ] ℂ).comp_memLp' hf

private lemma memLp_piLp_iff {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {q : ℝ}
    {f : Euclid3 → EuclideanSpace ℂ ι} :
    MemLp f (pQ q) μ ↔ ∀ i : ι, MemLp (fun x ↦ f x i) (pQ q) μ := by
  classical
  refine ⟨fun hf i ↦ memLp_piLp_apply hf i, fun hf ↦ ?_⟩
  have h1 : MemLp (fun x ↦ ∑ i : ι, (f x i) • EuclideanSpace.single i (1 : ℂ)) (pQ q) μ :=
    memLp_finsetSum Finset.univ fun i _ ↦
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
        (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ ι))).comp_memLp' (hf i)
  refine MemLp.ae_eq (Eventually.of_forall fun x ↦ ?_) h1
  ext i; simp [Pi.single_apply]

private lemma lpNorm_piLp_apply_le {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {q : ℝ}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f (pQ q) μ) (i : ι) :
    lpNorm (fun x ↦ f x i) (pQ q) μ ≤ lpNorm f (pQ q) μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top <|
    eLpNorm_mono_ae (memLp_piLp_apply hf i).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i)

private lemma lpNorm_piLp_le_sum {ι : Type*} [Fintype ι] {μ : Measure Euclid3}
    {q : ℝ} (hq : 1 ≤ q) {f : Euclid3 → EuclideanSpace ℂ ι}
    (hf : ∀ i, MemLp (fun x ↦ f x i) (pQ q) μ) :
    lpNorm f (pQ q) μ ≤ ∑ i : ι, lpNorm (fun x ↦ f x i) (pQ q) μ := by
  classical
  have heq : f = ∑ i : ι, fun x ↦ (f x i) • EuclideanSpace.single i (1 : ℂ) := by
    ext x i; simp [Pi.single_apply]
  have hterm (i : ι) :
      eLpNorm (fun x ↦ (f x i) • EuclideanSpace.single i (1 : ℂ)) (pQ q) μ =
        eLpNorm (fun x ↦ f x i) (pQ q) μ :=
    eLpNorm_congr_norm_ae
      ((hf i).aestronglyMeasurable.smul_const _) (hf i).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [norm_smul])
  have hle : eLpNorm f (pQ q) μ ≤ ∑ i : ι, eLpNorm (fun x ↦ f x i) (pQ q) μ := by
    conv_lhs => rw [heq]
    exact (eLpNorm_sum_le (s := Finset.univ) (p := pQ q) (fact_pQ_ge_one hq).out).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ hterm i)
  have hfin : ∑ i : ι, eLpNorm (fun x ↦ f x i) (pQ q) μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (hf i).eLpNorm_ne_top
  exact (ENNReal.toReal_mono hfin hle).trans_eq
    (ENNReal.toReal_sum fun i _ ↦ (hf i).eLpNorm_ne_top)

private lemma lpNorm_add_le {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3} {q : ℝ}
    (hq : 1 ≤ q) {f g : Euclid3 → E} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ q) μ) :
    lpNorm (f + g) (pQ q) μ ≤ lpNorm f (pQ q) μ + lpNorm g (pQ q) μ := by
  have hle := eLpNorm_add_le (f := f) (g := g) (μ := μ) (fact_pQ_ge_one hq).out
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    hle).trans_eq (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private lemma lpNorm_sub_le {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3} {q : ℝ}
    (hq : 1 ≤ q) {f g : Euclid3 → E} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ q) μ) :
    lpNorm (f - g) (pQ q) μ ≤ lpNorm f (pQ q) μ + lpNorm g (pQ q) μ := by
  have hle := eLpNorm_sub_le (f := f) (g := g) (μ := μ) (fact_pQ_ge_one hq).out
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    hle).trans_eq (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private lemma lpNorm_sum_le {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {q : ℝ} (hq : 1 ≤ q)
    {f : ι → Euclid3 → ℂ} (hf : ∀ i, MemLp (f i) (pQ q) μ) :
    lpNorm (fun x ↦ ∑ i : ι, f i x) (pQ q) μ ≤ ∑ i : ι, lpNorm (f i) (pQ q) μ := by
  have hle : eLpNorm (fun x ↦ ∑ i : ι, f i x) (pQ q) μ ≤ ∑ i : ι, eLpNorm (f i) (pQ q) μ := by
    have heq : (fun x ↦ ∑ i : ι, f i x) = ∑ i : ι, f i := by ext x; simp
    rw [heq]
    exact eLpNorm_sum_le (s := Finset.univ) (p := pQ q) (fact_pQ_ge_one hq).out
  have hfin : ∑ i : ι, eLpNorm (f i) (pQ q) μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (hf i).eLpNorm_ne_top
  exact (ENNReal.toReal_mono hfin hle).trans_eq (ENNReal.toReal_sum fun i _ ↦ (hf i).eLpNorm_ne_top)

private lemma lpNorm_mul_real_le {μ : Measure Euclid3} {q C : ℝ} (hC : 0 ≤ C)
    {a : Euclid3 → ℝ} (ha_m : AEStronglyMeasurable a μ) (ha_bd : ∀ᵐ x ∂μ, |a x| ≤ C)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ) :
    MemLp (fun x ↦ (a x : ℂ) * f x) (pQ q) μ ∧
      lpNorm (fun x ↦ (a x : ℂ) * f x) (pQ q) μ ≤ C * lpNorm f (pQ q) μ := by
  have hsm : AEStronglyMeasurable (fun x ↦ (a x : ℂ) * f x) μ :=
    (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable ha_m).mul hf.aestronglyMeasurable
  have hbd : ∀ᵐ x ∂μ, ‖(a x : ℂ) * f x‖ ≤ ‖C • f x‖ := ha_bd.mono fun x hx ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hle : eLpNorm (fun x ↦ (a x : ℂ) * f x) (pQ q) μ ≤
      ENNReal.ofReal C * eLpNorm f (pQ q) μ := by
    refine (eLpNorm_mono_ae hsm hbd).trans
      ((eLpNorm_const_smul_le (c := C) (f := f) (p := pQ q) (μ := μ)).trans_eq ?_)
    simp [Real.eNorm_eq_ofReal hC]
  refine ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top), ?_⟩
  rw [lpNorm, lpNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hle

private lemma lpNorm_congr_ae {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3} {q : ℝ}
    {f g : Euclid3 → E} (h : f =ᵐ[μ] g) : lpNorm f (pQ q) μ = lpNorm g (pQ q) μ :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

private lemma abs_lineDeriv_le_of_lipschitzWith {a : Euclid3 → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a) (x : Euclid3) (k : Fin 3) : |lineDeriv ℝ a x (e3 k)| ≤ (K : ℝ) := by
  let g : ℝ → ℝ := fun t ↦ a (x + t • e3 k)
  change |deriv g 0| ≤ (K : ℝ)
  by_cases hd : DifferentiableAt ℝ g 0
  · have hg : LipschitzWith K g := LipschitzWith.of_dist_le_mul fun t s ↦ by
      calc dist (g t) (g s) ≤ K * dist (x + t • e3 k) (x + s • e3 k) := ha.dist_le_mul _ _
        _ = K * dist t s := by
            rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
              PiLp.norm_single, norm_one, mul_one, ← Real.dist_eq]
    have hlim := (hd.hasDerivAt.tendsto_slope_zero_right).norm
    have hbd : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t⁻¹ • (g (0 + t) - g 0)‖ ≤ (K : ℝ) :=
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, zero_add,
          Real.norm_eq_abs, ← Real.dist_eq, inv_mul_le_iff₀ ht, mul_comm]
        simpa only [Real.dist_eq, sub_zero, abs_of_pos ht] using hg.dist_le_mul t 0
    simpa only [Real.norm_eq_abs] using le_of_tendsto hlim hbd
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact K.coe_nonneg

theorem memLp_lineDeriv_mul {U : Set Euclid3} (hU : IsOpen U) {q : ℝ} {a : Euclid3 → ℝ}
    {K : ℝ≥0} (ha : LipschitzWith K a) {u : Euclid3 → ℂ}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict U)) (k : Fin 3) :
    MemLp (fun x ↦ ((lineDeriv ℝ a x (EuclideanSpace.single k (1 : ℝ)) : ℝ) : ℂ) * u x)
        (ENNReal.ofReal q) (volume.restrict U) ∧
      lpNorm (fun x ↦ ((lineDeriv ℝ a x (EuclideanSpace.single k (1 : ℝ)) : ℝ) : ℂ) * u x)
        (ENNReal.ofReal q) (volume.restrict U) ≤
        (K : ℝ) * lpNorm u (ENNReal.ofReal q) (volume.restrict U) :=
  lpNorm_mul_real_le K.coe_nonneg
    ((ha.lipschitzOnWith (s := U)).memLp_lineDeriv hU (μ := volume) (e3 k)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ abs_lineDeriv_le_of_lipschitzWith ha x k) hu

theorem hasSecondOrderWeakDeriv_of_grad_hess {U : Set Euclid3} {u : Euclid3 → ℂ}
    {Du : Euclid3 → Vec3C} {D2u : Euclid3 → Mat3C}
    (h1 : HasWeakGradScalarOn U u Du) (h2 : HasWeakSpatialGradVec U Du D2u) (k l : Fin 3) :
    HasComplexMultiIndexWeakDeriv U (unitMultiIndex k + unitMultiIndex l)
      u (fun x ↦ D2u x (k, l)) := by
  have hpart {fr gr hr : Euclid3 → ℝ}
      (hf : HasMultiIndexWeakDeriv U (unitMultiIndex k) fr gr)
      (hg : HasMultiIndexWeakDeriv U (unitMultiIndex l) gr hr) :
      HasMultiIndexWeakDeriv U (unitMultiIndex k + unitMultiIndex l) fr hr :=
    ⟨hf.1, hg.2.1, fun φ hφ ↦ by
      have habs : multiIndexAbs (unitMultiIndex k + unitMultiIndex l) = 2 := by
        rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex, multiIndexAbs_unitMultiIndex]
      have hpa : multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) φ =
          partialDerivReal k (partialDerivReal l φ) := by
        rw [multiIndexPartialDeriv_add _ _ hφ.2.1,
          multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex]
      have ha := hf.2.2 (partialDerivReal l φ) (hφ.partialDerivReal l)
      have hb := hg.2.2 φ hφ
      rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex] at ha hb
      rw [habs, hpa]
      simp only [pow_one, neg_mul, one_mul, even_two, Even.neg_pow, one_pow] at ha hb ⊢
      linarith⟩
  exact ⟨hpart (h1 k).1 (h2 k l).1, hpart (h1 k).2 (h2 k l).2⟩

private lemma integrable_smul_of_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Euclid3} {g : Euclid3 → E} (hg : LocallyIntegrableOn g U volume)
    {φ : Euclid3 → ℝ} (hφ_c : Continuous φ) (hφ_cs : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ U) :
    Integrable (fun x ↦ φ x • g x) volume := by
  have hgK : IntegrableOn g (tsupport φ) volume :=
    LocallyIntegrableOn.integrableOn_compact_subset hg hφ_sub hφ_cs
  obtain ⟨B, hB⟩ := hφ_cs.exists_bound_of_continuous hφ_c
  have hK : IntegrableOn (fun x ↦ φ x • g x) (tsupport φ) volume :=
    (hgK.norm.const_mul B).mono'
      (hφ_c.aestronglyMeasurable.restrict.smul hgK.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp hK
  intro x hx
  exact subset_tsupport φ fun h0 ↦ hx (by simp [h0])

theorem weakDeriv_ae_eq {U : Set Euclid3} (hU : IsOpen U) {u g1 g2 : Euclid3 → ℂ}
    {k : Fin 3} (h1 : HasComplexMultiIndexWeakDeriv U (unitMultiIndex k) u g1)
    (h2 : HasComplexMultiIndexWeakDeriv U (unitMultiIndex k) u g2) :
    g1 =ᵐ[volume.restrict U] g2 := by
  have hpart {fr gr1 gr2 : Euclid3 → ℝ}
      (ha : HasMultiIndexWeakDeriv U (unitMultiIndex k) fr gr1)
      (hb : HasMultiIndexWeakDeriv U (unitMultiIndex k) fr gr2) :
      (fun x ↦ gr1 x - gr2 x) =ᵐ[volume.restrict U] 0 :=
    (ae_restrict_iff' hU.measurableSet).mpr
      (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (ha.2.1.sub hb.2.1)
        fun φ hφ_cd hφ_cs hφ_sub ↦ by
          have hφ : IsSmoothCompactSupportedOn U φ := ⟨hφ_cs, hφ_cd, hφ_sub⟩
          have heq1 := ha.2.2 φ hφ; have heq2 := hb.2.2 φ hφ
          rw [multiIndexAbs_unitMultiIndex] at heq1 heq2
          simp only [pow_one, neg_mul, one_mul] at heq1 heq2
          have hi1 : IntegrableOn (fun x ↦ gr1 x * φ x) U volume :=
            (integrable_smul_of_loc ha.2.1 hφ_cd.continuous hφ_cs hφ_sub).integrableOn.congr_fun
              (fun x _ ↦ by simp [smul_eq_mul, mul_comm]) hU.measurableSet
          have hi2 : IntegrableOn (fun x ↦ gr2 x * φ x) U volume :=
            (integrable_smul_of_loc hb.2.1 hφ_cd.continuous hφ_cs hφ_sub).integrableOn.congr_fun
              (fun x _ ↦ by simp [smul_eq_mul, mul_comm]) hU.measurableSet
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ_sub hm)]]
          have hsp : (fun x ↦ φ x • (gr1 x - gr2 x)) = fun x ↦ gr1 x * φ x - gr2 x * φ x := by
            ext x; simp [smul_eq_mul]; ring
          rw [hsp, integral_sub hi1 hi2]; linarith)
  filter_upwards [hpart h1.1 h2.1, hpart h1.2 h2.2] with x hre him
  exact Complex.ext (sub_eq_zero.mp hre) (sub_eq_zero.mp him)

private noncomputable def vec3CtoCLM (v : Vec3C) : Euclid3 →L[ℝ] ℂ :=
  ∑ k : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) k : Euclid3 →L[ℝ] ℝ).smulRight (v k)

private lemma vec3CtoCLM_apply (v : Vec3C) (w : Euclid3) :
    vec3CtoCLM v w = ∑ k : Fin 3, (w k : ℂ) * v k := by
  simp [vec3CtoCLM, Complex.real_smul]

private lemma vec3CtoCLM_e3 (v : Vec3C) (k : Fin 3) : vec3CtoCLM v (e3 k) = v k := by
  rw [vec3CtoCLM_apply, Finset.sum_eq_single k]
  · simp [e3]
  · intro j _ hjk; simp [e3, hjk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma hasWeakFDerivOn_of_hasWeakGradScalarOn {U : Set Euclid3} (hU : IsOpen U)
    {u : Euclid3 → ℂ} {Du : Euclid3 → Vec3C} (h : HasWeakGradScalarOn U u Du) :
    HasWeakFDerivOn (volume : Measure Euclid3) ⟨U, hU⟩ u (fun x ↦ vec3CtoCLM (Du x)) := by
  have hre_im_loc {f : Euclid3 → ℂ}
      (hre : LocallyIntegrableOn (fun x ↦ (f x).re) U volume)
      (him : LocallyIntegrableOn (fun x ↦ (f x).im) U volume) :
      LocallyIntegrableOn f U volume := by
    have h1 : LocallyIntegrableOn (fun x ↦ Complex.ofRealCLM ((f x).re) +
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) Complex.I) ((f x).im))
        U volume :=
      (Complex.ofRealCLM.locallyIntegrableOn_comp hre).add
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          Complex.I).locallyIntegrableOn_comp him)
    refine LocallyIntegrableOn.congr ?_ h1
    exact Eventually.of_forall fun x ↦ by
      simp only [Complex.ofRealCLM_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, Complex.real_smul]
      exact Complex.re_add_im (f x)
  have hu_loc : LocallyIntegrableOn u U volume := hre_im_loc (h 0).1.1 (h 0).2.1
  have hdir (k : Fin 3) :
      HasWeakLineDerivOn (volume : Measure Euclid3) ⟨U, hU⟩ u
        (fun x ↦ vec3CtoCLM (Du x) (e3 k)) (e3 k) := by
    have hDk_loc : LocallyIntegrableOn (fun x ↦ Du x k) U volume :=
      hre_im_loc (h k).1.2.1 (h k).2.2.1
    have hloc' : LocallyIntegrableOn (fun x ↦ vec3CtoCLM (Du x) (e3 k)) U volume :=
      LocallyIntegrableOn.congr
        (Eventually.of_forall fun x ↦ (vec3CtoCLM_e3 (Du x) k).symm) hDk_loc
    rw [TauCeti.hasWeakLineDerivOn_iff hu_loc hloc']
    intro φ hφ_cd hφ_cs hφ_sub
    have hφ : IsSmoothCompactSupportedOn U φ := ⟨hφ_cs, hφ_cd, hφ_sub⟩
    have hld (x : Euclid3) : lineDeriv ℝ φ x (e3 k) = partialDerivReal k φ x :=
      ((hφ_cd.differentiable (by simp)).differentiableAt (x := x)).lineDeriv_eq_fderiv
    have hset {f : Euclid3 → ℂ} {χ : Euclid3 → ℝ} (hχ_sub : tsupport χ ⊆ U) :
        (∫ x, χ x • f x) = ∫ x in U, f x * (χ x : ℂ) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (f := χ) fun hm ↦ hx (hχ_sub hm)]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [Complex.real_smul, mul_comm]
    have h1 := (h k).setIntegral_mul_eq hφ
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex] at h1
    simp only [pow_one, neg_mul, one_mul] at h1
    have hL : ∫ x, lineDeriv ℝ φ x (e3 k) • u x = ∫ x in U, u x * (partialDerivReal k φ x : ℂ) := by
      simp_rw [hld]; exact hset (hφ.partialDerivReal k).2.2
    have hR : ∫ x, φ x • vec3CtoCLM (Du x) (e3 k) = ∫ x in U, Du x k * (φ x : ℂ) := by
      simp_rw [vec3CtoCLM_e3]; exact hset hφ_sub
    rw [hL, hR, h1]
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.hasWeakFDerivOn_of_forall hu_loc fun k ↦ by
    simpa [EuclideanSpace.basisFun_apply] using hdir k

theorem hasWeakGradScalarOn_of_hasWeakFDerivOn {U : Set Euclid3} (hU : IsOpen U)
    {u : Euclid3 → ℂ} {D : Euclid3 → Euclid3 →L[ℝ] ℂ}
    (h : HasWeakFDerivOn (volume : Measure Euclid3) ⟨U, hU⟩ u D) :
    HasWeakGradScalarOn U u (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
      D x (EuclideanSpace.single k (1 : ℝ))) := fun k ↦ by
  have hwl := h.hasWeakLineDerivOn (e3 k)
  have hpart (part : ℂ →L[ℝ] ℝ) :
      HasMultiIndexWeakDeriv U (unitMultiIndex k)
        (fun x ↦ part (u x)) (fun x ↦ part (D x (e3 k))) := by
    refine ⟨part.locallyIntegrableOn_comp hwl.locallyIntegrableOn,
      part.locallyIntegrableOn_comp hwl.locallyIntegrableOn_deriv, fun φ hφ ↦ ?_⟩
    have hld (x : Euclid3) : lineDeriv ℝ φ x (e3 k) = partialDerivReal k φ x :=
      ((hφ.2.1.differentiable (by simp)).differentiableAt (x := x)).lineDeriv_eq_fderiv
    let φt : TestFunction ⟨U, hU⟩ ℝ ⊤ := ⟨φ, hφ.2.1, hφ.1, hφ.2.2⟩
    have heq := hwl.integral_lineDeriv_smul_eq_neg_integral_smul φt
    have hi1 : Integrable (fun x ↦ lineDeriv ℝ φ x (e3 k) • u x) volume := by
      have h1 := integrable_smul_of_loc hwl.locallyIntegrableOn
        (hφ.partialDerivReal k).2.1.continuous (hφ.partialDerivReal k).1
        (hφ.partialDerivReal k).2.2
      exact h1.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [hld])
    have hi2 : Integrable (fun x ↦ φ x • D x (e3 k)) volume :=
      integrable_smul_of_loc hwl.locallyIntegrableOn_deriv hφ.2.1.continuous hφ.1 hφ.2.2
    have hp := (part.integral_comp_comm hi1).trans ((congrArg part heq).trans
      ((map_neg part _).trans (congrArg Neg.neg (part.integral_comp_comm hi2).symm)))
    have hset {f : Euclid3 → ℂ} {χ : Euclid3 → ℝ} (hχ_sub : tsupport χ ⊆ U) :
        (∫ x, part (χ x • f x)) = ∫ x in U, part (f x) * χ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (f := χ) fun hm ↦ hx (hχ_sub hm)]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [part.map_smul, smul_eq_mul, mul_comm]
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex]
    simp only [pow_one, neg_mul, one_mul]
    have hL := hset (f := u) (χ := partialDerivReal k φ) (hφ.partialDerivReal k).2.2
    have hR := hset (f := fun x ↦ D x (e3 k)) (χ := φ) hφ.2.2
    simp_rw [hld] at hp
    simpa only [Function.comp_def, hL, hR] using hp
  exact ⟨hpart Complex.reCLM, hpart Complex.imCLM⟩

/-! ### Section 2: Boundary Chart Diffeomorphism & Weak Chain Rule -/

theorem tangentialCoord_add_smul_e3_two (u : Euclid3) (c : ℝ) :
    tangentialCoord (u + c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = tangentialCoord u := by
  ext α
  have hlt : (α : ℕ) < 2 := α.isLt
  simp [tangentialCoord_apply, Fin.ext_iff, show (α : ℕ) ≠ 2 by omega]

theorem tangentialCoord_sub_smul_e3_two (u : Euclid3) (c : ℝ) :
    tangentialCoord (u - c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = tangentialCoord u := by
  simpa [sub_eq_add_neg, neg_smul] using tangentialCoord_add_smul_e3_two u (-c)

theorem chartFinv_chartF (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (u : Euclid3) :
    chartFinv z Q ψ (chartF z Q ψ u) = u := by
  change Q.symm (z + Q (u + ψ (tangentialCoord u) • e3 2) - z) -
    ψ (tangentialCoord (Q.symm (z + Q (u + ψ (tangentialCoord u) • e3 2) - z))) • e3 2 = u
  simp only [add_sub_cancel_left, Q.symm_apply_apply, tangentialCoord_add_smul_e3_two,
    add_sub_cancel_right]

theorem chartF_chartFinv (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (x : Euclid3) :
    chartF z Q ψ (chartFinv z Q ψ x) = x := by
  change z + Q ((Q.symm (x - z) - ψ (tangentialCoord (Q.symm (x - z))) • e3 2) +
    ψ (tangentialCoord (Q.symm (x - z) - ψ (tangentialCoord (Q.symm (x - z))) • e3 2)) • e3 2) = x
  simp only [tangentialCoord_sub_smul_e3_two, sub_add_cancel, Q.apply_symm_apply, add_sub_cancel]

theorem chartF_continuous (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) : Continuous (chartF z Q ψ) :=
  continuous_const.add (Q.continuous.comp
    (continuous_id.add ((hψ_cd.continuous.comp tanCLM.continuous).smul continuous_const)))

theorem chartFinv_continuous (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) : Continuous (chartFinv z Q ψ) :=
  (continuous_id.sub ((hψ_cd.continuous.comp tanCLM.continuous).smul continuous_const)).comp
    (Q.symm.continuous.comp (continuous_id.sub continuous_const))

theorem measurePreserving_chartF (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) :
    MeasurePreserving (chartF z Q ψ) volume volume := by
  let Φ : Euclid3 → Euclid3 := fun u ↦ u + ψ (tangentialCoord u) • e3 2
  have hΦ_m : Measurable Φ :=
    (continuous_id.add ((hψ_cd.continuous.comp tanCLM.continuous).smul continuous_const)).measurable
  have hΦ_mp : MeasurePreserving Φ μ₃ μ₃ := by
    let e : ℝ × Euc2 → Euclid3 := fun p ↦ tsEuc3ToProd.symm (WithLp.toLp 2 p)
    have he_mp : MeasurePreserving e (volume.prod volume) μ₃ :=
      measurePreserving_euclid3ToProd_symm.comp (WithLp.volume_preserving_toLp ℝ Euc2)
    let sh : ℝ × Euc2 → ℝ × Euc2 := fun p ↦ (p.1 + ψ p.2, p.2)
    have hsh_m : Measurable sh :=
      ((continuous_fst.add (hψ_cd.continuous.comp continuous_snd)).prodMk continuous_snd).measurable
    have hshe_mp : MeasurePreserving sh (volume.prod volume) (volume.prod volume) :=
      ⟨hsh_m, Measure.ext fun s hs ↦ by
        rw [Measure.map_apply hsh_m hs, Measure.prod_apply_symm (hsh_m hs),
          Measure.prod_apply_symm hs]
        refine lintegral_congr fun y' ↦ ?_
        have hsy : MeasurableSet ((fun x : ℝ ↦ (x, y')) ⁻¹' s) :=
          hs.preimage (continuous_id.prodMk (continuous_const (y := y'))).measurable
        simpa [sh, Set.preimage] using
          (measurePreserving_add_right (volume : Measure ℝ) (ψ y')).measure_preimage
            hsy.nullMeasurableSet⟩
    have hcomp : Φ ∘ e = e ∘ sh := by
      funext ⟨u₂, u'⟩; ext k
      have ht (r : ℝ) : tangentialCoord (e (r, u')) = u' :=
        tangentialCoord_euclideanSplitJoin (n := 3) u' r
      have hv (r : ℝ) : (e (r, u')) 2 = r := by
        have h := verticalCoord_euclideanSplitJoin (n := 3) (by omega) u' r
        rwa [verticalCoord_apply_of_pos (by omega : 0 < 3)] at h
      fin_cases k
      · simpa [Φ, sh, e3, tangentialCoord_apply] using
          congrFun (congrArg WithLp.ofLp ((ht u₂).trans (ht (u₂ + ψ u')).symm)) 0
      · simpa [Φ, sh, e3, tangentialCoord_apply] using
          congrFun (congrArg WithLp.ofLp ((ht u₂).trans (ht (u₂ + ψ u')).symm)) 1
      · simp [Φ, sh, e3, ht u₂, hv u₂, hv (u₂ + ψ u')]
    refine ⟨hΦ_m, ?_⟩
    rw [← he_mp.map_eq, Measure.map_map hΦ_m he_mp.measurable, hcomp,
      ← Measure.map_map he_mp.measurable hshe_mp.measurable, hshe_mp.map_eq, he_mp.map_eq]
  exact ((measurePreserving_add_left μ₃ z).comp Q.measurePreserving).comp hΦ_mp

theorem measurePreserving_chartFinv (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) :
    MeasurePreserving (chartFinv z Q ψ) volume volume := by
  have hF_mp := measurePreserving_chartF z Q hψ_cd
  have hFinv_m := (chartFinv_continuous z Q hψ_cd).measurable
  refine ⟨hFinv_m, ?_⟩
  conv_lhs => rw [← hF_mp.map_eq]
  rw [Measure.map_map hFinv_m hF_mp.measurable,
    show chartFinv z Q ψ ∘ chartF z Q ψ = id from funext (chartFinv_chartF z Q ψ), Measure.map_id]

theorem hasFDerivAt_chartF (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (u : Euclid3) :
    HasFDerivAt (chartF z Q ψ)
      (Q.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ Euclid3 +
        ((fderiv ℝ ψ (tangentialCoord u)).comp
          ((WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap)).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))) u := by
  have hΦ_fd : HasFDerivAt (fun w : Euclid3 ↦ w + ψ (tangentialCoord w) • e3 2)
      (ContinuousLinearMap.id ℝ Euclid3 +
        ((fderiv ℝ ψ (tangentialCoord u)).comp tanCLM).smulRight (e3 2)) u :=
    (hasFDerivAt_id u).add ((((hψ_cd.differentiable one_ne_zero
      (tangentialCoord u)).hasFDerivAt).comp u tanCLM.hasFDerivAt).smul_const (e3 2))
  exact (Q.toContinuousLinearMap.hasFDerivAt.comp u hΦ_fd).const_add z

theorem hasFDerivAt_chartFinv (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (x : Euclid3) :
    HasFDerivAt (chartFinv z Q ψ)
      ((ContinuousLinearMap.id ℝ Euclid3 -
        ((fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp
          ((WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap)).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).comp
          Q.symm.toContinuousLinearMap) x := by
  have hΨ_fd (y : Euclid3) : HasFDerivAt (fun w : Euclid3 ↦ w - ψ (tangentialCoord w) • e3 2)
      (ContinuousLinearMap.id ℝ Euclid3 -
        ((fderiv ℝ ψ (tangentialCoord y)).comp tanCLM).smulRight (e3 2)) y :=
    (hasFDerivAt_id y).sub ((((hψ_cd.differentiable one_ne_zero
      (tangentialCoord y)).hasFDerivAt).comp y tanCLM.hasFDerivAt).smul_const (e3 2))
  have hlin : HasFDerivAt (fun x' ↦ Q.symm (x' - z)) Q.symm.toContinuousLinearMap x := by
    simpa [Function.comp_def] using
      (Q.symm.toContinuousLinearMap.hasFDerivAt (x := x - z)).comp x
        ((hasFDerivAt_id x).sub_const z)
  exact (hΨ_fd (Q.symm (x - z))).comp x hlin

theorem lipschitz_chartF (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1) :
    LipschitzWith 2 (chartF z Q ψ) :=
  lipschitzWith_of_nnNorm_fderiv_le (fun u ↦ (hasFDerivAt_chartF z Q hψ_cd u).differentiableAt)
    fun u ↦ by
      refine NNReal.coe_le_coe.mp ?_
      rw [coe_nnNorm, (hasFDerivAt_chartF z Q hψ_cd u).fderiv]
      change ‖Q.toContinuousLinearMap.comp _‖ ≤ 2
      have hQ : ‖Q.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
      have hS : ‖((fderiv ℝ ψ (tangentialCoord u)).comp tanCLM).smulRight (e3 2)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
            norm_smul, Real.norm_eq_abs, show ‖e3 2‖ = 1 by simp [e3], mul_one, tanCLM_apply]
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hDψ_bd _) (norm_tangentialCoord_le v) (norm_nonneg _) zero_le_one)
      have hA : ‖ContinuousLinearMap.id ℝ Euclid3 +
          ((fderiv ℝ ψ (tangentialCoord u)).comp tanCLM).smulRight (e3 2)‖ ≤ 2 := by
        linarith [norm_add_le (ContinuousLinearMap.id ℝ Euclid3)
          (((fderiv ℝ ψ (tangentialCoord u)).comp tanCLM).smulRight (e3 2)),
          ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Euclid3)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hQ hA (norm_nonneg _) zero_le_one).trans (by norm_num))

theorem lipschitz_chartFinv (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1) :
    LipschitzWith 2 (chartFinv z Q ψ) :=
  lipschitzWith_of_nnNorm_fderiv_le (fun x ↦ (hasFDerivAt_chartFinv z Q hψ_cd x).differentiableAt)
    fun x ↦ by
      refine NNReal.coe_le_coe.mp ?_
      rw [coe_nnNorm, (hasFDerivAt_chartFinv z Q hψ_cd x).fderiv]
      change ‖ContinuousLinearMap.comp _ Q.symm.toContinuousLinearMap‖ ≤ 2
      have hQ : ‖Q.symm.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
      have hS : ‖((fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp tanCLM).smulRight
          (e3 2)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
            norm_smul, Real.norm_eq_abs, show ‖e3 2‖ = 1 by simp [e3], mul_one, tanCLM_apply]
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hDψ_bd _) (norm_tangentialCoord_le v) (norm_nonneg _) zero_le_one)
      have hA : ‖ContinuousLinearMap.id ℝ Euclid3 -
          ((fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp tanCLM).smulRight (e3 2)‖ ≤ 2 := by
        linarith [norm_sub_le (ContinuousLinearMap.id ℝ Euclid3)
          (((fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp tanCLM).smulRight (e3 2)),
          ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Euclid3)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hA hQ (norm_nonneg _) (by norm_num)).trans (by norm_num))

theorem chartF_mem_iff_halfSpace3 {D : Set Euclid3} {z : Euclid3}
    {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {u : Euclid3} (hball : chartF z Q ψ u ∈ ball z ρ) :
    chartF z Q ψ u ∈ D ↔ u ∈ halfSpace3 := by
  let y : Euclid3 := u + ψ (tangentialCoord u) • e3 2
  have hy_norm : ‖y‖ < ρ := by
    have h1 : dist (z + Q y) z < ρ := mem_ball.mp hball
    rw [dist_eq_norm, add_sub_cancel_left, Q.norm_map] at h1
    exact h1
  have hm := hmatch y hy_norm
  have htan : tangentialCoord y = tangentialCoord u := tangentialCoord_add_smul_e3_two u _
  have hver : verticalCoord y = u 2 + ψ (tangentialCoord u) := by
    rw [verticalCoord_apply_of_pos (by omega : 0 < 3)]
    simp [y, e3]
  change z + Q y ∈ D ↔ u ∈ halfSpace3
  rw [hm, htan, hver, mem_halfSpace3_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem fderiv_chartF_e3 (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (u : Euclid3) (k : Fin 3) :
    fderiv ℝ (chartF z Q ψ) u (EuclideanSpace.single k (1 : ℝ)) =
      Q (EuclideanSpace.single k (1 : ℝ) + (match k with
        | 0 => bentSlope ψ 0 u
        | 1 => bentSlope ψ 1 u
        | 2 => 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  rw [(hasFDerivAt_chartF z Q hψ_cd u).fderiv]
  change Q (e3 k + (fderiv ℝ ψ (tangentialCoord u) (tangentialCoord (e3 k))) • e3 2) = _
  congr 3
  fin_cases k
  · dsimp only
    have ht : tangentialCoord (e3 0) = e2 0 := by
      ext α; fin_cases α <;> simp [tangentialCoord_apply, e3, e2]
    change fderiv ℝ ψ (tangentialCoord u) (tangentialCoord (e3 0)) = bentSlope ψ 0 u
    rw [ht]; rfl
  · dsimp only
    have ht : tangentialCoord (e3 1) = e2 1 := by
      ext α; fin_cases α <;> simp [tangentialCoord_apply, e3, e2]
    change fderiv ℝ ψ (tangentialCoord u) (tangentialCoord (e3 1)) = bentSlope ψ 1 u
    rw [ht]; rfl
  · dsimp only
    have ht : tangentialCoord (e3 2) = 0 := by
      ext α; fin_cases α <;> simp [tangentialCoord_apply, e3]
    change fderiv ℝ ψ (tangentialCoord u) (tangentialCoord (e3 2)) = 0
    rw [ht, map_zero]

theorem fderiv_chartFinv_e3 (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (x : Euclid3) (k : Fin 3) :
    fderiv ℝ (chartFinv z Q ψ) x (EuclideanSpace.single k (1 : ℝ)) =
      Q.symm (EuclideanSpace.single k (1 : ℝ)) -
        ((Q.symm (EuclideanSpace.single k (1 : ℝ))) 0 * bentSlope ψ 0 (chartFinv z Q ψ x) +
          (Q.symm (EuclideanSpace.single k (1 : ℝ))) 1 * bentSlope ψ 1 (chartFinv z Q ψ x)) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  rw [(hasFDerivAt_chartFinv z Q hψ_cd x).fderiv]
  change Q.symm (e3 k) -
      (fderiv ℝ ψ (tangentialCoord (Q.symm (x - z))) (tangentialCoord (Q.symm (e3 k)))) • e3 2 = _
  congr 2
  have htan_eq : tangentialCoord (Q.symm (x - z)) = tangentialCoord (chartFinv z Q ψ x) :=
    (tangentialCoord_sub_smul_e3_two _ _).symm
  have hdec (w : Euclid3) : tangentialCoord w = w 0 • e2 0 + w 1 • e2 1 := by
    ext α; fin_cases α <;> simp [tangentialCoord_apply, e2]
  rw [htan_eq, hdec (Q.symm (e3 k)), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

theorem hasWeakGrad_pullback_chartF {D : Set Euclid3} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_cl : IsClosed K) (hK_sub : K ⊆ ball z ρ)
    {h : Euclid3 → ℂ} {Dh : Euclid3 → Vec3C}
    (hwk : HasWeakGradScalarOn D h Dh)
    (hh0 : ∀ x, x ∉ K → h x = 0) (hDh0 : ∀ x, x ∉ K → Dh x = 0) :
    HasWeakGradScalarOn halfSpace3 (fun u ↦ h (chartF z Q ψ u))
      (fun u ↦ WithLp.toLp 2 fun k : Fin 3 ↦
        ∑ j : Fin 3, (((fderiv ℝ (chartF z Q ψ) u) (EuclideanSpace.single k (1 : ℝ))) j : ℂ) *
          Dh (chartF z Q ψ u) j) := by
  let F := chartF z Q ψ
  let U1 : Opens Euclid3 := ⟨halfSpace3 ∩ F ⁻¹' ball z ρ,
    isOpen_halfSpace3.inter (isOpen_ball.preimage (chartF_continuous z Q hψ_cd))⟩
  let U2 : Opens Euclid3 := ⟨halfSpace3 ∩ F ⁻¹' Kᶜ,
    isOpen_halfSpace3.inter (hK_cl.isOpen_compl.preimage (chartF_continuous z Q hψ_cd))⟩
  have hU_sup : U1 ⊔ U2 = ⟨halfSpace3, isOpen_halfSpace3⟩ := by
    apply Opens.ext; ext u
    simp only [Opens.coe_sup, Opens.coe_mk, Set.mem_union, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_compl_iff, U1, U2]
    refine ⟨fun hu ↦ hu.elim And.left And.left, fun hu ↦ ?_⟩
    by_cases hK : F u ∈ K
    · exact Or.inl ⟨hu, hK_sub hK⟩
    · exact Or.inr ⟨hu, hK⟩
  have hmaps : MapsTo F (U1 : Set Euclid3) D :=
    fun u hu ↦ (chartF_mem_iff_halfSpace3 hmatch hu.2).mpr hu.1
  have hfd1 := (hasWeakFDerivOn_of_hasWeakGradScalarOn hD hwk).comp_measurePreserving
    (measurePreserving_chartF z Q hψ_cd)
    (lipschitz_chartF z Q hψ_cd hDψ_bd).locallyLipschitz.locallyLipschitzOn hmaps
  have hfd2 : HasWeakFDerivOn (volume : Measure Euclid3) U2 (h ∘ F)
      (fun u ↦ (vec3CtoCLM (Dh (F u))).comp (fderiv ℝ F u)) := by
    have h0 : HasWeakFDerivOn (volume : Measure Euclid3) U2 (0 : Euclid3 → ℂ) 0 :=
      hasWeakFDerivOn_zero
    refine (h0.congr_ae ?_).congr_ae_deriv ?_
    · exact (ae_restrict_iff' U2.2.measurableSet).mpr (Eventually.of_forall fun u hu ↦ by
        simp [Function.comp_apply, hh0 _ hu.2])
    · exact (ae_restrict_iff' U2.2.measurableSet).mpr (Eventually.of_forall fun u hu ↦ by
        ext v; simp [vec3CtoCLM_apply, hDh0 _ hu.2])
  have hfd_all : HasWeakFDerivOn (volume : Measure Euclid3) ⟨halfSpace3, isOpen_halfSpace3⟩
      (h ∘ F) (fun u ↦ (vec3CtoCLM (Dh (F u))).comp (fderiv ℝ F u)) := by
    rw [← hU_sup]; exact hfd1.sup hfd2
  have hgrad := hasWeakGradScalarOn_of_hasWeakFDerivOn isOpen_halfSpace3 hfd_all
  intro k
  have hval (u : Euclid3) :
      ((vec3CtoCLM (Dh (F u))).comp (fderiv ℝ F u)) (EuclideanSpace.single k (1 : ℝ)) =
      ∑ j : Fin 3, (((fderiv ℝ (chartF z Q ψ) u) (EuclideanSpace.single k (1 : ℝ))) j : ℂ) *
        Dh (chartF z Q ψ u) j := by
    simp [vec3CtoCLM_apply, F]
  refine ⟨⟨(hgrad k).1.1,
      LocallyIntegrableOn.congr (Eventually.of_forall fun u ↦ congrArg Complex.re (hval u))
        (hgrad k).1.2.1,
      fun φ hφ ↦ ((hgrad k).1.2.2 φ hφ).trans (congrArg _ (integral_congr_ae
        (Eventually.of_forall fun u ↦ by dsimp only; rw [hval u])))⟩,
    ⟨(hgrad k).2.1,
      LocallyIntegrableOn.congr (Eventually.of_forall fun u ↦ congrArg Complex.im (hval u))
        (hgrad k).2.2.1,
      fun φ hφ ↦ ((hgrad k).2.2.2 φ hφ).trans (congrArg _ (integral_congr_ae
        (Eventually.of_forall fun u ↦ by dsimp only; rw [hval u])))⟩⟩

theorem hasWeakGrad_pushforward_chartFinv {D : Set Euclid3} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_cl : IsClosed K) (hK_sub : K ⊆ ball z ρ)
    {u : Euclid3 → ℂ} {Du : Euclid3 → Vec3C}
    (hwk : HasWeakGradScalarOn halfSpace3 u Du)
    (hu0 : ∀ x ∈ D, x ∉ K → u (chartFinv z Q ψ x) = 0) :
    HasWeakGradScalarOn D (fun x ↦ u (chartFinv z Q ψ x))
      (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
        K.indicator (fun y ↦ ∑ j : Fin 3,
          (((fderiv ℝ (chartFinv z Q ψ) y) (EuclideanSpace.single k (1 : ℝ))) j : ℂ) *
            Du (chartFinv z Q ψ y) j) x) := by
  let Finv := chartFinv z Q ψ
  let V1 : Opens Euclid3 := ⟨D ∩ ball z ρ, hD.inter isOpen_ball⟩
  let V2 : Opens Euclid3 := ⟨D ∩ Kᶜ, hD.inter hK_cl.isOpen_compl⟩
  have hV_sup : V1 ⊔ V2 = ⟨D, hD⟩ := by
    apply Opens.ext; ext x
    simp only [Opens.coe_sup, Opens.coe_mk, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, V1, V2]
    refine ⟨fun hx ↦ hx.elim And.left And.left, fun hx ↦ ?_⟩
    by_cases hK : x ∈ K
    · exact Or.inl ⟨hx, hK_sub hK⟩
    · exact Or.inr ⟨hx, hK⟩
  have hmaps : MapsTo Finv (V1 : Set Euclid3) halfSpace3 := fun x hx ↦ by
    have hball : chartF z Q ψ (Finv x) ∈ ball z ρ := by rw [chartF_chartFinv]; exact hx.2
    have hm := (chartF_mem_iff_halfSpace3 hmatch hball).mp
    rw [chartF_chartFinv] at hm; exact hm hx.1
  have hfd1 := (hasWeakFDerivOn_of_hasWeakGradScalarOn isOpen_halfSpace3 hwk).comp_measurePreserving
    (measurePreserving_chartFinv z Q hψ_cd)
    (lipschitz_chartFinv z Q hψ_cd hDψ_bd).locallyLipschitz.locallyLipschitzOn hmaps
  have hfd2 : HasWeakFDerivOn (volume : Measure Euclid3) V2 (u ∘ Finv) 0 :=
    hasWeakFDerivOn_zero.congr_ae <|
      (ae_restrict_iff' V2.2.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
        exact (hu0 x hx.1 hx.2).symm)
  let D_cand : Euclid3 → Euclid3 →L[ℝ] ℂ :=
    K.indicator fun x ↦ (vec3CtoCLM (Du (Finv x))).comp (fderiv ℝ Finv x)
  have hae_V12 : (fun x ↦ (vec3CtoCLM (Du (Finv x))).comp (fderiv ℝ Finv x)) =ᵐ[
      volume.restrict ((V1 ⊓ V2 : Opens Euclid3) : Set Euclid3)] 0 := by
    have h1 := (hfd1.mono (inf_le_left : V1 ⊓ V2 ≤ V1))
    have h2 := (hfd2.mono (inf_le_right : V1 ⊓ V2 ≤ V2))
    have hgrad1 := hasWeakGradScalarOn_of_hasWeakFDerivOn (V1 ⊓ V2).2 h1
    have hgrad2 := hasWeakGradScalarOn_of_hasWeakFDerivOn (V1 ⊓ V2).2 h2
    have hcomp (k : Fin 3) := weakDeriv_ae_eq (V1 ⊓ V2).2 (hgrad1 k) (hgrad2 k)
    filter_upwards [hcomp 0, hcomp 1, hcomp 2] with x h0 h1' h2'
    ext v
    have hv_eq : v = v 0 • e3 0 + v 1 • e3 1 + v 2 • e3 2 := by
      ext j; fin_cases j <;> simp [e3]
    rw [hv_eq]
    simp only [map_add, map_smul, ContinuousLinearMap.comp_apply, Pi.zero_apply,
      zero_apply, smul_zero, add_zero]
    have hz0 : (vec3CtoCLM (Du (Finv x))) ((fderiv ℝ Finv x) (e3 0)) = 0 := h0
    have hz1 : (vec3CtoCLM (Du (Finv x))) ((fderiv ℝ Finv x) (e3 1)) = 0 := h1'
    have hz2 : (vec3CtoCLM (Du (Finv x))) ((fderiv ℝ Finv x) (e3 2)) = 0 := h2'
    rw [hz0, hz1, hz2]; simp
  have hfd1' : HasWeakFDerivOn (volume : Measure Euclid3) V1 (u ∘ Finv) D_cand := by
    refine hfd1.congr_ae_deriv ?_
    refine (ae_restrict_iff' V1.isOpen.measurableSet).mpr ?_
    have h12 := (ae_restrict_iff' (V1 ⊓ V2).isOpen.measurableSet).mp hae_V12
    filter_upwards [h12] with x h12x hx1
    by_cases hK : x ∈ K
    · simp [D_cand, hK, Finv]
    · have hx12 : x ∈ ((V1 ⊓ V2 : Opens Euclid3) : Set Euclid3) := ⟨hx1, ⟨hx1.1, hK⟩⟩
      simpa [D_cand, hK, Finv] using h12x hx12
  have hfd2' : HasWeakFDerivOn (volume : Measure Euclid3) V2 (u ∘ Finv) D_cand := by
    refine hfd2.congr_ae_deriv ?_
    exact (ae_restrict_iff' V2.2.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
      have hnotK : x ∉ K := hx.2
      simp [D_cand, hnotK])
  have hfd_all : HasWeakFDerivOn (volume : Measure Euclid3) ⟨D, hD⟩ (u ∘ Finv) D_cand := by
    rw [← hV_sup]; exact hfd1'.sup hfd2'
  have hgrad := hasWeakGradScalarOn_of_hasWeakFDerivOn hD hfd_all
  have hval (k : Fin 3) (x : Euclid3) :
      D_cand x (EuclideanSpace.single k (1 : ℝ)) = K.indicator (fun y ↦ ∑ j : Fin 3,
        (((fderiv ℝ (chartFinv z Q ψ) y) (EuclideanSpace.single k (1 : ℝ))) j : ℂ) *
          Du (chartFinv z Q ψ y) j) x := by
    by_cases hK : x ∈ K <;> simp [D_cand, hK, vec3CtoCLM_apply, Finv]
  intro k
  refine ⟨⟨(hgrad k).1.1,
      LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ congrArg Complex.re (hval k x))
        (hgrad k).1.2.1,
      fun φ hφ ↦ ((hgrad k).1.2.2 φ hφ).trans (congrArg _ (integral_congr_ae
        (Eventually.of_forall fun x ↦ by dsimp only; rw [hval k x])))⟩,
    ⟨(hgrad k).2.1,
      LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ congrArg Complex.im (hval k x))
        (hgrad k).2.2.1,
      fun φ hφ ↦ ((hgrad k).2.2.2 φ hφ).trans (congrArg _ (integral_congr_ae
        (Eventually.of_forall fun x ↦ by dsimp only; rw [hval k x])))⟩⟩

theorem bentSlope_lipschitz {ψ : Euc2 → ℝ} {M_lip : ℝ} (hM : 0 < M_lip)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖) (α : Fin 2) :
    LipschitzWith ⟨M_lip, hM.le⟩ (bentSlope ψ α) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    change |(fderiv ℝ ψ (tangentialCoord u) - fderiv ℝ ψ (tangentialCoord v)) (e2 α)| ≤
      M_lip * dist u v
    rw [← Real.norm_eq_abs, dist_eq_norm]
    have htan_sub : ‖tangentialCoord u - tangentialCoord v‖ ≤ ‖u - v‖ := by
      rw [← tanCLM_apply, ← tanCLM_apply, ← map_sub, tanCLM_apply]
      exact norm_tangentialCoord_le (u - v)
    calc ‖(fderiv ℝ ψ (tangentialCoord u) - fderiv ℝ ψ (tangentialCoord v)) (e2 α)‖
        ≤ ‖fderiv ℝ ψ (tangentialCoord u) - fderiv ℝ ψ (tangentialCoord v)‖ * ‖e2 α‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ ψ (tangentialCoord u) - fderiv ℝ ψ (tangentialCoord v)‖ := by simp [e2]
      _ ≤ M_lip * ‖tangentialCoord u - tangentialCoord v‖ := hDψ_lip _ _
      _ ≤ M_lip * ‖u - v‖ := mul_le_mul_of_nonneg_left htan_sub hM.le

theorem smooth_lipschitz_bound {h : Euclid3 → ℝ} (hh : IsSmoothCompactSupportedOn Set.univ h) :
    ∃ B : ℝ, 0 < B ∧ (∀ x, |h x| ≤ B) ∧ (∀ k : Fin 3, ∀ x, |partialDerivReal k h x| ≤ B) ∧
      ∃ K : ℝ≥0, LipschitzWith K h := by
  obtain ⟨B0, hB0⟩ := hh.1.exists_bound_of_continuous hh.2.1.continuous
  choose B1 hB1 using fun k : Fin 3 ↦
    (hh.partialDerivReal k).1.exists_bound_of_continuous (hh.partialDerivReal k).2.1.continuous
  let B : ℝ := max 1 (max B0 (∑ k : Fin 3, max (B1 k) 0))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h0 (x : Euclid3) : |h x| ≤ B :=
    (Real.norm_eq_abs (h x) ▸ hB0 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h1 (k : Fin 3) (x : Euclid3) : |partialDerivReal k h x| ≤ B :=
    (Real.norm_eq_abs _ ▸ hB1 k x).trans <|
      (le_max_left (B1 k) 0).trans <|
        (Finset.single_le_sum (f := fun j : Fin 3 ↦ max (B1 j) 0)
          (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ k)).trans <|
            (le_max_right _ _).trans (le_max_right _ _)
  have h3B : 0 ≤ 3 * B := by linarith
  have hlip : LipschitzWith ⟨3 * B, h3B⟩ h :=
    lipschitzWith_of_nnNorm_fderiv_le (hh.2.1.differentiable (by simp)) fun x ↦ by
      refine NNReal.coe_le_coe.mp ?_
      rw [coe_nnNorm]
      exact ContinuousLinearMap.opNorm_le_bound _ h3B fun v ↦ by
        have hv : v = ∑ j : Fin 3, v j • e3 j := by ext j; simp [e3, Pi.single_apply]
        have heval : fderiv ℝ h x v = ∑ j : Fin 3, v j * partialDerivReal j h x := by
          conv_lhs => rw [hv, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [map_smul, partialDerivReal_apply]
        rw [heval, Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hj (j : Fin 3) : |v j * partialDerivReal j h x| ≤ B * ‖v‖ := by
          rw [abs_mul]
          have hvj : |v j| ≤ ‖v‖ := by
            rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v j
          calc |v j| * |partialDerivReal j h x| ≤ ‖v‖ * B :=
                mul_le_mul hvj (h1 j x) (abs_nonneg _) (norm_nonneg _)
            _ = B * ‖v‖ := mul_comm _ _
        refine (Finset.sum_le_sum fun j _ ↦ hj j).trans_eq ?_
        change (∑ _j : Fin 3, B * ‖v‖) = (3 * B) * ‖v‖
        simp; ring
  exact ⟨B, hB_pos, h0, h1, ⟨3 * B, h3B⟩, hlip⟩

theorem chartF_memLp_pullback {D : Set Euclid3} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {q : ℝ} {f : Euclid3 → ℂ}
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict D)) (hf0 : ∀ x, x ∉ K → f x = 0) :
    MemLp (fun u ↦ f (chartF z Q ψ u)) (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
      lpNorm (fun u ↦ f (chartF z Q ψ u)) (ENNReal.ofReal q) (volume.restrict halfSpace3) =
        lpNorm f (ENNReal.ofReal q) (volume.restrict D) := by
  let F := chartF z Q ψ
  have hF_mp := measurePreserving_chartF z Q hψ_cd
  have hD_ind : MemLp (D.indicator f) (pQ q) μ₃ :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).mpr hf
  have hcomp : MemLp ((D.indicator f) ∘ F) (pQ q) μ₃ := hD_ind.comp_measurePreserving hF_mp
  have hagree_hs : (fun u ↦ f (F u)) =ᵐ[μHs] (D.indicator f) ∘ F :=
    (ae_restrict_iff' isOpen_halfSpace3.measurableSet).mpr (Eventually.of_forall fun u hu ↦ by
      dsimp only [Function.comp_apply]
      by_cases hK : F u ∈ K
      · have hFD : F u ∈ D := (chartF_mem_iff_halfSpace3 hmatch (hK_sub hK)).mpr hu
        simp [hFD]
      · by_cases hFD : F u ∈ D <;> simp [hFD, hf0 _ hK])
  have hzero_out : ∀ u, u ∉ halfSpace3 → ((D.indicator f) ∘ F) u = 0 := fun u hu ↦ by
    dsimp only [Function.comp_apply]
    by_cases hK : F u ∈ K
    · have hnotD : F u ∉ D := fun hFD ↦ hu ((chartF_mem_iff_halfSpace3 hmatch (hK_sub hK)).mp hFD)
      simp [hnotD]
    · by_cases hFD : F u ∈ D <;> simp [hFD, hf0 _ hK]
  have hind_eq : halfSpace3.indicator ((D.indicator f) ∘ F) = (D.indicator f) ∘ F := by
    ext u
    by_cases hu : u ∈ halfSpace3
    · simp [hu]
    · rw [Set.indicator_of_notMem hu]; exact (hzero_out u hu).symm
  have hcomp_hs : MemLp ((D.indicator f) ∘ F) (pQ q) μHs :=
    hcomp.mono_measure Measure.restrict_le_self
  refine ⟨MemLp.ae_eq hagree_hs.symm hcomp_hs, ?_⟩
  rw [lpNorm_congr_ae hagree_hs, lpNorm, lpNorm,
    ← eLpNorm_indicator_eq_eLpNorm_restrict isOpen_halfSpace3.measurableSet.nullMeasurableSet,
    hind_eq, eLpNorm_comp_measurePreserving hD_ind.aestronglyMeasurable hF_mp,
    eLpNorm_indicator_eq_eLpNorm_restrict hD.measurableSet.nullMeasurableSet]

theorem chartF_integral_eq {D : Set Euclid3} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {f : Euclid3 → ℂ}
    (hf0 : ∀ x, x ∉ K → f x = 0) :
    ∫ u in halfSpace3, f (chartF z Q ψ u) = ∫ x in D, f x := by
  let F := chartF z Q ψ
  have hF_mp := measurePreserving_chartF z Q hψ_cd
  let hF_homeo : Euclid3 ≃ₜ Euclid3 :=
    ⟨⟨chartF z Q ψ, chartFinv z Q ψ, chartFinv_chartF z Q ψ, chartF_chartFinv z Q ψ⟩,
      chartF_continuous z Q hψ_cd, chartFinv_continuous z Q hψ_cd⟩
  have hme : MeasurableEmbedding (chartF z Q ψ) := hF_homeo.measurableEmbedding
  have hL : ∫ u in halfSpace3, f (F u) = ∫ u : Euclid3, D.indicator f (F u) := by
    rw [← integral_indicator isOpen_halfSpace3.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hK : F u ∈ K
    · have hiff := chartF_mem_iff_halfSpace3 hmatch (hK_sub hK)
      by_cases hu : u ∈ halfSpace3
      · have hFD : F u ∈ D := hiff.mpr hu
        simp [hu, hFD]
      · have hnotD : F u ∉ D := fun h ↦ hu (hiff.mp h)
        simp [hu, hnotD]
    · by_cases hu : u ∈ halfSpace3 <;> by_cases hFD : F u ∈ D <;> simp [hu, hFD, hf0 _ hK]
  rw [hL, hF_mp.integral_comp hme (D.indicator f), integral_indicator hD.measurableSet]

theorem orthogonal_dot_complex (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (a b : Fin 3 → ℂ) :
    ∑ j : Fin 3, a j * b j =
      ∑ m : Fin 3, (∑ j : Fin 3, (Q (EuclideanSpace.single m (1 : ℝ)) j : ℂ) * a j) *
        (∑ j : Fin 3, (Q (EuclideanSpace.single m (1 : ℝ)) j : ℂ) * b j) := by
  have horth (i j : Fin 3) :
      ∑ m : Fin 3, (Q (e3 m) i : ℝ) * Q (e3 m) j = if i = j then 1 else 0 := by
    have hq (m : Fin 3) (k : Fin 3) : Q (e3 m) k = (Q.symm (e3 k)) m := by
      have h1 := Q.inner_map_eq_flip (e3 m) (e3 k)
      have hL : inner ℝ (Q (e3 m)) (e3 k) = Q (e3 m) k := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single k]
        · simp [e3]
        · intro r _ hr; simp [e3, hr]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      have hR : inner ℝ (e3 m) (Q.symm (e3 k)) = (Q.symm (e3 k)) m := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single m]
        · simp [e3]
        · intro r _ hr; simp [e3, hr]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      linarith
    simp_rw [hq]
    have hinner := Q.symm.inner_map_map (e3 i) (e3 j)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct] at hinner
    have hR : ∑ m : Fin 3, star (e3 j m) * e3 i m = if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [e3, hij]
      · intro r _ hr; simp [e3, hr]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simpa [mul_comm] using hinner.trans hR
  have h1 : ∑ m : Fin 3, (∑ i : Fin 3, (Q (e3 m) i : ℂ) * a i) *
      (∑ j : Fin 3, (Q (e3 m) j : ℂ) * b j) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (((∑ m : Fin 3, Q (e3 m) i * Q (e3 m) j : ℝ) : ℂ) * (a i * b j)) := by
    simp only [Fin.sum_univ_three]; push_cast; ring
  rw [h1]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
  rw [Finset.sum_eq_single i]
  · simp [horth i i]
  · intro j _ hji; simp [horth i j, Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim


end ChartDiffeo

end TauCeti.PDE
