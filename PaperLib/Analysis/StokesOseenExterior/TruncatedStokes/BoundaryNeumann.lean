/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.ChartPullback
import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.NeumannCharts
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Boundary-Chart Localization for the Truncated-Domain Neumann Resolvent

This module transfers $W^{2,q}$ Hessian regularity between an open domain $D \subseteq \mathbb{R}^3$
and the upper half-space $\mathbb{R}^3_+$ via measure-preserving $C^{1,1}$ boundary-flattening
diffeomorphisms, and pushes forward bent half-space Neumann resolvent estimates back to the
truncated exterior domain $\Omega_R = \mathrm{truncatedDomain}\,\Omega\,R$.

## Main declarations

* `PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.boundary_chart_pullback_hess`:
  $W^{2,q}$ Hessian pullback from a $C^{1,1}$ boundary chart on $D$ to $\mathbb{R}^3_+$ under
  an arbitrary global slope bound $\|D\psi\| \le L$.
* `PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.boundary_chart_pushforward_hess`:
  quantitative $W^{2,q}$ Hessian pushforward from $\mathbb{R}^3_+$ back to $D$ with explicit
  structural constant $27(1 + L)(3(1 + L) + M_{\mathrm{lip}})$.
* `PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.boundary_neumann_localize_h2`:
  $H^1 \to H^2$ boundary localization with resolvent estimate for $q = 2$ and
  $\lambda \ge \lambda_0$.
* `PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.boundary_neumann_localize_compat`:
  $W^{2,p} \cap W^{1,r} \to W^{2,r}$ boundary regularity upgrade for $1 < p, r < \infty$ and
  $\lambda \ge \lambda_0$.
* `PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.boundary_neumann_localize_apriori`:
  $W^{2,q}$ boundary a priori estimate for $1 < q < \infty$ and $\lambda \ge \lambda_0$.

## References

* Y. Shibata and S. Shimizu, *On a resolvent estimate for the Stokes system with Neumann boundary
  condition*, Differential Integral Equations 16 (2003), 385--426.
* Y. Shibata and S. Shimizu, *On the $L_p$-$L_q$ maximal regularity of the Neumann problem for
  the Stokes equations in a bounded domain*, J. Reine Angew. Math. 615 (2008), 157--209.
* R. Farwig and H. Sohr, *Generalized resolvent estimates for the Stokes system in bounded and
  unbounded domains*, J. Math. Soc. Japan 46 (1994), 607--643.
* H. Sohr, *The Navier-Stokes Equations: An Elementary Functional Analytic Approach*,
  Birkhäuser, Basel, 2001.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, Berlin, 2001.
-/

public section

namespace PaperLib.Analysis.StokesOseenExterior.TruncatedStokes

open TauCeti TauCeti.PDE
open PaperLib.Analysis.PDE
open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal ContDiff

section BoundaryNeumann

private noncomputable abbrev μ₃ : Measure Euclid3 := volume

private noncomputable abbrev μHs : Measure Euclid3 := volume.restrict halfSpace3

private noncomputable abbrev pQ (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private noncomputable abbrev e3 (k : Fin 3) : Euclid3 := EuclideanSpace.single k (1 : ℝ)

private noncomputable abbrev e2 (α : Fin 2) : Euc2 := EuclideanSpace.single α (1 : ℝ)

private noncomputable def tanCLM : Euclid3 →L[ℝ] Euc2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (e2 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (e2 1)

private lemma tanCLM_apply (x : Euclid3) : tanCLM x = tangentialCoord x := by
  ext α
  fin_cases α <;> simp [tanCLM, tangentialCoord_apply, e2]

private lemma one_le_pQ {q : ℝ} (hq : 1 ≤ q) : (1 : ℝ≥0∞) ≤ pQ q := by
  simpa [pQ] using ENNReal.ofReal_le_ofReal hq

private lemma memLp_piLp_apply {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {p : ℝ≥0∞} {f : α → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ f x i) p μ :=
  (EuclideanSpace.proj (𝕜 := ℂ) i : EuclideanSpace ℂ ι →L[ℂ] ℂ).comp_memLp' hf

private lemma memLp_piLp_iff {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {p : ℝ≥0∞} {f : α → EuclideanSpace ℂ ι} :
    MemLp f p μ ↔ ∀ i : ι, MemLp (fun x ↦ f x i) p μ := by
  classical
  refine ⟨fun hf i ↦ memLp_piLp_apply hf i, fun hf ↦ ?_⟩
  have h1 : MemLp (fun x ↦ ∑ i : ι, (f x i) • EuclideanSpace.single i (1 : ℂ)) p μ :=
    memLp_finsetSum Finset.univ fun i _ ↦
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
        (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ ι))).comp_memLp' (hf i)
  refine MemLp.ae_eq (Eventually.of_forall fun x ↦ ?_) h1
  ext i; simp [Pi.single_apply]

private lemma lpNorm_piLp_apply_le {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {p : ℝ≥0∞} {f : α → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top <|
    eLpNorm_mono_ae (memLp_piLp_apply hf i).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i)

private lemma lpNorm_piLp_le_sum {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : α → EuclideanSpace ℂ ι}
    (hf : ∀ i, MemLp (fun x ↦ f x i) p μ) :
    lpNorm f p μ ≤ ∑ i : ι, lpNorm (fun x ↦ f x i) p μ := by
  classical
  have heq : f = ∑ i : ι, fun x ↦ (f x i) • EuclideanSpace.single i (1 : ℂ) := by
    ext x i; simp [Pi.single_apply]
  have hterm (i : ι) :
      eLpNorm (fun x ↦ (f x i) • EuclideanSpace.single i (1 : ℂ)) p μ =
        eLpNorm (fun x ↦ f x i) p μ :=
    eLpNorm_congr_norm_ae
      ((hf i).aestronglyMeasurable.smul_const _) (hf i).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [norm_smul])
  have hle : eLpNorm f p μ ≤ ∑ i : ι, eLpNorm (fun x ↦ f x i) p μ := by
    conv_lhs => rw [heq]
    exact (eLpNorm_sum_le (s := Finset.univ) (p := p) hp).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ hterm i)
  have hfin : ∑ i : ι, eLpNorm (fun x ↦ f x i) p μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (hf i).eLpNorm_ne_top
  exact (ENNReal.toReal_mono hfin hle).trans_eq
    (ENNReal.toReal_sum fun i _ ↦ (hf i).eLpNorm_ne_top)

private lemma lpNorm_add_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : α → E}
    (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpNorm (f + g) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  have hle := eLpNorm_add_le (f := f) (g := g) (μ := μ) hp
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    hle).trans_eq (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private lemma lpNorm_sub_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : α → E}
    (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpNorm (f - g) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  have hle := eLpNorm_sub_le (f := f) (g := g) (μ := μ) hp
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    hle).trans_eq (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private lemma lpNorm_sum_le {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ι → α → E} (hf : ∀ i, MemLp (f i) p μ) :
    lpNorm (fun x ↦ ∑ i : ι, f i x) p μ ≤ ∑ i : ι, lpNorm (f i) p μ := by
  have hle : eLpNorm (fun x ↦ ∑ i : ι, f i x) p μ ≤ ∑ i : ι, eLpNorm (f i) p μ := by
    have heq : (fun x ↦ ∑ i : ι, f i x) = ∑ i : ι, f i := by ext x; simp
    rw [heq]
    exact eLpNorm_sum_le (s := Finset.univ) (p := p) hp
  have hfin : ∑ i : ι, eLpNorm (f i) p μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (hf i).eLpNorm_ne_top
  exact (ENNReal.toReal_mono hfin hle).trans_eq (ENNReal.toReal_sum fun i _ ↦ (hf i).eLpNorm_ne_top)

private lemma lpNorm_mul_real_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {C : ℝ} (hC : 0 ≤ C) {a : α → ℝ} (ha_m : AEStronglyMeasurable a μ)
    (ha_bd : ∀ᵐ x ∂μ, |a x| ≤ C) {f : α → ℂ} (hf : MemLp f p μ) :
    MemLp (fun x ↦ (a x : ℂ) * f x) p μ ∧
      lpNorm (fun x ↦ (a x : ℂ) * f x) p μ ≤ C * lpNorm f p μ := by
  have hsm : AEStronglyMeasurable (fun x ↦ (a x : ℂ) * f x) μ :=
    (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable ha_m).mul hf.aestronglyMeasurable
  have hbd : ∀ᵐ x ∂μ, ‖(a x : ℂ) * f x‖ ≤ ‖C • f x‖ := ha_bd.mono fun x hx ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hle : eLpNorm (fun x ↦ (a x : ℂ) * f x) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ := by
    refine (eLpNorm_mono_ae hsm hbd).trans
      ((eLpNorm_const_smul_le (c := C) (f := f) (p := p) (μ := μ)).trans_eq ?_)
    simp [Real.eNorm_eq_ofReal hC]
  refine ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top), ?_⟩
  rw [lpNorm, lpNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hle

private lemma integrable_mul_lp {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ}
    (hq : 1 < q) {f g : α → ℂ} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ (q / (q - 1))) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  have hconj : ENNReal.HolderConjugate (pQ q) (pQ (q / (q - 1))) := by
    have hq' : Real.HolderConjugate q (q / (q - 1)) :=
      Real.holderConjugate_iff.mpr ⟨hq, by field_simp [show q - 1 ≠ 0 by linarith]; ring⟩
    exact ⟨by
      rw [pQ, pQ, ← ENNReal.ofReal_inv_of_pos (by linarith),
        ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) (by linarith)),
        ← ENNReal.ofReal_add (by positivity) (by positivity), hq'.inv_add_inv_eq_one,
        ENNReal.ofReal_one, inv_one]⟩
  exact hf.integrable_mul hg

private lemma hasComplexWeakDeriv_congr {U : Set Euclid3} {α : Fin 3 → ℕ}
    {u₁ u₂ g₁ g₂ : Euclid3 → ℂ} (h : HasComplexMultiIndexWeakDeriv U α u₁ g₁)
    (hu : ∀ x, u₁ x = u₂ x) (hg : ∀ x, g₁ x = g₂ x) :
    HasComplexMultiIndexWeakDeriv U α u₂ g₂ :=
  ⟨⟨LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ congrArg Complex.re (hu x)) h.1.1,
      LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ congrArg Complex.re (hg x)) h.1.2.1,
      fun φ hφ ↦ (integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [← hu x])).trans ((h.1.2.2 φ hφ).trans (congrArg _ (integral_congr_ae
        (Eventually.of_forall fun x ↦ by simp only [hg x]))))⟩,
    ⟨LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ congrArg Complex.im (hu x)) h.2.1,
      LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ congrArg Complex.im (hg x)) h.2.2.1,
      fun φ hφ ↦ (integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [← hu x])).trans ((h.2.2.2 φ hφ).trans (congrArg _ (integral_congr_ae
        (Eventually.of_forall fun x ↦ by simp only [hg x]))))⟩⟩

private lemma hasComplexWeakDeriv_real_const_mul {U : Set Euclid3} {α : Fin 3 → ℕ}
    {u g : Euclid3 → ℂ} (c : ℝ) (h : HasComplexMultiIndexWeakDeriv U α u g) :
    HasComplexMultiIndexWeakDeriv U α (fun x ↦ (c : ℂ) * u x) (fun x ↦ (c : ℂ) * g x) := by
  have hpart {fr gr : Euclid3 → ℝ} (hp : HasMultiIndexWeakDeriv U α fr gr) :
      HasMultiIndexWeakDeriv U α (fun x ↦ c * fr x) (fun x ↦ c * gr x) :=
    ⟨hp.1.smul c, hp.2.1.smul c, fun φ hφ ↦ by
      have h1 : (fun x ↦ c * fr x * multiIndexPartialDeriv α φ x) =
          fun x ↦ c * (fr x * multiIndexPartialDeriv α φ x) := by ext x; ring
      have h2 : (fun x ↦ c * gr x * φ x) = fun x ↦ c * (gr x * φ x) := by ext x; ring
      rw [h1, h2, integral_const_mul, integral_const_mul, hp.2.2 φ hφ]; ring⟩
  exact ⟨by simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using hpart h.1,
    by simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      using hpart h.2⟩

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

private lemma lipschitz_chartF_of_bound (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {L : ℝ} (hL : 0 ≤ L) {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ L) :
    LipschitzWith ⟨1 + L, by positivity⟩ (chartF z Q ψ) :=
  lipschitzWith_of_nnNorm_fderiv_le (fun u ↦ (hasFDerivAt_chartF z Q hψ_cd u).differentiableAt)
    fun u ↦ by
      refine NNReal.coe_le_coe.mp ?_
      rw [coe_nnNorm, (hasFDerivAt_chartF z Q hψ_cd u).fderiv]
      change ‖Q.toContinuousLinearMap.comp _‖ ≤ 1 + L
      have hQ : ‖Q.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
      have hS : ‖((fderiv ℝ ψ (tangentialCoord u)).comp
          ((WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap)).smulRight
            (e3 2)‖ ≤ L :=
        ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ by
          simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
            norm_smul, Real.norm_eq_abs, show ‖e3 2‖ = 1 by simp [e3], mul_one]
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hDψ_bd _) (norm_tangentialCoord_le v) (norm_nonneg _) hL)
      have hA : ‖ContinuousLinearMap.id ℝ Euclid3 +
          ((fderiv ℝ ψ (tangentialCoord u)).comp
            ((WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap)).smulRight
              (e3 2)‖ ≤ 1 + L := by
        linarith [norm_add_le (ContinuousLinearMap.id ℝ Euclid3)
          (((fderiv ℝ ψ (tangentialCoord u)).comp
            ((WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap)).smulRight (e3 2)),
          ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Euclid3)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hQ hA (norm_nonneg _) zero_le_one).trans (by linarith))

private lemma lipschitz_chartFinv_of_bound (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {L : ℝ} (hL : 0 ≤ L) {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ L) :
    LipschitzWith ⟨1 + L, by positivity⟩ (chartFinv z Q ψ) :=
  lipschitzWith_of_nnNorm_fderiv_le (fun x ↦ (hasFDerivAt_chartFinv z Q hψ_cd x).differentiableAt)
    fun x ↦ by
      refine NNReal.coe_le_coe.mp ?_
      rw [coe_nnNorm, (hasFDerivAt_chartFinv z Q hψ_cd x).fderiv]
      change ‖ContinuousLinearMap.comp _ Q.symm.toContinuousLinearMap‖ ≤ 1 + L
      have hQ : ‖Q.symm.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
      have hS : ‖((fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp
          ((WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap)).smulRight
            (e3 2)‖ ≤ L :=
        ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ by
          simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
            norm_smul, Real.norm_eq_abs, show ‖e3 2‖ = 1 by simp [e3], mul_one]
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hDψ_bd _) (norm_tangentialCoord_le v) (norm_nonneg _) hL)
      have hA : ‖ContinuousLinearMap.id ℝ Euclid3 -
          ((fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp
            ((WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap)).smulRight
              (e3 2)‖ ≤ 1 + L := by
        linarith [norm_sub_le (ContinuousLinearMap.id ℝ Euclid3)
          (((fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp
            ((WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap)).smulRight (e3 2)),
          ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Euclid3)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hA hQ (norm_nonneg _) (by positivity)).trans (by linarith))

private lemma hasWeakGrad_pullback_chartF_of_bound {D : Set Euclid3} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ L : ℝ} (hL : 0 ≤ L) {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ L)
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
    (lipschitz_chartF_of_bound z Q hL hψ_cd hDψ_bd).locallyLipschitz.locallyLipschitzOn hmaps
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

private lemma hasWeakGrad_pushforward_chartFinv_of_bound {D : Set Euclid3} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ L : ℝ} (hL : 0 ≤ L) {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ L)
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
    (lipschitz_chartFinv_of_bound z Q hL hψ_cd hDψ_bd).locallyLipschitz.locallyLipschitzOn hmaps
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


/-! ### Section 4: Hessian Pullback and Pushforward on a Boundary Chart -/

/-- **Boundary-chart $W^{2,q}$ Hessian pullback.**
Pulls back a $W^{2,q}(D)$ function `v` localized by a smooth cutoff `η ∈ C_c^∞(B(z, ρ / 2))`
along the measure-preserving $C^{1,1}$ boundary-flattening diffeomorphism `chartF z Q ψ` with
global slope bound `‖fderiv ℝ ψ y'‖ ≤ L` and slope Lipschitz constant `M_lip > 0`, producing a
weak spatial Hessian `D2v_t ∈ L^q(ℝ³_+)` of `bentPullbackDv z Q ψ η v Dv` that also represents
the second-order weak partial derivatives of `bentPullbackV z Q ψ η v`. -/
theorem boundary_chart_pullback_hess {D : Set Euclid3} (hD : IsOpen D) {q : ℝ}
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ L M_lip : ℝ} {ψ : Euc2 → ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L) (hM : 0 < M_lip) (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ L)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hv_wk : HasWeakGradScalarOn D v Dv) (hDv_wk : HasWeakSpatialGradVec D Dv D2v)
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict D))
    (hDv : MemLp Dv (ENNReal.ofReal q) (volume.restrict D))
    (hD2v : MemLp D2v (ENNReal.ofReal q) (volume.restrict D)) :
    let v_t := bentPullbackV z Q ψ η v
    let Dv_t := bentPullbackDv z Q ψ η v Dv
    ∃ D2v_t : Euclid3 → Mat3C,
      HasWeakSpatialGradVec halfSpace3 Dv_t D2v_t ∧
      (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3
        (unitMultiIndex k + unitMultiIndex l) v_t (fun u ↦ D2v_t u (k, l))) ∧
      MemLp D2v_t (ENNReal.ofReal q) (volume.restrict halfSpace3) := by
  intro v_t Dv_t
  set μD := volume.restrict D
  have hK_cl : IsClosed (tsupport η) := isClosed_tsupport η
  have hK_sub : tsupport η ⊆ ball z ρ := hη.2.2.trans (ball_subset_ball (by linarith))
  obtain ⟨Bη, hBη_pos, hBη0, hBη1, Kη, hη_lip⟩ :=
    smooth_lipschitz_bound ⟨hη.1, hη.2.1, fun _ _ ↦ trivial⟩
  choose Bdη hBdη_pos hBdη0 hBdη1 Kdη hdη_lip using fun j : Fin 3 ↦
    smooth_lipschitz_bound
      ⟨(hη.partialDerivReal j).1, (hη.partialDerivReal j).2.1, fun _ _ ↦ trivial⟩
  have hnotK_η {x : Euclid3} (hx : x ∉ tsupport η) : η x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hnotK_dη {x : Euclid3} (hx : x ∉ tsupport η) (j : Fin 3) : partialDerivReal j η x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_partialDerivReal_subset j η hm)
  have hnotK_ddη {x : Euclid3} (hx : x ∉ tsupport η) (j l : Fin 3) :
      partialDerivReal l (partialDerivReal j η) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hx (tsupport_partialDerivReal_subset j η
        (tsupport_partialDerivReal_subset l (partialDerivReal j η) hm))
  let Dw : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    (η x : ℂ) * Dv x j + v x * (partialDerivReal j η x : ℂ)
  let D2w : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
    (η x : ℂ) * D2v x p + (partialDerivReal p.2 η x : ℂ) * Dv x p.1 +
    (partialDerivReal p.1 η x : ℂ) * Dv x p.2 +
    (partialDerivReal p.2 (partialDerivReal p.1 η) x : ℂ) * v x
  have hDw_wk : HasWeakSpatialGradVec D Dw D2w := fun j l ↦ by
    have h1 := hasComplexWeakDeriv_lipschitz_mul_on hD hη_lip (hDv_wk j l)
    have h2 := hasComplexWeakDeriv_lipschitz_mul_on hD (hdη_lip j) (hv_wk l)
    have hsum := h1.add h2
    have hld1 (x : Euclid3) : lineDeriv ℝ η x (e3 l) = partialDerivReal l η x :=
      ((hη.2.1.differentiable (by simp)).differentiableAt (x := x)).lineDeriv_eq_fderiv
    have hld2 (x : Euclid3) :
        lineDeriv ℝ (partialDerivReal j η) x (e3 l) = partialDerivReal l (partialDerivReal j η) x :=
      (((hη.partialDerivReal j).2.1.differentiable (by simp)).differentiableAt
        (x := x)).lineDeriv_eq_fderiv
    have hval_eq (x : Euclid3) :
        (η x : ℂ) * Dv x j + (partialDerivReal j η x : ℂ) * v x = Dw x j := by
      simp only [Dw]; ring
    have hd_eq (x : Euclid3) :
        ((η x : ℂ) * D2v x (j, l) + ((lineDeriv ℝ η x (e3 l) : ℝ) : ℂ) * Dv x j) +
        ((partialDerivReal j η x : ℂ) * Dv x l +
          ((lineDeriv ℝ (partialDerivReal j η) x (e3 l) : ℝ) : ℂ) * v x) = D2w x (j, l) := by
      simp only [D2w, hld1, hld2]; ring
    exact ⟨⟨LocallyIntegrableOn.congr
          (Eventually.of_forall fun x ↦ congrArg Complex.re (hval_eq x)) hsum.1.1,
        LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ by
          change (((η x : ℂ) * D2v x (j, l) + ((lineDeriv ℝ η x (e3 l) : ℝ) : ℂ) * Dv x j) +
            ((partialDerivReal j η x : ℂ) * Dv x l +
              ((lineDeriv ℝ (partialDerivReal j η) x (e3 l) : ℝ) : ℂ) * v x)).re = _
          exact congrArg Complex.re (hd_eq x)) hsum.1.2.1,
        fun φ hφ ↦ (integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.add_apply]; rw [← hval_eq x])).trans ((hsum.1.2.2 φ hφ).trans
          (congrArg _ (integral_congr_ae (Eventually.of_forall fun x ↦ by
            change (((η x : ℂ) * D2v x (j, l) + ((lineDeriv ℝ η x (e3 l) : ℝ) : ℂ) * Dv x j) +
              ((partialDerivReal j η x : ℂ) * Dv x l +
                ((lineDeriv ℝ (partialDerivReal j η) x (e3 l) : ℝ) : ℂ) * v x)).re * φ x = _
            rw [hd_eq x]))))⟩,
      ⟨LocallyIntegrableOn.congr
          (Eventually.of_forall fun x ↦ congrArg Complex.im (hval_eq x)) hsum.2.1,
        LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ by
          change (((η x : ℂ) * D2v x (j, l) + ((lineDeriv ℝ η x (e3 l) : ℝ) : ℂ) * Dv x j) +
            ((partialDerivReal j η x : ℂ) * Dv x l +
              ((lineDeriv ℝ (partialDerivReal j η) x (e3 l) : ℝ) : ℂ) * v x)).im = _
          exact congrArg Complex.im (hd_eq x)) hsum.2.2.1,
        fun φ hφ ↦ (integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.add_apply]; rw [← hval_eq x])).trans ((hsum.2.2.2 φ hφ).trans
          (congrArg _ (integral_congr_ae (Eventually.of_forall fun x ↦ by
            change (((η x : ℂ) * D2v x (j, l) + ((lineDeriv ℝ η x (e3 l) : ℝ) : ℂ) * Dv x j) +
              ((partialDerivReal j η x : ℂ) * Dv x l +
                ((lineDeriv ℝ (partialDerivReal j η) x (e3 l) : ℝ) : ℂ) * v x)).im * φ x = _
            rw [hd_eq x]))))⟩⟩
  have hDw_pb_wk (j : Fin 3) :
      HasWeakGradScalarOn halfSpace3 (fun u ↦ Dw (chartF z Q ψ u) j)
        (fun u ↦ WithLp.toLp 2 fun l : Fin 3 ↦
          ∑ r : Fin 3, (((fderiv ℝ (chartF z Q ψ) u) (e3 l)) r : ℂ) *
            D2w (chartF z Q ψ u) (j, r)) := by
    have hwk_j : HasWeakGradScalarOn D (fun x ↦ Dw x j)
        (fun x ↦ WithLp.toLp 2 fun r : Fin 3 ↦ D2w x (j, r)) := fun r ↦ hDw_wk j r
    exact hasWeakGrad_pullback_chartF_of_bound hD hL hψ_cd hDψ_bd hmatch hK_cl hK_sub hwk_j
      (fun x hx ↦ by
        change (η x : ℂ) * Dv x j + v x * (partialDerivReal j η x : ℂ) = 0
        rw [hnotK_η hx, hnotK_dη hx j]; simp)
      (fun x hx ↦ by
        ext r
        change (η x : ℂ) * D2v x (j, r) + (partialDerivReal r η x : ℂ) * Dv x j +
          (partialDerivReal j η x : ℂ) * Dv x r +
          (partialDerivReal r (partialDerivReal j η) x : ℂ) * v x = 0
        rw [hnotK_η hx, hnotK_dη hx r, hnotK_dη hx j, hnotK_ddη hx j r]; simp)
  have hD2w_m (j r : Fin 3) : MemLp (fun u ↦ D2w (chartF z Q ψ u) (j, r)) (pQ q) μHs := by
    have hm_D : MemLp (fun x ↦ D2w x (j, r)) (pQ q) μD :=
      ((((lpNorm_mul_real_le hBη_pos.le hη.2.1.continuous.aestronglyMeasurable
          (Eventually.of_forall hBη0) (memLp_piLp_apply hD2v (j, r))).1).add
        (lpNorm_mul_real_le hBη_pos.le (hη.partialDerivReal r).2.1.continuous.aestronglyMeasurable
          (Eventually.of_forall (hBη1 r)) (memLp_piLp_apply hDv j)).1).add
        (lpNorm_mul_real_le hBη_pos.le (hη.partialDerivReal j).2.1.continuous.aestronglyMeasurable
          (Eventually.of_forall (hBη1 j)) (memLp_piLp_apply hDv r)).1).add
        (lpNorm_mul_real_le (hBdη_pos j).le
          ((hη.partialDerivReal j).partialDerivReal r).2.1.continuous.aestronglyMeasurable
          (Eventually.of_forall (hBdη1 j r)) hv).1
    exact (chartF_memLp_pullback hD hψ_cd hmatch hK_sub hm_D
      (fun x hx ↦ by
        change (η x : ℂ) * D2v x (j, r) + (partialDerivReal r η x : ℂ) * Dv x j +
          (partialDerivReal j η x : ℂ) * Dv x r +
          (partialDerivReal r (partialDerivReal j η) x : ℂ) * v x = 0
        rw [hnotK_η hx, hnotK_dη hx r, hnotK_dη hx j, hnotK_ddη hx j r]; simp)).1
  have hDw_m (j : Fin 3) : MemLp (fun u ↦ Dw (chartF z Q ψ u) j) (pQ q) μHs := by
    have hm_D : MemLp (fun x ↦ Dw x j) (pQ q) μD :=
      (lpNorm_mul_real_le hBη_pos.le hη.2.1.continuous.aestronglyMeasurable
        (Eventually.of_forall hBη0) (memLp_piLp_apply hDv j)).1.add
        (MemLp.ae_eq (Eventually.of_forall fun x ↦ by ring)
          (lpNorm_mul_real_le hBη_pos.le (hη.partialDerivReal j).2.1.continuous.aestronglyMeasurable
            (Eventually.of_forall (hBη1 j)) hv).1)
    exact (chartF_memLp_pullback hD hψ_cd hmatch hK_sub hm_D
      (fun x hx ↦ by
        change (η x : ℂ) * Dv x j + v x * (partialDerivReal j η x : ℂ) = 0
        rw [hnotK_η hx, hnotK_dη hx j]; simp)).1
  have hslope_bd (α : Fin 2) (u : Euclid3) : |bentSlope ψ α u| ≤ L := by
    change |fderiv ℝ ψ (tangentialCoord u) (e2 α)| ≤ L
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa [e2] using hDψ_bd _)
  have hslope_cont (α : Fin 2) : Continuous (bentSlope ψ α) :=
    ((ContinuousLinearMap.apply ℝ ℝ (e2 α)).continuous.comp
      ((hψ_cd.continuous_fderiv one_ne_zero).comp (tanCLM.continuous.congr tanCLM_apply)))
  have hF_df_bd (l r : Fin 3) (u : Euclid3) :
      |((fderiv ℝ (chartF z Q ψ) u) (e3 l)) r| ≤ 1 + L := by
    have h1 := PiLp.norm_apply_le ((fderiv ℝ (chartF z Q ψ) u) (e3 l)) r
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    have hnorm : ‖fderiv ℝ (chartF z Q ψ) u‖ ≤ 1 + L :=
      norm_fderiv_le_of_lipschitz ℝ (lipschitz_chartF_of_bound z Q hL hψ_cd hDψ_bd)
    simpa [e3] using hnorm
  have hF_df_cont (l r : Fin 3) : Continuous (fun u ↦ ((fderiv ℝ (chartF z Q ψ) u) (e3 l)) r) := by
    have hcont_fd : Continuous (fun u ↦ fderiv ℝ (chartF z Q ψ) u (e3 l)) := by
      simp_rw [fderiv_chartF_e3 z Q hψ_cd]
      fin_cases l <;> dsimp only [Fin.isValue]
      · exact Q.continuous.comp (continuous_const.add ((hslope_cont 0).smul continuous_const))
      · exact Q.continuous.comp (continuous_const.add ((hslope_cont 1).smul continuous_const))
      · exact continuous_const
    exact (EuclideanSpace.proj (𝕜 := ℝ) r : Euclid3 →L[ℝ] ℝ).continuous.comp hcont_fd
  let Qrot (m : Fin 3) (u : Euclid3) : ℂ := ∑ j : Fin 3, (Q (e3 m) j : ℂ) * Dw (chartF z Q ψ u) j
  let DQrot (m l : Fin 3) (u : Euclid3) : ℂ :=
    ∑ j : Fin 3, (Q (e3 m) j : ℂ) *
      ∑ r : Fin 3, (((fderiv ℝ (chartF z Q ψ) u) (e3 l)) r : ℂ) * D2w (chartF z Q ψ u) (j, r)
  have hQrot_wk (m l : Fin 3) :
      HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l) (Qrot m) (DQrot m l) := by
    have hc (j : Fin 3) := hasComplexWeakDeriv_real_const_mul (Q (e3 m) j) (hDw_pb_wk j l)
    exact hasComplexWeakDeriv_congr (((hc 0).add (hc 1)).add (hc 2))
      (fun u ↦ by simp [Qrot, Fin.sum_univ_three])
      (fun u ↦ by simp [DQrot, Fin.sum_univ_three])
  have hQrot_m (m : Fin 3) : MemLp (Qrot m) (pQ q) μHs :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hDw_m j).const_mul _
  have hDQrot_m (m l : Fin 3) : MemLp (DQrot m l) (pQ q) μHs :=
    memLp_finsetSum Finset.univ fun j _ ↦ (memLp_finsetSum Finset.univ fun r _ ↦
      (lpNorm_mul_real_le (by positivity) (hF_df_cont l r).aestronglyMeasurable
        (Eventually.of_forall (hF_df_bd l r)) (hD2w_m j r)).1).const_mul _
  let D2v_t : Euclid3 → Mat3C := fun u ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
    match p.1 with
    | 0 => DQrot 0 p.2 u + ((bentSlope ψ 0 u : ℂ) * DQrot 2 p.2 u +
        ((lineDeriv ℝ (bentSlope ψ 0) u (e3 p.2) : ℝ) : ℂ) * Qrot 2 u)
    | 1 => DQrot 1 p.2 u + ((bentSlope ψ 1 u : ℂ) * DQrot 2 p.2 u +
        ((lineDeriv ℝ (bentSlope ψ 1) u (e3 p.2) : ℝ) : ℂ) * Qrot 2 u)
    | 2 => DQrot 2 p.2 u
  have hD2vt_wk : HasWeakSpatialGradVec halfSpace3 Dv_t D2v_t := fun k l ↦ by
    fin_cases k <;> dsimp only [Fin.isValue]
    · have hp := hasComplexWeakDeriv_lipschitz_mul_on isOpen_halfSpace3
        (bentSlope_lipschitz hM hDψ_lip 0) (hQrot_wk 2 l)
      exact hasComplexWeakDeriv_congr ((hQrot_wk 0 l).add hp)
        (fun u ↦ by
          change Qrot 0 u + (bentSlope ψ 0 u : ℂ) * Qrot 2 u = Dv_t u 0
          rw [bentPullbackDv_apply, fderiv_chartF_e3 z Q hψ_cd]
          simp only [Qrot, Dw, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Fin.sum_univ_three]; push_cast; ring)
        (fun u ↦ rfl)
    · have hp := hasComplexWeakDeriv_lipschitz_mul_on isOpen_halfSpace3
        (bentSlope_lipschitz hM hDψ_lip 1) (hQrot_wk 2 l)
      exact hasComplexWeakDeriv_congr ((hQrot_wk 1 l).add hp)
        (fun u ↦ by
          change Qrot 1 u + (bentSlope ψ 1 u : ℂ) * Qrot 2 u = Dv_t u 1
          rw [bentPullbackDv_apply, fderiv_chartF_e3 z Q hψ_cd]
          simp only [Qrot, Dw, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Fin.sum_univ_three]; push_cast; ring)
        (fun u ↦ rfl)
    · exact hasComplexWeakDeriv_congr (hQrot_wk 2 l)
        (fun u ↦ by
          change Qrot 2 u = Dv_t u 2
          rw [bentPullbackDv_apply, fderiv_chartF_e3 z Q hψ_cd]; simp [Qrot, Dw])
        (fun u ↦ rfl)
  have hD2vt_m : MemLp D2v_t (pQ q) μHs := memLp_piLp_iff.mpr fun ⟨k, l⟩ ↦ by
    fin_cases k
    · exact (hDQrot_m 0 l).add
        ((lpNorm_mul_real_le hL (hslope_cont 0).aestronglyMeasurable
          (Eventually.of_forall (hslope_bd 0)) (hDQrot_m 2 l)).1.add
          (memLp_lineDeriv_mul isOpen_halfSpace3 (bentSlope_lipschitz hM hDψ_lip 0)
            (hQrot_m 2) l).1)
    · exact (hDQrot_m 1 l).add
        ((lpNorm_mul_real_le hL (hslope_cont 1).aestronglyMeasurable
          (Eventually.of_forall (hslope_bd 1)) (hDQrot_m 2 l)).1.add
          (memLp_lineDeriv_mul isOpen_halfSpace3 (bentSlope_lipschitz hM hDψ_lip 1)
            (hQrot_m 2) l).1)
    · exact hDQrot_m 2 l
  have hvt_wk : HasWeakGradScalarOn halfSpace3 v_t Dv_t := by
    have hmul : HasWeakGradScalarOn D (fun x ↦ (η x : ℂ) * v x) Dw := fun k ↦ by
      have hp := hasComplexWeakDeriv_lipschitz_mul_on hD hη_lip (hv_wk k)
      have hld (x : Euclid3) : lineDeriv ℝ η x (e3 k) = partialDerivReal k η x :=
        ((hη.2.1.differentiable (by simp)).differentiableAt (x := x)).lineDeriv_eq_fderiv
      exact hasComplexWeakDeriv_congr hp (fun _ ↦ rfl) (fun x ↦ by
        change (η x : ℂ) * Dv x k + ((lineDeriv ℝ η x (e3 k) : ℝ) : ℂ) * v x = Dw x k
        simp only [Dw, hld]; ring)
    exact hasWeakGrad_pullback_chartF_of_bound hD hL hψ_cd hDψ_bd hmatch hK_cl hK_sub hmul
      (fun x hx ↦ by simp [hnotK_η hx])
      (fun x hx ↦ by
        ext j
        change (η x : ℂ) * Dv x j + v x * (partialDerivReal j η x : ℂ) = 0
        rw [hnotK_η hx, hnotK_dη hx j]; simp)
  exact ⟨D2v_t, hD2vt_wk, hasSecondOrderWeakDeriv_of_grad_hess hvt_wk hD2vt_wk, hD2vt_m⟩

/-- **Quantitative boundary-chart $W^{2,q}$ Hessian pushforward.**
Pushes forward a weak spatial Hessian `D2v_t ∈ L^q(ℝ³_+)` of `bentPullbackDv z Q ψ η v Dv`
along `chartFinv z Q ψ` back to the open domain `D`, yielding a weak spatial gradient
`D2w ∈ L^q(D)` of `Dw = η Dv + v Dη` with explicit structural constant
`27 * (1 + L) * (3 * (1 + L) + M_lip)` for any exponent `q ≥ 1` and global slope bound `L ≥ 0`. -/
theorem boundary_chart_pushforward_hess {D : Set Euclid3} (hD : IsOpen D) {q : ℝ} (hq : 1 ≤ q)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ L M_lip : ℝ} {ψ : Euc2 → ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L) (hM : 0 < M_lip) (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ L)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C} {D2v_t : Euclid3 → Mat3C}
    (hD2vt_wk : HasWeakSpatialGradVec halfSpace3 (bentPullbackDv z Q ψ η v Dv) D2v_t)
    (hDvt_m : MemLp (bentPullbackDv z Q ψ η v Dv) (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hD2vt_m : MemLp D2v_t (ENNReal.ofReal q) (volume.restrict halfSpace3)) :
    let μD := volume.restrict D
    let Dw : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
      (η x : ℂ) * Dv x j + v x * (partialDerivReal j η x : ℂ)
    ∃ D2w : Euclid3 → Mat3C,
      HasWeakSpatialGradVec D Dw D2w ∧
      MemLp D2w (ENNReal.ofReal q) μD ∧
      lpNorm D2w (ENNReal.ofReal q) μD ≤
        27 * (1 + L) * (3 * (1 + L) + M_lip) *
          (lpNorm (bentPullbackDv z Q ψ η v Dv) (ENNReal.ofReal q) (volume.restrict halfSpace3) +
            lpNorm D2v_t (ENNReal.ofReal q) (volume.restrict halfSpace3)) := by
  intro μD Dw
  set Dv_t := bentPullbackDv z Q ψ η v Dv
  have hK_cl : IsClosed (tsupport η) := isClosed_tsupport η
  have hK_sub : tsupport η ⊆ ball z ρ := hη.2.2.trans (ball_subset_ball (by linarith))
  have hnotK_η {x : Euclid3} (hx : x ∉ tsupport η) : η x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hnotK_dη {x : Euclid3} (hx : x ∉ tsupport η) (j : Fin 3) : partialDerivReal j η x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_partialDerivReal_subset j η hm)
  have hDvt_zero (k : Fin 3) (x : Euclid3) (hx : x ∉ tsupport η) :
      Dv_t (chartFinv z Q ψ x) k = 0 := by
    simp only [Dv_t, bentPullbackDv_apply, chartF_chartFinv, hnotK_η hx, hnotK_dη hx]
    simp
  have hpush_wk (k : Fin 3) :=
    hasWeakGrad_pushforward_chartFinv_of_bound hD hL hψ_cd hDψ_bd hmatch hK_cl hK_sub
      (show HasWeakGradScalarOn halfSpace3 (fun u ↦ Dv_t u k)
          (fun u ↦ WithLp.toLp 2 fun r : Fin 3 ↦ D2v_t u (k, r)) from fun r ↦ hD2vt_wk k r)
      (fun x _ hx ↦ hDvt_zero k x hx)
  let s_x (α : Fin 2) (x : Euclid3) : ℝ := bentSlope ψ α (chartFinv z Q ψ x)
  have hs_lip (α : Fin 2) : LipschitzWith ⟨(1 + L) * M_lip, by positivity⟩ (s_x α) := by
    have h1 := (bentSlope_lipschitz hM hDψ_lip α).comp
      (lipschitz_chartFinv_of_bound z Q hL hψ_cd hDψ_bd)
    exact h1.weaken (by change M_lip * (1 + L) ≤ (1 + L) * M_lip; linarith)
  have hs_bd (α : Fin 2) (x : Euclid3) : |s_x α x| ≤ L := by
    change |fderiv ℝ ψ (tangentialCoord (chartFinv z Q ψ x)) (e2 α)| ≤ L
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa [e2] using hDψ_bd _)
  have hs_cont (α : Fin 2) : Continuous (s_x α) := (hs_lip α).continuous
  let G_push (k l : Fin 3) (x : Euclid3) : ℂ :=
    (tsupport η).indicator (fun y ↦ ∑ r : Fin 3,
      (((fderiv ℝ (chartFinv z Q ψ) y) (e3 l)) r : ℂ) * D2v_t (chartFinv z Q ψ y) (k, r)) x
  have hFinv_df_bd (l r : Fin 3) (x : Euclid3) :
      |((fderiv ℝ (chartFinv z Q ψ) x) (e3 l)) r| ≤ 1 + L := by
    have h1 := PiLp.norm_apply_le ((fderiv ℝ (chartFinv z Q ψ) x) (e3 l)) r
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    have hnorm : ‖fderiv ℝ (chartFinv z Q ψ) x‖ ≤ 1 + L :=
      norm_fderiv_le_of_lipschitz ℝ (lipschitz_chartFinv_of_bound z Q hL hψ_cd hDψ_bd)
    simpa [e3] using hnorm
  have hFinv_df_cont (l r : Fin 3) :
      Continuous (fun x ↦ ((fderiv ℝ (chartFinv z Q ψ) x) (e3 l)) r) := by
    have hcont_fd : Continuous (fun x ↦ fderiv ℝ (chartFinv z Q ψ) x (e3 l)) := by
      simp_rw [fderiv_chartFinv_e3 z Q hψ_cd]
      exact continuous_const.sub ((((continuous_const.mul (hs_cont 0)).add
        (continuous_const.mul (hs_cont 1))).smul continuous_const))
    exact (EuclideanSpace.proj (𝕜 := ℝ) r : Euclid3 →L[ℝ] ℝ).continuous.comp hcont_fd
  have hDvt_push_m (k : Fin 3) :
      MemLp (fun x ↦ Dv_t (chartFinv z Q ψ x) k) (pQ q) μD ∧
      lpNorm (fun x ↦ Dv_t (chartFinv z Q ψ x) k) (pQ q) μD ≤ lpNorm Dv_t (pQ q) μHs := by
    have hFinv_mp := measurePreserving_chartFinv z Q hψ_cd
    have hHs_ind : MemLp (halfSpace3.indicator (fun u ↦ Dv_t u k)) (pQ q) μ₃ :=
      (memLp_indicator_iff_restrict isOpen_halfSpace3.measurableSet.nullMeasurableSet).mpr
        (memLp_piLp_apply hDvt_m k)
    have hcomp : MemLp (halfSpace3.indicator (fun u ↦ Dv_t u k) ∘ chartFinv z Q ψ) (pQ q) μ₃ :=
      hHs_ind.comp_measurePreserving hFinv_mp
    have hagree : (fun x ↦ Dv_t (chartFinv z Q ψ x) k) =ᵐ[μD]
        halfSpace3.indicator (fun u ↦ Dv_t u k) ∘ chartFinv z Q ψ :=
      (ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall fun x hxD ↦ by
        dsimp only [Function.comp_apply]
        by_cases hK : x ∈ tsupport η
        · have hball : chartF z Q ψ (chartFinv z Q ψ x) ∈ ball z ρ := by
            rw [chartF_chartFinv]; exact hK_sub hK
          have hhs : chartFinv z Q ψ x ∈ halfSpace3 := by
            have hm := (chartF_mem_iff_halfSpace3 hmatch hball).mp
            rw [chartF_chartFinv] at hm
            exact hm hxD
          simp [hhs]
        · by_cases hhs : chartFinv z Q ψ x ∈ halfSpace3 <;> simp [hhs, hDvt_zero k x hK])
    refine ⟨MemLp.ae_eq hagree.symm (hcomp.mono_measure Measure.restrict_le_self), ?_⟩
    rw [MeasureTheory.lpNorm_congr_ae hagree, lpNorm]
    have hle : eLpNorm (halfSpace3.indicator (fun u ↦ Dv_t u k) ∘ chartFinv z Q ψ) (pQ q) μD ≤
        eLpNorm (halfSpace3.indicator (fun u ↦ Dv_t u k) ∘ chartFinv z Q ψ) (pQ q) μ₃ :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    rw [eLpNorm_comp_measurePreserving hHs_ind.aestronglyMeasurable hFinv_mp,
      eLpNorm_indicator_eq_eLpNorm_restrict
        isOpen_halfSpace3.measurableSet.nullMeasurableSet] at hle
    exact (ENNReal.toReal_mono (memLp_piLp_apply hDvt_m k).eLpNorm_ne_top hle).trans
      (lpNorm_piLp_apply_le hDvt_m k)
  have hG_push_m (k l : Fin 3) :
      MemLp (G_push k l) (pQ q) μD ∧
      lpNorm (G_push k l) (pQ q) μD ≤ 3 * (1 + L) * lpNorm D2v_t (pQ q) μHs := by
    have hFinv_mp := measurePreserving_chartFinv z Q hψ_cd
    have hterm (r : Fin 3) :
        MemLp ((tsupport η).indicator (fun y ↦ (((fderiv ℝ (chartFinv z Q ψ) y) (e3 l)) r : ℂ) *
            D2v_t (chartFinv z Q ψ y) (k, r))) (pQ q) μD ∧
        lpNorm ((tsupport η).indicator (fun y ↦ (((fderiv ℝ (chartFinv z Q ψ) y) (e3 l)) r : ℂ) *
            D2v_t (chartFinv z Q ψ y) (k, r))) (pQ q) μD ≤
          (1 + L) * lpNorm D2v_t (pQ q) μHs := by
      have hHs_ind : MemLp (halfSpace3.indicator (fun u ↦ D2v_t u (k, r))) (pQ q) μ₃ :=
        (memLp_indicator_iff_restrict isOpen_halfSpace3.measurableSet.nullMeasurableSet).mpr
          (memLp_piLp_apply hD2vt_m (k, r))
      have hcomp : MemLp (halfSpace3.indicator (fun u ↦ D2v_t u (k, r)) ∘ chartFinv z Q ψ)
          (pQ q) μD :=
        (hHs_ind.comp_measurePreserving hFinv_mp).mono_measure Measure.restrict_le_self
      have hcomp_n : lpNorm (halfSpace3.indicator (fun u ↦ D2v_t u (k, r)) ∘ chartFinv z Q ψ)
          (pQ q) μD ≤ lpNorm D2v_t (pQ q) μHs := by
        have hle : eLpNorm (halfSpace3.indicator (fun u ↦ D2v_t u (k, r)) ∘ chartFinv z Q ψ)
            (pQ q) μD ≤ eLpNorm (fun u ↦ D2v_t u (k, r)) (pQ q) μHs :=
          (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
            ((eLpNorm_comp_measurePreserving hHs_ind.aestronglyMeasurable hFinv_mp).trans
              (eLpNorm_indicator_eq_eLpNorm_restrict
                isOpen_halfSpace3.measurableSet.nullMeasurableSet))
        exact (ENNReal.toReal_mono (memLp_piLp_apply hD2vt_m (k, r)).eLpNorm_ne_top hle).trans
          (lpNorm_piLp_apply_le hD2vt_m (k, r))
      have hmul := lpNorm_mul_real_le (by positivity : (0 : ℝ) ≤ 1 + L)
        (hFinv_df_cont l r).aestronglyMeasurable (Eventually.of_forall (hFinv_df_bd l r)) hcomp
      have hind := hmul.1.indicator hK_cl.measurableSet.nullMeasurableSet
      have hagree : (tsupport η).indicator (fun y ↦
            (((fderiv ℝ (chartFinv z Q ψ) y) (e3 l)) r : ℂ) *
            D2v_t (chartFinv z Q ψ y) (k, r)) =ᵐ[μD]
          (tsupport η).indicator (fun y ↦ (((fderiv ℝ (chartFinv z Q ψ) y) (e3 l)) r : ℂ) *
            (halfSpace3.indicator (fun u ↦ D2v_t u (k, r)) ∘ chartFinv z Q ψ) y) :=
        (ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall fun y hyD ↦ by
          by_cases hK : y ∈ tsupport η
          · have hball : chartF z Q ψ (chartFinv z Q ψ y) ∈ ball z ρ := by
              rw [chartF_chartFinv]; exact hK_sub hK
            have hhs : chartFinv z Q ψ y ∈ halfSpace3 := by
              have hm := (chartF_mem_iff_halfSpace3 hmatch hball).mp
              rw [chartF_chartFinv] at hm; exact hm hyD
            simp [hK, hhs]
          · simp [hK])
      refine ⟨MemLp.ae_eq hagree.symm hind, ?_⟩
      rw [MeasureTheory.lpNorm_congr_ae hagree]
      have hle_ind : lpNorm ((tsupport η).indicator (fun y ↦
            (((fderiv ℝ (chartFinv z Q ψ) y) (e3 l)) r : ℂ) *
              (halfSpace3.indicator (fun u ↦ D2v_t u (k, r)) ∘ chartFinv z Q ψ) y)) (pQ q) μD ≤
          lpNorm (fun y ↦ (((fderiv ℝ (chartFinv z Q ψ) y) (e3 l)) r : ℂ) *
              (halfSpace3.indicator (fun u ↦ D2v_t u (k, r)) ∘ chartFinv z Q ψ) y) (pQ q) μD :=
        ENNReal.toReal_mono hmul.1.eLpNorm_ne_top
          (eLpNorm_indicator_le _ hK_cl.measurableSet.nullMeasurableSet)
      exact hle_ind.trans (hmul.2.trans (mul_le_mul_of_nonneg_left hcomp_n (by positivity)))
    have heq_G : G_push k l = fun y ↦ ∑ r : Fin 3, (tsupport η).indicator (fun x ↦
        (((fderiv ℝ (chartFinv z Q ψ) x) (e3 l)) r : ℂ) *
          D2v_t (chartFinv z Q ψ x) (k, r)) y := by
      ext y; by_cases hK : y ∈ tsupport η <;> simp [G_push, hK]
    rw [heq_G]
    refine ⟨memLp_finsetSum Finset.univ fun r _ ↦ (hterm r).1, ?_⟩
    exact (lpNorm_sum_le (one_le_pQ hq) fun r ↦ (hterm r).1).trans
      ((Finset.sum_le_sum fun r _ ↦ (hterm r).2).trans_eq (by simp; ring))
  let Rrot (m : Fin 3) (x : Euclid3) : ℂ :=
    match m with
    | 0 => Dv_t (chartFinv z Q ψ x) 0 - (s_x 0 x : ℂ) * Dv_t (chartFinv z Q ψ x) 2
    | 1 => Dv_t (chartFinv z Q ψ x) 1 - (s_x 1 x : ℂ) * Dv_t (chartFinv z Q ψ x) 2
    | 2 => Dv_t (chartFinv z Q ψ x) 2
  let DRrot (m l : Fin 3) (x : Euclid3) : ℂ :=
    match m with
    | 0 => G_push 0 l x - ((s_x 0 x : ℂ) * G_push 2 l x +
        ((lineDeriv ℝ (s_x 0) x (e3 l) : ℝ) : ℂ) * Dv_t (chartFinv z Q ψ x) 2)
    | 1 => G_push 1 l x - ((s_x 1 x : ℂ) * G_push 2 l x +
        ((lineDeriv ℝ (s_x 1) x (e3 l) : ℝ) : ℂ) * Dv_t (chartFinv z Q ψ x) 2)
    | 2 => G_push 2 l x
  have hRrot_wk (m l : Fin 3) :
      HasComplexMultiIndexWeakDeriv D (unitMultiIndex l) (Rrot m) (DRrot m l) := by
    fin_cases m
    · exact (hpush_wk 0 l).sub
        (hasComplexWeakDeriv_lipschitz_mul_on hD (hs_lip 0) (hpush_wk 2 l))
    · exact (hpush_wk 1 l).sub
        (hasComplexWeakDeriv_lipschitz_mul_on hD (hs_lip 1) (hpush_wk 2 l))
    · exact hpush_wk 2 l
  have hDRrot_m (m l : Fin 3) : MemLp (DRrot m l) (pQ q) μD ∧
      lpNorm (DRrot m l) (pQ q) μD ≤
        (1 + L) * (3 * (1 + L) + M_lip) * (lpNorm Dv_t (pQ q) μHs + lpNorm D2v_t (pQ q) μHs) := by
    have hv0 : 0 ≤ lpNorm Dv_t (pQ q) μHs := ENNReal.toReal_nonneg
    have h20 : 0 ≤ lpNorm D2v_t (pQ q) μHs := ENNReal.toReal_nonneg
    fin_cases m
    · have ha := lpNorm_mul_real_le hL (hs_cont 0).aestronglyMeasurable
        (Eventually.of_forall (hs_bd 0)) (hG_push_m 2 l).1
      have ha' : lpNorm (fun x ↦ (s_x 0 x : ℂ) * G_push 2 l x) (pQ q) μD ≤
          L * (3 * (1 + L) * lpNorm D2v_t (pQ q) μHs) :=
        ha.2.trans (mul_le_mul_of_nonneg_left (hG_push_m 2 l).2 hL)
      have hb := memLp_lineDeriv_mul hD (hs_lip 0) (hDvt_push_m 2).1 l
      refine ⟨(hG_push_m 0 l).1.sub (ha.1.add hb.1), ?_⟩
      have htri := (lpNorm_sub_le (one_le_pQ hq) (hG_push_m 0 l).1 (ha.1.add hb.1)).trans
        (add_le_add le_rfl (lpNorm_add_le (one_le_pQ hq) ha.1 hb.1))
      have hb' : lpNorm (fun x ↦ ((lineDeriv ℝ (s_x 0) x
          (EuclideanSpace.single l (1 : ℝ)) : ℝ) : ℂ) *
          Dv_t (chartFinv z Q ψ x) 2) (pQ q) μD ≤
          (1 + L) * M_lip * lpNorm Dv_t (pQ q) μHs := by
        have h1 : lpNorm (fun x ↦ ((lineDeriv ℝ (s_x 0) x
            (EuclideanSpace.single l (1 : ℝ)) : ℝ) : ℂ) *
            Dv_t (chartFinv z Q ψ x) 2) (pQ q) μD ≤
            ((1 + L) * M_lip) * lpNorm (fun x ↦ Dv_t (chartFinv z Q ψ x) 2) (pQ q) μD := hb.2
        exact h1.trans (mul_le_mul_of_nonneg_left (hDvt_push_m 2).2 (by positivity))
      change lpNorm (G_push 0 l - ((fun x ↦ (s_x 0 x : ℂ) * G_push 2 l x) +
          (fun x ↦ ((lineDeriv ℝ (s_x 0) x (EuclideanSpace.single l (1 : ℝ)) : ℝ) : ℂ) *
            Dv_t (chartFinv z Q ψ x) 2))) (pQ q) μD ≤ _
      calc lpNorm (G_push 0 l - ((fun x ↦ (s_x 0 x : ℂ) * G_push 2 l x) +
              (fun x ↦ ((lineDeriv ℝ (s_x 0) x (EuclideanSpace.single l (1 : ℝ)) : ℝ) : ℂ) *
                Dv_t (chartFinv z Q ψ x) 2))) (pQ q) μD
          ≤ 3 * (1 + L) * lpNorm D2v_t (pQ q) μHs +
              (L * (3 * (1 + L) * lpNorm D2v_t (pQ q) μHs) +
                (1 + L) * M_lip * lpNorm Dv_t (pQ q) μHs) := by
            linarith [htri, (hG_push_m 0 l).2, ha', hb']
        _ = (1 + L) * (3 * (1 + L)) * lpNorm D2v_t (pQ q) μHs +
              (1 + L) * M_lip * lpNorm Dv_t (pQ q) μHs := by ring
        _ ≤ (1 + L) * (3 * (1 + L) + M_lip) * lpNorm D2v_t (pQ q) μHs +
              (1 + L) * (3 * (1 + L) + M_lip) * lpNorm Dv_t (pQ q) μHs :=
            add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h20)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hv0)
        _ = (1 + L) * (3 * (1 + L) + M_lip) *
              (lpNorm Dv_t (pQ q) μHs + lpNorm D2v_t (pQ q) μHs) := by ring
    · have ha := lpNorm_mul_real_le hL (hs_cont 1).aestronglyMeasurable
        (Eventually.of_forall (hs_bd 1)) (hG_push_m 2 l).1
      have ha' : lpNorm (fun x ↦ (s_x 1 x : ℂ) * G_push 2 l x) (pQ q) μD ≤
          L * (3 * (1 + L) * lpNorm D2v_t (pQ q) μHs) :=
        ha.2.trans (mul_le_mul_of_nonneg_left (hG_push_m 2 l).2 hL)
      have hb := memLp_lineDeriv_mul hD (hs_lip 1) (hDvt_push_m 2).1 l
      refine ⟨(hG_push_m 1 l).1.sub (ha.1.add hb.1), ?_⟩
      have htri := (lpNorm_sub_le (one_le_pQ hq) (hG_push_m 1 l).1 (ha.1.add hb.1)).trans
        (add_le_add le_rfl (lpNorm_add_le (one_le_pQ hq) ha.1 hb.1))
      have hb' : lpNorm (fun x ↦ ((lineDeriv ℝ (s_x 1) x
          (EuclideanSpace.single l (1 : ℝ)) : ℝ) : ℂ) *
          Dv_t (chartFinv z Q ψ x) 2) (pQ q) μD ≤
          (1 + L) * M_lip * lpNorm Dv_t (pQ q) μHs := by
        have h1 : lpNorm (fun x ↦ ((lineDeriv ℝ (s_x 1) x
            (EuclideanSpace.single l (1 : ℝ)) : ℝ) : ℂ) *
            Dv_t (chartFinv z Q ψ x) 2) (pQ q) μD ≤
            ((1 + L) * M_lip) * lpNorm (fun x ↦ Dv_t (chartFinv z Q ψ x) 2) (pQ q) μD := hb.2
        exact h1.trans (mul_le_mul_of_nonneg_left (hDvt_push_m 2).2 (by positivity))
      change lpNorm (G_push 1 l - ((fun x ↦ (s_x 1 x : ℂ) * G_push 2 l x) +
          (fun x ↦ ((lineDeriv ℝ (s_x 1) x (EuclideanSpace.single l (1 : ℝ)) : ℝ) : ℂ) *
            Dv_t (chartFinv z Q ψ x) 2))) (pQ q) μD ≤ _
      calc lpNorm (G_push 1 l - ((fun x ↦ (s_x 1 x : ℂ) * G_push 2 l x) +
              (fun x ↦ ((lineDeriv ℝ (s_x 1) x (EuclideanSpace.single l (1 : ℝ)) : ℝ) : ℂ) *
                Dv_t (chartFinv z Q ψ x) 2))) (pQ q) μD
          ≤ 3 * (1 + L) * lpNorm D2v_t (pQ q) μHs +
              (L * (3 * (1 + L) * lpNorm D2v_t (pQ q) μHs) +
                (1 + L) * M_lip * lpNorm Dv_t (pQ q) μHs) := by
            linarith [htri, (hG_push_m 1 l).2, ha', hb']
        _ = (1 + L) * (3 * (1 + L)) * lpNorm D2v_t (pQ q) μHs +
              (1 + L) * M_lip * lpNorm Dv_t (pQ q) μHs := by ring
        _ ≤ (1 + L) * (3 * (1 + L) + M_lip) * lpNorm D2v_t (pQ q) μHs +
              (1 + L) * (3 * (1 + L) + M_lip) * lpNorm Dv_t (pQ q) μHs :=
            add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h20)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hv0)
        _ = (1 + L) * (3 * (1 + L) + M_lip) *
              (lpNorm Dv_t (pQ q) μHs + lpNorm D2v_t (pQ q) μHs) := by ring
    · refine ⟨(hG_push_m 2 l).1, ?_⟩
      have hcoeff : 3 * (1 + L) ≤ (1 + L) * (3 * (1 + L) + M_lip) := by nlinarith [hL, hM]
      calc lpNorm (G_push 2 l) (pQ q) μD
          ≤ 3 * (1 + L) * lpNorm D2v_t (pQ q) μHs := (hG_push_m 2 l).2
        _ ≤ (1 + L) * (3 * (1 + L) + M_lip) * lpNorm D2v_t (pQ q) μHs :=
            mul_le_mul_of_nonneg_right hcoeff h20
        _ ≤ (1 + L) * (3 * (1 + L) + M_lip) *
              (lpNorm Dv_t (pQ q) μHs + lpNorm D2v_t (pQ q) μHs) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hv0) (by positivity)
  have hDw_eq (j : Fin 3) (x : Euclid3) :
      Dw x j = ∑ m : Fin 3, (Q (e3 m) j : ℂ) * Rrot m x := by
    let u := chartFinv z Q ψ x
    have hFu : chartF z Q ψ u = x := chartF_chartFinv z Q ψ x
    have hdot := orthogonal_dot_complex Q (fun r ↦ Dw x r) (fun r ↦ if r = j then 1 else 0)
    have hL_sum : ∑ r : Fin 3, Dw x r * (if r = j then (1 : ℂ) else 0) = Dw x j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr; simp [hr]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hR_e (m : Fin 3) :
        ∑ r : Fin 3, (Q (e3 m) r : ℂ) * (if r = j then (1 : ℂ) else 0) = (Q (e3 m) j : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr; simp [hr]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hRm (m : Fin 3) : ∑ r : Fin 3, (Q (e3 m) r : ℂ) * Dw x r = Rrot m x := by
      have h2 : Dv_t u 2 = ∑ r : Fin 3, (Q (e3 2) r : ℂ) * Dw x r := by
        rw [bentPullbackDv_apply, fderiv_chartF_e3 z Q hψ_cd, hFu]; simp [Dw]
      fin_cases m
      · have h0 : Dv_t u 0 = ∑ r : Fin 3, (Q (e3 0) r : ℂ) * Dw x r +
            (bentSlope ψ 0 u : ℂ) * ∑ r : Fin 3, (Q (e3 2) r : ℂ) * Dw x r := by
          rw [bentPullbackDv_apply, fderiv_chartF_e3 z Q hψ_cd, hFu]
          simp only [Dw, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Fin.sum_univ_three]; push_cast; ring
        change ∑ r : Fin 3, (Q (e3 0) r : ℂ) * Dw x r = Dv_t u 0 - (bentSlope ψ 0 u : ℂ) * Dv_t u 2
        rw [h0, h2]; ring
      · have h1 : Dv_t u 1 = ∑ r : Fin 3, (Q (e3 1) r : ℂ) * Dw x r +
            (bentSlope ψ 1 u : ℂ) * ∑ r : Fin 3, (Q (e3 2) r : ℂ) * Dw x r := by
          rw [bentPullbackDv_apply, fderiv_chartF_e3 z Q hψ_cd, hFu]
          simp only [Dw, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Fin.sum_univ_three]; push_cast; ring
        change ∑ r : Fin 3, (Q (e3 1) r : ℂ) * Dw x r = Dv_t u 1 - (bentSlope ψ 1 u : ℂ) * Dv_t u 2
        rw [h1, h2]; ring
      · exact h2.symm
    rw [hL_sum] at hdot; simp_rw [hR_e, hRm] at hdot
    rw [hdot]; exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  let D2w : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
    ∑ m : Fin 3, (Q (e3 m) p.1 : ℂ) * DRrot m p.2 x
  have hD2w_wk : HasWeakSpatialGradVec D Dw D2w := fun j l ↦ by
    have hc (m : Fin 3) := hasComplexWeakDeriv_real_const_mul (Q (e3 m) j) (hRrot_wk m l)
    exact hasComplexWeakDeriv_congr (((hc 0).add (hc 1)).add (hc 2))
      (fun x ↦ by
        change ((Q (e3 0) j : ℂ) * Rrot 0 x + (Q (e3 1) j : ℂ) * Rrot 1 x) +
          (Q (e3 2) j : ℂ) * Rrot 2 x = Dw x j
        rw [hDw_eq j x, Fin.sum_univ_three])
      (fun x ↦ by
        change ((Q (e3 0) j : ℂ) * DRrot 0 l x + (Q (e3 1) j : ℂ) * DRrot 1 l x) +
          (Q (e3 2) j : ℂ) * DRrot 2 l x = D2w x (j, l)
        simp [D2w, Fin.sum_univ_three])
  have hD2w_p (p : Fin 3 × Fin 3) : MemLp (fun x ↦ D2w x p) (pQ q) μD ∧
      lpNorm (fun x ↦ D2w x p) (pQ q) μD ≤
        3 * (1 + L) * (3 * (1 + L) + M_lip) *
          (lpNorm Dv_t (pQ q) μHs + lpNorm D2v_t (pQ q) μHs) := by
    have hQ_le (m : Fin 3) : |Q (e3 m) p.1| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (Q (e3 m)) p.1).trans (by simp [e3])
    have htm (m : Fin 3) := lpNorm_mul_real_le zero_le_one aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ hQ_le m) (hDRrot_m m p.2).1
    refine ⟨memLp_finsetSum Finset.univ fun m _ ↦ (htm m).1, ?_⟩
    exact (lpNorm_sum_le (one_le_pQ hq) fun m ↦ (htm m).1).trans
      ((Finset.sum_le_sum
        (g := fun _ ↦ (1 + L) * (3 * (1 + L) + M_lip) *
          (lpNorm Dv_t (pQ q) μHs + lpNorm D2v_t (pQ q) μHs))
        fun m _ ↦ (htm m).2.trans (by rw [one_mul]; exact (hDRrot_m m p.2).2)).trans_eq
          (by simp; ring))
  refine ⟨D2w, hD2w_wk, memLp_piLp_iff.mpr fun p ↦ (hD2w_p p).1, ?_⟩
  have hsum := lpNorm_piLp_le_sum (one_le_pQ hq) fun p : Fin 3 × Fin 3 ↦ (hD2w_p p).1
  refine hsum.trans ((Finset.sum_le_sum fun p _ ↦ (hD2w_p p).2).trans_eq ?_)
  have hcard : (Finset.univ : Finset (Fin 3 × Fin 3)).card = 9 := by decide
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num; ring

/-! ### Section 5: Public Boundary-Chart Localization Theorems -/

private lemma combine_boundary_resolvent_bound {K_hess C₁ Cpb lam : ℝ}
    (hK : 0 ≤ K_hess) (hC₁ : 0 < C₁) (hCpb : 0 < Cpb) (hlam1 : 1 ≤ lam)
    {nw nDw nD2w nu nDu nD2u nF nG nDG ng nv nDv : ℝ}
    (h0_u : 0 ≤ nu) (h0_Du : 0 ≤ nDu) (h0_D2u : 0 ≤ nD2u)
    (h0_g : 0 ≤ ng) (h0_v : 0 ≤ nv) (h0_Dv : 0 ≤ nDv)
    (hv_eq : nw = nu) (hDw_bd : nDw ≤ 12 * nDu)
    (hD2w_bd : nD2w ≤ K_hess * (nDu + nD2u))
    (hest : lam * nu + √lam * nDu + nD2u ≤ C₁ * (nF + √lam * nG + nDG))
    (hF_bd : nF ≤ Cpb * (ng + nv + nDv)) (hG_bd : nG ≤ Cpb * nv)
    (hDG_bd : nDG ≤ Cpb * (nv + nDv)) :
    lam * nw + √lam * nDw + nD2w ≤
      ((K_hess + 12) * (2 * C₁ * Cpb)) * (ng + (√lam + 1) * nv + nDv) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hsqrt1 : 1 ≤ √lam := Real.one_le_sqrt.mpr hlam1
  have hsqrt0 : 0 ≤ √lam := Real.sqrt_nonneg lam
  have hDu_le : nDu ≤ √lam * nDu := le_mul_of_one_le_left h0_Du hsqrt1
  have hA : 1 ≤ K_hess + 12 := by linarith
  have h1 : lam * nw ≤ (K_hess + 12) * (lam * nu) := by
    rw [hv_eq]; exact le_mul_of_one_le_left (mul_nonneg hlam_pos.le h0_u) hA
  have h2 : √lam * nDw + K_hess * nDu ≤ (K_hess + 12) * (√lam * nDu) := by
    have hDw' : √lam * nDw ≤ 12 * (√lam * nDu) :=
      (mul_le_mul_of_nonneg_left hDw_bd hsqrt0).trans_eq (by ring)
    have hM' : K_hess * nDu ≤ K_hess * (√lam * nDu) :=
      mul_le_mul_of_nonneg_left hDu_le hK
    linarith
  have h3 : K_hess * nD2u ≤ (K_hess + 12) * nD2u :=
    mul_le_mul_of_nonneg_right (by linarith) h0_D2u
  have hlhs : lam * nw + √lam * nDw + nD2w ≤
      (K_hess + 12) * (lam * nu + √lam * nDu + nD2u) := by linarith
  have hinner : nF + √lam * nG + nDG ≤ 2 * Cpb * (ng + (√lam + 1) * nv + nDv) := by
    have hG' : √lam * nG ≤ Cpb * (√lam * nv) :=
      (mul_le_mul_of_nonneg_left hG_bd hsqrt0).trans_eq (by ring)
    have hCg : 0 ≤ Cpb * ng := mul_nonneg hCpb.le h0_g
    have hCsv : 0 ≤ Cpb * (√lam * nv) := mul_nonneg hCpb.le (mul_nonneg hsqrt0 h0_v)
    have hCDv : 0 ≤ Cpb * nDv := mul_nonneg hCpb.le h0_Dv
    linarith [hF_bd, hG', hDG_bd, hCg, hCsv, hCDv]
  have hrhs : C₁ * (nF + √lam * nG + nDG) ≤
      (2 * C₁ * Cpb) * (ng + (√lam + 1) * nv + nDv) :=
    (mul_le_mul_of_nonneg_left hinner hC₁.le).trans_eq (by ring)
  calc lam * nw + √lam * nDw + nD2w
      ≤ (K_hess + 12) * (lam * nu + √lam * nDu + nD2u) := hlhs
    _ ≤ (K_hess + 12) * (C₁ * (nF + √lam * nG + nDG)) :=
        mul_le_mul_of_nonneg_left hest (by positivity)
    _ ≤ (K_hess + 12) * ((2 * C₁ * Cpb) * (ng + (√lam + 1) * nv + nDv)) :=
        mul_le_mul_of_nonneg_left hrhs (by positivity)
    _ = ((K_hess + 12) * (2 * C₁ * Cpb)) * (ng + (√lam + 1) * nv + nDv) := by ring

/-- **$H^1 \to H^2$ boundary localization with resolvent estimate ($q = 2$).**
On a zero-slope $C^{1,1}$ boundary chart `(z, Q, ρ, M_lip, ψ)` whose slope satisfies the smallness
threshold of `exists_bentHalfSpace_neumann_resolvent (q := 2)` and `≤ 1 / 4`, for any smooth
cutoff `η ∈ C_c^∞(B(z, ρ / 2))` and sufficiently large `lam ≥ lam₀`, the localized piece
`w = η v` of any $H^1(\Omega_R)$ weak solution to `IsTruncatedNeumannResolvent ΩR lam g v Dv`
has $L^2(\Omega_R)$ weak second derivatives `D2w` satisfying the sharp resolvent bound. -/
theorem boundary_neumann_localize_h2 {Ω : Set Euclid3} {R : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ρ M_lip : ℝ) (ψ : Euc2 → ℝ),
        0 < ρ → 0 < M_lip → ContDiff ℝ 1 ψ →
        (∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε₀) →
        (∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖) →
        (∀ y : Euclid3, ‖y‖ < ρ →
          (z + Q y ∈ truncatedDomain Ω R ↔ ψ (tangentialCoord y) < verticalCoord y)) →
        ∀ (η : Euclid3 → ℝ), IsSmoothCompactSupportedOn (ball z (ρ / 2)) η →
        ∃ (C lam₀ : ℝ), 0 < C ∧ 0 < lam₀ ∧
          ∀ (lam : ℝ), lam₀ ≤ lam →
          ∀ (g v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C),
            IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam g v Dv →
            MemLp g (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)) →
            MemLp v (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)) →
            MemLp Dv (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)) →
            let ΩR := truncatedDomain Ω R
            let μΩ := volume.restrict ΩR
            let w : Euclid3 → ℂ := fun x ↦ (η x : ℂ) * v x
            let Dw : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
              (η x : ℂ) * Dv x k + v x * (partialDerivReal k η x : ℂ)
            ∃ D2w : Euclid3 → Mat3C,
              HasWeakSpatialGradVec ΩR Dw D2w ∧
              MemLp D2w (ENNReal.ofReal 2) μΩ ∧
              lam * lpNorm w (ENNReal.ofReal 2) μΩ +
                √lam * lpNorm Dw (ENNReal.ofReal 2) μΩ +
                lpNorm D2w (ENNReal.ofReal 2) μΩ ≤
                C * (lpNorm g (ENNReal.ofReal 2) μΩ +
                  (√lam + 1) * lpNorm v (ENNReal.ofReal 2) μΩ +
                  lpNorm Dv (ENNReal.ofReal 2) μΩ) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, hbent⟩ :=
    exists_bentHalfSpace_neumann_resolvent (q := 2) (by norm_num)
  refine ⟨min (1 / 4) ε₁, lt_min (by norm_num) hε₁,
    fun z Q ρ M_lip ψ hρ hM hψ_cd hDψ_bd hDψ_lip hmatch η hη ↦ ?_⟩
  have hDψ_q : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1 / 4 := fun y' ↦
    (hDψ_bd y').trans (min_le_left _ _)
  have hDψ_1 : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1 := fun y' ↦
    (hDψ_q y').trans (by norm_num)
  have hDψ_e1 : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε₁ := fun y' ↦
    (hDψ_bd y').trans (min_le_right _ _)
  obtain ⟨lam₁, hlam₁_pos, hsolve⟩ := hbent M_lip hM
  have hΩR_open : IsOpen (truncatedDomain Ω R) := by
    obtain ⟨_, _, hbdry⟩ := hasCkHolderBoundary_truncatedDomain hΩ hR hcompl
    exact hbdry.isOpen
  have hsol_zero : IsTruncatedNeumannResolvent (truncatedDomain Ω R) 1 0 0 0 :=
    isTruncatedNeumannResolvent_zero hΩR_open 1
  obtain ⟨_, _, _, _, _, _, Cpb, hCpb_pos, hpb_bd⟩ :=
    boundary_chart_bent_pullback hΩ hR hcompl (q := 2) (by norm_num) hρ hM hψ_cd
      hDψ_1 hDψ_lip hmatch hη hsol_zero MemLp.zero MemLp.zero MemLp.zero
  let K_hess : ℝ := 27 * (1 + 1) * (3 * (1 + 1) + M_lip)
  let C : ℝ := (K_hess + 12) * (2 * C₁ * Cpb)
  refine ⟨C, max 1 lam₁, by positivity, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun lam hlam g v Dv hsol hg hv hDv ↦ ?_⟩
  intro ΩR μΩ w Dw
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left 1 lam₁).trans hlam)
  have hlam_ge1 : 1 ≤ lam := (le_max_left 1 lam₁).trans hlam
  have hlam_ge : lam₁ ≤ lam := (le_max_right 1 lam₁).trans hlam
  obtain ⟨hbent_sol, hvt_m, hDvt_m, hFt_m, hGt_m, hDGt_m, _⟩ :=
    boundary_chart_bent_pullback hΩ hR hcompl (q := 2) (by norm_num) hρ hM hψ_cd
      hDψ_1 hDψ_lip hmatch hη hsol hg hv hDv
  obtain ⟨hF_bd, hG_bd, hDG_bd, hv_eq, hDw_bd⟩ := hpb_bd g v Dv hg hv hDv
  obtain ⟨u, Du, D2u, _, hD2u_wk, _, hu_m, hDu_m, hD2u_m, hu_sol, hu_est⟩ :=
    hsolve ψ hψ_cd hDψ_e1 hDψ_lip lam hlam_ge _ _ _ hFt_m hGt_m hDGt_m hbent_sol.2.1
  have hdiff_sol : IsBentHalfSpaceNeumann ψ lam 0 0 0
      (bentPullbackV z Q ψ η v - u) (bentPullbackDv z Q ψ η v Dv - Du) := by
    refine ⟨fun k ↦ (hbent_sol.1 k).sub (hu_sol.1 k),
      fun k ↦ ⟨⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun φ _ ↦ by simp⟩,
        ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun φ _ ↦ by simp⟩⟩,
      fun φ hφ ↦ ?_⟩
    have h1 := hbent_sol.2.2 φ hφ
    have h2 := hu_sol.2.2 φ hφ
    have hsm_q' {χ' : Euclid3 → ℝ} (hχ' : IsSmoothCompactSupportedOn Set.univ χ') :
        MemLp (fun x ↦ (χ' x : ℂ)) (pQ (2 / (2 - 1))) μHs :=
      (Complex.ofRealCLM.comp_memLp'
        (hχ'.2.1.continuous.memLp_of_hasCompactSupport hχ'.1)).mono_measure Measure.restrict_le_self
    have hint_form {f : Euclid3 → ℂ} {Df : Euclid3 → Vec3C}
        (hf : MemLp f (pQ 2) μHs) (hDf : MemLp Df (pQ 2) μHs) :
        Integrable (fun x ↦ (lam : ℂ) * f x * (φ x : ℂ) +
          ∑ k : Fin 3, Df x k * (partialDerivReal k φ x : ℂ) +
          ∑ j : Fin 3, ∑ k : Fin 3,
            (bentCoeff ψ j k x : ℂ) * Df x k * (partialDerivReal j φ x : ℂ)) μHs := by
      have hi1 := integrable_mul_lp (q := 2) (by norm_num) (hf.const_mul (lam : ℂ)) (hsm_q' hφ)
      have hi2 := integrable_finsetSum Finset.univ fun k _ ↦
        integrable_mul_lp (q := 2) (by norm_num)
          (memLp_piLp_apply hDf k) (hsm_q' (hφ.partialDerivReal k))
      have hi3 := integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ by
          have hsc (α : Fin 2) : Continuous (bentSlope ψ α) :=
            ((ContinuousLinearMap.apply ℝ ℝ (e2 α)).continuous.comp
              ((hψ_cd.continuous_fderiv one_ne_zero).comp (tanCLM.continuous.congr tanCLM_apply)))
          have hbc : Continuous (bentCoeff ψ j k) := by
            fin_cases j <;> fin_cases k
            · exact continuous_const
            · exact continuous_const
            · exact (hsc 0).neg
            · exact continuous_const
            · exact continuous_const
            · exact (hsc 1).neg
            · exact (hsc 0).neg
            · exact (hsc 1).neg
            · exact ((hsc 0).pow 2).add ((hsc 1).pow 2)
          have hsb (α : Fin 2) (x : Euclid3) : |bentSlope ψ α x| ≤ 1 := by
            change |fderiv ℝ ψ (tangentialCoord x) (e2 α)| ≤ 1
            rw [← Real.norm_eq_abs]
            exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa [e2] using hDψ_1 _)
          have hbbd (x : Euclid3) : |bentCoeff ψ j k x| ≤ 2 := by
            fin_cases j <;> fin_cases k
            · change |(0 : ℝ)| ≤ 2; norm_num
            · change |(0 : ℝ)| ≤ 2; norm_num
            · change |-bentSlope ψ 0 x| ≤ 2; rw [abs_neg]; linarith [hsb 0 x]
            · change |(0 : ℝ)| ≤ 2; norm_num
            · change |(0 : ℝ)| ≤ 2; norm_num
            · change |-bentSlope ψ 1 x| ≤ 2; rw [abs_neg]; linarith [hsb 1 x]
            · change |-bentSlope ψ 0 x| ≤ 2; rw [abs_neg]; linarith [hsb 0 x]
            · change |-bentSlope ψ 1 x| ≤ 2; rw [abs_neg]; linarith [hsb 1 x]
            · change |(bentSlope ψ 0 x) ^ 2 + (bentSlope ψ 1 x) ^ 2| ≤ 2
              rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
              nlinarith [sq_abs (bentSlope ψ 0 x), sq_abs (bentSlope ψ 1 x),
                abs_nonneg (bentSlope ψ 0 x), abs_nonneg (bentSlope ψ 1 x), hsb 0 x, hsb 1 x]
          exact integrable_mul_lp (q := 2) (by norm_num)
            (lpNorm_mul_real_le (by norm_num) hbc.aestronglyMeasurable
              (Eventually.of_forall hbbd) (memLp_piLp_apply hDf k)).1
            (hsm_q' (hφ.partialDerivReal j))
      exact (hi1.add hi2).add hi3
    have hsp : (fun x ↦ (lam : ℂ) * (bentPullbackV z Q ψ η v - u) x * (φ x : ℂ) +
        ∑ k : Fin 3, (bentPullbackDv z Q ψ η v Dv - Du) x k * (partialDerivReal k φ x : ℂ) +
        ∑ j : Fin 3, ∑ k : Fin 3, (bentCoeff ψ j k x : ℂ) *
          (bentPullbackDv z Q ψ η v Dv - Du) x k * (partialDerivReal j φ x : ℂ)) =
        fun x ↦ ((lam : ℂ) * bentPullbackV z Q ψ η v x * (φ x : ℂ) +
          ∑ k : Fin 3, bentPullbackDv z Q ψ η v Dv x k * (partialDerivReal k φ x : ℂ) +
          ∑ j : Fin 3, ∑ k : Fin 3, (bentCoeff ψ j k x : ℂ) *
            bentPullbackDv z Q ψ η v Dv x k * (partialDerivReal j φ x : ℂ)) -
        ((lam : ℂ) * u x * (φ x : ℂ) +
          ∑ k : Fin 3, Du x k * (partialDerivReal k φ x : ℂ) +
          ∑ j : Fin 3, ∑ k : Fin 3, (bentCoeff ψ j k x : ℂ) * Du x k *
            (partialDerivReal j φ x : ℂ)) := by
      ext x; simp only [Pi.sub_apply, PiLp.sub_apply, Fin.sum_univ_three]; ring
    rw [hsp, integral_sub (hint_form hvt_m hDvt_m) (hint_form hu_m hDu_m), h1, h2, sub_self]
    simp
  obtain ⟨hv_eq_u, hDv_eq_Du⟩ := bentHalfSpace_h1_unique hlam_pos hψ_cd hDψ_q
    (by simpa only [pQ, ENNReal.ofReal_ofNat] using hvt_m.sub hu_m)
    (by simpa only [pQ, ENNReal.ofReal_ofNat] using hDvt_m.sub hDu_m) hdiff_sol
  have hvt_ae : bentPullbackV z Q ψ η v =ᵐ[μHs] u :=
    hv_eq_u.mono fun x hx ↦ sub_eq_zero.mp hx
  have hDvt_ae : bentPullbackDv z Q ψ η v Dv =ᵐ[μHs] Du :=
    hDv_eq_Du.mono fun x hx ↦ sub_eq_zero.mp hx
  have hD2vt_wk : HasWeakSpatialGradVec halfSpace3 (bentPullbackDv z Q ψ η v Dv) D2u :=
    fun k l ↦ by
      have hae_k : (fun x ↦ bentPullbackDv z Q ψ η v Dv x k) =ᵐ[μHs] (fun x ↦ Du x k) :=
        hDvt_ae.mono fun x hx ↦ congrArg (fun p : Vec3C ↦ p k) hx
      have hpart {fr1 fr2 gr : Euclid3 → ℝ} (hae : fr1 =ᵐ[μHs] fr2)
          (h : HasMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l) fr2 gr) :
          HasMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l) fr1 gr :=
        ⟨LocallyIntegrableOn.congr hae.symm h.1, h.2.1, fun φ hφ ↦
          (integral_congr_ae (hae.mono fun x hx ↦ by rw [hx])).trans (h.2.2 φ hφ)⟩
      exact ⟨hpart (hae_k.mono fun x hx ↦ congrArg Complex.re hx) (hD2u_wk k l).1,
        hpart (hae_k.mono fun x hx ↦ congrArg Complex.im hx) (hD2u_wk k l).2⟩
  obtain ⟨D2w, hD2w_wk, hD2w_m, hD2w_bd⟩ :=
    boundary_chart_pushforward_hess hΩR_open (q := 2) (by norm_num) hρ zero_le_one hM hψ_cd hDψ_1
      hDψ_lip hmatch hη hD2vt_wk hDvt_m hD2u_m
  refine ⟨D2w, hD2w_wk, hD2w_m, ?_⟩
  have hn_v : lpNorm (bentPullbackV z Q ψ η v) (pQ 2) μHs = lpNorm u (pQ 2) μHs :=
    MeasureTheory.lpNorm_congr_ae hvt_ae
  have hn_Dv : lpNorm (bentPullbackDv z Q ψ η v Dv) (pQ 2) μHs = lpNorm Du (pQ 2) μHs :=
    MeasureTheory.lpNorm_congr_ae hDvt_ae
  rw [hn_v] at hv_eq
  rw [hn_Dv] at hDw_bd hD2w_bd
  exact combine_boundary_resolvent_bound (by positivity : 0 ≤ K_hess) hC₁ hCpb_pos hlam_ge1
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hv_eq hDw_bd hD2w_bd hu_est hF_bd hG_bd hDG_bd

/-- **$W^{2,p} \cap W^{1,r} \to W^{2,r}$ boundary regularity upgrade.**
On a zero-slope $C^{1,1}$ boundary chart with slope below the compatibility threshold of
`exists_bentHalfSpace_neumann_compat hp hr`, if `(v, Dv, D2v)` solves the truncated Neumann
resolvent equation in $W^{2,p}(\Omega_R)$ with `g, v, Dv ∈ L^r(ΩR)` and `lam ≥ lam₀`, then the
localized piece `w = η v` has weak second derivatives `D2w ∈ L^r(ΩR)`. -/
theorem boundary_neumann_localize_compat {Ω : Set Euclid3} {R p r : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hp : 1 < p) (hr : 1 < r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ρ M_lip : ℝ) (ψ : Euc2 → ℝ),
        0 < ρ → 0 < M_lip → ContDiff ℝ 1 ψ →
        (∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε₀) →
        (∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖) →
        (∀ y : Euclid3, ‖y‖ < ρ →
          (z + Q y ∈ truncatedDomain Ω R ↔ ψ (tangentialCoord y) < verticalCoord y)) →
        ∀ (η : Euclid3 → ℝ), IsSmoothCompactSupportedOn (ball z (ρ / 2)) η →
        ∃ lam₀ : ℝ, 0 < lam₀ ∧
          ∀ (lam : ℝ), lam₀ ≤ lam →
          ∀ (g v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
            IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam g v Dv →
            HasWeakSpatialGradVec (truncatedDomain Ω R) Dv D2v →
            MemLp g (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)) →
            MemLp v (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)) →
            MemLp Dv (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)) →
            MemLp D2v (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)) →
            MemLp g (ENNReal.ofReal r) (volume.restrict (truncatedDomain Ω R)) →
            MemLp v (ENNReal.ofReal r) (volume.restrict (truncatedDomain Ω R)) →
            MemLp Dv (ENNReal.ofReal r) (volume.restrict (truncatedDomain Ω R)) →
            let ΩR := truncatedDomain Ω R
            let Dw : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
              (η x : ℂ) * Dv x k + v x * (partialDerivReal k η x : ℂ)
            ∃ D2w : Euclid3 → Mat3C,
              HasWeakSpatialGradVec ΩR Dw D2w ∧
              MemLp D2w (ENNReal.ofReal r) (volume.restrict ΩR) := by
  obtain ⟨ε₁, hε₁, hcompat⟩ := exists_bentHalfSpace_neumann_compat hp hr
  refine ⟨min 1 ε₁, lt_min zero_lt_one hε₁,
    fun z Q ρ M_lip ψ hρ hM hψ_cd hDψ_bd hDψ_lip hmatch η hη ↦ ?_⟩
  have hDψ_1 : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1 := fun y' ↦
    (hDψ_bd y').trans (min_le_left _ _)
  have hDψ_e1 : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε₁ := fun y' ↦
    (hDψ_bd y').trans (min_le_right _ _)
  obtain ⟨lam₁, hlam₁_pos, hupg⟩ := hcompat M_lip hM
  have hΩR_open : IsOpen (truncatedDomain Ω R) := by
    obtain ⟨_, _, hbdry⟩ := hasCkHolderBoundary_truncatedDomain hΩ hR hcompl
    exact hbdry.isOpen
  refine ⟨lam₁, hlam₁_pos,
    fun lam hlam g v Dv D2v hsol hD2v_wk hgp hvp hDvp hD2vp hgr hvr hDvr ↦ ?_⟩
  obtain ⟨hbent_sol, hvp_t, hDvp_t, hFp_t, hGp_t, hDGp_t, _⟩ :=
    boundary_chart_bent_pullback hΩ hR hcompl hp hρ hM hψ_cd
      hDψ_1 hDψ_lip hmatch hη hsol hgp hvp hDvp
  obtain ⟨_, hvr_t, hDvr_t, hFr_t, hGr_t, hDGr_t, _⟩ :=
    boundary_chart_bent_pullback hΩ hR hcompl hr hρ hM hψ_cd
      hDψ_1 hDψ_lip hmatch hη hsol hgr hvr hDvr
  obtain ⟨D2v_t, hD2vt_wk, hD2vt_2nd, hD2vt_p⟩ :=
    boundary_chart_pullback_hess hΩR_open hρ zero_le_one hM hψ_cd hDψ_1 hDψ_lip hmatch hη
      hsol.hasWeakGrad hD2v_wk hvp hDvp hD2vp
  have hupg_res := hupg ψ hψ_cd hDψ_e1 hDψ_lip lam hlam _ _ _ _ _ _
    hFp_t hGp_t hDGp_t hFr_t hGr_t hDGr_t hvp_t hDvp_t hD2vt_p hD2vt_wk hD2vt_2nd hbent_sol
  obtain ⟨D2w, hD2w_wk, hD2w_m, _⟩ :=
    boundary_chart_pushforward_hess hΩR_open hr.le hρ zero_le_one hM hψ_cd hDψ_1 hDψ_lip hmatch hη
      hD2vt_wk hDvr_t hupg_res.2.2
  exact ⟨D2w, hD2w_wk, hD2w_m⟩

/-- **$W^{2,q}$ boundary-chart a priori resolvent estimate ($1 < q < \infty$).**
On a zero-slope $C^{1,1}$ boundary chart with slope below the threshold of
`exists_bentHalfSpace_neumann_apriori hq`, for any smooth cutoff `η ∈ C_c^∞(B(z, ρ / 2))` and
sufficiently large `lam ≥ lam₀`, the localized piece `w = η v` of any $W^{2,q}(\Omega_R)$
solution satisfies the sharp resolvent bound with lower-order commutator terms on the RHS. -/
theorem boundary_neumann_localize_apriori {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ρ M_lip : ℝ) (ψ : Euc2 → ℝ),
        0 < ρ → 0 < M_lip → ContDiff ℝ 1 ψ →
        (∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε₀) →
        (∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖) →
        (∀ y : Euclid3, ‖y‖ < ρ →
          (z + Q y ∈ truncatedDomain Ω R ↔ ψ (tangentialCoord y) < verticalCoord y)) →
        ∀ (η : Euclid3 → ℝ), IsSmoothCompactSupportedOn (ball z (ρ / 2)) η →
        ∃ (C lam₀ : ℝ), 0 < C ∧ 0 < lam₀ ∧
          ∀ (lam : ℝ), lam₀ ≤ lam →
          ∀ (g v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
            IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam g v Dv →
            HasWeakSpatialGradVec (truncatedDomain Ω R) Dv D2v →
            MemLp g (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) →
            MemLp v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) →
            MemLp Dv (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) →
            MemLp D2v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) →
            let ΩR := truncatedDomain Ω R
            let μΩ := volume.restrict ΩR
            let w : Euclid3 → ℂ := fun x ↦ (η x : ℂ) * v x
            let Dw : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
              (η x : ℂ) * Dv x k + v x * (partialDerivReal k η x : ℂ)
            ∃ D2w : Euclid3 → Mat3C,
              HasWeakSpatialGradVec ΩR Dw D2w ∧
              MemLp D2w (ENNReal.ofReal q) μΩ ∧
              lam * lpNorm w (ENNReal.ofReal q) μΩ +
                √lam * lpNorm Dw (ENNReal.ofReal q) μΩ +
                lpNorm D2w (ENNReal.ofReal q) μΩ ≤
                C * (lpNorm g (ENNReal.ofReal q) μΩ +
                  (√lam + 1) * lpNorm v (ENNReal.ofReal q) μΩ +
                  lpNorm Dv (ENNReal.ofReal q) μΩ) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, hap⟩ := exists_bentHalfSpace_neumann_apriori hq
  refine ⟨min 1 ε₁, lt_min zero_lt_one hε₁,
    fun z Q ρ M_lip ψ hρ hM hψ_cd hDψ_bd hDψ_lip hmatch η hη ↦ ?_⟩
  have hDψ_1 : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1 := fun y' ↦
    (hDψ_bd y').trans (min_le_left _ _)
  have hDψ_e1 : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε₁ := fun y' ↦
    (hDψ_bd y').trans (min_le_right _ _)
  obtain ⟨lam₁, hlam₁_pos, hbound⟩ := hap M_lip hM
  have hΩR_open : IsOpen (truncatedDomain Ω R) := by
    obtain ⟨_, _, hbdry⟩ := hasCkHolderBoundary_truncatedDomain hΩ hR hcompl
    exact hbdry.isOpen
  have hsol_zero : IsTruncatedNeumannResolvent (truncatedDomain Ω R) 1 0 0 0 :=
    isTruncatedNeumannResolvent_zero hΩR_open 1
  obtain ⟨_, _, _, _, _, _, Cpb, hCpb_pos, hpb_bd⟩ :=
    boundary_chart_bent_pullback hΩ hR hcompl hq hρ hM hψ_cd
      hDψ_1 hDψ_lip hmatch hη hsol_zero MemLp.zero MemLp.zero MemLp.zero
  let K_hess : ℝ := 27 * (1 + 1) * (3 * (1 + 1) + M_lip)
  let C : ℝ := (K_hess + 12) * (2 * C₁ * Cpb)
  refine ⟨C, max 1 lam₁, by positivity, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun lam hlam g v Dv D2v hsol hD2v_wk hg hv hDv hD2v ↦ ?_⟩
  intro ΩR μΩ w Dw
  have hlam_ge1 : 1 ≤ lam := (le_max_left 1 lam₁).trans hlam
  have hlam_ge : lam₁ ≤ lam := (le_max_right 1 lam₁).trans hlam
  obtain ⟨hbent_sol, hvt_m, hDvt_m, hFt_m, hGt_m, hDGt_m, _⟩ :=
    boundary_chart_bent_pullback hΩ hR hcompl hq hρ hM hψ_cd
      hDψ_1 hDψ_lip hmatch hη hsol hg hv hDv
  obtain ⟨hF_bd, hG_bd, hDG_bd, hv_eq, hDw_bd⟩ := hpb_bd g v Dv hg hv hDv
  obtain ⟨D2v_t, hD2vt_wk, hD2vt_2nd, hD2vt_m⟩ :=
    boundary_chart_pullback_hess hΩR_open hρ zero_le_one hM hψ_cd hDψ_1 hDψ_lip hmatch hη
      hsol.hasWeakGrad hD2v_wk hv hDv hD2v
  have hest := hbound ψ hψ_cd hDψ_e1 hDψ_lip lam hlam_ge _ _ _ _ _ _
    hFt_m hGt_m hDGt_m hvt_m hDvt_m hD2vt_m hD2vt_wk hD2vt_2nd hbent_sol
  obtain ⟨D2w, hD2w_wk, hD2w_m, hD2w_bd⟩ :=
    boundary_chart_pushforward_hess hΩR_open hq.le hρ zero_le_one hM hψ_cd hDψ_1 hDψ_lip hmatch hη
      hD2vt_wk hDvt_m hD2vt_m
  exact ⟨D2w, hD2w_wk, hD2w_m,
    combine_boundary_resolvent_bound (by positivity : 0 ≤ K_hess) hC₁ hCpb_pos hlam_ge1
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      hv_eq hDw_bd hD2w_bd hest hF_bd hG_bd hDG_bd⟩

end BoundaryNeumann

end PaperLib.Analysis.StokesOseenExterior.TruncatedStokes

end
