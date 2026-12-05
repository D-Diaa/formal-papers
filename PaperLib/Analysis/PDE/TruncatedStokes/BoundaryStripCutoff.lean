/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.BentNeumann
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.RotatedChart
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.TruncatedCompactness

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.Sobolev.LipschitzSmoothDensity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Trace.HalfSpace
import TauCeti.Analysis.Sobolev.Trace.Hyperplane
import TauCeti.Analysis.Sobolev.Trace.Strip
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Truncated-Domain Neumann Setup, Smooth Density, and Boundary-Strip Cutoff

This module supplies the weak truncated-domain Neumann resolvent predicate (including openness of
the domain and local integrability up to the boundary), the truncated-domain specialization of
$C_c^\infty(\mathbb{R}^3)$ density in $W^{1,r}(\Omega_R)$ derived from the general $n$-dimensional
Lipschitz-domain density theorem in `PaperLib.Analysis.Sobolev.LipschitzSmoothDensity`,
$W^{1,q'}(\Omega_R)$ weak testing, the pointwise a.e. PDE from weak Hessians, chart-flattening
diffeomorphism properties, and the $O(\delta^{1/r})$ boundary-strip cutoff estimate
`PaperLib.Analysis.PDE.exists_boundaryStrip_cutoff_bound` for scalar and vector $W^{1,r}(\Omega_R)$
fields on bounded truncated $C^{1,1}$ exterior domains $\Omega_R = \Omega \cap B(0, R)$.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Analysis.PDE.IsTruncatedNeumannResolvent`: weak variational Neumann resolvent
  $(\lambda - \Delta) v = g$ with $\partial_\nu v = 0$ on an open domain $D \subseteq \mathbb{R}^3$
  with local integrability of $g$, $v$, and $Dv$ up to $\partial D$.
* `PaperLib.Analysis.PDE.chartF`, `PaperLib.Analysis.PDE.chartFinv`: boundary-chart flattening
  diffeomorphism and its inverse.

## Main results

* `PaperLib.Analysis.PDE.exists_smooth_approx_w1p_real_truncatedDomain`: $C_c^\infty(\mathbb{R}^3)$
  density in $W^{1,r}(\Omega_R)$ derived as a corollary of general $n$-dimensional Lipschitz-domain
  smooth density.
* `PaperLib.Analysis.PDE.isTruncatedNeumannResolvent_test_w1p`: extension of the weak Neumann
  resolvent identity to complex test pairs in $W^{1,q'}(\Omega_R)$.
* `PaperLib.Analysis.PDE.hasWeakDeriv_second_of_hasWeakSpatialGradVec` and
  `PaperLib.Analysis.PDE.ae_pde_of_isTruncatedNeumannResolvent`: second-order weak derivatives and
  pointwise a.e. elliptic PDE $(\lambda - \Delta) v = g$ on $D$.
* `PaperLib.Analysis.PDE.chart_diffeo_props`: bijectivity, measure preservation, Lipschitz bounds,
  and Fr\'echet derivatives of `(chartF, chartFinv)`.
* `PaperLib.Analysis.PDE.exists_boundaryStrip_cutoff_bound`: simultaneous $O(\delta^{1/r})$
  boundary-strip cutoff estimate for scalar and vector $W^{1,r}(\Omega_R)$ fields.

## References

* Y. Shibata and S. Shimizu, *On the $L_p$-$L_q$ maximal regularity of the Neumann problem for the
  Stokes equations in a bounded domain*, J. Reine Angew. Math. **615** (2008), 157–209,
  doi:10.1515/crelle.2008.013.
* W. Borchers and H. Sohr, *On the equations $\mathrm{rot}\, v = g$ and $\mathrm{div}\, u = f$ with
  zero boundary conditions*, Hokkaido Math. J. **19** (1990), no. 1, 67–87,
  doi:10.14492/hokmj/1381517172.
* R. Farwig and H. Sohr, *Generalized resolvent estimates for the Stokes system in bounded and
  unbounded domains*, J. Math. Soc. Japan **46** (1994), no. 4, 607–643,
  doi:10.2969/jmsj/04640607.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  American Mathematical Society, 2010, doi:10.1090/gsm/019.
* W. P. Ziemer, *Weakly Differentiable Functions*, Graduate Texts in Mathematics **120**,
  Springer, 1989, doi:10.1007/978-1-4612-1015-3.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter _root_.MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open PaperLib.Analysis.Sobolev
open scoped ContDiff Distributions ENNReal Gradient
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Section 1: Weak Neumann Predicate, $W^{1,r}(\Omega_R)$ Smooth Density, and Pointwise PDE -/

section TruncatedNeumannSetup

/-- Weak variational Neumann resolvent $(\lambda - \Delta) v = g$ with $\partial_\nu v = 0$ on an
open domain $D \subseteq \mathbb{R}^3$. Requiring `IsOpen D` together with local integrability of
`g`, `v`, and `Dv` with respect to `volume.restrict D` (equivalently integrability on `D ∩ K` for
every compact set `K ⊆ ℝ³`) guarantees that both Bochner integrals against every
$\varphi \in C_c^\infty(\mathbb{R}^3)$ are well-defined up to $\partial D$. -/
structure IsTruncatedNeumannResolvent (D : Set Euclid3) (lam : ℝ)
    (g v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) : Prop where
  /-- The spatial domain $D \subseteq \mathbb{R}^3$ is open. -/
  isOpen : IsOpen D
  /-- Weak first-order spatial gradient $Dv$ of $v$ on $D$. -/
  hasWeakGrad : HasWeakGradScalarOn D v Dv
  /-- Local integrability of $g$ up to $\partial D$ (integrable on $D \cap K$ for compact $K$). -/
  locallyIntegrable_g : LocallyIntegrable g (volume.restrict D)
  /-- Local integrability of $v$ up to $\partial D$ (integrable on $D \cap K$ for compact $K$). -/
  locallyIntegrable_v : LocallyIntegrable v (volume.restrict D)
  /-- Local integrability of $Dv$ up to $\partial D$ (integrable on $D \cap K$ for compact $K$). -/
  locallyIntegrable_Dv : LocallyIntegrable Dv (volume.restrict D)
  /-- Weak variational Neumann identity against globally supported smooth test functions. -/
  weak_eq : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
    ∫ x in D, ((lam : ℂ) * v x * (φ x : ℂ) +
      ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ)) =
    ∫ x in D, g x * (φ x : ℂ)

/-- The zero field $(0, 0)$ solves the homogeneous weak Neumann resolvent problem on any open
domain $D \subseteq \mathbb{R}^3$. -/
lemma isTruncatedNeumannResolvent_zero {D : Set Euclid3} (hD : IsOpen D) (lam : ℝ) :
    IsTruncatedNeumannResolvent D lam 0 0 0 where
  isOpen := hD
  hasWeakGrad := fun _ ↦ ⟨hasMultiIndexWeakDeriv_zero_fun _ _, hasMultiIndexWeakDeriv_zero_fun _ _⟩
  locallyIntegrable_g := locallyIntegrable_const 0
  locallyIntegrable_v := locallyIntegrable_const 0
  locallyIntegrable_Dv := locallyIntegrable_const 0
  weak_eq := fun _ _ ↦ by simp

/-- Every `IsTruncatedNeumannResolvent` solution has `g`, `v`, and `Dv` integrable on `D ∩ K` for
every compact set `K ⊆ ℝ³`. -/
lemma IsTruncatedNeumannResolvent.integrableOn_inter_compact {D : Set Euclid3} {lam : ℝ}
    {g v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hsol : IsTruncatedNeumannResolvent D lam g v Dv) {K : Set Euclid3} (hK : IsCompact K) :
    IntegrableOn g (D ∩ K) volume ∧ IntegrableOn v (D ∩ K) volume ∧
      IntegrableOn Dv (D ∩ K) volume := by
  have hconv {E : Type} [NormedAddCommGroup E] {f : Euclid3 → E}
      (hf : LocallyIntegrable f (volume.restrict D)) : IntegrableOn f (D ∩ K) volume := by
    have h1 : IntegrableOn f K (volume.restrict D) := hf.integrableOn_isCompact hK
    rwa [IntegrableOn, Measure.restrict_restrict hK.measurableSet, inter_comm] at h1
  exact ⟨hconv hsol.locallyIntegrable_g, hconv hsol.locallyIntegrable_v,
    hconv hsol.locallyIntegrable_Dv⟩

private lemma integrableOn_mul_smooth_compact_of_locallyIntegrable {D : Set Euclid3}
    {f : Euclid3 → ℂ} (hf : LocallyIntegrable f (volume.restrict D))
    {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
    IntegrableOn (fun x ↦ f x * (ψ x : ℂ)) D volume := by
  obtain ⟨B, hB⟩ := hψ.1.exists_bound_of_continuous hψ.2.1.continuous
  have hK : IntegrableOn f (tsupport ψ) (volume.restrict D) :=
    hf.integrableOn_isCompact hψ.1.isCompact
  have hind : Integrable ((tsupport ψ).indicator fun x ↦ B * ‖f x‖) (volume.restrict D) :=
    (integrable_indicator_iff (isClosed_tsupport ψ).measurableSet).mpr (hK.norm.const_mul B)
  refine hind.mono'
    (hf.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hψ.2.1.continuous).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport ψ
  · rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_real]
    calc ‖f x‖ * ‖ψ x‖ ≤ ‖f x‖ * B := mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
      _ = B * ‖f x‖ := mul_comm _ _
  · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [Set.indicator_of_notMem hx, h0]

/-- Both integrands in the weak variational Neumann identity are Bochner integrable on $D$ for
every $\varphi \in C_c^\infty(\mathbb{R}^3; \mathbb{R})$. -/
lemma IsTruncatedNeumannResolvent.integrable_mul_test {D : Set Euclid3} {lam : ℝ}
    {g v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hsol : IsTruncatedNeumannResolvent D lam g v Dv)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    IntegrableOn (fun x ↦ (lam : ℂ) * v x * (φ x : ℂ) +
      ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ)) D volume ∧
    IntegrableOn (fun x ↦ g x * (φ x : ℂ)) D volume := by
  have hv : IntegrableOn (fun x ↦ (lam : ℂ) * v x * (φ x : ℂ)) D volume :=
    ((integrableOn_mul_smooth_compact_of_locallyIntegrable hsol.locallyIntegrable_v
      hφ).const_mul (lam : ℂ)).congr (Eventually.of_forall fun x ↦ by ring)
  have hDv (k : Fin 3) :
      IntegrableOn (fun x ↦ Dv x k * (partialDerivReal k φ x : ℂ)) D volume := by
    have hloc_k : LocallyIntegrable (fun x ↦ Dv x k) (volume.restrict D) := fun x ↦ by
      obtain ⟨s, hs, hint⟩ := hsol.locallyIntegrable_Dv x
      exact ⟨s, hs, (PiLp.proj (p := 2) (𝕜 := ℂ) (fun _ : Fin 3 ↦ ℂ) k).integrable_comp hint⟩
    exact integrableOn_mul_smooth_compact_of_locallyIntegrable hloc_k (hφ.partialDerivReal k)
  exact ⟨hv.add (integrable_finsetSum Finset.univ fun k _ ↦ hDv k),
    integrableOn_mul_smooth_compact_of_locallyIntegrable hsol.locallyIntegrable_g hφ⟩

/-- The forcing term $g$ of an `IsTruncatedNeumannResolvent` solution is locally integrable on
$D$. -/
lemma IsTruncatedNeumannResolvent.locallyIntegrableOn_g {D : Set Euclid3} {lam : ℝ}
    {g v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hsol : IsTruncatedNeumannResolvent D lam g v Dv) :
    LocallyIntegrableOn g D volume := fun x hx ↦ by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hsol.isOpen x hx
  have hcb_sub : closedBall x (r / 2) ⊆ D :=
    (closedBall_subset_ball (half_lt_self hr)).trans hsub
  refine ⟨closedBall x (r / 2), nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hr)), ?_⟩
  have h1 := (hsol.integrableOn_inter_compact (isCompact_closedBall x (r / 2))).1
  rwa [inter_eq_right.mpr hcb_sub] at h1

private abbrev μ₃ : Measure Euclid3 := volume

private abbrev e3 (k : Fin 3) : Euclid3 := EuclideanSpace.single k 1

private abbrev pQ (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private lemma fact_pQ_ge_one {q : ℝ} (hq : 1 ≤ q) : Fact (1 ≤ pQ q) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq⟩

private lemma q_conj_pos {q : ℝ} (hq : 1 < q) : 1 < q / (q - 1) := by
  rw [one_lt_div (by linarith)]; linarith

private lemma holderConj_pQ {q : ℝ} (hq : 1 < q) :
    (pQ q).HolderConjugate (pQ (q / (q - 1))) := by
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) (by linarith)), inv_div,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have h : q⁻¹ + (q - 1) / q = 1 := by field_simp [show q ≠ 0 by linarith]; ring
  rw [h, ENNReal.ofReal_one]

private lemma lpNorm_add_le {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3} {q : ℝ}
    (hq : 1 ≤ q) {f g : Euclid3 → E} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ q) μ) :
    lpNorm (f + g) (pQ q) μ ≤ lpNorm f (pQ q) μ + lpNorm g (pQ q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (fact_pQ_ge_one hq).out
  rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := f) (g := g) hp1)

private lemma lpNorm_smul_real_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Euclid3} {q M : ℝ} (hM : 0 ≤ M) {a : Euclid3 → ℝ} {f : Euclid3 → E}
    (ha_m : AEStronglyMeasurable a μ) (ha_bd : ∀ᵐ x ∂μ, |a x| ≤ M) (hf : MemLp f (pQ q) μ) :
    MemLp (fun x ↦ a x • f x) (pQ q) μ ∧
      lpNorm (fun x ↦ a x • f x) (pQ q) μ ≤ M * lpNorm f (pQ q) μ := by
  have hdom : ∀ᵐ x ∂μ, ‖a x • f x‖ ≤ M * ‖f x‖ := ha_bd.mono fun x hx ↦ by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hsm := ha_m.smul hf.aestronglyMeasurable
  refine ⟨(hf.norm.const_mul M).mono' hsm hdom, ?_⟩
  have hle : eLpNorm (fun x ↦ a x • f x) (pQ q) μ ≤ ENNReal.ofReal M * eLpNorm f (pQ q) μ := by
    have hsm' := eLpNorm_const_smul (c := M) (f := f) (p := pQ q) (μ := μ)
    rw [Real.eNorm_eq_ofReal hM] at hsm'
    rw [← hsm']
    exact eLpNorm_mono_ae hsm (hdom.mono fun x hx ↦ by
      simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM] using hx)
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
    hle).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, lpNorm])

private lemma memLp_piLp_apply {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {p : ℝ≥0∞}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ f x i) p μ :=
  (PiLp.proj (p := 2) (𝕜 := ℂ) (fun _ : ι ↦ ℂ) i).comp_memLp' hf

private lemma lpNorm_piLp_apply_le {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {p : ℝ≥0∞}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_ae
    (memLp_piLp_apply hf i).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i))

private lemma lpNorm_piLp_le_sum {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {q : ℝ}
    (hq : 1 ≤ q) {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f (pQ q) μ) :
    lpNorm f (pQ q) μ ≤ ∑ i : ι, lpNorm (fun x ↦ f x i) (pQ q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (fact_pQ_ge_one hq).out
  have hsum : ∀ x, ‖f x‖ ≤ ‖∑ i : ι, ‖f x i‖‖ := fun x ↦ by
    have hnn : 0 ≤ ∑ i : ι, ‖f x i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (f x i)
    rw [Real.norm_of_nonneg hnn]
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      fun (i : ι) _ ↦ norm_nonneg (f x i)
    rw [← EuclideanSpace.norm_sq_eq] at h
    nlinarith [norm_nonneg (f x)]
  have he : eLpNorm f (pQ q) μ ≤ ∑ i : ι, eLpNorm (fun x ↦ ‖f x i‖) (pQ q) μ := by
    have h1 := eLpNorm_mono_ae (p := pQ q) hf.aestronglyMeasurable (Eventually.of_forall hsum)
    have h2 : (fun x ↦ ∑ i : ι, ‖f x i‖) = ∑ i : ι, fun x ↦ ‖f x i‖ := by ext x; simp
    rw [h2] at h1
    exact h1.trans (eLpNorm_sum_le (μ := μ) (s := Finset.univ) (f := fun i x ↦ ‖f x i‖) hp1)
  have hfin : ∑ i : ι, eLpNorm (fun x ↦ ‖f x i‖) (pQ q) μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (memLp_piLp_apply hf i).norm.eLpNorm_ne_top
  refine (ENNReal.toReal_mono hfin he).trans_eq ?_
  rw [ENNReal.toReal_sum fun i _ ↦ (memLp_piLp_apply hf i).norm.eLpNorm_ne_top]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (memLp_piLp_apply hf i).norm.aestronglyMeasurable (memLp_piLp_apply hf i).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simp))

private lemma lpNorm_re_im_le {μ : Measure Euclid3} {q : ℝ} (hq : 1 ≤ q)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ) :
    lpNorm f (pQ q) μ ≤
      lpNorm (fun x ↦ (f x).re) (pQ q) μ + lpNorm (fun x ↦ (f x).im) (pQ q) μ := by
  have hre := Complex.reCLM.comp_memLp' hf
  have him := Complex.imCLM.comp_memLp' hf
  have h1 : lpNorm f (pQ q) μ ≤ lpNorm (fun x ↦ ((f x).re : ℂ)) (pQ q) μ +
      lpNorm (fun x ↦ ((f x).im : ℂ) * Complex.I) (pQ q) μ := by
    have heq : f = (fun x ↦ ((f x).re : ℂ)) + (fun x ↦ ((f x).im : ℂ) * Complex.I) := by
      ext x; exact (Complex.re_add_im (f x)).symm
    conv_lhs => rw [heq]
    exact lpNorm_add_le hq (Complex.ofRealCLM.comp_memLp' hre)
      ((Complex.ofRealCLM.comp_memLp' him).mul_const Complex.I)
  refine h1.trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      (Complex.ofRealCLM.comp_memLp' hre).aestronglyMeasurable hre.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp))
  · exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      ((Complex.ofRealCLM.comp_memLp' him).mul_const Complex.I).aestronglyMeasurable
      him.aestronglyMeasurable (Eventually.of_forall fun x ↦ by simp))

private lemma integrable_mul_and_norm_integral_le {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {f g : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ (q / (q - 1))) μ) :
    Integrable (fun x ↦ f x * g x) μ ∧
      ‖∫ x, f x * g x ∂μ‖ ≤ lpNorm f (pQ q) μ * lpNorm g (pQ (q / (q - 1))) μ := by
  have hc := holderConj_pQ hq
  have hrc : Real.HolderConjugate q (q / (q - 1)) := by
    rw [Real.holderConjugate_iff]; refine ⟨hq, ?_⟩
    field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]; ring
  have hi : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ?_⟩
  have hlint : ∫⁻ x, ‖f x * g x‖ₑ ∂μ ≤ eLpNorm f (pQ q) μ * eLpNorm g (pQ (q / (q - 1))) μ := by
    rw [show (fun x ↦ ‖f x * g x‖ₑ) = fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ by ext x; simp [eNorm_mul]]
    have hq_pos : 0 < q := by linarith
    have hq'_pos : 0 < q / (q - 1) := div_pos hq_pos (by linarith)
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrc
      hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq'_pos).ne'
        ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal hq'_pos.le]
  have hnorm_eq : ∫ x, ‖f x * g x‖ ∂μ = (∫⁻ x, ‖f x * g x‖ₑ ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hi.norm.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun x ↦ ofReal_norm _
  rw [hnorm_eq, lpNorm, lpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hlint

private lemma multiIndexAbs_unit (k : Fin 3) : multiIndexAbs (unitMultiIndex k) = 1 := by
  simp [multiIndexAbs, unitMultiIndex]

private lemma isBoundedLipschitzDomain_truncatedDomain {Ω : Set Euclid3} {R : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) :
    IsBoundedLipschitzDomain (truncatedDomain Ω R) := by
  obtain ⟨r₀, M, hbdry⟩ := hasCkHolderBoundary_truncatedDomain hΩ hR hcompl
  exact isBoundedLipschitzDomain_iff.mpr
    ⟨isBounded_ball.subset (truncatedDomain_subset_ball Ω R), r₀, M,
      hbdry.hasLipschitzBoundary⟩

private lemma coord_weak_of_hasMultiIndexWeakDeriv {D : Set Euclid3}
    {f : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hweak : ∀ k : Fin 3, HasMultiIndexWeakDeriv D (unitMultiIndex k) f (fun x ↦ g x k))
    (k : Fin 3) (φ : Euclid3 → ℝ) (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ)
    (hts : tsupport φ ⊆ D) :
    ∫ x in D, f x * fderiv ℝ φ x (EuclideanSpace.single k 1) = -∫ x in D, g x k * φ x := by
  have hw := (hweak k).2.2 φ ⟨hcs, hcd, hts⟩
  rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unit] at hw
  simpa only [pow_one, neg_mul, one_mul, partialDerivReal_apply] using hw

private lemma grad_eq_toLp_partialDerivReal (φ : Euclid3 → ℝ) (x : Euclid3) :
    ∇ φ x = WithLp.toLp 2 (fun k : Fin 3 ↦ partialDerivReal k φ x) := by
  ext k
  have h1 : inner ℝ (∇ φ x) (e3 k) = fderiv ℝ φ x (e3 k) := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have h2 : inner ℝ (∇ φ x) (e3 k) = (∇ φ x) k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [e3]
  change (∇ φ x) k = partialDerivReal k φ x
  rw [← h2, h1, partialDerivReal_apply]

/-- Real $C_c^\infty(\mathbb{R}^3; \mathbb{R})$ approximation in $W^{1,r}(\Omega_R)$, derived as a
corollary of `PaperLib.Analysis.Sobolev.exists_smooth_approx_w1p_coord_lipschitzDomain`. -/
theorem exists_smooth_approx_w1p_real_truncatedDomain {Ω : Set Euclid3} {R r : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hr : 1 ≤ r)
    {f : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hweak : ∀ k : Fin 3, HasMultiIndexWeakDeriv (truncatedDomain Ω R) (unitMultiIndex k)
      f (fun x ↦ g x k))
    (hf : MemLp f (ENNReal.ofReal r) (volume.restrict (truncatedDomain Ω R)))
    (hg : MemLp g (ENNReal.ofReal r) (volume.restrict (truncatedDomain Ω R))) :
    let ΩR := truncatedDomain Ω R
    ∃ φ : ℕ → Euclid3 → ℝ, (∀ n, IsSmoothCompactSupportedOn Set.univ (φ n)) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ φ n x - f x) (ENNReal.ofReal r) (volume.restrict ΩR))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ partialDerivReal k (φ n) x) -
        g x) (ENNReal.ofReal r) (volume.restrict ΩR)) atTop (𝓝 0) := by
  intro ΩR
  obtain ⟨φ, hφ, ht0, ht1⟩ := exists_smooth_approx_w1p_coord_lipschitzDomain
    (isBoundedLipschitzDomain_truncatedDomain hΩ hR hcompl) hr
    (coord_weak_of_hasMultiIndexWeakDeriv hweak) hf hg
  refine ⟨φ, fun n ↦ ⟨(hφ n).1, (hφ n).2, fun _ _ ↦ trivial⟩, ht0, ?_⟩
  exact ht1.congr fun n ↦ by
    congr 1; ext x; rw [grad_eq_toLp_partialDerivReal]

/-- A weak Neumann resolvent solution in $W^{1,q}(\Omega_R)$ with $g \in L^q(\Omega_R)$ satisfies
the weak variational identity against every complex test pair $(\phi, D\phi) \in W^{1,q'}(\Omega_R)$
with $q' = q / (q - 1)$. -/
theorem isTruncatedNeumannResolvent_test_w1p {Ω : Set Euclid3} {R q lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q)
    {g v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hsol : IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam g v Dv)
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDv : MemLp Dv (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    {φ : Euclid3 → ℂ} {Dφ : Euclid3 → Vec3C}
    (hφ_wk : HasWeakGradScalarOn (truncatedDomain Ω R) φ Dφ)
    (hφ : MemLp φ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (truncatedDomain Ω R)))
    (hDφ : MemLp Dφ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (truncatedDomain Ω R))) :
    let ΩR := truncatedDomain Ω R
    ∫ x in ΩR, ((lam : ℂ) * v x * φ x + ∑ k : Fin 3, Dv x k * Dφ x k) =
      ∫ x in ΩR, g x * φ x := by
  intro ΩR; set μ := volume.restrict ΩR; set q' := q / (q - 1)
  have hq'1 : 1 ≤ q' := (q_conj_pos hq).le
  have hreal (f : Euclid3 → ℝ) (Df : Euclid3 → Euclid3)
      (hwk : ∀ k : Fin 3, HasMultiIndexWeakDeriv ΩR (unitMultiIndex k) f (fun x ↦ Df x k))
      (hf : MemLp f (pQ q') μ) (hDf : MemLp Df (pQ q') μ) :
      ∫ x in ΩR, ((lam : ℂ) * v x * (f x : ℂ) + ∑ k : Fin 3, Dv x k * (Df x k : ℂ)) =
        ∫ x in ΩR, g x * (f x : ℂ) := by
    obtain ⟨φn, hφn, ht0, ht1⟩ := exists_smooth_approx_w1p_real_truncatedDomain
      hΩ hR hcompl hq'1 hwk hf hDf
    have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      ((measure_mono (truncatedDomain_subset_ball Ω R)).trans_lt measure_ball_lt_top).ne
    have hsm_m (h : Euclid3 → ℝ) (hh : IsSmoothCompactSupportedOn Set.univ h) :
        MemLp (fun x ↦ (h x : ℂ)) (pQ q') μ := by
      obtain ⟨B, hB⟩ := hh.1.exists_bound_of_continuous hh.2.1.continuous
      exact MemLp.of_bound (Complex.continuous_ofReal.comp hh.2.1.continuous).aestronglyMeasurable B
        (Eventually.of_forall fun x ↦ by simpa [Complex.norm_real] using hB x)
    have hlim_pair {a : Euclid3 → ℂ} (ha : MemLp a (pQ q) μ) {bn : ℕ → Euclid3 → ℝ}
        {b : Euclid3 → ℝ} (hbn : ∀ n, MemLp (fun x ↦ (bn n x : ℂ)) (pQ q') μ)
        (hb : MemLp b (pQ q') μ)
        (ht : Tendsto (fun n ↦ lpNorm (fun x ↦ bn n x - b x) (pQ q') μ) atTop (𝓝 0)) :
        Tendsto (fun n ↦ ∫ x in ΩR, a x * (bn n x : ℂ)) atTop (𝓝 (∫ x in ΩR, a x * (b x : ℂ))) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hbc : MemLp (fun x ↦ (b x : ℂ)) (pQ q') μ := Complex.ofRealCLM.comp_memLp' hb
      have hzero : Tendsto (fun n ↦ lpNorm a (pQ q) μ * lpNorm (fun x ↦ bn n x - b x) (pQ q') μ)
          atTop (𝓝 0) := by simpa using ht.const_mul (lpNorm a (pQ q) μ)
      filter_upwards [(Metric.tendsto_nhds.mp hzero) ε hε] with n hn
      rw [dist_eq_norm, ← integral_sub (integrable_mul_and_norm_integral_le hq ha (hbn n)).1
        (integrable_mul_and_norm_integral_le hq ha hbc).1]
      have heq : (fun x ↦ a x * (bn n x : ℂ) - a x * (b x : ℂ)) =
          fun x ↦ a x * ((bn n x - b x : ℝ) : ℂ) := by ext x; push_cast; ring
      rw [heq]
      have hsub_m : MemLp (fun x ↦ ((bn n x - b x : ℝ) : ℂ)) (pQ q') μ := by
        convert (hbn n).sub hbc using 1; ext x; simp
      have hbd := (integrable_mul_and_norm_integral_le hq ha hsub_m).2
      have hsm_b : AEStronglyMeasurable (fun x ↦ bn n x - b x) μ :=
        (Complex.reCLM.comp_memLp' (hbn n)).aestronglyMeasurable.sub hb.aestronglyMeasurable
      have hnrm : lpNorm (fun x ↦ ((bn n x - b x : ℝ) : ℂ)) (pQ q') μ =
          lpNorm (fun x ↦ bn n x - b x) (pQ q') μ :=
        congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hsm_b) hsm_b
          (Eventually.of_forall fun x ↦ by rw [Complex.norm_real, Real.norm_eq_abs]))
      rw [hnrm] at hbd
      exact hbd.trans_lt ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hn))
    have hL0 := hlim_pair (hv.const_mul (lam : ℂ)) (fun n ↦ hsm_m (φn n) (hφn n)) hf ht0
    have hR := hlim_pair hg (fun n ↦ hsm_m (φn n) (hφn n)) hf ht0
    have hLk (k : Fin 3) : Tendsto (fun n ↦ ∫ x in ΩR, Dv x k * (partialDerivReal k (φn n) x : ℂ))
        atTop (𝓝 (∫ x in ΩR, Dv x k * (Df x k : ℂ))) := by
      refine hlim_pair (memLp_piLp_apply hDv k)
        (fun n ↦ hsm_m _ ((hφn n).partialDerivReal k))
        ((EuclideanSpace.proj (𝕜 := ℝ) k : Euclid3 →L[ℝ] ℝ).comp_memLp' hDf)
        (squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) ht1)
      have hmeas : AEStronglyMeasurable (fun x ↦ partialDerivReal k (φn n) x - Df x k) μ :=
        (((hφn n).partialDerivReal k).2.1.continuous.aestronglyMeasurable).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) k : Euclid3 →L[ℝ] ℝ).comp_memLp' hDf).aestronglyMeasurable
      exact ENNReal.toReal_mono (by
          have h1 : MemLp (fun x ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ partialDerivReal j (φn n) x))
              (pQ q') μ := by
            have hcont (j : Fin 3) := ((hφn n).partialDerivReal j).2.1.continuous
            have hcpt (j : Fin 3) := ((hφn n).partialDerivReal j).1
            choose B hB using fun j : Fin 3 ↦ (hcpt j).exists_bound_of_continuous (hcont j)
            refine MemLp.of_bound
              ((PiLp.continuous_toLp 2 _).comp (continuous_pi hcont)).aestronglyMeasurable
              (∑ j : Fin 3, max (B j) 0) (Eventually.of_forall fun x ↦ ?_)
            have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
              fun j : Fin 3 ↦ fun _ ↦ norm_nonneg (partialDerivReal j (φn n) x)
            have hnorm_sq : ‖WithLp.toLp 2 (fun j : Fin 3 ↦ partialDerivReal j (φn n) x)‖ ^ 2 =
                ∑ j : Fin 3, ‖partialDerivReal j (φn n) x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
            rw [← hnorm_sq] at hsq
            have hsum_le : ∑ j : Fin 3, ‖partialDerivReal j (φn n) x‖ ≤
                ∑ j : Fin 3, max (B j) 0 :=
              Finset.sum_le_sum fun j _ ↦ (hB j x).trans (le_max_left _ _)
            nlinarith [norm_nonneg (WithLp.toLp 2 fun j : Fin 3 ↦ partialDerivReal j (φn n) x),
              Finset.sum_nonneg (s := Finset.univ)
                fun j _ ↦ norm_nonneg (partialDerivReal j (φn n) x)]
          exact (h1.sub hDf).eLpNorm_ne_top)
        (eLpNorm_mono_ae hmeas (Eventually.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
            (WithLp.toLp 2 (fun j : Fin 3 ↦ partialDerivReal j (φn n) x) - Df x) k))
    have hL := hL0.add (tendsto_finsetSum Finset.univ fun k _ ↦ hLk k)
    have hLeq (n : ℕ) : (∫ x in ΩR, (lam : ℂ) * v x * (φn n x : ℂ)) +
        ∑ k : Fin 3, ∫ x in ΩR, Dv x k * (partialDerivReal k (φn n) x : ℂ) =
        ∫ x in ΩR, g x * (φn n x : ℂ) := by
      rw [← integral_finsetSum Finset.univ fun k _ ↦
            (integrable_mul_and_norm_integral_le hq (memLp_piLp_apply hDv k)
              (hsm_m _ ((hφn n).partialDerivReal k))).1,
        ← integral_add (integrable_mul_and_norm_integral_le hq (hv.const_mul (lam : ℂ))
          (hsm_m _ (hφn n))).1 (integrable_finsetSum Finset.univ fun k _ ↦
            (integrable_mul_and_norm_integral_le hq (memLp_piLp_apply hDv k)
              (hsm_m _ ((hφn n).partialDerivReal k))).1)]
      exact hsol.weak_eq (φn n) (hφn n)
    have hLfin : (∫ x in ΩR, (lam : ℂ) * v x * (f x : ℂ)) +
        ∑ k : Fin 3, ∫ x in ΩR, Dv x k * (Df x k : ℂ) =
        ∫ x in ΩR, ((lam : ℂ) * v x * (f x : ℂ) + ∑ k : Fin 3, Dv x k * (Df x k : ℂ)) := by
      have hi0 : Integrable (fun x ↦ (lam : ℂ) * v x * (f x : ℂ)) μ :=
        (integrable_mul_and_norm_integral_le hq (hv.const_mul (lam : ℂ))
          (Complex.ofRealCLM.comp_memLp' hf)).1
      have hik (k : Fin 3) : Integrable (fun x ↦ Dv x k * (Df x k : ℂ)) μ :=
        (integrable_mul_and_norm_integral_le hq (memLp_piLp_apply hDv k)
          (Complex.ofRealCLM.comp_memLp'
            ((EuclideanSpace.proj (𝕜 := ℝ) k : Euclid3 →L[ℝ] ℝ).comp_memLp' hDf))).1
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hik k,
        ← integral_add hi0 (integrable_finsetSum Finset.univ fun k _ ↦ hik k)]
    rw [← hLfin]
    exact tendsto_nhds_unique (hL.congr hLeq) hR
  have hre := hreal (fun x ↦ (φ x).re) (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dφ x k).re)
    (fun k ↦ (hφ_wk k).1) (Complex.reCLM.comp_memLp' hφ)
    (memLp_piLp_iff.mpr fun k ↦ Complex.reCLM.comp_memLp' (memLp_piLp_apply hDφ k))
  have him := hreal (fun x ↦ (φ x).im) (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dφ x k).im)
    (fun k ↦ (hφ_wk k).2) (Complex.imCLM.comp_memLp' hφ)
    (memLp_piLp_iff.mpr fun k ↦ Complex.imCLM.comp_memLp' (memLp_piLp_apply hDφ k))
  have hadd_L : ∫ x in ΩR, ((lam : ℂ) * v x * φ x + ∑ k : Fin 3, Dv x k * Dφ x k) =
      (∫ x in ΩR, ((lam : ℂ) * v x * ((φ x).re : ℂ) +
        ∑ k : Fin 3, Dv x k * ((Dφ x k).re : ℂ))) +
      Complex.I * (∫ x in ΩR, ((lam : ℂ) * v x * ((φ x).im : ℂ) +
        ∑ k : Fin 3, Dv x k * ((Dφ x k).im : ℂ))) := by
    have hi_re : Integrable (fun x ↦ (lam : ℂ) * v x * ((φ x).re : ℂ) +
        ∑ k : Fin 3, Dv x k * ((Dφ x k).re : ℂ)) μ :=
      (integrable_mul_and_norm_integral_le hq (hv.const_mul (lam : ℂ))
        (Complex.ofRealCLM.comp_memLp' (Complex.reCLM.comp_memLp' hφ))).1.add
        (integrable_finsetSum Finset.univ fun k _ ↦
          (integrable_mul_and_norm_integral_le hq (memLp_piLp_apply hDv k)
            (Complex.ofRealCLM.comp_memLp'
              (Complex.reCLM.comp_memLp' (memLp_piLp_apply hDφ k)))).1)
    have hi_im : Integrable (fun x ↦ Complex.I * ((lam : ℂ) * v x * ((φ x).im : ℂ) +
        ∑ k : Fin 3, Dv x k * ((Dφ x k).im : ℂ))) μ :=
      ((integrable_mul_and_norm_integral_le hq (hv.const_mul (lam : ℂ))
        (Complex.ofRealCLM.comp_memLp' (Complex.imCLM.comp_memLp' hφ))).1.add
        (integrable_finsetSum Finset.univ fun k _ ↦
          (integrable_mul_and_norm_integral_le hq (memLp_piLp_apply hDv k)
            (Complex.ofRealCLM.comp_memLp'
              (Complex.imCLM.comp_memLp' (memLp_piLp_apply hDφ k)))).1)).const_mul Complex.I
    rw [← integral_const_mul, ← integral_add hi_re hi_im]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hsplit (z : ℂ) : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
      simpa [mul_comm] using (Complex.re_add_im z).symm
    dsimp only
    have hsum : ∑ k : Fin 3, Dv x k * Dφ x k =
        (∑ k : Fin 3, Dv x k * ((Dφ x k).re : ℂ)) +
        Complex.I * ∑ k : Fin 3, Dv x k * ((Dφ x k).im : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs => rw [hsplit (Dφ x k)]
      ring
    conv_lhs => rw [hsplit (φ x), hsum]
    ring
  have hadd_R : ∫ x in ΩR, g x * φ x =
      (∫ x in ΩR, g x * ((φ x).re : ℂ)) + Complex.I * ∫ x in ΩR, g x * ((φ x).im : ℂ) := by
    have hi_re : Integrable (fun x ↦ g x * ((φ x).re : ℂ)) μ :=
      (integrable_mul_and_norm_integral_le hq hg
        (Complex.ofRealCLM.comp_memLp' (Complex.reCLM.comp_memLp' hφ))).1
    have hi_im : Integrable (fun x ↦ Complex.I * (g x * ((φ x).im : ℂ))) μ :=
      (integrable_mul_and_norm_integral_le hq hg
        (Complex.ofRealCLM.comp_memLp' (Complex.imCLM.comp_memLp' hφ))).1.const_mul Complex.I
    rw [← integral_const_mul, ← integral_add hi_re hi_im]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hsplit : φ x = ((φ x).re : ℂ) + Complex.I * ((φ x).im : ℂ) := by
      simpa [mul_comm] using (Complex.re_add_im (φ x)).symm
    conv_lhs => rw [hsplit]
    ring
  rw [hadd_L, hre, him, hadd_R]

/-- First-order weak gradient plus weak gradient of the gradient implies second-order weak
multi-index derivatives on any domain $D \subseteq \mathbb{R}^3$. -/
theorem hasWeakDeriv_second_of_hasWeakSpatialGradVec {D : Set Euclid3}
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (h1 : HasWeakGradScalarOn D v Dv) (h2 : HasWeakSpatialGradVec D Dv D2v) (k l : Fin 3) :
    HasComplexMultiIndexWeakDeriv D (unitMultiIndex k + unitMultiIndex l) v
      (fun x ↦ D2v x (k, l)) := by
  have hpart (part : ℂ →L[ℝ] ℝ)
      (h1p : HasMultiIndexWeakDeriv D (unitMultiIndex k) (fun x ↦ part (v x))
        (fun x ↦ part (Dv x k)))
      (h2p : HasMultiIndexWeakDeriv D (unitMultiIndex l) (fun x ↦ part (Dv x k))
        (fun x ↦ part (D2v x (k, l)))) :
      HasMultiIndexWeakDeriv D (unitMultiIndex k + unitMultiIndex l)
        (fun x ↦ part (v x)) (fun x ↦ part (D2v x (k, l))) := by
    refine ⟨h1p.1, h2p.2.1, fun φ hφ ↦ ?_⟩
    have hmd : multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) φ =
        partialDerivReal k (partialDerivReal l φ) := by
      ext x
      rw [multiIndexPartialDeriv_add _ _ hφ.2.1, multiIndexPartialDeriv_unitMultiIndex,
        multiIndexPartialDeriv_unitMultiIndex]
    have habs : multiIndexAbs (unitMultiIndex k + unitMultiIndex l) = 2 := by
      simp [multiIndexAbs, Finset.sum_add_distrib, unitMultiIndex]
    rw [hmd, habs]
    have hs1 := h1p.2.2 (partialDerivReal l φ) (hφ.partialDerivReal l)
    have hs2 := h2p.2.2 φ hφ
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unit] at hs1 hs2
    simp only [pow_one, neg_mul, one_mul] at hs1 hs2
    rw [hs1, hs2]; ring
  exact ⟨hpart Complex.reCLM (h1 k).1 (h2 k l).1, hpart Complex.imCLM (h1 k).2 (h2 k l).2⟩

/-- Pointwise a.e. PDE $(\lambda - \Delta) v = g$ on $D$ from the weak Neumann resolvent identity
and $W^{2,1}_{\mathrm{loc}}$ weak Hessian `HasWeakSpatialGradVec D Dv D2v`. -/
theorem ae_pde_of_isTruncatedNeumannResolvent {D : Set Euclid3} {lam : ℝ}
    {g v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hsol : IsTruncatedNeumannResolvent D lam g v Dv) (h2 : HasWeakSpatialGradVec D Dv D2v) :
    (fun x ↦ (lam : ℂ) * v x - ∑ k : Fin 3, D2v x (k, k)) =ᵐ[volume.restrict D] g := by
  have hD : IsOpen D := hsol.isOpen
  have hg_loc : LocallyIntegrableOn g D volume := hsol.locallyIntegrableOn_g
  let diff : Euclid3 → ℂ := fun x ↦ (lam : ℂ) * v x - ∑ k : Fin 3, D2v x (k, k) - g x
  have hloc_of_re_im {f : Euclid3 → ℂ} (hre : LocallyIntegrableOn (fun x ↦ (f x).re) D volume)
      (him : LocallyIntegrableOn (fun x ↦ (f x).im) D volume) : LocallyIntegrableOn f D volume := by
    have hsum : LocallyIntegrableOn
        (fun x ↦ ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)) D volume :=
      (Complex.ofRealCLM.locallyIntegrableOn_comp hre).add
        ((Complex.ofRealCLM.locallyIntegrableOn_comp him).smul Complex.I)
    exact hsum.congr (EventuallyEq.of_eq (funext fun x ↦ by
      simpa [mul_comm] using Complex.re_add_im (f x)))
  have hloc_v : LocallyIntegrableOn v D volume :=
    hloc_of_re_im (hsol.hasWeakGrad 0).1.1 (hsol.hasWeakGrad 0).2.1
  have hloc_lv : LocallyIntegrableOn (fun x ↦ (lam : ℂ) * v x) D volume := hloc_v.smul (lam : ℂ)
  have hloc_d (k : Fin 3) : LocallyIntegrableOn (fun x ↦ D2v x (k, k)) D volume :=
    hloc_of_re_im (h2 k k).1.2.1 (h2 k k).2.2.1
  have hloc_Dv (k : Fin 3) : LocallyIntegrableOn (fun x ↦ Dv x k) D volume :=
    hloc_of_re_im (h2 k k).1.1 (h2 k k).2.1
  have hloc_sum : LocallyIntegrableOn (fun x ↦ ∑ k : Fin 3, D2v x (k, k)) D volume := by
    have hfin : ∀ s : Finset (Fin 3),
        LocallyIntegrableOn (fun x ↦ ∑ k ∈ s, D2v x (k, k)) D volume := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using (locallyIntegrableOn_const (0 : ℂ))
      | insert a s ha ih =>
        have heq : (fun x ↦ ∑ k ∈ insert a s, D2v x (k, k)) =
            (fun x ↦ D2v x (a, a)) + fun x ↦ ∑ k ∈ s, D2v x (k, k) := by
          ext x; simp [Finset.sum_insert ha]
        rw [heq]; exact (hloc_d a).add ih
    exact hfin Finset.univ
  have hloc_diff : LocallyIntegrableOn diff D volume := (hloc_lv.sub hloc_sum).sub hg_loc
  have hzero (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn D φ) :
      ∫ x in D, diff x * (φ x : ℂ) = 0 := by
    have hφ_u : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, fun _ _ ↦ trivial⟩
    have hint_f {f : Euclid3 → ℂ} (hf : LocallyIntegrableOn f D volume)
        {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn D ψ) :
        Integrable (fun x ↦ f x * (ψ x : ℂ)) (volume.restrict D) :=
      (hf.integrable_smul_right_of_hasCompactSupport
        (Complex.continuous_ofReal.comp hψ.2.1.continuous)
        (hψ.1.comp_left Complex.ofReal_zero)
        ((tsupport_comp_subset Complex.ofReal_zero ψ).trans hψ.2.2)).integrableOn.congr
        (Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
    have hibp (k : Fin 3) : ∫ x in D, Dv x k * (partialDerivReal k φ x : ℂ) =
        -∫ x in D, D2v x (k, k) * (φ x : ℂ) := by
      have h := (h2 k k).setIntegral_mul_eq hφ
      rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unit] at h
      simpa only [pow_one, neg_mul, one_mul] using h
    have hEq := hsol.weak_eq φ hφ_u
    rw [integral_add (hint_f hloc_lv hφ)
        (integrable_finsetSum Finset.univ fun k _ ↦ hint_f (hloc_Dv k) (hφ.partialDerivReal k)),
      integral_finsetSum Finset.univ fun k _ ↦ hint_f (hloc_Dv k) (hφ.partialDerivReal k)] at hEq
    simp_rw [hibp, Finset.sum_neg_distrib] at hEq
    have hsplit : (fun x ↦ diff x * (φ x : ℂ)) = fun x ↦
        ((lam : ℂ) * v x * (φ x : ℂ) - ∑ k : Fin 3, D2v x (k, k) * (φ x : ℂ)) -
          g x * (φ x : ℂ) := by
      ext x; dsimp only [diff]; rw [sub_mul, sub_mul, Finset.sum_mul]
    have hi_lv : Integrable (fun x ↦ (lam : ℂ) * v x * (φ x : ℂ)) (volume.restrict D) :=
      hint_f hloc_lv hφ
    have hi_sum : Integrable (fun x ↦ ∑ k : Fin 3, D2v x (k, k) * (φ x : ℂ)) (volume.restrict D) :=
      integrable_finsetSum Finset.univ fun k _ ↦ hint_f (hloc_d k) hφ
    have hi_sub : Integrable
        (fun x ↦ (lam : ℂ) * v x * (φ x : ℂ) - ∑ k : Fin 3, D2v x (k, k) * (φ x : ℂ))
        (volume.restrict D) := hi_lv.sub hi_sum
    rw [hsplit, integral_sub hi_sub (hint_f hg_loc hφ), integral_sub hi_lv hi_sum,
      integral_finsetSum Finset.univ fun k _ ↦ hint_f (hloc_d k) hφ]
    linear_combination hEq
  have hae_part (part : ℂ →L[ℝ] ℝ) : (fun x ↦ part (diff x)) =ᵐ[volume.restrict D] 0 :=
    (ae_restrict_iff' hD.measurableSet).mpr
      (hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero (part.locallyIntegrableOn_comp hloc_diff)
        fun φ hφ_cd hφ_cs hφ_sub ↦ by
          have hφ : IsSmoothCompactSupportedOn D φ := ⟨hφ_cs, hφ_cd, hφ_sub⟩
          have hi : Integrable (fun x ↦ diff x * (φ x : ℂ)) (volume.restrict D) :=
            (hloc_diff.integrable_smul_right_of_hasCompactSupport
              (Complex.continuous_ofReal.comp hφ_cd.continuous)
              (hφ_cs.comp_left Complex.ofReal_zero)
              ((tsupport_comp_subset Complex.ofReal_zero φ).trans hφ_sub)).integrableOn.congr
              (Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ_sub hm)]]
          have hcomm := (part.integral_comp_comm hi).trans (by rw [hzero φ hφ, map_zero])
          refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hcomm
          simpa only [Complex.real_smul, smul_eq_mul, mul_comm] using
            (part.map_smul (φ x) (diff x)).symm)
  filter_upwards [hae_part Complex.reCLM, hae_part Complex.imCLM] with x hre him
  exact sub_eq_zero.mp (Complex.ext hre him)

/-- Non-vacuity witness: a constant function $v \equiv 1$ with $Dv \equiv 0$ solves the weak
Neumann resolvent problem $(\lambda - \Delta) 1 = \lambda$ on the open unit ball $B(0, 1)$. -/
example (lam : ℝ) :
    IsTruncatedNeumannResolvent (ball (0 : Euclid3) 1) lam (fun _ ↦ (lam : ℂ)) (fun _ ↦ 1) 0 where
  isOpen := isOpen_ball
  hasWeakGrad := fun k ↦ by
    refine ⟨⟨locallyIntegrableOn_const 1, locallyIntegrableOn_const 0, fun φ hφ ↦ ?_⟩,
      hasMultiIndexWeakDeriv_zero_fun _ _⟩
    simp only [Complex.one_re, one_mul, Pi.zero_apply, PiLp.zero_apply, Complex.zero_re, zero_mul,
      integral_zero, mul_zero, multiIndexPartialDeriv_unitMultiIndex]
    exact setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn hφ k
  locallyIntegrable_g := locallyIntegrable_const _
  locallyIntegrable_v := locallyIntegrable_const _
  locallyIntegrable_Dv := locallyIntegrable_const 0
  weak_eq := fun φ _ ↦ by simp

/-- Sharpness witness: a non-open singleton $\{0\} \subset \mathbb{R}^3$ cannot satisfy
`IsTruncatedNeumannResolvent`. -/
example (lam : ℝ) : ¬ IsTruncatedNeumannResolvent ({0} : Set Euclid3) lam 0 0 0 := fun h ↦ by
  have hopen : IsOpen ({0} : Set Euclid3) := h.isOpen
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen 0 rfl
  have hmem : (r / 2) • e3 0 ∈ ({0} : Set Euclid3) := hsub (by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos hr).le,
      show ‖e3 0‖ = 1 by simp [e3], mul_one]
    exact half_lt_self hr)
  have h0 : (r / 2) • e3 0 = 0 := hmem
  have hne : (r / 2 : ℝ) ≠ 0 := (half_pos hr).ne'
  have he0 : e3 0 ≠ 0 := by
    intro hzero; have := congrFun (congrArg WithLp.ofLp hzero) 0; simp [e3] at this
  exact hne ((smul_eq_zero.mp h0).resolve_right he0)

end TruncatedNeumannSetup

/-! ### Section 2: Chart Diffeomorphisms and Boundary-Strip Cutoff Estimate -/

section BoundaryStripCutoff

/-- Boundary-chart flattening map sending half-space coordinates `u` to physical coordinates. -/
abbrev chartF (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (u : Euclid3) : Euclid3 := z + Q (u + ψ (tangentialCoord u) • EuclideanSpace.single 2 1)

/-- Inverse boundary-chart map flattening physical coordinates `x` to half-space coordinates. -/
abbrev chartFinv (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (x : Euclid3) : Euclid3 :=
  Q.symm (x - z) - ψ (tangentialCoord (Q.symm (x - z))) • EuclideanSpace.single 2 1

/-- For the flat boundary graph $\psi = 0$, `chartF` reduces to the rigid motion
$u \mapsto z + Q u$. -/
@[simp] lemma chartF_zero (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (u : Euclid3) :
    chartF z Q 0 u = z + Q u := by
  simp [chartF]

/-- For the flat boundary graph $\psi = 0$, `chartFinv` reduces to $x \mapsto Q^{-1}(x - z)$. -/
@[simp] lemma chartFinv_zero (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (x : Euclid3) :
    chartFinv z Q 0 x = Q.symm (x - z) := by
  simp [chartFinv]

/-- Continuity of the boundary-chart flattening map `chartF` for any continuous boundary graph
$\psi$. -/
@[fun_prop] lemma continuous_chartF (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ : Continuous ψ) : Continuous (chartF z Q ψ) :=
  let tanCLM : Euclid3 →L[ℝ] Euc2 :=
    (WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap
  continuous_const.add (Q.continuous.comp
    (continuous_id.add ((hψ.comp tanCLM.continuous).smul continuous_const)))

/-- Continuity of the inverse boundary-chart map `chartFinv` for any continuous boundary graph
$\psi$. -/
@[fun_prop] lemma continuous_chartFinv (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ : Continuous ψ) : Continuous (chartFinv z Q ψ) :=
  let tanCLM : Euclid3 →L[ℝ] Euc2 :=
    (WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap
  (continuous_id.sub ((hψ.comp tanCLM.continuous).smul continuous_const)).comp
    (Q.symm.continuous.comp (continuous_id.sub continuous_const))

/-- Bijection, measure preservation, global Lipschitz/derivative bounds, and Fr\'echet derivatives
of the $C^1$ chart-flattening pair `(chartF, chartFinv)`. -/
lemma chart_diffeo_props (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1 / 4) :
    let tanCLM : Euclid3 →L[ℝ] Euc2 :=
      (WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap
    (∀ u, chartFinv z Q ψ (chartF z Q ψ u) = u) ∧
    (∀ x, chartF z Q ψ (chartFinv z Q ψ x) = x) ∧
    Continuous (chartF z Q ψ) ∧ Continuous (chartFinv z Q ψ) ∧
    MeasurePreserving (chartF z Q ψ) volume volume ∧
    MeasurePreserving (chartFinv z Q ψ) volume volume ∧
    LipschitzWith (5 / 4 : NNReal) (chartF z Q ψ) ∧
    LipschitzWith (5 / 4 : NNReal) (chartFinv z Q ψ) ∧
    (∀ u, HasFDerivAt (chartF z Q ψ)
      (Q.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ Euclid3 +
        ((fderiv ℝ ψ (tangentialCoord u)).comp tanCLM).smulRight (EuclideanSpace.single 2 1))) u) ∧
    (∀ x, HasFDerivAt (chartFinv z Q ψ)
      ((ContinuousLinearMap.id ℝ Euclid3 -
        ((fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp tanCLM).smulRight
          (EuclideanSpace.single 2 1)).comp Q.symm.toContinuousLinearMap) x) ∧
    (∀ u, ‖fderiv ℝ (chartF z Q ψ) u‖ ≤ 5 / 4) ∧
    (∀ x, ‖fderiv ℝ (chartFinv z Q ψ) x‖ ≤ 5 / 4) := by
  intro tanCLM
  let Φ : Euclid3 → Euclid3 := fun u ↦ u + ψ (tangentialCoord u) • e3 2
  let Ψ : Euclid3 → Euclid3 := fun y ↦ y - ψ (tangentialCoord y) • e3 2
  have htan_Φ (u : Euclid3) : tangentialCoord (Φ u) = tangentialCoord u := by
    ext i; fin_cases i <;> simp [Φ, tangentialCoord_apply, e3]
  have htan_Ψ (y : Euclid3) : tangentialCoord (Ψ y) = tangentialCoord y := by
    ext i; fin_cases i <;> simp [Ψ, tangentialCoord_apply, e3]
  have hFinvF (u : Euclid3) : chartFinv z Q ψ (chartF z Q ψ u) = u := by
    change Ψ (Q.symm ((z + Q (Φ u)) - z)) = u; simp [Ψ, Φ, htan_Φ]
  have hFFinv (x : Euclid3) : chartF z Q ψ (chartFinv z Q ψ x) = x := by
    change z + Q (Φ (Ψ (Q.symm (x - z)))) = x; simp [Ψ, Φ, htan_Ψ]
  have hF_cont : Continuous (chartF z Q ψ) :=
    continuous_const.add (Q.continuous.comp
      (continuous_id.add ((hψ_cd.continuous.comp tanCLM.continuous).smul continuous_const)))
  have hFinv_cont : Continuous (chartFinv z Q ψ) :=
    (continuous_id.sub ((hψ_cd.continuous.comp tanCLM.continuous).smul continuous_const)).comp
      (Q.symm.continuous.comp (continuous_id.sub continuous_const))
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
  have hF_mp : MeasurePreserving (chartF z Q ψ) μ₃ μ₃ :=
    ((measurePreserving_add_left μ₃ z).comp Q.measurePreserving).comp hΦ_mp
  have hFinv_mp : MeasurePreserving (chartFinv z Q ψ) μ₃ μ₃ := ⟨hFinv_cont.measurable, by
    conv_lhs => rw [← hF_mp.map_eq]
    rw [Measure.map_map hFinv_cont.measurable hF_mp.measurable,
      show chartFinv z Q ψ ∘ chartF z Q ψ = id from funext hFinvF, Measure.map_id]⟩
  have hS_norm (y' : Euc2) :
      ‖((fderiv ℝ ψ y').comp tanCLM).smulRight (e3 2)‖ ≤ 1 / 4 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        norm_smul, Real.norm_eq_abs, show ‖e3 2‖ = 1 by simp [e3], mul_one]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hDψ_bd y') (norm_tangentialCoord_le v) (norm_nonneg _) (by norm_num))
  have hF_fd (u : Euclid3) : HasFDerivAt (chartF z Q ψ)
      (Q.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ Euclid3 +
        ((fderiv ℝ ψ (tangentialCoord u)).comp tanCLM).smulRight (e3 2))) u := by
    have hΦ_fd : HasFDerivAt Φ (ContinuousLinearMap.id ℝ Euclid3 +
        ((fderiv ℝ ψ (tangentialCoord u)).comp tanCLM).smulRight (e3 2)) u :=
      (hasFDerivAt_id u).add ((((hψ_cd.differentiable one_ne_zero
        (tangentialCoord u)).hasFDerivAt).comp u tanCLM.hasFDerivAt).smul_const (e3 2))
    exact (Q.toContinuousLinearMap.hasFDerivAt.comp u hΦ_fd).const_add z
  have hFinv_fd (x : Euclid3) : HasFDerivAt (chartFinv z Q ψ)
      ((ContinuousLinearMap.id ℝ Euclid3 -
        ((fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp tanCLM).smulRight (e3 2)).comp
          Q.symm.toContinuousLinearMap) x := by
    have hΨ_fd (y : Euclid3) : HasFDerivAt Ψ (ContinuousLinearMap.id ℝ Euclid3 -
        ((fderiv ℝ ψ (tangentialCoord y)).comp tanCLM).smulRight (e3 2)) y :=
      (hasFDerivAt_id y).sub ((((hψ_cd.differentiable one_ne_zero
        (tangentialCoord y)).hasFDerivAt).comp y tanCLM.hasFDerivAt).smul_const (e3 2))
    have hlin : HasFDerivAt (fun x' ↦ Q.symm (x' - z)) Q.symm.toContinuousLinearMap x := by
      simpa [Function.comp_def] using
        (Q.symm.toContinuousLinearMap.hasFDerivAt (x := x - z)).comp x
          ((hasFDerivAt_id x).sub_const z)
    exact (hΨ_fd (Q.symm (x - z))).comp x hlin
  have hF_norm (u : Euclid3) : ‖fderiv ℝ (chartF z Q ψ) u‖ ≤ 5 / 4 := by
    rw [(hF_fd u).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hQ : ‖Q.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    have hA : ‖ContinuousLinearMap.id ℝ Euclid3 +
        ((fderiv ℝ ψ (tangentialCoord u)).comp tanCLM).smulRight (e3 2)‖ ≤ 5 / 4 := by
      linarith [norm_add_le (ContinuousLinearMap.id ℝ Euclid3)
        (((fderiv ℝ ψ (tangentialCoord u)).comp tanCLM).smulRight (e3 2)),
        ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Euclid3), hS_norm (tangentialCoord u)]
    exact (mul_le_mul hQ hA (norm_nonneg _) zero_le_one).trans (by norm_num)
  have hFinv_norm (x : Euclid3) : ‖fderiv ℝ (chartFinv z Q ψ) x‖ ≤ 5 / 4 := by
    rw [(hFinv_fd x).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hQ : ‖Q.symm.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    have hA : ‖ContinuousLinearMap.id ℝ Euclid3 -
        ((fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp tanCLM).smulRight (e3 2)‖ ≤
          5 / 4 := by
      linarith [norm_sub_le (ContinuousLinearMap.id ℝ Euclid3)
        (((fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp tanCLM).smulRight (e3 2)),
        ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Euclid3),
        hS_norm (tangentialCoord (Q.symm (x - z)))]
    exact (mul_le_mul hA hQ (norm_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨hFinvF, hFFinv, hF_cont, hFinv_cont, hF_mp, hFinv_mp,
    lipschitzWith_of_nnNorm_fderiv_le (fun u ↦ (hF_fd u).differentiableAt) fun u ↦
      NNReal.coe_le_coe.mp (by rw [coe_nnNorm]; exact_mod_cast hF_norm u),
    lipschitzWith_of_nnNorm_fderiv_le (fun x ↦ (hFinv_fd x).differentiableAt) fun x ↦
      NNReal.coe_le_coe.mp (by rw [coe_nnNorm]; exact_mod_cast hFinv_norm x),
    hF_fd, hFinv_fd, hF_norm, hFinv_norm⟩

/-- Half-space strip $L^r$ estimate on `normalStrip 0 δ` for test functions `φ : 𝓓(⊤, ℝ)`. -/
private lemma strip_norm_le_w1p_test {r δ : ℝ} (hr : 1 < r) (hδ : 0 < δ) [Fact (1 ≤ pQ r)]
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × Euc2))), ℝ)) :
    let uφ := W1p.ofTestFunctionₗ (volume : Measure (WithLp 2 (ℝ × Euc2))) ⊤ (pQ r) φ
    ‖W1p.value (W1p.restrictL (le_top : normalStrip (E := Euc2) 0 δ ≤ ⊤) uφ)‖ ≤
      r ^ (1 / r) * δ ^ (1 / r) * ‖uφ‖ := by
  intro uφ
  let S : Opens (WithLp 2 (ℝ × Euc2)) := normalStrip (E := Euc2) 0 δ
  let wφ := W1p.restrictL (le_top : S ≤ ⊤) uφ
  have hr1 : 1 ≤ r := hr.le
  have hr0 : (0 : ℝ) < r := by linarith
  have hp0 : pQ r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hpr : (pQ r).toReal = r := ENNReal.toReal_ofReal hr0.le
  have hφ_v : W1p.value uφ =ᵐ[volume.restrict ((⊤ : Opens (WithLp 2 (ℝ × Euc2))) : Set _)]
      (φ : WithLp 2 (ℝ × Euc2) → ℝ) := by
    rw [W1p.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae (mu := volume) (pQ r) φ
  have hφ_g : W1p.gradient uφ =ᵐ[volume.restrict ((⊤ : Opens (WithLp 2 (ℝ × Euc2))) : Set _)]
      ∇ (φ : WithLp 2 (ℝ × Euc2) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae (mu := volume) (pQ r) φ
  have hw_v : W1p.value wφ =ᵐ[volume.restrict (S : Set (WithLp 2 (ℝ × Euc2)))]
      (φ : WithLp 2 (ℝ × Euc2) → ℝ) := by
    have htop : W1p.value uφ =ᵐ[volume] (φ : WithLp 2 (ℝ × Euc2) → ℝ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hφ_v
    exact (W1p.value_restrictL_ae le_top uφ).trans (ae_mono Measure.restrict_le_self htop)
  have hpow : ‖W1p.value wφ‖ ^ r = ∫ x in (S : Set (WithLp 2 (ℝ × Euc2))), |φ x| ^ r := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow (f := W1p.value wφ) hp0 ENNReal.ofReal_ne_top
    rw [hpr] at h1
    rw [← h1]
    exact integral_congr_ae (hw_v.mono fun x hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs])
  have hpre : WithLp.toLp 2 ⁻¹' (S : Set (WithLp 2 (ℝ × Euc2))) =
      Ioo 0 δ ×ˢ (univ : Set Euc2) := by
    ext ⟨a, y⟩; simp [S, mem_normalStrip]
  have hf_int : Integrable (fun z : ℝ × Euc2 ↦ |φ (WithLp.toLp 2 z)| ^ r)
      ((volume.restrict (Ioo 0 δ)).prod volume) := by
    have hc : Continuous (fun x : WithLp 2 (ℝ × Euc2) ↦ |φ x| ^ r) :=
      φ.continuous.abs.rpow_const fun _ ↦ Or.inr hr0.le
    have hcs : HasCompactSupport (fun x : WithLp 2 (ℝ × Euc2) ↦ |φ x| ^ r) :=
      φ.hasCompactSupport.mono fun x hx hz ↦ hx (by simp [hz, hr0.ne'])
    have hi : Integrable (fun x : WithLp 2 (ℝ × Euc2) ↦ |φ x| ^ r) volume :=
      hc.integrable_of_hasCompactSupport hcs
    have hp : Integrable (fun z : ℝ × Euc2 ↦ |φ (WithLp.toLp 2 z)| ^ r)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (WithLp.volume_preserving_toLp ℝ Euc2).integrable_comp
        hi.aestronglyMeasurable |>.mpr hi
    exact hp.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hE_eq : ∫ x : WithLp 2 (ℝ × Euc2),
      (r - 1) * |φ x| ^ r + ‖fderiv ℝ (φ : WithLp 2 (ℝ × Euc2) → ℝ) x‖ ^ r =
      (r - 1) * ‖W1p.value uφ‖ ^ r + ‖W1p.gradient uφ‖ ^ r := by
    have h := integral_rpow_energy_eq_of_ae_eq (p := pQ r) ENNReal.ofReal_ne_top
      (u := (φ : WithLp 2 (ℝ × Euc2) → ℝ)) hφ_v hφ_g
    simpa only [Opens.coe_top, Measure.restrict_univ, hpr] using h
  have hE_le : (r - 1) * ‖W1p.value uφ‖ ^ r + ‖W1p.gradient uφ‖ ^ r ≤ r * ‖uφ‖ ^ r := by
    have h1 : ‖W1p.value uφ‖ ^ r ≤ ‖uφ‖ ^ r :=
      Real.rpow_le_rpow (norm_nonneg _) (W1p.norm_value_le uφ) hr0.le
    have h2 : ‖W1p.gradient uφ‖ ^ r ≤ ‖uφ‖ ^ r :=
      Real.rpow_le_rpow (norm_nonneg _) (W1p.norm_gradient_le uφ) hr0.le
    nlinarith [sub_nonneg.mpr hr1]
  have hstrip_rpow : ‖W1p.value wφ‖ ^ r ≤ r * δ * ‖uφ‖ ^ r := by
    rw [hpow]
    have hcoord := (WithLp.volume_preserving_toLp ℝ Euc2).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (ℝ × Euc2)).measurableEmbedding
      (fun x : WithLp 2 (ℝ × Euc2) ↦ |φ x| ^ r) (S : Set (WithLp 2 (ℝ × Euc2)))
    rw [hpre, Measure.volume_eq_prod] at hcoord
    rw [← hcoord, ← Measure.restrict_prod_eq_prod_univ, integral_prod _ hf_int]
    have hslice (a : ℝ) : ∫ y : Euc2, |φ (WithLp.toLp 2 (a, y))| ^ r ≤ r * ‖uφ‖ ^ r :=
      (integral_hyperplane_abs_rpow_le_integral (φ.contDiff.of_le (by simp))
        φ.hasCompactSupport a hr1).trans (hE_eq.le.trans hE_le)
    have hconst (M : ℝ) : ∫ _a in Ioo (0 : ℝ) δ, (r * M) = r * δ * M := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hδ.le, mul_left_comm, ← mul_assoc]
    exact (integral_mono_of_nonneg
      (Eventually.of_forall fun a ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := r * ‖uφ‖ ^ r))
      (Eventually.of_forall hslice)).trans_eq (hconst (‖uφ‖ ^ r))
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hstrip_rpow
    (show (0 : ℝ) ≤ 1 / r by positivity)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
    Real.mul_rpow hr0.le hδ.le, ← Real.rpow_mul (norm_nonneg _),
    mul_one_div_cancel hr0.ne', Real.rpow_one] at hroot
  exact hroot

/-- Half-space strip $L^r$ estimate on `normalStrip 0 δ` for whole-space `W^{1,r}(ℝ × ℝ²)`
functions via `strip_norm_le_w1p_test` and test-function density. -/
private lemma strip_norm_le_w1p {r δ : ℝ} (hr : 1 < r) (hδ : 0 < δ) [Fact (1 ≤ pQ r)]
    (v : W1p (volume : Measure (WithLp 2 (ℝ × Euc2))) ⊤ (pQ r)) :
    ‖W1p.value (W1p.restrictL (le_top : normalStrip (E := Euc2) 0 δ ≤ ⊤) v)‖ ≤
      r ^ (1 / r) * δ ^ (1 / r) * ‖v‖ := by
  let S : Opens (WithLp 2 (ℝ × Euc2)) := normalStrip (E := Euc2) 0 δ
  have hclosed : IsClosed {u : W1p (volume : Measure (WithLp 2 (ℝ × Euc2))) ⊤ (pQ r) |
      ‖(W1p.valueL.comp (W1p.restrictL (le_top : S ≤ ⊤))) u‖ ≤
        r ^ (1 / r) * δ ^ (1 / r) * ‖u‖} :=
    isClosed_le ((W1p.valueL.comp (W1p.restrictL (le_top : S ≤ ⊤))).continuous.norm)
      (continuous_const.mul continuous_norm)
  rw [← W1p.valueL_apply]
  exact (W1p.denseRange_ofTestFunctionₗ_top (p := pQ r) ENNReal.ofReal_ne_top).induction_on
    v hclosed fun φ ↦ by simpa only [ContinuousLinearMap.comp_apply, W1p.valueL_apply] using
      strip_norm_le_w1p_test hr hδ φ

/-- Single boundary-chart $L^r$ strip bound for `(1 - χ) η f` via `W1p.compMeasurePreservingL`
and `strip_norm_le_w1p`. -/
private lemma boundaryStrip_piece_bound {ΩR : Set Euclid3} (hopen : IsOpen ΩR)
    {r δ ρ : ℝ} (hr : 1 < r) (hδ_pos : 0 < δ) (hδ_ρ : 2 * δ < ρ) [Fact (1 ≤ pQ r)]
    (hcompl_ne : ΩRᶜ.Nonempty) (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1 / 4)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ →
      (z + Q y ∈ ΩR ↔ ψ (tangentialCoord y) < verticalCoord y))
    {χ η : Euclid3 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ_K : ∀ x ∈ closure ΩR ∩ {x : Euclid3 | δ / 2 ≤ Metric.infDist x ΩRᶜ}, χ x = 1)
    (hη_supp : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η)
    (hη_nn : ∀ x, 0 ≤ η x) (hη_le1 : ∀ x ∈ ΩR, η x ≤ 1)
    {f : Euclid3 → ℝ} (hf : MemLp f (pQ r) (volume.restrict ΩR))
    (W : W1p (volume : Measure Euclid3) ⊤ (pQ r))
    (hW_res : W1p.value W =ᵐ[volume.restrict ΩR] f) :
    lpNorm (fun x ↦ (1 - χ x) * η x * f x) (pQ r) (volume.restrict ΩR) ≤
      (5 / 4 : ℝ) * r ^ (1 / r) * δ ^ (1 / r) * ‖W‖ := by
  set μ := volume.restrict ΩR
  obtain ⟨_, hFFinv, _, _, hF_mp, hFinv_mp, hF_lip, hFinv_lip, _, _, _, _⟩ :=
    chart_diffeo_props z Q hψ_cd hDψ_bd
  let Φ : WithLp 2 (ℝ × Euc2) → Euclid3 := fun y ↦ chartF z Q ψ (tsEuc3ToProd.symm y)
  have hΦ_mp : MeasurePreserving Φ volume volume := hF_mp.comp measurePreserving_euclid3ToProd_symm
  have hΦ_lip : LipschitzWith (5 / 4 : NNReal) Φ := by
    have h1 := hF_lip.comp tsEuc3ToProd.symm.lipschitzWith
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [Φ, mul_one] using h1.dist_le_mul x y
  have hΦ_fd (y : WithLp 2 (ℝ × Euc2)) : ‖fderiv ℝ Φ y‖ ≤ 5 / 4 :=
    norm_fderiv_le_of_lipschitz ℝ hΦ_lip
  let compL := W1p.compMeasurePreservingL (p := pQ r) (U := ⊤) (V := ⊤)
    hΦ_mp (by simp) hΦ_lip.locallyLipschitz.locallyLipschitzOn (fun y _ ↦ hΦ_fd y)
  let Vi := compL W
  let S : Opens (WithLp 2 (ℝ × Euc2)) := normalStrip (E := Euc2) 0 δ
  have hVi_bd : ‖W1p.value (W1p.restrictL (le_top : S ≤ ⊤) Vi)‖ ≤
      (5 / 4 : ℝ) * r ^ (1 / r) * δ ^ (1 / r) * ‖W‖ := by
    have hs := strip_norm_le_w1p (r := r) hr hδ_pos Vi
    have hvn : ‖Vi‖ ≤ (5 / 4 : ℝ) * ‖W‖ :=
      (compL.le_opNorm W).trans (mul_le_mul_of_nonneg_right
        ((W1p.norm_compMeasurePreservingL_le _ _ _ _).trans_eq (by norm_num)) (norm_nonneg _))
    have hpos : 0 ≤ r ^ (1 / r) * δ ^ (1 / r) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hvn hpos]
  let S3 : Set Euclid3 := {u : Euclid3 | 0 < u 2 ∧ u 2 < δ}
  have hstrip_inc (x : Euclid3) (hx : x ∈ ΩR) (h1 : (1 - χ x) * η x ≠ 0) :
      chartFinv z Q ψ x ∈ S3 := by
    have hχne : χ x ≠ 1 := fun hc ↦ h1 (by simp [hc])
    have hts : x ∈ tsupport η := subset_tsupport _ (fun hz ↦ h1 (by simp [hz]))
    have hinf : Metric.infDist x ΩRᶜ < δ / 2 := by
      by_contra hge; exact hχne (hχ_K x ⟨subset_closure hx, not_lt.mp hge⟩)
    obtain ⟨y, hyc, hxy⟩ := (Metric.infDist_lt_iff hcompl_ne).mp hinf
    have hxz : ‖x - z‖ < ρ / 2 := by simpa [mem_ball, dist_eq_norm] using hη_supp.2.2 hts
    have hyz : ‖y - z‖ < ρ := by
      have hd : ‖y - x‖ < δ / 2 := by rwa [← dist_eq_norm, dist_comm]
      have htri := norm_add_le (y - x) (x - z)
      rw [sub_add_sub_cancel] at htri; linarith
    have hFinv2 (p : Euclid3) :
        (chartFinv z Q ψ p) 2 = Q.symm (p - z) 2 - ψ (tangentialCoord (Q.symm (p - z))) := by
      simp [chartFinv]
    have hx2_pos : 0 < (chartFinv z Q ψ x) 2 := by
      have hm := (hmatch (Q.symm (x - z)) (by rw [Q.symm.norm_map]; linarith)).mp
        (by simpa using hx)
      rw [verticalCoord_apply_of_pos (by omega : 0 < 3)] at hm
      change _ < Q.symm (x - z) 2 at hm; linarith [hFinv2 x]
    have hy2_le : (chartFinv z Q ψ y) 2 ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hm := (hmatch (Q.symm (y - z)) (by rw [Q.symm.norm_map]; exact hyz)).mpr
        (by rw [verticalCoord_apply_of_pos (by omega : 0 < 3)]
            change _ < Q.symm (y - z) 2; linarith [hFinv2 y])
      exact hyc (by simpa using hm)
    have hdiff : (chartFinv z Q ψ x) 2 - (chartFinv z Q ψ y) 2 ≤ (5 / 4 : ℝ) * ‖x - y‖ := by
      have h1' : |(chartFinv z Q ψ x - chartFinv z Q ψ y) 2| ≤
          ‖chartFinv z Q ψ x - chartFinv z Q ψ y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (chartFinv z Q ψ x - chartFinv z Q ψ y) 2
      have h2' := hFinv_lip.dist_le_mul x y
      rw [dist_eq_norm, dist_eq_norm] at h2'
      exact (le_abs_self _).trans (h1'.trans (by exact_mod_cast h2'))
    rw [dist_eq_norm] at hxy
    exact ⟨hx2_pos, by linarith⟩
  have hmeas_piece : AEStronglyMeasurable (fun x ↦ (1 - χ x) * η x * f x) μ :=
    (((continuous_const.sub hχ_cd.continuous).mul
      hη_supp.2.1.continuous).aestronglyMeasurable).mul hf.aestronglyMeasurable
  have hpre_S3 : tsEuc3ToProd.symm ⁻¹' S3 = (S : Set (WithLp 2 (ℝ × Euc2))) := by
    ext y; simp only [mem_preimage, S3, mem_ofPred_eq, S, SetLike.mem_coe, mem_normalStrip]
    have h2 : (tsEuc3ToProd.symm y) 2 = (WithLp.ofLp y).1 := by
      have h := verticalCoord_euclideanSplitJoin (n := 3) (by omega)
        (WithLp.ofLp y).2 (WithLp.ofLp y).1
      rw [verticalCoord_apply_of_pos (by omega : 0 < 3)] at h; exact h
    rw [h2]
  have hmp_total : MeasurePreserving (tsEuc3ToProd ∘ chartFinv z Q ψ) μ₃ volume :=
    measurePreserving_euclid3ToProd.comp hFinv_mp
  have hle_eLp : eLpNorm (fun x ↦ (1 - χ x) * η x * f x) (pQ r) μ ≤
      eLpNorm (W1p.value (W1p.restrictL (le_top : S ≤ ⊤) Vi)) (pQ r)
        (volume.restrict (S : Set (WithLp 2 (ℝ × Euc2)))) := by
    have hdom : eLpNorm (fun x ↦ (1 - χ x) * η x * f x) (pQ r) μ ≤
        eLpNorm (S3.indicator
          (fun u ↦ W1p.value W (chartF z Q ψ u)) ∘ chartFinv z Q ψ) (pQ r) μ₃ := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hopen.measurableSet.nullMeasurableSet]
      refine eLpNorm_mono_ae
        ((aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr hmeas_piece) ?_
      have hW_ae : ∀ᵐ x ∂μ₃, x ∈ ΩR → W1p.value W x = f x :=
        (ae_restrict_iff' hopen.measurableSet).mp hW_res
      filter_upwards [hW_ae] with x hxW
      by_cases hx : x ∈ ΩR
      · rw [Set.indicator_of_mem hx]
        by_cases h0 : (1 - χ x) * η x = 0
        · simp [h0]
        · have hin : chartFinv z Q ψ x ∈ S3 := hstrip_inc x hx h0
          simp only [Function.comp_apply, Set.indicator_of_mem hin, hFFinv, hxW hx,
            Real.norm_eq_abs, abs_mul]
          have hc1 : |1 - χ x| ≤ 1 := by
            rw [abs_of_nonneg (by linarith [(hχ_01 x).2])]; linarith [(hχ_01 x).1]
          have hc2 : |η x| ≤ 1 := by rw [abs_of_nonneg (hη_nn x)]; exact hη_le1 x hx
          have hc12 : |1 - χ x| * |η x| ≤ 1 :=
            (mul_le_mul hc1 hc2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          nlinarith [abs_nonneg (f x)]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
    refine hdom.trans_eq ?_
    have hVi_top : W1p.value Vi =ᵐ[volume] fun y ↦ W1p.value W (Φ y) := by
      have h := W1p.value_compMeasurePreservingL_ae (p := pQ r) (U := ⊤) (V := ⊤)
        hΦ_mp (by simp) hΦ_lip.locallyLipschitz.locallyLipschitzOn (fun y _ ↦ hΦ_fd y) W
      simpa only [Opens.coe_top, Measure.restrict_univ] using h
    have hVi_ae : W1p.value (W1p.restrictL (le_top : S ≤ ⊤) Vi)
        =ᵐ[volume.restrict (S : Set (WithLp 2 (ℝ × Euc2)))] fun y ↦ W1p.value W (Φ y) :=
      (W1p.value_restrictL_ae (le_top : S ≤ ⊤) Vi).trans (ae_mono Measure.restrict_le_self hVi_top)
    rw [eLpNorm_congr_ae hVi_ae]
    have hS_ind := eLpNorm_indicator_eq_eLpNorm_restrict (s := (S : Set (WithLp 2 (ℝ × Euc2))))
      S.2.measurableSet.nullMeasurableSet (f := fun y ↦ W1p.value W (Φ y)) (p := pQ r)
      (μ := volume)
    rw [← hS_ind]
    have hW_sm : AEStronglyMeasurable (W1p.value W) volume := by
      simpa [Opens.coe_top] using (Lp.memLp (W1p.value W)).aestronglyMeasurable
    have hsm_ind : AEStronglyMeasurable
        ((S : Set (WithLp 2 (ℝ × Euc2))).indicator (fun y ↦ W1p.value W (Φ y))) volume :=
      (hW_sm.comp_measurePreserving hΦ_mp).indicator S.2.measurableSet
    rw [← eLpNorm_comp_measurePreserving hsm_ind hmp_total]
    refine eLpNorm_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, Φ]
    by_cases hmem : chartFinv z Q ψ x ∈ S3
    · have hmem' : tsEuc3ToProd (chartFinv z Q ψ x) ∈ (S : Set (WithLp 2 (ℝ × Euc2))) := by
        rw [← hpre_S3, mem_preimage, tsEuc3ToProd.symm_apply_apply]; exact hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', tsEuc3ToProd.symm_apply_apply]
    · have hmem' : tsEuc3ToProd (chartFinv z Q ψ x) ∉ (S : Set (WithLp 2 (ℝ × Euc2))) := by
        rw [← hpre_S3, mem_preimage, tsEuc3ToProd.symm_apply_apply]; exact hmem
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
  have hfin : eLpNorm (W1p.value (W1p.restrictL (le_top : S ≤ ⊤) Vi)) (pQ r)
      (volume.restrict (S : Set (WithLp 2 (ℝ × Euc2)))) ≠ ⊤ := (Lp.memLp _).eLpNorm_ne_top
  exact ((ENNReal.toReal_mono hfin hle_eLp).trans_eq (Lp.norm_def _).symm).trans hVi_bd

/-- Lift a real scalar boundary-strip cutoff estimate to complex scalar and `Vec3C` fields. -/
private lemma boundaryStrip_complex_and_vec_of_real {ΩR : Set Euclid3} {r K : ℝ}
    (hr : 1 < r) (hK : 0 ≤ K) {χ : Euclid3 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hreal : ∀ (f : Euclid3 → ℝ) (g : Euclid3 → Euclid3),
      (∀ k : Fin 3, HasMultiIndexWeakDeriv ΩR (unitMultiIndex k) f (fun x ↦ g x k)) →
      MemLp f (pQ r) (volume.restrict ΩR) → MemLp g (pQ r) (volume.restrict ΩR) →
      lpNorm (fun x ↦ (1 - χ x) * f x) (pQ r) (volume.restrict ΩR) ≤
        K * (lpNorm f (pQ r) (volume.restrict ΩR) + lpNorm g (pQ r) (volume.restrict ΩR))) :
    let μ := volume.restrict ΩR
    (∀ (w : Euclid3 → ℂ) (Dw : Euclid3 → Vec3C),
      HasWeakGradScalarOn ΩR w Dw → MemLp w (pQ r) μ → MemLp Dw (pQ r) μ →
      lpNorm (fun x ↦ (1 - χ x) • w x) (pQ r) μ ≤
        6 * K * (lpNorm w (pQ r) μ + lpNorm Dw (pQ r) μ)) ∧
    (∀ (w : Euclid3 → Vec3C) (Dw : Euclid3 → Mat3C),
      HasWeakSpatialGradVec ΩR w Dw → MemLp w (pQ r) μ → MemLp Dw (pQ r) μ →
      lpNorm (fun x ↦ (1 - χ x) • w x) (pQ r) μ ≤
        6 * K * (lpNorm w (pQ r) μ + lpNorm Dw (pQ r) μ)) := by
  set μ := volume.restrict ΩR
  have h1χ_bd : ∀ᵐ x ∂μ, |1 - χ x| ≤ 1 := Eventually.of_forall fun x ↦ by
    rw [abs_of_nonneg (by linarith [(hχ_01 x).2])]; linarith [(hχ_01 x).1]
  have hscalar (w : Euclid3 → ℂ) (Dw : Euclid3 → Vec3C)
      (hgrad : HasWeakGradScalarOn ΩR w Dw) (hw : MemLp w (pQ r) μ) (hDw : MemLp Dw (pQ r) μ) :
      lpNorm (fun x ↦ (1 - χ x) • w x) (pQ r) μ ≤
        2 * K * (lpNorm w (pQ r) μ + lpNorm Dw (pQ r) μ) := by
    have hsm : MemLp (fun x ↦ (1 - χ x) • w x) (pQ r) μ :=
      (lpNorm_smul_real_le zero_le_one (continuous_const.sub hχ_cd.continuous).aestronglyMeasurable
        h1χ_bd hw).1
    have hpart (part : ℂ →L[ℝ] ℝ) (hpb : ∀ z : ℂ, |part z| ≤ ‖z‖)
        (hwk : ∀ k : Fin 3, HasMultiIndexWeakDeriv ΩR (unitMultiIndex k)
          (fun x ↦ part (w x)) (fun x ↦ part (Dw x k))) :
        lpNorm (fun x ↦ part ((1 - χ x) • w x)) (pQ r) μ ≤
          K * (lpNorm w (pQ r) μ + lpNorm Dw (pQ r) μ) := by
      have heq : (fun x ↦ part ((1 - χ x) • w x)) = fun x ↦ (1 - χ x) * part (w x) := by
        ext x; rw [map_smul, smul_eq_mul]
      rw [heq]
      have hpw := part.comp_memLp' hw
      have hpDw : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Dw x k)) (pQ r) μ :=
        memLp_piLp_iff.mpr fun k ↦ part.comp_memLp' (memLp_piLp_apply hDw k)
      refine (hreal _ _ hwk hpw hpDw).trans (mul_le_mul_of_nonneg_left (add_le_add
        (ENNReal.toReal_mono hw.eLpNorm_ne_top (eLpNorm_mono_ae hpw.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hpb (w x))))
        (ENNReal.toReal_mono hDw.eLpNorm_ne_top (eLpNorm_mono_ae hpDw.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
              EuclideanSpace.norm_sq_eq]
            exact Finset.sum_le_sum fun k _ ↦ by
              simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hpb (Dw x k)) 2))))
        hK)
    have hre := hpart Complex.reCLM Complex.abs_re_le_norm (fun k ↦ (hgrad k).1)
    have him := hpart Complex.imCLM Complex.abs_im_le_norm (fun k ↦ (hgrad k).2)
    exact (lpNorm_re_im_le hr.le hsm).trans (by
      change lpNorm (fun x ↦ Complex.reCLM ((1 - χ x) • w x)) (pQ r) μ +
        lpNorm (fun x ↦ Complex.imCLM ((1 - χ x) • w x)) (pQ r) μ ≤ _
      linarith [add_le_add hre him])
  refine ⟨fun w Dw hg hw hDw ↦ ?_, fun w Dw hg hw hDw ↦ ?_⟩
  · have hnn : 0 ≤ K * (lpNorm w (pQ r) μ + lpNorm Dw (pQ r) μ) :=
      mul_nonneg hK (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    linarith [hscalar w Dw hg hw hDw]
  · have hsm : MemLp (fun x ↦ (1 - χ x) • w x) (pQ r) μ :=
      (lpNorm_smul_real_le zero_le_one (continuous_const.sub hχ_cd.continuous).aestronglyMeasurable
        h1χ_bd hw).1
    refine (lpNorm_piLp_le_sum hr.le hsm).trans ?_
    have hj (j : Fin 3) : lpNorm (fun x ↦ ((1 - χ x) • w x) j) (pQ r) μ ≤
        2 * K * (lpNorm w (pQ r) μ + lpNorm Dw (pQ r) μ) := by
      have hrow : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ Dw x (j, k)) (pQ r) μ :=
        memLp_piLp_iff.mpr fun k ↦ memLp_piLp_apply hDw (j, k)
      have hrow_le : lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ Dw x (j, k)) (pQ r) μ ≤
          lpNorm Dw (pQ r) μ :=
        ENNReal.toReal_mono hDw.eLpNorm_ne_top (eLpNorm_mono_ae hrow.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
              EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
            exact Finset.single_le_sum (f := fun j' : Fin 3 ↦ ∑ k : Fin 3, ‖Dw x (j', k)‖ ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)))
      exact (hscalar (fun x ↦ w x j) (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ Dw x (j, k))
        (fun k ↦ hg j k) (memLp_piLp_apply hw j) hrow).trans
        (mul_le_mul_of_nonneg_left (add_le_add (lpNorm_piLp_apply_le hw j) hrow_le) (by linarith))
    calc ∑ j : Fin 3, lpNorm (fun x ↦ ((1 - χ x) • w x) j) (pQ r) μ
        ≤ ∑ _j : Fin 3, (2 * K * (lpNorm w (pQ r) μ + lpNorm Dw (pQ r) μ)) :=
          Finset.sum_le_sum fun j _ ↦ hj j
      _ = 6 * K * (lpNorm w (pQ r) μ + lpNorm Dw (pQ r) μ) := by simp; ring

/-- **Boundary-strip $O(\delta^{1/r})$ cutoff estimate on $\Omega_R$**: for every $1 < r < \infty$
there exist $C_r, \delta_0 > 0$ such that for every $\delta \in (0, \delta_0)$ there is an interior
cutoff $\chi \in C_c^\infty(\Omega_R; [0, 1])$ controlling $\|(1 - \chi) w\|_{L^r(\Omega_R)}$ by
$C_r \delta^{1/r} (\|w\|_{L^r(\Omega_R)} + \|Dw\|_{L^r(\Omega_R)})$ simultaneously for all scalar
and vector $W^{1,r}(\Omega_R)$ fields. -/
theorem exists_boundaryStrip_cutoff_bound {Ω : Set Euclid3} {R r : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hr : 1 < r) :
    let ΩR := truncatedDomain Ω R
    ∃ C_r δ₀ : ℝ, 0 < C_r ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ χ : Euclid3 → ℝ, IsSmoothCompactSupportedOn ΩR χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ (w : Euclid3 → ℂ) (Dw : Euclid3 → Vec3C),
          HasWeakGradScalarOn ΩR w Dw →
          MemLp w (ENNReal.ofReal r) (volume.restrict ΩR) →
          MemLp Dw (ENNReal.ofReal r) (volume.restrict ΩR) →
          lpNorm (fun x ↦ (1 - χ x) • w x) (ENNReal.ofReal r) (volume.restrict ΩR) ≤
            C_r * δ ^ (1 / r) * (lpNorm w (ENNReal.ofReal r) (volume.restrict ΩR) +
              lpNorm Dw (ENNReal.ofReal r) (volume.restrict ΩR))) ∧
        (∀ (w : Euclid3 → Vec3C) (Dw : Euclid3 → Mat3C),
          HasWeakSpatialGradVec ΩR w Dw →
          MemLp w (ENNReal.ofReal r) (volume.restrict ΩR) →
          MemLp Dw (ENNReal.ofReal r) (volume.restrict ΩR) →
          lpNorm (fun x ↦ (1 - χ x) • w x) (ENNReal.ofReal r) (volume.restrict ΩR) ≤
            C_r * δ ^ (1 / r) * (lpNorm w (ENNReal.ofReal r) (volume.restrict ΩR) +
              lpNorm Dw (ENNReal.ofReal r) (volume.restrict ΩR))) := by
  intro ΩR; set μ := volume.restrict ΩR
  have : Fact (1 ≤ pQ r) := fact_pQ_ge_one hr.le
  have hlip : IsBoundedLipschitzDomain ΩR := isBoundedLipschitzDomain_truncatedDomain hΩ hR hcompl
  have hopen : IsOpen ΩR := hlip.isOpen
  have hbdd : Bornology.IsBounded ΩR := (isBoundedLipschitzDomain_iff.mp hlip).1
  obtain ⟨Ext, hExt_id, _⟩ := exists_w1p_extension_lipschitzDomain hlip (r := r)
  obtain ⟨_, _, hbdry⟩ := hasCkHolderBoundary_truncatedDomain hΩ hR hcompl
  obtain ⟨N, z, Q, ρ, _, ψ, η₀, η, hchart, ⟨hη₀_supp, hη₀_01⟩, hη_info, hsum_one⟩ :=
    exists_c11_partition_of_unity hbdry hbdd (by norm_num : (0 : ℝ) < 1 / 4)
  have hρ_pos (i : Fin N) : 0 < ρ i := (hchart i).2.1
  have hψ_cd (i : Fin N) : ContDiff ℝ 1 (ψ i) := (hchart i).2.2.2.2.2.1
  have hDψ_bd (i : Fin N) : ∀ y' : Euc2, ‖fderiv ℝ (ψ i) y'‖ ≤ 1 / 4 :=
    (hchart i).2.2.2.2.2.2.2.2.1
  have hmatch (i : Fin N) : ∀ y : Euclid3, ‖y‖ < ρ i →
      (z i + Q i y ∈ ΩR ↔ ψ i (tangentialCoord y) < verticalCoord y) :=
    (hchart i).2.2.2.2.2.2.2.2.2.2
  have hη_supp (i : Fin N) : IsSmoothCompactSupportedOn (ball (z i) (ρ i / 2)) (η i) :=
    (hη_info i).1
  have hη_nn (i : Fin N) (x : Euclid3) : 0 ≤ η i x := ((hη_info i).2 x).1
  have hcompl_ne : ΩRᶜ.Nonempty := ⟨(2 * R) • e3 0, fun hmem ↦ by
    have hb := mem_ball_zero_iff.mp (truncatedDomain_subset_ball Ω R hmem)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), show ‖e3 0‖ = 1 by simp [e3], mul_one] at hb
    linarith⟩
  obtain ⟨d₀, hd₀_pos, hd₀⟩ : ∃ d₀ > 0, ∀ x ∈ tsupport η₀, d₀ ≤ Metric.infDist x ΩRᶜ := by
    by_cases hne : (tsupport η₀).Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hη₀_supp.1.isCompact.exists_isMinOn hne
        (Metric.continuous_infDist_pt ΩRᶜ).continuousOn
      have hpos : 0 < Metric.infDist x₀ ΩRᶜ :=
        (hopen.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp
          (not_not.mpr (hη₀_supp.2.2 hx₀))
      exact ⟨Metric.infDist x₀ ΩRᶜ, hpos, fun x hx ↦ hmin hx⟩
    · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_d0, hδ₀_ρ⟩ :
      ∃ δ₀ > 0, δ₀ ≤ d₀ ∧ ∀ i : Fin N, 2 * δ₀ < ρ i := by
    have hfin : ∀ s : Finset (Fin N), ∃ δ > 0, δ ≤ d₀ ∧ ∀ i ∈ s, 2 * δ < ρ i := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨d₀, hd₀_pos, le_rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      | insert a s _ ih =>
        obtain ⟨δ, hδp, hδd, hδs⟩ := ih
        refine ⟨min δ (ρ a / 4), lt_min hδp (div_pos (hρ_pos a) (by norm_num)),
          (min_le_left _ _).trans hδd, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · linarith [min_le_right δ (ρ i / 4), hρ_pos i]
        · linarith [min_le_left δ (ρ a / 4), hδs i his]
    obtain ⟨δ, h1, h2, h3⟩ := hfin Finset.univ
    exact ⟨δ, h1, h2, fun i ↦ h3 i (Finset.mem_univ i)⟩
  let C_real : ℝ := (N : ℝ) * (5 / 4 : ℝ) * r ^ (1 / r) * (‖Ext‖ + 1) + 1
  refine ⟨6 * C_real, δ₀, by positivity, hδ₀_pos, fun δ hδ_pos hδ_lt ↦ ?_⟩
  let K : Set Euclid3 := closure ΩR ∩ {x : Euclid3 | δ / 2 ≤ Metric.infDist x ΩRᶜ}
  have hK_cpt : IsCompact K :=
    (isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).inter_right
      (isClosed_le continuous_const (Metric.continuous_infDist_pt ΩRᶜ))
  have hK_sub : K ⊆ ΩR := fun x hx ↦ by
    have hpos : 0 < Metric.infDist x ΩRᶜ := lt_of_lt_of_le (half_pos hδ_pos) hx.2
    have hnot : x ∉ ΩRᶜ := (hopen.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mpr hpos
    exact not_not.mp hnot
  obtain ⟨χ, hχ_cd, hχ_rng, hχ_one, hχ_cpt, hχ_ts⟩ := hK_cpt.exists_contDiff_cutoff hopen hK_sub
  have hχ_01 (x : Euclid3) : 0 ≤ χ x ∧ χ x ≤ 1 := hχ_rng ⟨x, rfl⟩
  have hχ_K (x : Euclid3) (hx : x ∈ K) : χ x = 1 := interior_subset (hχ_one hx)
  have hη₀_zero (x : Euclid3) : (1 - χ x) * η₀ x = 0 := by
    by_cases hx : x ∈ tsupport η₀
    · have hxK : x ∈ K := ⟨subset_closure (hη₀_supp.2.2 hx), by
        change δ / 2 ≤ Metric.infDist x ΩRᶜ; linarith [hd₀ x hx, hδ₀_d0, hδ_lt, hδ_pos]⟩
      rw [hχ_K x hxK, sub_self, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hη_le1 (i : Fin N) (x : Euclid3) (hx : x ∈ ΩR) : η i x ≤ 1 := by
    have h1 : η i x ≤ ∑ j : Fin N, η j x :=
      Finset.single_le_sum (fun j _ ↦ hη_nn j x) (Finset.mem_univ i)
    linarith [hsum_one x (subset_closure hx), (hη₀_01 x).1]
  have hreal_bound (f : Euclid3 → ℝ) (g : Euclid3 → Euclid3)
      (hweak : ∀ k : Fin 3, HasMultiIndexWeakDeriv ΩR (unitMultiIndex k) f (fun x ↦ g x k))
      (hf : MemLp f (pQ r) μ) (hg : MemLp g (pQ r) μ) :
      lpNorm (fun x ↦ (1 - χ x) * f x) (pQ r) μ ≤
        C_real * δ ^ (1 / r) * (lpNorm f (pQ r) μ + lpNorm g (pQ r) μ) := by
    obtain ⟨w, hw_v, hw_g⟩ := exists_w1p_of_coord_weak_deriv hopen hf hg
      (coord_weak_of_hasMultiIndexWeakDeriv hweak)
    let W := Ext w
    have hW_res : W1p.value W =ᵐ[μ] f := by
      have hres : W1p.restrictL (le_top : (⟨ΩR, hopen⟩ : Opens Euclid3) ≤ ⊤) W = w :=
        DFunLike.congr_fun hExt_id w
      rw [← hres] at hw_v
      exact (W1p.value_restrictL_ae (le_top : (⟨ΩR, hopen⟩ : Opens Euclid3) ≤ ⊤) W).symm.trans hw_v
    have hW_norm : ‖W‖ ≤ (‖Ext‖ + 1) * (lpNorm f (pQ r) μ + lpNorm g (pQ r) μ) := by
      have hw_n : ‖w‖ ≤ lpNorm f (pQ r) μ + lpNorm g (pQ r) μ := by
        refine (W1p.norm_le_norm_value_add_norm_gradient w).trans_eq (congrArg₂ (· + ·) ?_ ?_)
        · rw [Lp.norm_def, lpNorm]
          exact congrArg ENNReal.toReal (eLpNorm_congr_ae hw_v)
        · rw [Lp.norm_def, lpNorm]
          exact congrArg ENNReal.toReal (eLpNorm_congr_ae hw_g)
      exact (Ext.le_opNorm w).trans (mul_le_mul (by linarith) hw_n (norm_nonneg _) (by positivity))
    have hsplit : (fun x ↦ (1 - χ x) * f x) =ᵐ[μ]
        fun x ↦ ∑ i : Fin N, (1 - χ x) * η i x * f x :=
      (ae_restrict_iff' hopen.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
        dsimp only; rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hs : ∑ i : Fin N, η i x = 1 - η₀ x := by linarith [hsum_one x (subset_closure hx)]
        rw [hs]; linear_combination (hη₀_zero x) * f x)
    have hpm (i : Fin N) : MemLp (fun x ↦ (1 - χ x) * η i x * f x) (pQ r) μ := by
      have hbd_i : ∀ᵐ x ∂μ, |(1 - χ x) * η i x| ≤ 1 := (ae_restrict_iff' hopen.measurableSet).mpr
        (Eventually.of_forall fun x hx ↦ by
          rw [abs_mul, abs_of_nonneg (by linarith [(hχ_01 x).2]), abs_of_nonneg (hη_nn i x)]
          exact (mul_le_mul (by linarith [(hχ_01 x).1]) (hη_le1 i x hx)
            (hη_nn i x) zero_le_one).trans_eq (one_mul 1))
      exact (lpNorm_smul_real_le zero_le_one
        ((continuous_const.sub hχ_cd.continuous).mul
          (hη_supp i).2.1.continuous).aestronglyMeasurable hbd_i hf).1
    have hsum_le : lpNorm (fun x ↦ (1 - χ x) * f x) (pQ r) μ ≤
        ∑ i : Fin N, lpNorm (fun x ↦ (1 - χ x) * η i x * f x) (pQ r) μ := by
      rw [lpNorm_congr_ae hsplit]
      have h1 := eLpNorm_sum_le (μ := μ) (s := Finset.univ)
        (f := fun i x ↦ (1 - χ x) * η i x * f x) (fact_pQ_ge_one hr.le).out
      rw [show (∑ i : Fin N, fun x ↦ (1 - χ x) * η i x * f x) =
        fun x ↦ ∑ i : Fin N, (1 - χ x) * η i x * f x by ext x; simp] at h1
      have hfin : ∑ i : Fin N, eLpNorm (fun x ↦ (1 - χ x) * η i x * f x) (pQ r) μ ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun i _ ↦ (hpm i).eLpNorm_ne_top
      exact (ENNReal.toReal_mono hfin h1).trans_eq
        (ENNReal.toReal_sum fun i _ ↦ (hpm i).eLpNorm_ne_top)
    have hpiece_all (i : Fin N) :
        lpNorm (fun x ↦ (1 - χ x) * η i x * f x) (pQ r) μ ≤
          (5 / 4 : ℝ) * r ^ (1 / r) * δ ^ (1 / r) * ‖W‖ :=
      boundaryStrip_piece_bound hopen hr hδ_pos (by linarith [hδ₀_ρ i]) hcompl_ne
        (z i) (Q i) (hψ_cd i) (hDψ_bd i) (hmatch i) hχ_cd hχ_01 hχ_K
        (hη_supp i) (hη_nn i) (hη_le1 i) hf W hW_res
    have hle_C : (N : ℝ) * (5 / 4 : ℝ) * r ^ (1 / r) * (‖Ext‖ + 1) ≤ C_real :=
      le_add_of_nonneg_right zero_le_one
    have hnn_d : 0 ≤ δ ^ (1 / r) * (lpNorm f (pQ r) μ + lpNorm g (pQ r) μ) :=
      mul_nonneg (by positivity) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    calc lpNorm (fun x ↦ (1 - χ x) * f x) (pQ r) μ
        ≤ ∑ _i : Fin N, ((5 / 4 : ℝ) * r ^ (1 / r) * δ ^ (1 / r) * ‖W‖) :=
          hsum_le.trans (Finset.sum_le_sum fun i _ ↦ hpiece_all i)
      _ = (N : ℝ) * (5 / 4 : ℝ) * r ^ (1 / r) * δ ^ (1 / r) * ‖W‖ := by simp; ring
      _ ≤ (N : ℝ) * (5 / 4 : ℝ) * r ^ (1 / r) * δ ^ (1 / r) *
            ((‖Ext‖ + 1) * (lpNorm f (pQ r) μ + lpNorm g (pQ r) μ)) :=
          mul_le_mul_of_nonneg_left hW_norm (by positivity)
      _ = ((N : ℝ) * (5 / 4 : ℝ) * r ^ (1 / r) * (‖Ext‖ + 1)) *
            (δ ^ (1 / r) * (lpNorm f (pQ r) μ + lpNorm g (pQ r) μ)) := by ring
      _ ≤ C_real * δ ^ (1 / r) * (lpNorm f (pQ r) μ + lpNorm g (pQ r) μ) :=
          (mul_le_mul_of_nonneg_right hle_C hnn_d).trans_eq (by ring)
  have hboth := boundaryStrip_complex_and_vec_of_real hr (K := C_real * δ ^ (1 / r))
    (by positivity) hχ_cd hχ_01 hreal_bound
  exact ⟨χ, ⟨hχ_cpt, hχ_cd, hχ_ts⟩, hχ_01,
    fun w Dw hg hw hDw ↦ (hboth.1 w Dw hg hw hDw).trans_eq (by ring),
    fun w Dw hg hw hDw ↦ (hboth.2 w Dw hg hw hDw).trans_eq (by ring)⟩

end BoundaryStripCutoff

end PaperLib.Analysis.PDE
