module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.WeakDerivative
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Stein Kernel and Regularized Distance for Lipschitz Hypographs

This module supplies the geometric and analytic primitives for the Stein $H^2$ extension operator
across a Lipschitz graph $\{y_3 = \psi(y')\} \subset \mathbb{R}^3$:

* a smooth compactly supported 1D Stein kernel `steinKernel` supported in
  $[5/4, 7/4] \subset (1, 2)$ satisfying $\int \phi = 1$ and $\int t \phi(t)\,dt = 0$;
* a $C^2$ regularized distance $\delta$ on the open epigraph
  $U_+ = \{y \in \mathbb{R}^3 : \psi(y') < y_3\}$ of any $M$-Lipschitz profile
  $\psi : \mathbb{R}^2 \to \mathbb{R}$, constructed via scale-homogeneous 2D mollification
  $\tilde\psi(x', s)$ and the inverse function theorem on $(x', s) \mapsto (x', \tilde\psi + K s)$,
  with uniform bounds on $\delta / (y_3 - \psi(y'))$, $\|D\delta\|$, $\delta \|D^2\delta\|$, and
  the vertical reflection slope $\partial_3 (y_3 - \lambda \delta(y)) \in [-(1 + C_0), -1]$ for
  all $\lambda \in [1, 2]$.

## Main declarations

* `MeasureTheory.steinKernel`, `MeasureTheory.contDiff_steinKernel`,
  `MeasureTheory.steinKernel_eq_zero_of_not_mem`, `MeasureTheory.integral_steinKernel`,
  `MeasureTheory.integral_mul_steinKernel`, `MeasureTheory.setIntegral_steinKernel_Icc`,
  `MeasureTheory.setIntegral_mul_steinKernel_Icc`: smooth 1D Stein kernel with exact zeroth and
  first moments.
* `MeasureTheory.exists_regularizedDistance_of_lipschitz`: existence of a continuous regularized
  distance $\delta$ on $\mathbb{R}^3$, $C^2$ on the open epigraph $U_+$, with exact equivalence
  and first/second derivative bounds.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace MeasureTheory

private abbrev Euclid2 : Type := EuclideanSpace ℝ (Fin 2)

section SteinKernel

/-- Base smooth bump on $\mathbb{R}$ centered at $3/2$ with support $(5/4, 7/4) \subset (1, 2)$. -/
private def steinBaseBump : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private def steinBaseWeight : ℝ → ℝ :=
  steinBaseBump.normed (volume : Measure ℝ)

private def steinMean : ℝ :=
  ∫ t : ℝ, t * steinBaseWeight t

private def steinVar : ℝ :=
  ∫ t : ℝ, (t - steinMean) ^ 2 * steinBaseWeight t

private lemma steinBaseWeight_eq_zero_of_not_mem {t : ℝ}
    (ht : t ∉ Set.Icc (5 / 4 : ℝ) (7 / 4)) : steinBaseWeight t = 0 := by
  have hcl : closedBall (3 / 2 : ℝ) (1 / 4) = Set.Icc (5 / 4 : ℝ) (7 / 4) := by
    rw [Real.closedBall_eq_Icc]; norm_num
  have hnot : t ∉ tsupport steinBaseWeight := by
    rw [steinBaseWeight, steinBaseBump.tsupport_normed_eq, show steinBaseBump.rOut = 1 / 4 from rfl,
      hcl]
    exact ht
  exact image_eq_zero_of_notMem_tsupport hnot

private lemma integrable_mul_steinBaseWeight (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun t : ℝ ↦ f t * steinBaseWeight t) (volume : Measure ℝ) :=
  (hf.mul steinBaseBump.continuous_normed).integrable_of_hasCompactSupport
    steinBaseBump.hasCompactSupport_normed.mul_left

private lemma steinVar_pos : 0 < steinVar := by
  let g : ℝ → ℝ := fun t ↦ (t - steinMean) ^ 2 * steinBaseWeight t
  have hg_cont : Continuous g :=
    ((continuous_id.sub continuous_const).pow 2).mul steinBaseBump.continuous_normed
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t ↦
    mul_nonneg (sq_nonneg _) (steinBaseBump.nonneg_normed t)
  have hg_int : Integrable g (volume : Measure ℝ) :=
    integrable_mul_steinBaseWeight (fun t ↦ (t - steinMean) ^ 2)
      ((continuous_id.sub continuous_const).pow 2)
  have hsupp : (Function.support g).Nonempty := by
    by_cases hm : steinMean = 3 / 2
    · refine ⟨13 / 8, ?_⟩
      simp only [Function.mem_support, g, hm, ne_eq, mul_eq_zero, sq_eq_zero_iff]
      push Not
      refine ⟨by norm_num, ?_⟩
      have hmem : (13 / 8 : ℝ) ∈ Function.support steinBaseWeight := by
        rw [steinBaseWeight, steinBaseBump.support_normed_eq, Real.ball_eq_Ioo]
        change (13 / 8 : ℝ) ∈ Set.Ioo (3 / 2 - 1 / 4) (3 / 2 + 1 / 4)
        constructor <;> norm_num
      exact hmem
    · refine ⟨3 / 2, ?_⟩
      simp only [Function.mem_support, g, ne_eq, mul_eq_zero, sq_eq_zero_iff]
      push Not
      refine ⟨sub_ne_zero.mpr (Ne.symm hm), ?_⟩
      rw [← Function.mem_support, steinBaseWeight, steinBaseBump.support_normed_eq]
      exact mem_ball_self steinBaseBump.rOut_pos
  exact (integral_pos_iff_support_of_nonneg hg_nonneg hg_int).mpr
    ((hg_cont.isOpen_support).measure_pos volume hsupp)

/-- Smooth compactly supported 1D Stein extension kernel on $[5/4, 7/4] \subset (1, 2)$ with
$\int \phi = 1$ and $\int t\,\phi(t)\,dt = 0$. -/
def steinKernel (t : ℝ) : ℝ :=
  (1 - (steinMean / steinVar) * (t - steinMean)) * steinBaseWeight t

/-- Smoothness of `steinKernel`. -/
theorem contDiff_steinKernel : ContDiff ℝ ∞ steinKernel :=
  (contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    steinBaseBump.contDiff_normed

/-- `steinKernel` vanishes outside $[5/4, 7/4]$. -/
theorem steinKernel_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Set.Icc (5 / 4 : ℝ) (7 / 4)) :
    steinKernel t = 0 := by
  simp [steinKernel, steinBaseWeight_eq_zero_of_not_mem ht]

/-- Compact support of `steinKernel`. -/
theorem hasCompactSupport_steinKernel : HasCompactSupport steinKernel :=
  steinBaseBump.hasCompactSupport_normed.mul_left

/-- Integrability of `steinKernel`. -/
theorem integrable_steinKernel : Integrable steinKernel (volume : Measure ℝ) :=
  contDiff_steinKernel.continuous.integrable_of_hasCompactSupport hasCompactSupport_steinKernel

private lemma integral_sub_mean_steinBaseWeight :
    ∫ t : ℝ, (t - steinMean) * steinBaseWeight t = 0 := by
  have h1 : Integrable steinBaseWeight (volume : Measure ℝ) := steinBaseBump.integrable_normed
  have h2 : Integrable (fun t : ℝ ↦ t * steinBaseWeight t) (volume : Measure ℝ) :=
    integrable_mul_steinBaseWeight id continuous_id
  have hsplit : (fun t : ℝ ↦ (t - steinMean) * steinBaseWeight t) =
      fun t ↦ t * steinBaseWeight t - steinMean * steinBaseWeight t := by
    ext t; ring
  rw [hsplit, integral_sub h2 (h1.const_mul steinMean), integral_const_mul]
  change steinMean - steinMean * ∫ t : ℝ, steinBaseWeight t = 0
  rw [steinBaseWeight, steinBaseBump.integral_normed]; ring

/-- Zeroth moment $\int_{\mathbb{R}} \phi(t)\,dt = 1$. -/
theorem integral_steinKernel : ∫ t : ℝ, steinKernel t = 1 := by
  have h1 : Integrable steinBaseWeight (volume : Measure ℝ) := steinBaseBump.integrable_normed
  have h3 : Integrable (fun t : ℝ ↦ (t - steinMean) * steinBaseWeight t) (volume : Measure ℝ) :=
    integrable_mul_steinBaseWeight (fun t ↦ t - steinMean) (continuous_id.sub continuous_const)
  have heq : steinKernel = fun t ↦
      steinBaseWeight t - (steinMean / steinVar) * ((t - steinMean) * steinBaseWeight t) := by
    ext t; unfold steinKernel; ring
  rw [heq, integral_sub h1 (h3.const_mul _), integral_const_mul,
    integral_sub_mean_steinBaseWeight, mul_zero, sub_zero, steinBaseWeight,
    steinBaseBump.integral_normed]

/-- First moment $\int_{\mathbb{R}} t\,\phi(t)\,dt = 0$. -/
theorem integral_mul_steinKernel : ∫ t : ℝ, t * steinKernel t = 0 := by
  have h2 : Integrable (fun t : ℝ ↦ t * steinBaseWeight t) (volume : Measure ℝ) :=
    integrable_mul_steinBaseWeight id continuous_id
  have h3 : Integrable (fun t : ℝ ↦ (t - steinMean) * steinBaseWeight t) (volume : Measure ℝ) :=
    integrable_mul_steinBaseWeight (fun t ↦ t - steinMean) (continuous_id.sub continuous_const)
  have h4 : Integrable (fun t : ℝ ↦ (t - steinMean) ^ 2 * steinBaseWeight t)
      (volume : Measure ℝ) :=
    integrable_mul_steinBaseWeight (fun t ↦ (t - steinMean) ^ 2)
      ((continuous_id.sub continuous_const).pow 2)
  have hsum : Integrable (fun t : ℝ ↦ (t - steinMean) ^ 2 * steinBaseWeight t +
      steinMean * ((t - steinMean) * steinBaseWeight t)) (volume : Measure ℝ) :=
    h4.add (h3.const_mul _)
  have heq : (fun t : ℝ ↦ t * steinKernel t) = fun t ↦
      t * steinBaseWeight t -
        (steinMean / steinVar) * ((t - steinMean) ^ 2 * steinBaseWeight t +
          steinMean * ((t - steinMean) * steinBaseWeight t)) := by
    ext t; unfold steinKernel; ring
  rw [heq, integral_sub h2 (hsum.const_mul _), integral_const_mul,
    integral_add h4 (h3.const_mul _), integral_const_mul, integral_sub_mean_steinBaseWeight,
    mul_zero, add_zero]
  change steinMean - (steinMean / steinVar) * steinVar = 0
  rw [div_mul_cancel₀ _ steinVar_pos.ne', sub_self]

/-- Zeroth moment restricted to $[1, 2]$. -/
theorem setIntegral_steinKernel_Icc : ∫ t in Set.Icc (1 : ℝ) 2, steinKernel t = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_steinKernel]
  intro t ht
  exact steinKernel_eq_zero_of_not_mem fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩

/-- First moment restricted to $[1, 2]$. -/
theorem setIntegral_mul_steinKernel_Icc : ∫ t in Set.Icc (1 : ℝ) 2, t * steinKernel t = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_mul_steinKernel]
  intro t ht
  rw [steinKernel_eq_zero_of_not_mem fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩, mul_zero]

end SteinKernel

section RegularizedProfile

private theorem contDiffOn_two_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {f : E → F} {f' : E → E →L[ℝ] F} {f'' : E → E →L[ℝ] E →L[ℝ] F}
    (hf : ∀ x ∈ U, HasFDerivAt f (f' x) x)
    (hf' : ∀ x ∈ U, HasFDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' U) : ContDiffOn ℝ 2 f U := by
  have hcd0 : ContDiffOn ℝ 0 f'' U := contDiffOn_zero.mpr hf''
  have hcd1 : ContDiffOn ℝ 1 f' U := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx ↦ (hf' x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hcd0.congr fun x hx ↦ (hf' x hx).fderiv
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hcd1.congr fun x hx ↦ (hf x hx).fderiv

private lemma continuous_of_lipschitz {ψ : Euclid2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hψ : ∀ x' z', |ψ x' - ψ z'| ≤ M * ‖x' - z'‖) : Continuous ψ := by
  rw [Metric.continuous_iff]
  intro x' ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun z' hz' ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hz'
  calc |ψ z' - ψ x'| = |ψ x' - ψ z'| := abs_sub_comm _ _
    _ ≤ M * ‖x' - z'‖ := hψ x' z'
    _ = M * ‖z' - x'‖ := by rw [norm_sub_rev]
    _ ≤ (M + 1) * ‖z' - x'‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hz' (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Open upper half-space in $\mathbb{R}^2 \times \mathbb{R}$. -/
private def upperProd : Set (Euclid2 × ℝ) := {q | 0 < q.2}

private lemma isOpen_upperProd : IsOpen upperProd :=
  isOpen_lt continuous_const continuous_snd

private def mollBump2 : ContDiffBump (0 : Euclid2) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def moll2 : Euclid2 → ℝ :=
  mollBump2.normed (volume : Measure Euclid2)

/-- Homogeneous 2D mollification kernel $G(u, s) = s^{-2}\rho(u/s)$ for $s > 0$. -/
private def homKernel (q : Euclid2 × ℝ) : ℝ :=
  if 0 < q.2 then q.2⁻¹ ^ 2 * moll2 (q.2⁻¹ • q.1) else 0

private lemma homKernel_of_pos (u : Euclid2) {s : ℝ} (hs : 0 < s) :
    homKernel (u, s) = s⁻¹ ^ 2 * moll2 (s⁻¹ • u) := by
  unfold homKernel; simp [hs]

private lemma contDiffOn_homKernel : ContDiffOn ℝ ∞ homKernel upperProd := by
  have hraw : ContDiffOn ℝ ∞ (fun q : Euclid2 × ℝ ↦ q.2⁻¹ ^ 2 * moll2 (q.2⁻¹ • q.1)) upperProd := by
    have hinv : ContDiffOn ℝ ∞ (fun q : Euclid2 × ℝ ↦ q.2⁻¹) upperProd :=
      contDiffOn_snd.inv fun q hq ↦ ne_of_gt hq
    exact (hinv.pow 2).mul (mollBump2.contDiff_normed.comp_contDiffOn (hinv.smul contDiffOn_fst))
  exact hraw.congr fun q hq ↦ homKernel_of_pos q.1 hq

private lemma homKernel_nonneg (q : Euclid2 × ℝ) : 0 ≤ homKernel q := by
  unfold homKernel
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (mollBump2.nonneg_normed _)
  · exact le_rfl

private lemma homKernel_eq_zero_of_le_norm (u : Euclid2) {s : ℝ} (hs : 0 < s)
    (hle : s ≤ ‖u‖) : homKernel (u, s) = 0 := by
  rw [homKernel_of_pos u hs]
  have hnot : s⁻¹ • u ∉ Function.support moll2 := by
    rw [moll2, mollBump2.support_normed_eq, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), not_lt, inv_mul_eq_div, show mollBump2.rOut = 1 from rfl,
      one_le_div hs]
    exact hle
  rw [Function.notMem_support.mp hnot, mul_zero]

private lemma fderiv_homKernel_eq_zero_of_lt_norm (u : Euclid2) {s : ℝ} (hs : 0 < s)
    (hlt : s < ‖u‖) :
    fderiv ℝ homKernel (u, s) = 0 ∧ fderiv ℝ (fderiv ℝ homKernel) (u, s) = 0 := by
  let W : Set (Euclid2 × ℝ) := {p | 0 < p.2 ∧ p.2 < ‖p.1‖}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_norm.comp continuous_fst))
  have hqW : (u, s) ∈ W := ⟨hs, hlt⟩
  have hzero : homKernel =ᶠ[𝓝 (u, s)] 0 := by
    filter_upwards [hW_open.mem_nhds hqW] with p hp
    exact homKernel_eq_zero_of_le_norm p.1 hp.1 hp.2.le
  have h1 : fderiv ℝ homKernel (u, s) = 0 := by
    rw [hzero.fderiv_eq]; exact fderiv_const_apply 0
  have h1_ev : fderiv ℝ homKernel =ᶠ[𝓝 (u, s)] 0 := by
    filter_upwards [hW_open.mem_nhds hqW] with p hp
    have hpz : homKernel =ᶠ[𝓝 p] 0 := by
      filter_upwards [hW_open.mem_nhds hp] with r hr
      exact homKernel_eq_zero_of_le_norm r.1 hr.1 hr.2.le
    rw [hpz.fderiv_eq]; exact fderiv_const_apply 0
  have h2 : fderiv ℝ (fderiv ℝ homKernel) (u, s) = 0 := by
    rw [h1_ev.fderiv_eq]; exact fderiv_const_apply 0
  exact ⟨h1, h2⟩

private lemma homKernel_smul {s : ℝ} (hs : 0 < s) {q : Euclid2 × ℝ} (hq : 0 < q.2) :
    homKernel (s • q) = s⁻¹ ^ 2 * homKernel q := by
  rw [show s • q = (s • q.1, s * q.2) from rfl, homKernel_of_pos _ (mul_pos hs hq),
    homKernel_of_pos _ hq, mul_inv, mul_pow, smul_smul]
  have hcan : q.2⁻¹ * s⁻¹ * s = q.2⁻¹ := by field_simp [hs.ne', hq.ne']
  have hcan' : s⁻¹ * q.2⁻¹ * s = q.2⁻¹ := by rw [mul_comm s⁻¹]; exact hcan
  rw [hcan']
  ring

private lemma fderiv_smul_hom {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Euclid2 × ℝ) → F} {k : ℕ} (hf : ContDiffOn ℝ ∞ f upperProd)
    (hhom : ∀ {s : ℝ}, 0 < s → ∀ {q : Euclid2 × ℝ}, 0 < q.2 → f (s • q) = s⁻¹ ^ k • f q)
    {s : ℝ} (hs : 0 < s) {q : Euclid2 × ℝ} (hq : 0 < q.2) :
    fderiv ℝ f (s • q) = s⁻¹ ^ (k + 1) • fderiv ℝ f q := by
  have hsq : s • q ∈ upperProd := mul_pos hs hq
  have hS : HasFDerivAt (fun p : Euclid2 × ℝ ↦ s • p)
      (s • ContinuousLinearMap.id ℝ (Euclid2 × ℝ)) q :=
    (s • ContinuousLinearMap.id ℝ (Euclid2 × ℝ)).hasFDerivAt
  have hfq : HasFDerivAt f (fderiv ℝ f q) q :=
    ((hf.contDiffAt (isOpen_upperProd.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hfsq : HasFDerivAt f (fderiv ℝ f (s • q)) (s • q) :=
    ((hf.contDiffAt (isOpen_upperProd.mem_nhds hsq)).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hfsq.comp q hS
  have hev : (fun p : Euclid2 × ℝ ↦ f (s • p)) =ᶠ[𝓝 q] fun p ↦ s⁻¹ ^ k • f p := by
    filter_upwards [isOpen_upperProd.mem_nhds hq] with p hp
    exact hhom hs hp
  have hrhs := (hfq.const_smul (s⁻¹ ^ k)).congr_of_eventuallyEq hev
  have heq := hcomp.unique hrhs
  have hlhs : (fderiv ℝ f (s • q)).comp (s • ContinuousLinearMap.id ℝ (Euclid2 × ℝ)) =
      s • fderiv ℝ f (s • q) :=
    ContinuousLinearMap.ext fun v ↦ by simp
  rw [hlhs] at heq
  have hmul := congrArg (fun L ↦ s⁻¹ • L) heq
  rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, smul_smul, ← pow_succ'] at hmul
  exact hmul

private lemma fderiv_homKernel_smul {s : ℝ} (hs : 0 < s) {q : Euclid2 × ℝ} (hq : 0 < q.2) :
    fderiv ℝ homKernel (s • q) = s⁻¹ ^ 3 • fderiv ℝ homKernel q :=
  fderiv_smul_hom contDiffOn_homKernel
    (fun {_} hs' {_} hq' ↦ by simpa [smul_eq_mul] using homKernel_smul hs' hq') hs hq

private lemma fderiv2_homKernel_smul {s : ℝ} (hs : 0 < s) {q : Euclid2 × ℝ} (hq : 0 < q.2) :
    fderiv ℝ (fderiv ℝ homKernel) (s • q) = s⁻¹ ^ 4 • fderiv ℝ (fderiv ℝ homKernel) q :=
  fderiv_smul_hom (contDiffOn_homKernel.fderiv_of_isOpen isOpen_upperProd (by simp))
    (fun {_} hs' {_} hq' ↦ fderiv_homKernel_smul hs' hq') hs hq

private lemma integral_homKernel_sub (x' : Euclid2) {s : ℝ} (hs : 0 < s) :
    ∫ w' : Euclid2, homKernel (x' - w', s) = 1 := by
  have hneg : ∫ u : Euclid2, homKernel (-u, s) = ∫ u : Euclid2, homKernel (u, s) := by
    have h := Measure.integral_comp_smul (volume : Measure Euclid2)
      (fun u : Euclid2 ↦ homKernel (u, s)) (-1 : ℝ)
    simpa [finrank_euclideanSpace_fin] using h
  have hstep1 : ∫ w' : Euclid2, homKernel (x' - w', s) = ∫ u : Euclid2, homKernel (u, s) := by
    have htrans := integral_add_right_eq_self (μ := (volume : Measure Euclid2))
      (fun u : Euclid2 ↦ homKernel (-u, s)) (-x')
    have hfn : (fun w' : Euclid2 ↦ homKernel (-(w' + -x'), s)) =
        fun w' : Euclid2 ↦ homKernel (x' - w', s) := by
      ext w'; congr 2; abel
    rw [hfn] at htrans
    exact htrans.trans hneg
  rw [hstep1]
  have hfn : (fun u : Euclid2 ↦ homKernel (u, s)) =
      fun u : Euclid2 ↦ s⁻¹ ^ 2 * moll2 (s⁻¹ • u) :=
    funext fun u ↦ homKernel_of_pos u hs
  rw [hfn, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume moll2 hs.le,
    finrank_euclideanSpace_fin, smul_eq_mul, moll2, mollBump2.integral_normed,
    mul_one, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne')]

private lemma exists_homKernel_deriv_bounds :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ (u : Euclid2) {s : ℝ}, 0 < s → ‖u‖ ≤ s →
        ‖fderiv ℝ homKernel (u, s)‖ ≤ B₁ * s⁻¹ ^ 3) ∧
      (∀ (u : Euclid2) {s : ℝ}, 0 < s → ‖u‖ ≤ s →
        ‖fderiv ℝ (fderiv ℝ homKernel) (u, s)‖ ≤ B₂ * s⁻¹ ^ 4) := by
  have hcd1 : ContDiffOn ℝ ∞ (fderiv ℝ homKernel) upperProd :=
    contDiffOn_homKernel.fderiv_of_isOpen isOpen_upperProd (by simp)
  have hcd2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ homKernel)) upperProd :=
    hcd1.fderiv_of_isOpen isOpen_upperProd (by simp)
  have hK_sub : ∀ u ∈ closedBall (0 : Euclid2) 1, (u, (1 : ℝ)) ∈ upperProd :=
    fun _ _ ↦ (zero_lt_one : (0 : ℝ) < 1)
  have hc1 : ContinuousOn (fun u : Euclid2 ↦ fderiv ℝ homKernel (u, (1 : ℝ)))
      (closedBall 0 1) :=
    hcd1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hK_sub
  have hc2 : ContinuousOn (fun u : Euclid2 ↦ fderiv ℝ (fderiv ℝ homKernel) (u, (1 : ℝ)))
      (closedBall 0 1) :=
    hcd2.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hK_sub
  obtain ⟨b₁, hb₁⟩ := (isCompact_closedBall (0 : Euclid2) 1).exists_bound_of_continuousOn hc1
  obtain ⟨b₂, hb₂⟩ := (isCompact_closedBall (0 : Euclid2) 1).exists_bound_of_continuousOn hc2
  have hscale (u : Euclid2) {s : ℝ} (hs : 0 < s) (hle : ‖u‖ ≤ s) :
      s⁻¹ • u ∈ closedBall (0 : Euclid2) 1 ∧ (u, s) = s • (s⁻¹ • u, (1 : ℝ)) := by
    refine ⟨?_, Prod.ext ?_ ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
        inv_mul_eq_div, div_le_one hs]
      exact hle
    · change u = s • (s⁻¹ • u); rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    · change s = s * 1; ring
  refine ⟨max b₁ 0, max b₂ 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro u s hs hle
    obtain ⟨hv, hq⟩ := hscale u hs hle
    rw [hq, fderiv_homKernel_smul hs zero_lt_one, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) 3), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hb₁ _ hv).trans (le_max_left _ _))
      (pow_nonneg (inv_nonneg.mpr hs.le) 3)
  · intro u s hs hle
    obtain ⟨hv, hq⟩ := hscale u hs hle
    rw [hq, fderiv2_homKernel_smul hs zero_lt_one, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) 4), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hb₂ _ hv).trans (le_max_left _ _))
      (pow_nonneg (inv_nonneg.mpr hs.le) 4)

/-- Regularized profile $\tilde\psi(x', s) = \int G(x' - w', s) \psi(w')\,dw'$ for $s > 0$. -/
private def regProfile (ψ : Euclid2 → ℝ) (q : Euclid2 × ℝ) : ℝ :=
  ∫ w' : Euclid2, homKernel (q.1 - w', q.2) * ψ w'

private lemma regProfile_hasFDerivAt_and_contDiffOn {ψ : Euclid2 → ℝ} (hψ_cont : Continuous ψ) :
    ContDiffOn ℝ 2 (regProfile ψ) upperProd ∧
      (∀ q ∈ upperProd,
        HasFDerivAt (regProfile ψ)
          (∫ w' : Euclid2, ψ w' • fderiv ℝ homKernel (q.1 - w', q.2)) q) ∧
      (∀ q ∈ upperProd,
        HasFDerivAt (fderiv ℝ (regProfile ψ))
          (∫ w' : Euclid2, ψ w' • fderiv ℝ (fderiv ℝ homKernel) (q.1 - w', q.2)) q) := by
  have hcd1 : ContDiffOn ℝ ∞ (fderiv ℝ homKernel) upperProd :=
    contDiffOn_homKernel.fderiv_of_isOpen isOpen_upperProd (by simp)
  have hcd2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ homKernel)) upperProd :=
    hcd1.fderiv_of_isOpen isOpen_upperProd (by simp)
  have htrans (w' : Euclid2) (q : Euclid2 × ℝ) :
      HasFDerivAt (fun p : Euclid2 × ℝ ↦ (p.1 - w', p.2))
        (ContinuousLinearMap.id ℝ (Euclid2 × ℝ)) q := by
    have hfun : (fun p : Euclid2 × ℝ ↦ (p.1 - w', p.2)) = fun p ↦ p + (-w', (0 : ℝ)) := by
      ext p <;> simp [sub_eq_add_neg]
    rw [hfun]
    exact (hasFDerivAt_id q).add_const (-w', (0 : ℝ))
  have hloc : ∀ q₀ ∈ upperProd,
      ∃ (U₀ : Set (Euclid2 × ℝ)) (R : ℝ),
        IsOpen U₀ ∧ q₀ ∈ U₀ ∧ U₀ ⊆ upperProd ∧
        (∀ q ∈ U₀, ∀ w' : Euclid2, w' ∉ closedBall (0 : Euclid2) R →
          q.2 < ‖q.1 - w'‖) := by
    intro q₀ hq₀
    have hq₀_pos : 0 < q₀.2 := hq₀
    refine ⟨ball q₀.1 (q₀.2 / 2) ×ˢ Set.Ioo (q₀.2 / 2) (3 * q₀.2 / 2),
      ‖q₀.1‖ + 2 * q₀.2 + 1, isOpen_ball.prod isOpen_Ioo,
      ⟨mem_ball_self (half_pos hq₀_pos), by constructor <;> linarith⟩,
      fun q hq ↦ by change 0 < q.2; linarith [hq.2.1], ?_⟩
    intro q hq w' hw'
    rw [mem_closedBall_zero_iff, not_le] at hw'
    have hq1 : ‖q.1‖ < ‖q₀.1‖ + q₀.2 / 2 := by
      have hdist : ‖q.1 - q₀.1‖ < q₀.2 / 2 := by simpa [dist_eq_norm] using hq.1
      calc ‖q.1‖ = ‖(q.1 - q₀.1) + q₀.1‖ := by abel_nf
        _ ≤ ‖q.1 - q₀.1‖ + ‖q₀.1‖ := norm_add_le _ _
        _ < ‖q₀.1‖ + q₀.2 / 2 := by linarith
    have htri : ‖w'‖ ≤ ‖q.1 - w'‖ + ‖q.1‖ := by
      calc ‖w'‖ = ‖-(q.1 - w') + q.1‖ := by abel_nf
        _ ≤ ‖-(q.1 - w')‖ + ‖q.1‖ := norm_add_le _ _
        _ = ‖q.1 - w'‖ + ‖q.1‖ := by rw [norm_neg]
    linarith [hq.2.2]
  have hd1 : ∀ q₀ ∈ upperProd,
      HasFDerivAt (regProfile ψ)
        (∫ w' : Euclid2, ψ w' • fderiv ℝ homKernel (q₀.1 - w', q₀.2)) q₀ := by
    intro q₀ hq₀
    obtain ⟨U₀, R, hU₀_open, hq₀U, hU₀_sub, hfar⟩ := hloc q₀ hq₀
    let K : Set Euclid2 := closedBall (0 : Euclid2) R
    let F : (Euclid2 × ℝ) → Euclid2 → ℝ := fun q w' ↦ homKernel (q.1 - w', q.2) * ψ w'
    have hF_deriv (w' : Euclid2) (q : Euclid2 × ℝ) (hq : q ∈ U₀) :
        HasFDerivAt (fun p ↦ F p w') (ψ w' • fderiv ℝ homKernel (q.1 - w', q.2)) q := by
      have hmem : (q.1 - w', q.2) ∈ upperProd := show 0 < q.2 from hU₀_sub hq
      have hG : HasFDerivAt homKernel (fderiv ℝ homKernel (q.1 - w', q.2)) (q.1 - w', q.2) :=
        ((contDiffOn_homKernel.contDiffAt (isOpen_upperProd.mem_nhds hmem)).differentiableAt
          (by simp)).hasFDerivAt
      have hcomp := hG.comp q (htrans w' q)
      rw [ContinuousLinearMap.comp_id] at hcomp
      simpa [F, mul_comm] using hcomp.mul_const (ψ w')
    have hF_cont : ContinuousOn F.uncurry (U₀ ×ˢ K) :=
      (contDiffOn_homKernel.continuousOn.comp
        (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
          (continuous_snd.comp continuous_fst)).continuousOn
        fun (p : (Euclid2 × ℝ) × Euclid2) (hp : p ∈ U₀ ×ˢ K) ↦
          show 0 < p.1.2 from hU₀_sub hp.1).mul
        (hψ_cont.comp continuous_snd).continuousOn
    have hF_fderiv_cont : ContinuousOn
        (fun p : (Euclid2 × ℝ) × Euclid2 ↦ fderiv ℝ (fun y ↦ F y p.2) p.1) (U₀ ×ˢ K) :=
      ((hψ_cont.comp continuous_snd).continuousOn.smul
        (hcd1.continuousOn.comp
          (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
            (continuous_snd.comp continuous_fst)).continuousOn
          fun (p : (Euclid2 × ℝ) × Euclid2) (hp : p ∈ U₀ ×ˢ K) ↦
            show 0 < p.1.2 from hU₀_sub hp.1)).congr
        fun p hp ↦ (hF_deriv p.2 p.1 hp.1).fderiv
    have hset := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume)
      (hU₀_open.mem_nhds hq₀U) (isCompact_closedBall 0 R) measurableSet_closedBall
      measure_closedBall_lt_top.ne Subset.rfl hF_cont
      (fun w' _ q hq ↦ (hF_deriv w' q hq).differentiableAt.differentiableWithinAt)
      hF_fderiv_cont
    have hev : regProfile ψ =ᶠ[𝓝 q₀] fun q ↦ ∫ w' in K, F q w' := by
      filter_upwards [hU₀_open.mem_nhds hq₀U] with q hq
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w' hw' ↦ by
        simp [F, homKernel_eq_zero_of_le_norm (q.1 - w') (hU₀_sub hq) (hfar q hq w' hw').le]
    have hval : (∫ w' in K, fderiv ℝ (fun q ↦ F q w') q₀) =
        ∫ w' : Euclid2, ψ w' • fderiv ℝ homKernel (q₀.1 - w', q₀.2) := by
      rw [setIntegral_congr_fun measurableSet_closedBall fun w' _ ↦ (hF_deriv w' q₀ hq₀U).fderiv]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w' hw' ↦ by
        rw [(fderiv_homKernel_eq_zero_of_lt_norm (q₀.1 - w') hq₀ (hfar q₀ hq₀U w' hw')).1,
          smul_zero]
    rw [hval] at hset
    exact hset.congr_of_eventuallyEq hev
  have hd2 : ∀ q₀ ∈ upperProd,
      HasFDerivAt (fderiv ℝ (regProfile ψ))
        (∫ w' : Euclid2, ψ w' • fderiv ℝ (fderiv ℝ homKernel) (q₀.1 - w', q₀.2)) q₀ := by
    intro q₀ hq₀
    obtain ⟨U₀, R, hU₀_open, hq₀U, hU₀_sub, hfar⟩ := hloc q₀ hq₀
    let K : Set Euclid2 := closedBall (0 : Euclid2) R
    let F₁ : (Euclid2 × ℝ) → Euclid2 → (Euclid2 × ℝ) →L[ℝ] ℝ :=
      fun q w' ↦ ψ w' • fderiv ℝ homKernel (q.1 - w', q.2)
    have hF₁_deriv (w' : Euclid2) (q : Euclid2 × ℝ) (hq : q ∈ U₀) :
        HasFDerivAt (fun p ↦ F₁ p w')
          (ψ w' • fderiv ℝ (fderiv ℝ homKernel) (q.1 - w', q.2)) q := by
      have hmem : (q.1 - w', q.2) ∈ upperProd := show 0 < q.2 from hU₀_sub hq
      have hG : HasFDerivAt (fderiv ℝ homKernel)
          (fderiv ℝ (fderiv ℝ homKernel) (q.1 - w', q.2)) (q.1 - w', q.2) :=
        ((hcd1.contDiffAt (isOpen_upperProd.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      have hcomp := hG.comp q (htrans w' q)
      rw [ContinuousLinearMap.comp_id] at hcomp
      exact hcomp.const_smul (ψ w')
    have hF₁_cont : ContinuousOn F₁.uncurry (U₀ ×ˢ K) :=
      (hψ_cont.comp continuous_snd).continuousOn.smul
        (hcd1.continuousOn.comp
          (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
            (continuous_snd.comp continuous_fst)).continuousOn
          fun (p : (Euclid2 × ℝ) × Euclid2) (hp : p ∈ U₀ ×ˢ K) ↦
            show 0 < p.1.2 from hU₀_sub hp.1)
    have hF₁_fderiv_cont : ContinuousOn
        (fun p : (Euclid2 × ℝ) × Euclid2 ↦ fderiv ℝ (fun y ↦ F₁ y p.2) p.1) (U₀ ×ˢ K) :=
      ((hψ_cont.comp continuous_snd).continuousOn.smul
        (hcd2.continuousOn.comp
          (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
            (continuous_snd.comp continuous_fst)).continuousOn
          fun (p : (Euclid2 × ℝ) × Euclid2) (hp : p ∈ U₀ ×ˢ K) ↦
            show 0 < p.1.2 from hU₀_sub hp.1)).congr
        fun p hp ↦ (hF₁_deriv p.2 p.1 hp.1).fderiv
    have hset := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume)
      (hU₀_open.mem_nhds hq₀U) (isCompact_closedBall 0 R) measurableSet_closedBall
      measure_closedBall_lt_top.ne Subset.rfl hF₁_cont
      (fun w' _ q hq ↦ (hF₁_deriv w' q hq).differentiableAt.differentiableWithinAt)
      hF₁_fderiv_cont
    have hev : fderiv ℝ (regProfile ψ) =ᶠ[𝓝 q₀] fun q ↦ ∫ w' in K, F₁ q w' := by
      filter_upwards [hU₀_open.mem_nhds hq₀U] with q hq
      rw [(hd1 q (hU₀_sub hq)).fderiv]
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w' hw' ↦ by
        simp [F₁, (fderiv_homKernel_eq_zero_of_lt_norm (q.1 - w') (hU₀_sub hq)
          (hfar q hq w' hw')).1]
    have hval : (∫ w' in K, fderiv ℝ (fun q ↦ F₁ q w') q₀) =
        ∫ w' : Euclid2, ψ w' • fderiv ℝ (fderiv ℝ homKernel) (q₀.1 - w', q₀.2) := by
      rw [setIntegral_congr_fun measurableSet_closedBall fun w' _ ↦ (hF₁_deriv w' q₀ hq₀U).fderiv]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w' hw' ↦ by
        rw [(fderiv_homKernel_eq_zero_of_lt_norm (q₀.1 - w') hq₀ (hfar q₀ hq₀U w' hw')).2,
          smul_zero]
    rw [hval] at hset
    exact hset.congr_of_eventuallyEq hev
  have hc2 : ContinuousOn (fun q : Euclid2 × ℝ ↦
      ∫ w' : Euclid2, ψ w' • fderiv ℝ (fderiv ℝ homKernel) (q.1 - w', q.2)) upperProd := by
    intro q₀ hq₀
    obtain ⟨U₀, R, hU₀_open, hq₀U, hU₀_sub, hfar⟩ := hloc q₀ hq₀
    have hcU : ContinuousOn (fun q : Euclid2 × ℝ ↦
        ∫ w' : Euclid2, ψ w' • fderiv ℝ (fderiv ℝ homKernel) (q.1 - w', q.2)) U₀ := by
      refine continuousOn_integral_of_compact_support (isCompact_closedBall (0 : Euclid2) R) ?_ ?_
      · exact (hψ_cont.comp continuous_snd).continuousOn.smul
          (hcd2.continuousOn.comp
            (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
              (continuous_snd.comp continuous_fst)).continuousOn
            fun p hp ↦ show 0 < p.1.2 from hU₀_sub hp.1)
      · intro q w' hq hw'
        rw [(fderiv_homKernel_eq_zero_of_lt_norm (q.1 - w') (hU₀_sub hq) (hfar q hq w' hw')).2,
          smul_zero]
    exact (hcU.continuousAt (hU₀_open.mem_nhds hq₀U)).continuousWithinAt
  have hcd2_reg : ContDiffOn ℝ 2 (regProfile ψ) upperProd := by
    refine contDiffOn_two_of_hasFDerivAt isOpen_upperProd hd1 ?_ hc2
    intro q hq
    exact (hd2 q hq).congr_of_eventuallyEq
      (by filter_upwards [isOpen_upperProd.mem_nhds hq] with p hp; exact (hd1 p hp).fderiv.symm)
  exact ⟨hcd2_reg, hd1, hd2⟩

private lemma integral_fderiv_homKernel_eq_zero {q : Euclid2 × ℝ} (hq : q ∈ upperProd) :
    (∫ w' : Euclid2, fderiv ℝ homKernel (q.1 - w', q.2)) = 0 ∧
      (∫ w' : Euclid2, fderiv ℝ (fderiv ℝ homKernel) (q.1 - w', q.2)) = 0 := by
  obtain ⟨_, hd1, hd2⟩ := regProfile_hasFDerivAt_and_contDiffOn (ψ := fun _ ↦ (1 : ℝ))
    continuous_const
  have hconst : regProfile (fun _ ↦ (1 : ℝ)) =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_upperProd.mem_nhds hq] with p hp
    simpa [regProfile] using integral_homKernel_sub p.1 hp
  have h1 : (∫ w' : Euclid2, fderiv ℝ homKernel (q.1 - w', q.2)) = 0 := by
    have heq := ((hd1 q hq).congr_of_eventuallyEq hconst.symm).unique (hasFDerivAt_const (1 : ℝ) q)
    simpa only [one_smul] using heq
  have h1_ev : fderiv ℝ (regProfile (fun _ ↦ (1 : ℝ))) =ᶠ[𝓝 q] fun _ ↦ 0 := by
    filter_upwards [isOpen_upperProd.mem_nhds hq] with p hp
    have hp_const : regProfile (fun _ ↦ (1 : ℝ)) =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_upperProd.mem_nhds hp] with r hr
      simpa [regProfile] using integral_homKernel_sub r.1 hr
    rw [hp_const.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
  have h2 : (∫ w' : Euclid2, fderiv ℝ (fderiv ℝ homKernel) (q.1 - w', q.2)) = 0 := by
    have heq := ((hd2 q hq).congr_of_eventuallyEq h1_ev.symm).unique
      (hasFDerivAt_const (0 : (Euclid2 × ℝ) →L[ℝ] ℝ) q)
    simpa only [one_smul] using heq
  exact ⟨h1, h2⟩

/-- Generic norm estimate for $\int \psi(w') \cdot K(x' - w', s)\,dw'$ when $K$ has zero integral,
vanishes for $\|u\| > s$, and satisfies $\|K(u, s)\| \le A$ for $\|u\| \le s$. -/
private lemma norm_integral_lipschitz_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : Euclid2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hψ : ∀ x' z', |ψ x' - ψ z'| ≤ M * ‖x' - z'‖)
    {K : (Euclid2 × ℝ) → F} (hK_cont : ContinuousOn K upperProd)
    {q : Euclid2 × ℝ} (hq : 0 < q.2)
    (hK_zero : ∀ u : Euclid2, q.2 < ‖u‖ → K (u, q.2) = 0)
    (hK_int0 : (∫ w' : Euclid2, K (q.1 - w', q.2)) = 0)
    {A : ℝ} (hK_bd : ∀ u : Euclid2, ‖u‖ ≤ q.2 → ‖K (u, q.2)‖ ≤ A) :
    ‖∫ w' : Euclid2, ψ w' • K (q.1 - w', q.2)‖ ≤
      volume.real (closedBall (0 : Euclid2) 1) * q.2 ^ 2 * (M * q.2) * A := by
  have hψ_cont : Continuous ψ := continuous_of_lipschitz hM hψ
  have hK_slice : Continuous (fun w' : Euclid2 ↦ K (q.1 - w', q.2)) :=
    hK_cont.comp_continuous ((continuous_const.sub continuous_id).prodMk continuous_const)
      fun _ ↦ hq
  have hsupp_sub : Function.support (fun w' : Euclid2 ↦ K (q.1 - w', q.2)) ⊆
      closedBall q.1 (q.2 + 1) := by
    intro w' hw'
    rw [Function.mem_support] at hw'
    rw [mem_closedBall_iff_norm, norm_sub_rev]
    by_contra hgt
    exact hw' (hK_zero (q.1 - w') (by linarith [not_le.mp hgt]))
  have hK_int : Integrable (fun w' : Euclid2 ↦ K (q.1 - w', q.2)) volume :=
    hK_slice.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q.1 (q.2 + 1)) hsupp_sub)
  have hψK_int : Integrable (fun w' : Euclid2 ↦ ψ w' • K (q.1 - w', q.2)) volume := by
    refine (hψ_cont.smul hK_slice).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q.1 (q.2 + 1)) ?_)
    intro w' hw'
    exact hsupp_sub (fun h ↦ hw' (by simp [h]))
  have hqK_int : Integrable (fun w' : Euclid2 ↦ ψ q.1 • K (q.1 - w', q.2)) volume :=
    hK_int.smul (ψ q.1)
  have hsub : (∫ w' : Euclid2, ψ w' • K (q.1 - w', q.2)) =
      ∫ w' in closedBall q.1 q.2, (ψ w' - ψ q.1) • K (q.1 - w', q.2) := by
    have h1 : (∫ w' : Euclid2, (ψ w' - ψ q.1) • K (q.1 - w', q.2)) =
        ∫ w' : Euclid2, ψ w' • K (q.1 - w', q.2) := by
      have hfn : (fun w' : Euclid2 ↦ (ψ w' - ψ q.1) • K (q.1 - w', q.2)) =
          fun w' ↦ ψ w' • K (q.1 - w', q.2) - ψ q.1 • K (q.1 - w', q.2) :=
        funext fun w' ↦ sub_smul _ _ _
      rw [hfn, integral_sub hψK_int hqK_int, integral_smul, hK_int0, smul_zero, sub_zero]
    rw [← h1]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w' hw' ↦ ?_
    rw [mem_closedBall_iff_norm, norm_sub_rev, not_le] at hw'
    rw [hK_zero (q.1 - w') hw', smul_zero]
  rw [hsub]
  have hball_vol : volume.real (closedBall q.1 q.2) =
      volume.real (closedBall (0 : Euclid2) 1) * q.2 ^ 2 := by
    rw [Measure.addHaar_real_closedBall' volume q.1 hq.le, finrank_euclideanSpace_fin, mul_comm]
  calc ‖∫ w' in closedBall q.1 q.2, (ψ w' - ψ q.1) • K (q.1 - w', q.2)‖
      ≤ ∫ w' in closedBall q.1 q.2, ‖(ψ w' - ψ q.1) • K (q.1 - w', q.2)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _w' in closedBall q.1 q.2, (M * q.2) * A := by
        refine setIntegral_mono_on ?_ (integrableOn_const measure_closedBall_lt_top.ne)
          measurableSet_closedBall ?_
        · exact ((hψK_int.sub hqK_int).congr (Eventually.of_forall fun w' ↦
            (sub_smul _ _ _).symm)).norm.integrableOn
        · intro w' hw'
          rw [mem_closedBall_iff_norm, norm_sub_rev] at hw'
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul ?_ (hK_bd (q.1 - w') hw') (norm_nonneg _) (mul_nonneg hM hq.le)
          calc |ψ w' - ψ q.1| = |ψ q.1 - ψ w'| := abs_sub_comm _ _
            _ ≤ M * ‖q.1 - w'‖ := hψ q.1 w'
            _ ≤ M * q.2 := mul_le_mul_of_nonneg_left hw' hM
    _ = volume.real (closedBall (0 : Euclid2) 1) * q.2 ^ 2 * (M * q.2) * A := by
        rw [setIntegral_const, smul_eq_mul, hball_vol]; ring

private lemma exists_regProfile_bounds :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (ψ : Euclid2 → ℝ) (M : ℝ), 0 ≤ M →
        (∀ x' z', |ψ x' - ψ z'| ≤ M * ‖x' - z'‖) →
        ContDiffOn ℝ 2 (regProfile ψ) upperProd ∧
          (∀ q ∈ upperProd, |regProfile ψ q - ψ q.1| ≤ M * q.2) ∧
          (∀ q ∈ upperProd, ‖fderiv ℝ (regProfile ψ) q‖ ≤ C₁ * M) ∧
          (∀ q ∈ upperProd, ‖fderiv ℝ (fderiv ℝ (regProfile ψ)) q‖ ≤ C₂ * M / q.2) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hbd1, hbd2⟩ := exists_homKernel_deriv_bounds
  let V₂ : ℝ := volume.real (closedBall (0 : Euclid2) 1)
  have hV₂ : 0 ≤ V₂ := measureReal_nonneg
  refine ⟨V₂ * B₁, V₂ * B₂, mul_nonneg hV₂ hB₁, mul_nonneg hV₂ hB₂, ?_⟩
  intro ψ M hM hψ
  have hψ_cont : Continuous ψ := continuous_of_lipschitz hM hψ
  obtain ⟨hcd2, hd1, hd2⟩ := regProfile_hasFDerivAt_and_contDiffOn hψ_cont
  have hcd1_G : ContDiffOn ℝ ∞ (fderiv ℝ homKernel) upperProd :=
    contDiffOn_homKernel.fderiv_of_isOpen isOpen_upperProd (by simp)
  have hcd2_G : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ homKernel)) upperProd :=
    hcd1_G.fderiv_of_isOpen isOpen_upperProd (by simp)
  refine ⟨hcd2, ?_, ?_, ?_⟩
  · intro q hq
    have hqpos : 0 < q.2 := hq
    have hG_slice : Continuous (fun w' : Euclid2 ↦ homKernel (q.1 - w', q.2)) :=
      contDiffOn_homKernel.continuousOn.comp_continuous
        ((continuous_const.sub continuous_id).prodMk continuous_const) fun _ ↦ hqpos
    have hsupp : Function.support (fun w' : Euclid2 ↦ homKernel (q.1 - w', q.2)) ⊆
        closedBall q.1 q.2 := by
      intro w' hw'
      rw [Function.mem_support] at hw'
      rw [mem_closedBall_iff_norm, norm_sub_rev]
      by_contra hgt
      exact hw' (homKernel_eq_zero_of_le_norm (q.1 - w') hqpos (le_of_not_ge hgt))
    have hG_int : Integrable (fun w' : Euclid2 ↦ homKernel (q.1 - w', q.2)) volume :=
      hG_slice.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q.1 q.2) hsupp)
    have hGψ_int : Integrable (fun w' : Euclid2 ↦ homKernel (q.1 - w', q.2) * ψ w') volume := by
      refine (hG_slice.mul hψ_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q.1 q.2) ?_)
      intro w' hw'
      exact hsupp (fun h ↦ hw' (by simp [h]))
    have hdiff : regProfile ψ q - ψ q.1 =
        ∫ w' : Euclid2, homKernel (q.1 - w', q.2) * (ψ w' - ψ q.1) := by
      have hsub : (fun w' : Euclid2 ↦ homKernel (q.1 - w', q.2) * (ψ w' - ψ q.1)) =
          fun w' ↦ homKernel (q.1 - w', q.2) * ψ w' - homKernel (q.1 - w', q.2) * ψ q.1 := by
        ext w'; ring
      rw [hsub, integral_sub hGψ_int (hG_int.mul_const _), integral_mul_const,
        integral_homKernel_sub q.1 hqpos, one_mul]
      rfl
    rw [hdiff]
    calc |∫ w' : Euclid2, homKernel (q.1 - w', q.2) * (ψ w' - ψ q.1)|
        ≤ ∫ w' : Euclid2, |homKernel (q.1 - w', q.2) * (ψ w' - ψ q.1)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ w' : Euclid2, homKernel (q.1 - w', q.2) * (M * q.2) := by
          have hint_diff : Integrable
              (fun w' : Euclid2 ↦ homKernel (q.1 - w', q.2) * (ψ w' - ψ q.1)) volume :=
            (hGψ_int.sub (hG_int.mul_const (ψ q.1))).congr (Eventually.of_forall fun w' ↦ by
              change homKernel (q.1 - w', q.2) * ψ w' -
                homKernel (q.1 - w', q.2) * ψ q.1 = _; ring)
          refine integral_mono hint_diff.abs (hG_int.mul_const _) fun w' ↦ ?_
          rw [abs_mul, abs_of_nonneg (homKernel_nonneg _)]
          by_cases hle : ‖q.1 - w'‖ ≤ q.2
          · refine mul_le_mul_of_nonneg_left ?_ (homKernel_nonneg _)
            calc |ψ w' - ψ q.1| = |ψ q.1 - ψ w'| := abs_sub_comm _ _
              _ ≤ M * ‖q.1 - w'‖ := hψ q.1 w'
              _ ≤ M * q.2 := mul_le_mul_of_nonneg_left hle hM
          · rw [homKernel_eq_zero_of_le_norm (q.1 - w') hqpos (le_of_not_ge hle),
              zero_mul, zero_mul]
      _ = M * q.2 := by rw [integral_mul_const, integral_homKernel_sub q.1 hqpos, one_mul]
  · intro q hq
    have hqpos : 0 < q.2 := hq
    rw [(hd1 q hq).fderiv]
    have h := norm_integral_lipschitz_smul_le hM hψ hcd1_G.continuousOn hqpos
      (fun u hu ↦ (fderiv_homKernel_eq_zero_of_lt_norm u hqpos hu).1)
      (integral_fderiv_homKernel_eq_zero hq).1
      (fun u hu ↦ hbd1 u hqpos hu)
    refine h.trans_eq ?_
    change V₂ * q.2 ^ 2 * (M * q.2) * (B₁ * q.2⁻¹ ^ 3) = V₂ * B₁ * M
    field_simp [hqpos.ne']
  · intro q hq
    have hqpos : 0 < q.2 := hq
    rw [(hd2 q hq).fderiv]
    have h := norm_integral_lipschitz_smul_le hM hψ hcd2_G.continuousOn hqpos
      (fun u hu ↦ (fderiv_homKernel_eq_zero_of_lt_norm u hqpos hu).2)
      (integral_fderiv_homKernel_eq_zero hq).2
      (fun u hu ↦ hbd2 u hqpos hu)
    refine h.trans_eq ?_
    change V₂ * q.2 ^ 2 * (M * q.2) * (B₂ * q.2⁻¹ ^ 4) = V₂ * B₂ * M / q.2
    field_simp [hqpos.ne']

end RegularizedProfile

section RegularizedDistance

/-- Linear equivalence splitting $\mathbb{R}^3 \simeq \mathbb{R}^2 \times \mathbb{R}$. -/
private def splitEquiv3 : Euclid3 ≃L[ℝ] Euclid2 × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y ↦ (tangentialCoord y, verticalCoord y)
      invFun := fun p ↦ euclideanSplitJoin p.1 p.2
      left_inv := euclideanSplitJoin_tangentialCoord_verticalCoord
      right_inv := fun p ↦ Prod.ext (tangentialCoord_euclideanSplitJoin (n := 3) p.1 p.2)
        (verticalCoord_euclideanSplitJoin (n := 3) (by omega) p.1 p.2)
      map_add' := fun x y ↦ Prod.ext (tangentialCoord_add x y) (verticalCoord_add x y)
      map_smul' := fun c x ↦ Prod.ext
        (by ext i; simp [tangentialCoord_apply])
        (by simp [verticalCoord_apply_of_pos]) }

private lemma norm_splitEquiv3_le_one : ‖(splitEquiv3 : Euclid3 →L[ℝ] Euclid2 × ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul]
  change max ‖tangentialCoord y‖ ‖verticalCoord y‖ ≤ ‖y‖
  refine max_le (norm_tangentialCoord_le y) ?_
  rw [verticalCoord_apply_of_pos (by omega)]
  exact PiLp.norm_apply_le y ⟨2, by omega⟩

private lemma splitEquiv3_single_two :
    splitEquiv3 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = (0, 1) := by
  refine Prod.ext ?_ ?_
  · ext i
    have hne : (⟨i.1, by omega⟩ : Fin 3) ≠ 2 := by
      intro h; have hi := i.isLt; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [splitEquiv3, tangentialCoord_apply, EuclideanSpace.single, hne]
  · simp [splitEquiv3, verticalCoord_apply_of_pos, EuclideanSpace.single]

/-- Explicit triangular linear equivalence `(v', v₃) ↦ (v', A v' + b v₃)` for `b ≠ 0`. -/
private def triangularCLE (A : Euclid2 →L[ℝ] ℝ) {b : ℝ} (hb : b ≠ 0) :
    (Euclid2 × ℝ) ≃L[ℝ] (Euclid2 × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (v.1, A v.1 + b * v.2)
      invFun := fun w ↦ (w.1, b⁻¹ * (w.2 - A w.1))
      left_inv := fun v ↦ Prod.ext rfl (by field_simp [hb]; ring)
      right_inv := fun w ↦ Prod.ext rfl (by field_simp [hb]; ring)
      map_add' := fun u v ↦ Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
      map_smul' := fun c v ↦ Prod.ext rfl (by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; ring) }

private lemma norm_triangularCLE_symm_le (A : Euclid2 →L[ℝ] ℝ) {b : ℝ} (hb : 2 ≤ b) :
    ‖((triangularCLE A (by linarith)).symm : (Euclid2 × ℝ) →L[ℝ] (Euclid2 × ℝ))‖ ≤ 1 + ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  change max ‖w.1‖ ‖b⁻¹ * (w.2 - A w.1)‖ ≤ (1 + ‖A‖) * max ‖w.1‖ ‖w.2‖
  refine max_le ?_ ?_
  · calc ‖w.1‖ ≤ 1 * max ‖w.1‖ ‖w.2‖ := by rw [one_mul]; exact le_max_left _ _
      _ ≤ (1 + ‖A‖) * max ‖w.1‖ ‖w.2‖ :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg A])
            (le_max_of_le_left (norm_nonneg _))
  · have hbpos : 0 < b := by linarith
    have hinv : b⁻¹ ≤ 1 := by rw [inv_le_one₀ hbpos]; linarith
    calc ‖b⁻¹ * (w.2 - A w.1)‖ = b⁻¹ * ‖w.2 - A w.1‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hbpos)]
      _ ≤ 1 * (‖w.2‖ + ‖A w.1‖) :=
          mul_le_mul hinv (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (max ‖w.1‖ ‖w.2‖ + ‖A‖ * max ‖w.1‖ ‖w.2‖) := by
          rw [one_mul, one_mul]
          refine add_le_add (le_max_right _ _) ?_
          exact (A.le_opNorm w.1).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg A))
      _ = (1 + ‖A‖) * max ‖w.1‖ ‖w.2‖ := by ring

/-- **Regularized distance for a Lipschitz epigraph.** Given an $M$-Lipschitz function
$\psi : \mathbb{R}^2 \to \mathbb{R}$ and its open epigraph
$U = \{y \in \mathbb{R}^3 : \psi(y') < y_3\}$, there exists a continuous function
$\delta : \mathbb{R}^3 \to \mathbb{R}$ vanishing outside $U$, $C^2$ on $U$, equivalent to
$y_3 - \psi(y')$ on $U$, with uniform bounds on $\|D\delta\|$ and $\delta \|D^2\delta\|$, and
vertical reflection slope $\partial_3(y_3 - \lambda\delta(y)) \in [-(1 + C_0), -1]$ for all
$\lambda \in [1, 2]$. -/
theorem exists_regularizedDistance_of_lipschitz
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hψ : ∀ x' z', |ψ x' - ψ z'| ≤ M * ‖x' - z'‖) :
    let U : Set Euclid3 := {y | ψ (tangentialCoord y) < verticalCoord y}
    ∃ (δ : Euclid3 → ℝ) (C₀ C₁ C₂ C_up : ℝ),
      0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 2 ≤ C_up ∧
      Continuous δ ∧
      (∀ y, y ∉ U → δ y = 0) ∧
      ContDiffOn ℝ 2 δ U ∧
      (∀ y ∈ U, 2 * (verticalCoord y - ψ (tangentialCoord y)) ≤ δ y ∧
        δ y ≤ C_up * (verticalCoord y - ψ (tangentialCoord y))) ∧
      (∀ y ∈ U, ‖fderiv ℝ δ y‖ ≤ C₁) ∧
      (∀ y ∈ U, δ y * ‖fderiv ℝ (fderiv ℝ δ) y‖ ≤ C₂) ∧
      (∀ y ∈ U, ∀ lam ∈ Set.Icc (1 : ℝ) 2,
        verticalCoord y - lam * δ y ≤ 2 * ψ (tangentialCoord y) - verticalCoord y) ∧
      (∀ y ∈ U, ∀ lam ∈ Set.Icc (1 : ℝ) 2,
        HasDerivAt (fun t : ℝ ↦ t - lam * δ (euclideanSplitJoin (tangentialCoord y) t))
          (1 - lam * fderiv ℝ δ y (EuclideanSpace.single 2 1)) (verticalCoord y) ∧
        -(1 + C₀) ≤ 1 - lam * fderiv ℝ δ y (EuclideanSpace.single 2 1) ∧
        1 - lam * fderiv ℝ δ y (EuclideanSpace.single 2 1) ≤ -1) := by
  intro U
  obtain ⟨B₁, B₂, hB₁, hB₂, hreg_all⟩ := exists_regProfile_bounds
  obtain ⟨hreg_cd2, hreg_dist, hreg_d1, hreg_d2⟩ := hreg_all ψ M hM hψ
  have hψ_cont : Continuous ψ := continuous_of_lipschitz hM hψ
  let K : ℝ := (B₁ + 1) * M + 2
  have hKM_sub : 2 ≤ K - M := by dsimp [K]; nlinarith
  have hKB_sub : 2 ≤ K - B₁ * M := by dsimp [K]; nlinarith
  have hKM_add : 0 < K + M := by linarith
  have hKB_add : 0 < K + B₁ * M := by dsimp [K]; nlinarith
  let h : Euclid2 × ℝ → ℝ := fun q ↦ regProfile ψ q + K * q.2
  have hh_cd2 : ContDiffOn ℝ 2 h upperProd :=
    hreg_cd2.add (contDiffOn_const.mul contDiffOn_snd)
  have hh_fderiv (q : Euclid2 × ℝ) (hq : q ∈ upperProd) :
      HasFDerivAt h (fderiv ℝ (regProfile ψ) q + K • ContinuousLinearMap.snd ℝ Euclid2 ℝ) q := by
    have hr := ((hreg_cd2.contDiffAt (isOpen_upperProd.mem_nhds hq)).differentiableAt
      (by norm_num)).hasFDerivAt
    exact hr.add ((ContinuousLinearMap.snd ℝ Euclid2 ℝ).hasFDerivAt.const_mul K)
  have hh_fderiv_eq (q : Euclid2 × ℝ) (hq : q ∈ upperProd) :
      fderiv ℝ h q = fderiv ℝ (regProfile ψ) q + K • ContinuousLinearMap.snd ℝ Euclid2 ℝ :=
    (hh_fderiv q hq).fderiv
  have hh_fderiv2_eq (q : Euclid2 × ℝ) (hq : q ∈ upperProd) :
      fderiv ℝ (fderiv ℝ h) q = fderiv ℝ (fderiv ℝ (regProfile ψ)) q := by
    have hev : fderiv ℝ h =ᶠ[𝓝 q]
        fun p ↦ fderiv ℝ (regProfile ψ) p + K • ContinuousLinearMap.snd ℝ Euclid2 ℝ := by
      filter_upwards [isOpen_upperProd.mem_nhds hq] with p hp
      exact hh_fderiv_eq p hp
    rw [hev.fderiv_eq]
    have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ (regProfile ψ)) upperProd :=
      hreg_cd2.fderiv_of_isOpen isOpen_upperProd le_rfl
    have hd : DifferentiableAt ℝ (fderiv ℝ (regProfile ψ)) q :=
      (hcd1.contDiffAt (isOpen_upperProd.mem_nhds hq)).differentiableAt one_ne_zero
    exact (hd.hasFDerivAt.add_const _).fderiv
  have hh_ds (q : Euclid2 × ℝ) (hq : q ∈ upperProd) :
      2 ≤ fderiv ℝ h q (0, 1) ∧ fderiv ℝ h q (0, 1) ≤ K + B₁ * M := by
    have hval : fderiv ℝ h q (0, 1) = fderiv ℝ (regProfile ψ) q (0, 1) + K := by
      rw [hh_fderiv_eq q hq]
      change fderiv ℝ (regProfile ψ) q (0, 1) + K * 1 = _
      ring
    rw [hval]
    have hnorm01 : ‖((0 : Euclid2), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have hbd : |fderiv ℝ (regProfile ψ) q (0, 1)| ≤ B₁ * M := by
      calc |fderiv ℝ (regProfile ψ) q (0, 1)| = ‖fderiv ℝ (regProfile ψ) q (0, 1)‖ := rfl
        _ ≤ ‖fderiv ℝ (regProfile ψ) q‖ * ‖((0 : Euclid2), (1 : ℝ))‖ :=
            (fderiv ℝ (regProfile ψ) q).le_opNorm _
        _ ≤ (B₁ * M) * 1 := by
            rw [hnorm01]; exact mul_le_mul_of_nonneg_right (hreg_d1 q hq) zero_le_one
        _ = B₁ * M := mul_one _
    have habs := abs_le.mp hbd
    constructor <;> linarith
  have hh_slice_deriv (x' : Euclid2) {s : ℝ} (hs : 0 < s) :
      HasDerivAt (fun t : ℝ ↦ h (x', t)) (fderiv ℝ h (x', s) (0, 1)) s := by
    have hmap : HasDerivAt (fun t : ℝ ↦ (x', t)) ((0 : Euclid2), (1 : ℝ)) s :=
      (hasDerivAt_const s x').prodMk (hasDerivAt_id s)
    have hfd : HasFDerivAt h (fderiv ℝ h (x', s)) (x', s) := by
      rw [hh_fderiv_eq (x', s) hs]; exact hh_fderiv (x', s) hs
    exact hfd.comp_hasDerivAt s hmap
  have hh_strictMono (x' : Euclid2) : StrictMonoOn (fun t : ℝ ↦ h (x', t)) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · exact hh_cd2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ht
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hh_slice_deriv x' ht).deriv]
      linarith [(hh_ds (x', t) ht).1]
  have hh_bounds (x' : Euclid2) {s : ℝ} (hs : 0 < s) :
      (K - M) * s ≤ h (x', s) - ψ x' ∧ h (x', s) - ψ x' ≤ (K + M) * s := by
    have hd := abs_le.mp (hreg_dist (x', s) hs)
    change -(M * s) ≤ regProfile ψ (x', s) - ψ x' ∧ regProfile ψ (x', s) - ψ x' ≤ M * s at hd
    dsimp only [h]
    constructor <;> linarith
  let V : Set (Euclid2 × ℝ) := {p | ψ p.1 < p.2}
  have hV_open : IsOpen V := isOpen_lt (hψ_cont.comp continuous_fst) continuous_snd
  have hexists_s : ∀ p ∈ V, ∃ s : ℝ, 0 < s ∧ h (p.1, s) = p.2 := by
    intro p hp
    have hdpos : 0 < p.2 - ψ p.1 := sub_pos.mpr hp
    let a : ℝ := (p.2 - ψ p.1) / (2 * (K + M))
    let b : ℝ := (p.2 - ψ p.1) / (K - M) + 1
    have ha : 0 < a := div_pos hdpos (by linarith)
    have hab : a ≤ b := by
      have h1 : (p.2 - ψ p.1) / (2 * (K + M)) ≤ (p.2 - ψ p.1) / (K - M) :=
        div_le_div_of_nonneg_left hdpos.le (by linarith) (by linarith)
      linarith
    have hfa : h (p.1, a) ≤ p.2 := by
      have hb1 := (hh_bounds p.1 ha).2
      have ha_eq : (K + M) * a = (p.2 - ψ p.1) / 2 := by
        dsimp [a]; field_simp [hKM_add.ne']
      linarith
    have hfb : p.2 ≤ h (p.1, b) := by
      have hb1 := (hh_bounds p.1 (lt_of_lt_of_le ha hab)).1
      have hb_eq : (K - M) * b = (p.2 - ψ p.1) + (K - M) := by
        dsimp [b]; field_simp [show K - M ≠ 0 by linarith]
      linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ h (p.1, t)) (Set.Icc a b) :=
      hh_cd2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ lt_of_lt_of_le ha ht.1
    obtain ⟨s, hsI, hhs⟩ := intermediate_value_Icc hab hcont ⟨hfa, hfb⟩
    exact ⟨s, lt_of_lt_of_le ha hsI.1, hhs⟩
  let Sprod : Euclid2 × ℝ → ℝ := fun p ↦
    if hp : p ∈ V then Classical.choose (hexists_s p hp) else 0
  have hSprod_spec (p : Euclid2 × ℝ) (hp : p ∈ V) :
      0 < Sprod p ∧ h (p.1, Sprod p) = p.2 := by
    simpa [Sprod, hp] using Classical.choose_spec (hexists_s p hp)
  have hSprod_eq_zero (p : Euclid2 × ℝ) (hp : p ∉ V) : Sprod p = 0 := by
    simp [Sprod, hp]
  have hSprod_bounds (p : Euclid2 × ℝ) (hp : p ∈ V) :
      (p.2 - ψ p.1) / (K + M) ≤ Sprod p ∧ Sprod p ≤ (p.2 - ψ p.1) / (K - M) := by
    obtain ⟨hspos, hhs⟩ := hSprod_spec p hp
    obtain ⟨hb1, hb2⟩ := hh_bounds p.1 hspos
    rw [hhs] at hb1 hb2
    constructor
    · rw [div_le_iff₀ hKM_add]; linarith
    · rw [le_div_iff₀ (by linarith : 0 < K - M)]; linarith
  let Φ : Euclid2 × ℝ → Euclid2 × ℝ := fun q ↦ (q.1, h q)
  let Ψ : Euclid2 × ℝ → Euclid2 × ℝ := fun p ↦ (p.1, Sprod p)
  have hΦ_cd2 : ContDiffOn ℝ 2 Φ upperProd := contDiffOn_fst.prodMk hh_cd2
  have hΦ_inj : Set.InjOn Φ upperProd := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have h1 : q₁.1 = q₂.1 := by simpa [Φ] using congrArg Prod.fst hEq
    have h2 : h (q₁.1, q₁.2) = h (q₁.1, q₂.2) := by
      have hsnd : h q₁ = h q₂ := by simpa [Φ] using congrArg Prod.snd hEq
      have hq₁_eq : (q₁.1, q₁.2) = q₁ := rfl
      have hq₂_eq : (q₁.1, q₂.2) = q₂ := Prod.ext h1 rfl
      rw [hq₁_eq, hq₂_eq]
      exact hsnd
    exact Prod.ext h1 ((hh_strictMono q₁.1).injOn hq₁ hq₂ h2)
  have hΦ_fderiv (q : Euclid2 × ℝ) (hq : q ∈ upperProd) :
      let A : Euclid2 →L[ℝ] ℝ := (fderiv ℝ h q).comp (ContinuousLinearMap.inl ℝ Euclid2 ℝ)
      let b : ℝ := fderiv ℝ h q (0, 1)
      ∃ hb : 2 ≤ b,
        HasFDerivAt Φ (triangularCLE A (by linarith) : (Euclid2 × ℝ) →L[ℝ] (Euclid2 × ℝ)) q ∧
        ‖A‖ ≤ B₁ * M := by
    intro A b
    have hb_ge : 2 ≤ b := (hh_ds q hq).1
    refine ⟨hb_ge, ?_, ?_⟩
    · have hh_fd : HasFDerivAt h (fderiv ℝ h q) q := by
        rw [hh_fderiv_eq q hq]; exact hh_fderiv q hq
      have hfd : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ Euclid2 ℝ).prod (fderiv ℝ h q)) q :=
        (ContinuousLinearMap.fst ℝ Euclid2 ℝ).hasFDerivAt.prodMk hh_fd
      have heq : ((ContinuousLinearMap.fst ℝ Euclid2 ℝ).prod (fderiv ℝ h q)) =
          (triangularCLE A (b := b) (by linarith) : (Euclid2 × ℝ) →L[ℝ] (Euclid2 × ℝ)) := by
        refine ContinuousLinearMap.ext fun v ↦ Prod.ext rfl ?_
        change fderiv ℝ h q v = A v.1 + b * v.2
        have hv : v = (v.1, (0 : ℝ)) + v.2 • ((0 : Euclid2), (1 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hv]
        rw [map_add, map_smul, smul_eq_mul, mul_comm]; rfl
      rw [← heq]
      exact hfd
    · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB₁ hM) fun v' ↦ ?_
      change ‖fderiv ℝ h q (v', 0)‖ ≤ B₁ * M * ‖v'‖
      have hval : fderiv ℝ h q (v', 0) = fderiv ℝ (regProfile ψ) q (v', 0) := by
        rw [hh_fderiv_eq q hq]
        change fderiv ℝ (regProfile ψ) q (v', 0) + K * 0 = _
        ring
      rw [hval]
      have hnormv : ‖(v', (0 : ℝ))‖ = ‖v'‖ := by simp [Prod.norm_def]
      calc ‖fderiv ℝ (regProfile ψ) q (v', 0)‖
          ≤ ‖fderiv ℝ (regProfile ψ) q‖ * ‖(v', (0 : ℝ))‖ :=
            (fderiv ℝ (regProfile ψ) q).le_opNorm _
        _ ≤ B₁ * M * ‖v'‖ := by
            rw [hnormv]; exact mul_le_mul_of_nonneg_right (hreg_d1 q hq) (norm_nonneg _)
  have hΨ_cd2_and_d1 :
      ContDiffOn ℝ 2 Ψ V ∧
        (∀ p ∈ V,
          let q := Ψ p
          let A : Euclid2 →L[ℝ] ℝ := (fderiv ℝ h q).comp (ContinuousLinearMap.inl ℝ Euclid2 ℝ)
          let b : ℝ := fderiv ℝ h q (0, 1)
          ∃ hb : 2 ≤ b,
            HasFDerivAt Ψ
              ((triangularCLE A (by linarith)).symm : (Euclid2 × ℝ) →L[ℝ] (Euclid2 × ℝ)) p ∧
            ‖fderiv ℝ Ψ p‖ ≤ 1 + B₁ * M ∧
            fderiv ℝ Sprod p (0, 1) = b⁻¹) := by
    have hpt : ∀ p₀ ∈ V,
        ContDiffAt ℝ 2 Ψ p₀ ∧
          (let q₀ := Ψ p₀
           let A : Euclid2 →L[ℝ] ℝ := (fderiv ℝ h q₀).comp (ContinuousLinearMap.inl ℝ Euclid2 ℝ)
           let b : ℝ := fderiv ℝ h q₀ (0, 1)
           ∃ hb : 2 ≤ b,
             HasFDerivAt Ψ
               ((triangularCLE A (by linarith)).symm : (Euclid2 × ℝ) →L[ℝ] (Euclid2 × ℝ)) p₀ ∧
             ‖fderiv ℝ Ψ p₀‖ ≤ 1 + B₁ * M ∧
             fderiv ℝ Sprod p₀ (0, 1) = b⁻¹) := by
      intro p₀ hp₀
      let q₀ := Ψ p₀
      have hq₀U : q₀ ∈ upperProd := (hSprod_spec p₀ hp₀).1
      have hΦq₀ : Φ q₀ = p₀ := Prod.ext rfl (hSprod_spec p₀ hp₀).2
      obtain ⟨hb, hΦ', hA_norm⟩ := hΦ_fderiv q₀ hq₀U
      let e := triangularCLE
        ((fderiv ℝ h q₀).comp (ContinuousLinearMap.inl ℝ Euclid2 ℝ))
        (b := fderiv ℝ h q₀ (0, 1)) (by linarith)
      have hΦ_cdAt : ContDiffAt ℝ 2 Φ q₀ := hΦ_cd2.contDiffAt (isOpen_upperProd.mem_nhds hq₀U)
      let g := hΦ_cdAt.localInverse hΦ' (by norm_num)
      have hg_cd : ContDiffAt ℝ 2 g p₀ := by
        simpa [hΦq₀] using hΦ_cdAt.to_localInverse hΦ' (by norm_num)
      have hg_val : g p₀ = q₀ := by
        simpa [hΦq₀] using hΦ_cdAt.localInverse_apply_image hΦ' (by norm_num)
      have hΦ_strict := hΦ_cdAt.hasStrictFDerivAt hΦ' (by norm_num)
      have hg_right : ∀ᶠ p in 𝓝 p₀, Φ (g p) = p := by
        simpa [g, ContDiffAt.localInverse, hΦq₀] using hΦ_strict.eventually_right_inverse
      have hg_mem : ∀ᶠ p in 𝓝 p₀, g p ∈ upperProd :=
        hg_cd.continuousAt.eventually (by rw [hg_val]; exact isOpen_upperProd.mem_nhds hq₀U)
      have hΨ_eq_g : Ψ =ᶠ[𝓝 p₀] g := by
        filter_upwards [hV_open.mem_nhds hp₀, hg_right, hg_mem] with p hp hright hmem
        have hΦΨ : Φ (Ψ p) = p := Prod.ext rfl (hSprod_spec p hp).2
        exact hΦ_inj (hSprod_spec p hp).1 hmem (hΦΨ.trans hright.symm)
      have hΨ_cd : ContDiffAt ℝ 2 Ψ p₀ := hg_cd.congr_of_eventuallyEq hΨ_eq_g
      have hg_fd : HasFDerivAt g (e.symm : (Euclid2 × ℝ) →L[ℝ] (Euclid2 × ℝ)) p₀ := by
        simpa [g, ContDiffAt.localInverse, hΦq₀] using hΦ_strict.to_localInverse.hasFDerivAt
      have hΨ_fd : HasFDerivAt Ψ (e.symm : (Euclid2 × ℝ) →L[ℝ] (Euclid2 × ℝ)) p₀ :=
        hg_fd.congr_of_eventuallyEq hΨ_eq_g
      have hnorm : ‖fderiv ℝ Ψ p₀‖ ≤ 1 + B₁ * M := by
        rw [hΨ_fd.fderiv]
        exact (norm_triangularCLE_symm_le _ hb).trans (by linarith)
      have hS_fd : HasFDerivAt Sprod
          ((ContinuousLinearMap.snd ℝ Euclid2 ℝ).comp
            (e.symm : (Euclid2 × ℝ) →L[ℝ] (Euclid2 × ℝ))) p₀ :=
        (ContinuousLinearMap.snd ℝ Euclid2 ℝ).hasFDerivAt.comp p₀ hΨ_fd
      have hS_01 : fderiv ℝ Sprod p₀ (0, 1) = (fderiv ℝ h q₀ (0, 1))⁻¹ := by
        rw [hS_fd.fderiv]
        change (fderiv ℝ h q₀ (0, 1))⁻¹ * (1 - ((fderiv ℝ h q₀).comp
          (ContinuousLinearMap.inl ℝ Euclid2 ℝ)) 0) = _
        rw [map_zero, sub_zero, mul_one]
      exact ⟨hΨ_cd, hb, hΨ_fd, hnorm, hS_01⟩
    exact ⟨fun p hp ↦ (hpt p hp).1.contDiffWithinAt, fun p hp ↦ (hpt p hp).2⟩
  have hSprod_cd2 : ContDiffOn ℝ 2 Sprod V :=
    (ContinuousLinearMap.snd ℝ Euclid2 ℝ).contDiff.comp_contDiffOn hΨ_cd2_and_d1.1
  have hnorm_snd : ‖ContinuousLinearMap.snd ℝ Euclid2 ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]; exact le_max_right ‖v.1‖ ‖v.2‖
  have hSprod_d1 (p : Euclid2 × ℝ) (hp : p ∈ V) : ‖fderiv ℝ Sprod p‖ ≤ 1 + B₁ * M := by
    obtain ⟨_, hΨ_fd, hnorm, _⟩ := hΨ_cd2_and_d1.2 p hp
    have hS_fd : HasFDerivAt Sprod
        ((ContinuousLinearMap.snd ℝ Euclid2 ℝ).comp (fderiv ℝ Ψ p)) p := by
      rw [hΨ_fd.fderiv]
      exact (ContinuousLinearMap.snd ℝ Euclid2 ℝ).hasFDerivAt.comp p hΨ_fd
    rw [hS_fd.fderiv]
    calc ‖(ContinuousLinearMap.snd ℝ Euclid2 ℝ).comp (fderiv ℝ Ψ p)‖
        ≤ ‖ContinuousLinearMap.snd ℝ Euclid2 ℝ‖ * ‖fderiv ℝ Ψ p‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (1 + B₁ * M) := mul_le_mul hnorm_snd hnorm (norm_nonneg _) zero_le_one
      _ = 1 + B₁ * M := one_mul _
  have hSprod_d2 (p : Euclid2 × ℝ) (hp : p ∈ V) :
      Sprod p * ‖fderiv ℝ (fderiv ℝ Sprod) p‖ ≤ (1 / 2) * B₂ * M * (1 + B₁ * M) ^ 2 := by
    let q := Ψ p
    have hqU : q ∈ upperProd := (hSprod_spec p hp).1
    have hqU_pos : 0 < Sprod p := hqU
    have hF_ev : (fun r ↦ (fderiv ℝ h (Ψ r)).comp (fderiv ℝ Ψ r)) =ᶠ[𝓝 p]
        fun _ ↦ ContinuousLinearMap.snd ℝ Euclid2 ℝ := by
      filter_upwards [hV_open.mem_nhds hp] with r hr
      have hr_id : (fun x ↦ h (Ψ x)) =ᶠ[𝓝 r] fun x ↦ x.2 := by
        filter_upwards [hV_open.mem_nhds hr] with x hx
        exact (hSprod_spec x hx).2
      have hΨ_diff : HasFDerivAt Ψ (fderiv ℝ Ψ r) r :=
        ((hΨ_cd2_and_d1.1.contDiffAt (hV_open.mem_nhds hr)).differentiableAt
          (by norm_num)).hasFDerivAt
      have hh_diff : HasFDerivAt h (fderiv ℝ h (Ψ r)) (Ψ r) :=
        ((hh_cd2.contDiffAt (isOpen_upperProd.mem_nhds (hSprod_spec r hr).1)).differentiableAt
          (by norm_num)).hasFDerivAt
      exact ((hh_diff.comp r hΨ_diff).congr_of_eventuallyEq hr_id.symm).unique
        (ContinuousLinearMap.snd ℝ Euclid2 ℝ).hasFDerivAt
    have hc_diff : HasFDerivAt (fun r ↦ fderiv ℝ h (Ψ r))
        ((fderiv ℝ (fderiv ℝ h) q).comp (fderiv ℝ Ψ p)) p := by
      have hh_cd1 : ContDiffOn ℝ 1 (fderiv ℝ h) upperProd :=
        hh_cd2.fderiv_of_isOpen isOpen_upperProd le_rfl
      have h1 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) q) q :=
        ((hh_cd1.contDiffAt (isOpen_upperProd.mem_nhds hqU)).differentiableAt
          one_ne_zero).hasFDerivAt
      have h2 : HasFDerivAt Ψ (fderiv ℝ Ψ p) p :=
        ((hΨ_cd2_and_d1.1.contDiffAt (hV_open.mem_nhds hp)).differentiableAt
          (by norm_num)).hasFDerivAt
      exact h1.comp p h2
    have hΨ_cd1 : ContDiffOn ℝ 1 (fderiv ℝ Ψ) V :=
      hΨ_cd2_and_d1.1.fderiv_of_isOpen hV_open le_rfl
    have hd_diff : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) p) p :=
      ((hΨ_cd1.contDiffAt (hV_open.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    have hprod := (hc_diff.clm_comp hd_diff).congr_of_eventuallyEq hF_ev.symm
    have hzero := hprod.unique (hasFDerivAt_const (ContinuousLinearMap.snd ℝ Euclid2 ℝ) p)
    have hΨ_snd_ev : fderiv ℝ Ψ =ᶠ[𝓝 p] fun r ↦
        (ContinuousLinearMap.inl ℝ Euclid2 ℝ).comp (ContinuousLinearMap.fst ℝ Euclid2 ℝ) +
          (ContinuousLinearMap.inr ℝ Euclid2 ℝ).comp (fderiv ℝ Sprod r) := by
      filter_upwards [hV_open.mem_nhds hp] with r hr
      have hS_diff : HasFDerivAt Sprod (fderiv ℝ Sprod r) r :=
        ((hSprod_cd2.contDiffAt (hV_open.mem_nhds hr)).differentiableAt (by norm_num)).hasFDerivAt
      have hΨ_r : HasFDerivAt Ψ
          ((ContinuousLinearMap.fst ℝ Euclid2 ℝ).prod (fderiv ℝ Sprod r)) r :=
        (ContinuousLinearMap.fst ℝ Euclid2 ℝ).hasFDerivAt.prodMk hS_diff
      rw [hΨ_r.fderiv]
      exact ContinuousLinearMap.ext fun v ↦ Prod.ext (by simp) (by simp)
    have hS_cd1 : ContDiffOn ℝ 1 (fderiv ℝ Sprod) V :=
      hSprod_cd2.fderiv_of_isOpen hV_open le_rfl
    have hS2_diff : HasFDerivAt (fderiv ℝ Sprod) (fderiv ℝ (fderiv ℝ Sprod) p) p :=
      ((hS_cd1.contDiffAt (hV_open.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    have hΨ2_eq : fderiv ℝ (fderiv ℝ Ψ) p =
        ((ContinuousLinearMap.compL ℝ (Euclid2 × ℝ) ℝ (Euclid2 × ℝ)
          (ContinuousLinearMap.inr ℝ Euclid2 ℝ))).comp (fderiv ℝ (fderiv ℝ Sprod) p) := by
      have hconst_add := ((ContinuousLinearMap.compL ℝ (Euclid2 × ℝ) ℝ (Euclid2 × ℝ)
        (ContinuousLinearMap.inr ℝ Euclid2 ℝ)).hasFDerivAt.comp p hS2_diff).const_add
        ((ContinuousLinearMap.inl ℝ Euclid2 ℝ).comp (ContinuousLinearMap.fst ℝ Euclid2 ℝ))
      exact (hd_diff.congr_of_eventuallyEq hΨ_snd_ev.symm).unique hconst_add
    have hb_ge : 2 ≤ fderiv ℝ h q (0, 1) := (hh_ds q hqU).1
    have hb_pos : 0 < fderiv ℝ h q (0, 1) := by linarith
    obtain ⟨_, _, hΨ_norm, _⟩ := hΨ_cd2_and_d1.2 p hp
    have hptwise : ∀ u w : Euclid2 × ℝ,
        |fderiv ℝ (fderiv ℝ Sprod) p u w| ≤
          ((1 / 2) * (B₂ * M / Sprod p) * (1 + B₁ * M) ^ 2) * ‖u‖ * ‖w‖ := by
      intro u w
      have hz := congrArg (fun L ↦ (L u) w) hzero
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
        zero_apply] at hz
      rw [hΨ2_eq] at hz
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.inr_apply] at hz
      have hlin : fderiv ℝ h q (0, fderiv ℝ (fderiv ℝ Sprod) p u w) =
          fderiv ℝ (fderiv ℝ Sprod) p u w * fderiv ℝ h q (0, 1) := by
        have hvec : ((0 : Euclid2), fderiv ℝ (fderiv ℝ Sprod) p u w) =
            fderiv ℝ (fderiv ℝ Sprod) p u w • ((0 : Euclid2), (1 : ℝ)) := by
          ext <;> simp
        rw [hvec, map_smul, smul_eq_mul]
      rw [hlin] at hz
      have hsolve : fderiv ℝ (fderiv ℝ Sprod) p u w =
          -(fderiv ℝ (fderiv ℝ h) q (fderiv ℝ Ψ p u) (fderiv ℝ Ψ p w)) / fderiv ℝ h q (0, 1) := by
        field_simp [hb_pos.ne']; linarith
      rw [hsolve, abs_div, abs_neg, abs_of_pos hb_pos, hh_fderiv2_eq q hqU]
      have hnum : ‖fderiv ℝ (fderiv ℝ (regProfile ψ)) q (fderiv ℝ Ψ p u) (fderiv ℝ Ψ p w)‖ ≤
          (B₂ * M / Sprod p) * ((1 + B₁ * M) * ‖u‖) * ((1 + B₁ * M) * ‖w‖) := by
        calc ‖fderiv ℝ (fderiv ℝ (regProfile ψ)) q (fderiv ℝ Ψ p u) (fderiv ℝ Ψ p w)‖
            ≤ ‖fderiv ℝ (fderiv ℝ (regProfile ψ)) q (fderiv ℝ Ψ p u)‖ * ‖fderiv ℝ Ψ p w‖ :=
              (fderiv ℝ (fderiv ℝ (regProfile ψ)) q (fderiv ℝ Ψ p u)).le_opNorm _
          _ ≤ (‖fderiv ℝ (fderiv ℝ (regProfile ψ)) q‖ * ‖fderiv ℝ Ψ p u‖) * ‖fderiv ℝ Ψ p w‖ :=
              mul_le_mul_of_nonneg_right
                ((fderiv ℝ (fderiv ℝ (regProfile ψ)) q).le_opNorm _) (norm_nonneg _)
          _ ≤ ((B₂ * M / Sprod p) * ((1 + B₁ * M) * ‖u‖)) * ((1 + B₁ * M) * ‖w‖) := by
              have h1 : ‖fderiv ℝ Ψ p u‖ ≤ (1 + B₁ * M) * ‖u‖ :=
                ((fderiv ℝ Ψ p).le_opNorm u).trans
                  (mul_le_mul_of_nonneg_right hΨ_norm (norm_nonneg u))
              have h2 : ‖fderiv ℝ Ψ p w‖ ≤ (1 + B₁ * M) * ‖w‖ :=
                ((fderiv ℝ Ψ p).le_opNorm w).trans
                  (mul_le_mul_of_nonneg_right hΨ_norm (norm_nonneg w))
              have h3 : 0 ≤ B₂ * M / Sprod p := div_nonneg (mul_nonneg hB₂ hM) hqU_pos.le
              exact mul_le_mul (mul_le_mul (hreg_d2 q hqU) h1 (norm_nonneg _) h3)
                h2 (norm_nonneg _) (mul_nonneg h3 (mul_nonneg (by positivity) (norm_nonneg u)))
      calc |fderiv ℝ (fderiv ℝ (regProfile ψ)) q (fderiv ℝ Ψ p u) (fderiv ℝ Ψ p w)| /
            fderiv ℝ h q (0, 1)
          ≤ |fderiv ℝ (fderiv ℝ (regProfile ψ)) q (fderiv ℝ Ψ p u) (fderiv ℝ Ψ p w)| / 2 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_two hb_ge
        _ ≤ ((B₂ * M / Sprod p) * ((1 + B₁ * M) * ‖u‖) * ((1 + B₁ * M) * ‖w‖)) / 2 :=
            div_le_div_of_nonneg_right hnum zero_le_two
        _ = ((1 / 2) * (B₂ * M / Sprod p) * (1 + B₁ * M) ^ 2) * ‖u‖ * ‖w‖ := by ring
    have hnorm2 : ‖fderiv ℝ (fderiv ℝ Sprod) p‖ ≤
        (1 / 2) * (B₂ * M / Sprod p) * (1 + B₁ * M) ^ 2 := by
      have hnn : 0 ≤ (1 / 2) * (B₂ * M / Sprod p) * (1 + B₁ * M) ^ 2 := by positivity
      refine ContinuousLinearMap.opNorm_le_bound _ hnn fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hnn (norm_nonneg u)) fun w ↦ ?_
      exact hptwise u w
    calc Sprod p * ‖fderiv ℝ (fderiv ℝ Sprod) p‖
        ≤ Sprod p * ((1 / 2) * (B₂ * M / Sprod p) * (1 + B₁ * M) ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm2 hqU_pos.le
      _ = (1 / 2) * B₂ * M * (1 + B₁ * M) ^ 2 := by field_simp [hqU_pos.ne']
  have hSprod_cont : Continuous Sprod := by
    rw [continuous_iff_continuousAt]
    intro p₀
    by_cases hp₀ : p₀ ∈ V
    · exact hSprod_cd2.continuousOn.continuousAt (hV_open.mem_nhds hp₀)
    · have hp₀_le : p₀.2 ≤ ψ p₀.1 := not_lt.mp hp₀
      rw [Metric.continuousAt_iff, hSprod_eq_zero p₀ hp₀]
      intro ε hε
      have hopen : IsOpen {p : Euclid2 × ℝ | p.2 - ψ p.1 < (K - M) * ε} :=
        isOpen_lt (continuous_snd.sub (hψ_cont.comp continuous_fst)) continuous_const
      have hmem : p₀ ∈ {p : Euclid2 × ℝ | p.2 - ψ p.1 < (K - M) * ε} := by
        change p₀.2 - ψ p₀.1 < (K - M) * ε
        have h2 : 0 < (K - M) * ε := mul_pos (by linarith) hε
        linarith
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen p₀ hmem
      refine ⟨r, hr, fun p hp ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      by_cases hpV : p ∈ V
      · rw [abs_of_pos (hSprod_spec p hpV).1]
        calc Sprod p ≤ (p.2 - ψ p.1) / (K - M) := (hSprod_bounds p hpV).2
          _ < ((K - M) * ε) / (K - M) := div_lt_div_of_pos_right (hball hp) (by linarith)
          _ = ε := mul_div_cancel_left₀ ε (by linarith)
      · rw [hSprod_eq_zero p hpV, abs_zero]; exact hε
  let c : ℝ := 2 * (K + (B₁ + 1) * M)
  have hc_pos : 0 < c := by dsimp [c]; nlinarith
  have hc_ge1 : 2 * (K + M) ≤ c := by dsimp [c]; nlinarith
  have hc_ge2 : 2 * (K + B₁ * M) ≤ c := by dsimp [c]; nlinarith
  let δ : Euclid3 → ℝ := fun y ↦ c * Sprod (splitEquiv3 y)
  have hU_open : IsOpen U := hV_open.preimage splitEquiv3.continuous
  have hδ_cd2 : ContDiffOn ℝ 2 δ U :=
    contDiffOn_const.mul (hSprod_cd2.comp splitEquiv3.contDiff.contDiffOn fun y hy ↦ hy)
  have hδ_fderiv (y : Euclid3) (hy : y ∈ U) :
      fderiv ℝ δ y =
        (c • fderiv ℝ Sprod (splitEquiv3 y)).comp (splitEquiv3 : Euclid3 →L[ℝ] Euclid2 × ℝ) := by
    have hS_fd : HasFDerivAt Sprod (fderiv ℝ Sprod (splitEquiv3 y)) (splitEquiv3 y) :=
      ((hSprod_cd2.contDiffAt (hV_open.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    exact ((hS_fd.comp y splitEquiv3.hasFDerivAt).const_mul c).fderiv
  have hδ_fderiv2 (y : Euclid3) (hy : y ∈ U) :
      ‖fderiv ℝ (fderiv ℝ δ) y‖ ≤ c * ‖fderiv ℝ (fderiv ℝ Sprod) (splitEquiv3 y)‖ := by
    let post : ((Euclid2 × ℝ) →L[ℝ] ℝ) →L[ℝ] (Euclid3 →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ Euclid3 (Euclid2 × ℝ) ℝ).flip
        (splitEquiv3 : Euclid3 →L[ℝ] Euclid2 × ℝ)
    have hpost_norm : ‖post‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
      rw [one_mul]
      change ‖L.comp (splitEquiv3 : Euclid3 →L[ℝ] Euclid2 × ℝ)‖ ≤ ‖L‖
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by simpa using mul_le_mul_of_nonneg_left norm_splitEquiv3_le_one (norm_nonneg L))
    have hev : fderiv ℝ δ =ᶠ[𝓝 y] fun z ↦ post (c • fderiv ℝ Sprod (splitEquiv3 z)) := by
      filter_upwards [hU_open.mem_nhds hy] with z hz
      exact hδ_fderiv z hz
    have hS_cd1 : ContDiffOn ℝ 1 (fderiv ℝ Sprod) V :=
      hSprod_cd2.fderiv_of_isOpen hV_open le_rfl
    have hS2 : HasFDerivAt (fderiv ℝ Sprod)
        (fderiv ℝ (fderiv ℝ Sprod) (splitEquiv3 y)) (splitEquiv3 y) :=
      ((hS_cd1.contDiffAt (hV_open.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
    have hfd2 : HasFDerivAt (fderiv ℝ δ)
        ((post.comp (c • fderiv ℝ (fderiv ℝ Sprod) (splitEquiv3 y))).comp
          (splitEquiv3 : Euclid3 →L[ℝ] Euclid2 × ℝ)) y := by
      have h2 := post.hasFDerivAt.comp y ((hS2.comp y splitEquiv3.hasFDerivAt).const_smul c)
      have hlin : post.comp (c • ((fderiv ℝ (fderiv ℝ Sprod) (splitEquiv3 y)).comp
            (splitEquiv3 : Euclid3 →L[ℝ] Euclid2 × ℝ))) =
          (post.comp (c • fderiv ℝ (fderiv ℝ Sprod) (splitEquiv3 y))).comp
            (splitEquiv3 : Euclid3 →L[ℝ] Euclid2 × ℝ) :=
        ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by simp
      rw [hlin] at h2
      exact h2.congr_of_eventuallyEq hev
    rw [hfd2.fderiv]
    calc ‖(post.comp (c • fderiv ℝ (fderiv ℝ Sprod) (splitEquiv3 y))).comp
            (splitEquiv3 : Euclid3 →L[ℝ] Euclid2 × ℝ)‖
        ≤ ‖post.comp (c • fderiv ℝ (fderiv ℝ Sprod) (splitEquiv3 y))‖ *
            ‖(splitEquiv3 : Euclid3 →L[ℝ] Euclid2 × ℝ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖post‖ * ‖c • fderiv ℝ (fderiv ℝ Sprod) (splitEquiv3 y)‖) * 1 :=
          mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) norm_splitEquiv3_le_one
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (1 * (c * ‖fderiv ℝ (fderiv ℝ Sprod) (splitEquiv3 y)‖)) * 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpost_norm (by positivity)) zero_le_one
      _ = c * ‖fderiv ℝ (fderiv ℝ Sprod) (splitEquiv3 y)‖ := by ring
  refine ⟨δ, c, c * (1 + B₁ * M), c ^ 2 * ((1 / 2) * B₂ * M * (1 + B₁ * M) ^ 2),
    c / (K - M), hc_pos.le, by positivity, by positivity, ?_, ?_, ?_, hδ_cd2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith : 0 < K - M)]; dsimp [c]; nlinarith
  · exact continuous_const.mul (hSprod_cont.comp splitEquiv3.continuous)
  · intro y hy; simp [δ, hSprod_eq_zero (splitEquiv3 y) hy]
  · intro y hy
    obtain ⟨hlb, hub⟩ := hSprod_bounds (splitEquiv3 y) hy
    have hgap : 0 < verticalCoord y - ψ (tangentialCoord y) := sub_pos.mpr hy
    constructor
    · calc 2 * (verticalCoord y - ψ (tangentialCoord y))
          = (2 * (K + M)) * ((verticalCoord y - ψ (tangentialCoord y)) / (K + M)) := by
            field_simp [hKM_add.ne']
        _ ≤ c * Sprod (splitEquiv3 y) :=
            mul_le_mul hc_ge1 hlb (div_nonneg hgap.le hKM_add.le) hc_pos.le
    · calc c * Sprod (splitEquiv3 y)
          ≤ c * ((verticalCoord y - ψ (tangentialCoord y)) / (K - M)) :=
            mul_le_mul_of_nonneg_left hub hc_pos.le
        _ = (c / (K - M)) * (verticalCoord y - ψ (tangentialCoord y)) := by ring
  · intro y hy
    rw [hδ_fderiv y hy]
    calc ‖(c • fderiv ℝ Sprod (splitEquiv3 y)).comp (splitEquiv3 : Euclid3 →L[ℝ] Euclid2 × ℝ)‖
        ≤ ‖c • fderiv ℝ Sprod (splitEquiv3 y)‖ * ‖(splitEquiv3 : Euclid3 →L[ℝ] Euclid2 × ℝ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (c * (1 + B₁ * M)) * 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hSprod_d1 _ hy) hc_pos.le)
            norm_splitEquiv3_le_one (norm_nonneg _) (by positivity)
      _ = c * (1 + B₁ * M) := mul_one _
  · intro y hy
    have hSpos : 0 < Sprod (splitEquiv3 y) := (hSprod_spec (splitEquiv3 y) hy).1
    calc δ y * ‖fderiv ℝ (fderiv ℝ δ) y‖
        ≤ (c * Sprod (splitEquiv3 y)) * (c * ‖fderiv ℝ (fderiv ℝ Sprod) (splitEquiv3 y)‖) :=
          mul_le_mul_of_nonneg_left (hδ_fderiv2 y hy) (mul_nonneg hc_pos.le hSpos.le)
      _ = c ^ 2 * (Sprod (splitEquiv3 y) * ‖fderiv ℝ (fderiv ℝ Sprod) (splitEquiv3 y)‖) := by ring
      _ ≤ c ^ 2 * ((1 / 2) * B₂ * M * (1 + B₁ * M) ^ 2) :=
          mul_le_mul_of_nonneg_left (hSprod_d2 (splitEquiv3 y) hy) (sq_nonneg c)
  · intro y hy lam hlam
    have hgap : 0 < verticalCoord y - ψ (tangentialCoord y) := sub_pos.mpr hy
    have hδ_lb : 2 * (verticalCoord y - ψ (tangentialCoord y)) ≤ δ y := by
      obtain ⟨hlb, _⟩ := hSprod_bounds (splitEquiv3 y) hy
      calc 2 * (verticalCoord y - ψ (tangentialCoord y))
          = (2 * (K + M)) * ((verticalCoord y - ψ (tangentialCoord y)) / (K + M)) := by
            field_simp [hKM_add.ne']
        _ ≤ c * Sprod (splitEquiv3 y) :=
            mul_le_mul hc_ge1 hlb (div_nonneg hgap.le hKM_add.le) hc_pos.le
    have h1 : 2 * (verticalCoord y - ψ (tangentialCoord y)) ≤ lam * δ y := by
      calc 2 * (verticalCoord y - ψ (tangentialCoord y)) ≤ 1 * δ y := by linarith
        _ ≤ lam * δ y := mul_le_mul_of_nonneg_right hlam.1 (by linarith)
    linarith
  · intro y hy lam hlam
    have hδ_at : HasFDerivAt δ (fderiv ℝ δ y) y :=
      ((hδ_cd2.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ euclideanSplitJoin (tangentialCoord y) t)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (verticalCoord y) := by
      have hfn : (fun t : ℝ ↦ euclideanSplitJoin (tangentialCoord y) t) =
          fun t ↦ euclideanSplitJoin (tangentialCoord y) 0 +
            t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        ext t i
        fin_cases i <;>
          simp [euclideanSplitJoin_apply, EuclideanSpace.single]
      rw [hfn]
      simpa using ((hasDerivAt_id (verticalCoord y)).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add
        (euclideanSplitJoin (tangentialCoord y) 0)
    have hcomp : HasDerivAt (fun t : ℝ ↦ δ (euclideanSplitJoin (tangentialCoord y) t))
        (fderiv ℝ δ y (EuclideanSpace.single 2 1)) (verticalCoord y) := by
      have hδ_at' : HasFDerivAt δ (fderiv ℝ δ y)
          (euclideanSplitJoin (tangentialCoord y) (verticalCoord y)) := by
        rwa [euclideanSplitJoin_tangentialCoord_verticalCoord]
      exact hδ_at'.comp_hasDerivAt (verticalCoord y) hline
    have hderiv : HasDerivAt
        (fun t : ℝ ↦ t - lam * δ (euclideanSplitJoin (tangentialCoord y) t))
        (1 - lam * fderiv ℝ δ y (EuclideanSpace.single 2 1)) (verticalCoord y) :=
      (hasDerivAt_id (verticalCoord y)).sub (hcomp.const_mul lam)
    obtain ⟨hb_ge, _, _, hS01⟩ := hΨ_cd2_and_d1.2 (splitEquiv3 y) hy
    have hqU : Ψ (splitEquiv3 y) ∈ upperProd := (hSprod_spec (splitEquiv3 y) hy).1
    have hb_le : fderiv ℝ h (Ψ (splitEquiv3 y)) (0, 1) ≤ K + B₁ * M := (hh_ds _ hqU).2
    have hb_pos : 0 < fderiv ℝ h (Ψ (splitEquiv3 y)) (0, 1) := by linarith
    have hval : fderiv ℝ δ y (EuclideanSpace.single 2 1) =
        c * (fderiv ℝ h (Ψ (splitEquiv3 y)) (0, 1))⁻¹ := by
      rw [hδ_fderiv y hy]
      change c * fderiv ℝ Sprod (splitEquiv3 y) (splitEquiv3 (EuclideanSpace.single 2 1)) = _
      rw [splitEquiv3_single_two, hS01]
    refine ⟨hderiv, ?_, ?_⟩
    · rw [hval]
      have hinv_le : (fderiv ℝ h (Ψ (splitEquiv3 y)) (0, 1))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ hb_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      have hprod_le : lam * (c * (fderiv ℝ h (Ψ (splitEquiv3 y)) (0, 1))⁻¹) ≤ c := by
        calc lam * (c * (fderiv ℝ h (Ψ (splitEquiv3 y)) (0, 1))⁻¹)
            ≤ 2 * (c * (1 / 2)) :=
              mul_le_mul hlam.2 (mul_le_mul_of_nonneg_left hinv_le hc_pos.le)
                (mul_nonneg hc_pos.le (inv_nonneg.mpr hb_pos.le)) zero_le_two
          _ = c := by ring
      linarith
    · rw [hval]
      have hinv_ge : (K + B₁ * M)⁻¹ ≤ (fderiv ℝ h (Ψ (splitEquiv3 y)) (0, 1))⁻¹ :=
        inv_anti₀ hb_pos hb_le
      have hprod_ge : 2 ≤ lam * (c * (fderiv ℝ h (Ψ (splitEquiv3 y)) (0, 1))⁻¹) := by
        calc (2 : ℝ) = 1 * ((2 * (K + B₁ * M)) * (K + B₁ * M)⁻¹) := by
              field_simp [hKB_add.ne']
          _ ≤ lam * (c * (fderiv ℝ h (Ψ (splitEquiv3 y)) (0, 1))⁻¹) := by
              refine mul_le_mul hlam.1 ?_ (by positivity) (by linarith [hlam.1])
              exact mul_le_mul hc_ge2 hinv_ge (inv_nonneg.mpr hKB_add.le) hc_pos.le
      linarith

end RegularizedDistance

end MeasureTheory
