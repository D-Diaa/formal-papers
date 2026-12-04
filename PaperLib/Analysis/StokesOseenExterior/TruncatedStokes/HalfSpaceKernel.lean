/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.Notation
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.MultiplierKernel
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Hardy–Schur Half-Space Boundary-Layer Kernel on $L^q((0, \infty) \times V)$

Pointwise Fourier kernel representation `blTest` and uniform Hardy–Schur $L^q$ bound on
$L^q((0, \infty) \times V; \mathbb{C})$ ($1 < q < \infty$) for any finite-dimensional real inner
product space $V$ with $\dim_{\mathbb{R}} V < 2N$ and any symbol family $m(x, y, \xi')$ satisfying a
uniform order-$N$ Mihlin bound with $(x + y)^{-1}$ Hardy decay:
$$\|D_{\xi'}^k m(x, y, \xi')\| \le \frac{A}{x + y} \|\xi'\|^{-k} \qquad (k \le N,\; x, y > 0,\;
  \xi' \neq 0).$$

## Main results
1. `halfProdOpen`, `μHalf`, `integrable_inv_one_add_norm_sq_pow`, and density of
   `TestFunction.ambientToLp` on $L^p(\mu_{\mathrm{half}}(V))$.
2. Tangential Schwartz slices `sliceTest`, uniform order-$N$ Fourier decay
   `sliceTest_fourier_decay`, continuity in $L^p$ and Fourier variables, explicit pointwise
   Fourier representation `blTest m φ`, and the Hardy–Schur $L^q$ bound
   `blTest_memLp_and_lpNorm_le`.
-/

noncomputable section

namespace PaperLib.Analysis.StokesOseenExterior.TruncatedStokes

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open TauCeti.PDE (memLp_top_of_contDiffOn_compl_zero exists_mihlinMultiplierCLM_norm_le
  lpNorm_bochner_hardyKernel_le)
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace SchwartzMap FourierTransform
  Distributions Laplacian LineDeriv ComplexInnerProductSpace

/-! ### Section 1: Half-Space Product Measure, Test-Function Density, and Slices -/

section HalfProdSetup

/-- Open half-space $(0, \infty) \times V$ in product coordinates. -/
@[expose] public def halfProdOpen (V : Type*) [TopologicalSpace V] : Opens (ℝ × V) :=
  ⟨Ioi (0 : ℝ) ×ˢ Set.univ, isOpen_Ioi.prod isOpen_univ⟩

@[simp]
public lemma mem_halfProdOpen_iff {V : Type*} [TopologicalSpace V] (z : ℝ × V) :
    z ∈ halfProdOpen V ↔ 0 < z.1 := by
  simp [halfProdOpen]

/-- Product Lebesgue–Haar measure on $(0, \infty) \times V$. -/
@[expose] public def μHalf (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : Measure (ℝ × V) :=
  (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure V)

public lemma μHalf_eq_restrict (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    μHalf V = (volume : Measure (ℝ × V)).restrict (halfProdOpen V : Set (ℝ × V)) := by
  rw [μHalf, ← Measure.restrict_univ (μ := (volume : Measure V)), Measure.prod_restrict,
    ← Measure.volume_eq_prod]
  rfl

public instance instIsFiniteMeasureOnCompacts_μHalf (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] : IsFiniteMeasureOnCompacts (μHalf V) := by
  rw [μHalf_eq_restrict]; infer_instance

private lemma ofReal_gt_one {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

/-- Integrability of $(1 + \|\xi'\|^2)^{-m}$ on a finite-dimensional real inner product space $V$
whenever $\dim_{\mathbb{R}} V < 2m$. -/
public lemma integrable_inv_one_add_norm_sq_pow {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) :
    Integrable (fun ξ' : V ↦ ((1 + ‖ξ'‖ ^ 2) ^ m)⁻¹) (volume : Measure V) := by
  have h : Integrable (fun ξ' : V ↦ (1 + ‖ξ'‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2))
      (volume : Measure V) :=
    integrable_rpow_neg_one_add_norm_sq (by exact_mod_cast hm)
  refine h.congr (Eventually.of_forall fun ξ' ↦ ?_)
  dsimp only
  have hpos : 0 ≤ 1 + ‖ξ'‖ ^ 2 := by positivity
  rw [show -((2 * m : ℕ) : ℝ) / 2 = -(m : ℝ) by push_cast; ring,
    Real.rpow_neg hpos, Real.rpow_natCast]

/-- Smooth compactly supported test functions on $(0, \infty) \times V$ are dense in
$L^p(\mu_{\mathrm{half}}(V); \mathbb{C})$ for $1 \le p < \infty$. -/
public theorem denseRange_ambientToLp_halfProd {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    DenseRange (TestFunction.ambientToLp (n := (⊤ : ℕ∞)) (Ω := halfProdOpen V)
      (F := ℂ) p (μHalf V)) := by
  let μSub : Measure (halfProdOpen V) :=
    Measure.comap (Subtype.val : halfProdOpen V → ℝ × V) (volume : Measure (ℝ × V))
  have hopen : Topology.IsOpenEmbedding (Subtype.val : halfProdOpen V → ℝ × V) :=
    (halfProdOpen V).isOpen.isOpenEmbedding_subtypeVal
  have : μSub.Regular := Measure.Regular.comap' volume hopen
  have hmp : MeasurePreserving (Subtype.val : halfProdOpen V → ℝ × V) μSub (μHalf V) := by
    refine ⟨hopen.continuous.measurable, ?_⟩
    rw [μHalf_eq_restrict]
    exact map_comap_subtype_coe (halfProdOpen V).isOpen.measurableSet volume
  have hdense_sub := TestFunction.denseRange_toLp (n := (⊤ : ℕ∞)) (Ω := halfProdOpen V)
    (F := ℂ) (p := p) (μ := μSub) hp_top
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hf_sub : MemLp (fun z : halfProdOpen V ↦ f z.1) p μSub :=
    (Lp.memLp f).comp_measurePreserving hmp
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp (hdense_sub (hf_sub.toLp _)) ε hε
  refine ⟨TestFunction.ambientToLp p (μHalf V) φ, mem_range_self φ, ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have hsub_ae : ⇑(f - TestFunction.ambientToLp p (μHalf V) φ) =ᵐ[μHalf V]
      fun z ↦ f z - φ z := by
    filter_upwards [Lp.coeFn_sub f (TestFunction.ambientToLp p (μHalf V) φ),
      TestFunction.coeFn_ambientToLp (p := p) (ν := μHalf V) φ] with z h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hsub_sub : ⇑(hf_sub.toLp _ - TestFunction.toLp p μSub φ) =ᵐ[μSub]
      fun z : halfProdOpen V ↦ f z.1 - φ z.1 := by
    filter_upwards [Lp.coeFn_sub (hf_sub.toLp _) (TestFunction.toLp p μSub φ),
      hf_sub.coeFn_toLp, TestFunction.coeFn_toLp (p := p) (μ := μSub) φ] with z h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rw [eLpNorm_congr_ae hsub_ae,
    ← eLpNorm_comp_measurePreserving (g := fun z ↦ f z - φ z)
      ((Lp.aestronglyMeasurable f).sub φ.continuous.aestronglyMeasurable) hmp]
  change (eLpNorm (fun z : halfProdOpen V ↦ f z.1 - φ z.1) p μSub).toReal < ε
  rw [← eLpNorm_congr_ae hsub_sub, ← Lp.norm_def, ← dist_eq_norm]
  exact hdist

/-- Every test function $\varphi \in \mathcal{D}((0, \infty) \times V; \mathbb{C})$ has
support contained in a compact cylinder $[\delta, R] \times \overline{B(0, R)}$ with
$0 < \delta < R$. -/
public lemma exists_support_cylinder_halfProd {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (φ : 𝓓(halfProdOpen V, ℂ)) :
    ∃ δ R : ℝ, 0 < δ ∧ δ < R ∧
      tsupport (φ : ℝ × V → ℂ) ⊆ Icc δ R ×ˢ closedBall 0 R := by
  let K : Set (ℝ × V) := tsupport (φ : ℝ × V → ℂ)
  have hK : IsCompact K := φ.hasCompactSupport
  have hK_sub : K ⊆ Ioi (0 : ℝ) ×ˢ Set.univ := φ.tsupport_subset
  by_cases hne : K.Nonempty
  · have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
    have hK2 : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    obtain ⟨δ, hδ_mem, hδ_min⟩ := hK1.exists_isMinOn (hne.image _) continuousOn_id
    obtain ⟨R₁, _, hR₁_max⟩ := hK1.exists_isMaxOn (hne.image _) continuousOn_id
    obtain ⟨R₂, hR₂⟩ := hK2.isBounded.subset_closedBall (0 : V)
    have hδ_pos : 0 < δ := by
      rcases hδ_mem with ⟨z, hz, rfl⟩
      exact (hK_sub hz).1
    let R : ℝ := max (max R₁ R₂) (δ + 1)
    refine ⟨δ, R, hδ_pos, by dsimp only [R]; linarith [le_max_right (max R₁ R₂) (δ + 1)],
      fun z hz ↦ ⟨⟨hδ_min ⟨z, hz, rfl⟩, ?_⟩, ?_⟩⟩
    · have h1 : z.1 ≤ R₁ := hR₁_max ⟨z, hz, rfl⟩
      exact h1.trans ((le_max_left R₁ R₂).trans (le_max_left _ _))
    · have h2 : z.2 ∈ closedBall (0 : V) R₂ := hR₂ ⟨z, hz, rfl⟩
      exact closedBall_subset_closedBall ((le_max_right R₁ R₂).trans (le_max_left _ _)) h2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, 2, one_pos, by norm_num, ?_⟩
    simp [K, hne]

/-- Tangential Schwartz slice $x' \mapsto \varphi(y, x')$ of a test function
$\varphi \in \mathcal{D}((0, \infty) \times V; \mathbb{C})$. -/
public def sliceTest {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (φ : 𝓓(halfProdOpen V, ℂ)) (y : ℝ) : 𝓢(V, ℂ) :=
  have hcs : HasCompactSupport (fun x' : V ↦ φ (y, x')) := by
    obtain ⟨_, R, _, _, hsub⟩ := exists_support_cylinder_halfProd φ
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) R)
      fun x' hx' ↦ ?_
    exact (hsub (subset_tsupport _ hx')).2
  have hcd : ContDiff ℝ ∞ (fun x' : V ↦ φ (y, x')) :=
    φ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  hcs.toSchwartzMap hcd

@[simp]
public lemma sliceTest_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (φ : 𝓓(halfProdOpen V, ℂ)) (y : ℝ) (x' : V) :
    sliceTest φ y x' = φ (y, x') := by
  unfold sliceTest; rfl

public lemma sliceTest_eq_zero_of_not_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] {φ : 𝓓(halfProdOpen V, ℂ)} {δ R y : ℝ}
    (hsub : tsupport (φ : ℝ × V → ℂ) ⊆ Icc δ R ×ˢ closedBall 0 R)
    (hy : y ∉ Icc δ R) :
    sliceTest φ y = 0 := by
  ext x'
  simp only [sliceTest_apply, zero_apply]
  by_contra hne
  exact hy (hsub (subset_tsupport _ hne)).1

public lemma sliceTest_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (φ ψ : 𝓓(halfProdOpen V, ℂ)) (y : ℝ) :
    sliceTest (φ + ψ) y = sliceTest φ y + sliceTest ψ y := by
  ext x'; simp [sliceTest_apply]

public lemma sliceTest_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (c : 𝕜) (φ : 𝓓(halfProdOpen V, ℂ)) (y : ℝ) :
    sliceTest (c • φ) y = c • sliceTest φ y := by
  ext x'; simp [sliceTest_apply]

public lemma ambientToLp_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : 𝕜) (φ : 𝓓(halfProdOpen V, ℂ)) :
    TestFunction.ambientToLp p (μHalf V) (c • φ) =
      c • TestFunction.ambientToLp p (μHalf V) φ := by
  apply Lp.ext
  filter_upwards [TestFunction.coeFn_ambientToLp (p := p) (ν := μHalf V) (c • φ),
    Lp.coeFn_smul c (TestFunction.ambientToLp p (μHalf V) φ),
    TestFunction.coeFn_ambientToLp (p := p) (ν := μHalf V) φ] with z h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  simp

private lemma lineDerivOp_sliceTest_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] (φ : 𝓓(halfProdOpen V, ℂ)) (y : ℝ) (v x' : V) :
    LineDeriv.lineDerivOp v (sliceTest φ y) x' =
      fderiv ℝ (φ : ℝ × V → ℂ) (y, x') (0, v) := by
  change fderiv ℝ (fun u : V ↦ φ (y, u)) x' v = _
  let ι : V → ℝ × V := fun u ↦ (y, u)
  have hι : HasFDerivAt ι (ContinuousLinearMap.inr ℝ ℝ V) x' :=
    (hasFDerivAt_const y x').prodMk (hasFDerivAt_id x')
  have hφ : HasFDerivAt (φ : ℝ × V → ℂ)
      (fderiv ℝ (φ : ℝ × V → ℂ) (y, x')) (y, x') :=
    (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp : fderiv ℝ (fun u : V ↦ φ (y, u)) x' =
      (fderiv ℝ (φ : ℝ × V → ℂ) (y, x')).comp (ContinuousLinearMap.inr ℝ ℝ V) :=
    (hφ.comp x' hι).fderiv
  exact congrArg (fun L ↦ L v) hcomp

private lemma sliceTest_lineDeriv_exists {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] (ψ : 𝓓(halfProdOpen V, ℂ)) (v : V) :
    ∃ ψ' : 𝓓(halfProdOpen V, ℂ),
      tsupport (ψ' : ℝ × V → ℂ) ⊆ tsupport (ψ : ℝ × V → ℂ) ∧
      ∀ y : ℝ, LineDeriv.lineDerivOp v (sliceTest ψ y) = sliceTest ψ' y := by
  let g : ℝ × V → ℂ := fun z ↦ fderiv ℝ (ψ : ℝ × V → ℂ) z (0, v)
  have hg_cd : ContDiff ℝ ∞ g :=
    ((ψ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hg_supp : tsupport g ⊆ tsupport (ψ : ℝ × V → ℂ) := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closure
    by_contra hnot
    have hev : (ψ : ℝ × V → ℂ) =ᶠ[𝓝 z] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have : fderiv ℝ (ψ : ℝ × V → ℂ) z = 0 := by rw [hev.fderiv_eq]; simp
    exact hz (by simp [g, this])
  refine ⟨⟨g, hg_cd, HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport
    ((subset_tsupport _).trans hg_supp), hg_supp.trans ψ.tsupport_subset⟩, hg_supp, fun y ↦ ?_⟩
  exact SchwartzMap.ext fun x' ↦ lineDerivOp_sliceTest_apply ψ y v x'

private lemma sliceTest_laplacian_exists {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (ψ : 𝓓(halfProdOpen V, ℂ)) :
    ∃ ψL : 𝓓(halfProdOpen V, ℂ),
      tsupport (ψL : ℝ × V → ℂ) ⊆ tsupport (ψ : ℝ × V → ℂ) ∧
      ∀ y : ℝ, Δ (sliceTest ψ y) = sliceTest ψL y := by
  let b := stdOrthonormalBasis ℝ V
  have hdir (i : Fin (Module.finrank ℝ V)) :
      ∃ ψ₂ : 𝓓(halfProdOpen V, ℂ),
        tsupport (ψ₂ : ℝ × V → ℂ) ⊆ tsupport (ψ : ℝ × V → ℂ) ∧
        ∀ y : ℝ, LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b i) (sliceTest ψ y)) =
          sliceTest ψ₂ y := by
    obtain ⟨ψ₁, hsupp1, h1⟩ := sliceTest_lineDeriv_exists ψ (b i)
    obtain ⟨ψ₂, hsupp2, h2⟩ := sliceTest_lineDeriv_exists ψ₁ (b i)
    refine ⟨ψ₂, hsupp2.trans hsupp1, fun y ↦ ?_⟩
    rw [h1 y, h2 y]
  choose ψ₂ hsupp₂ hψ₂ using hdir
  let ψL : 𝓓(halfProdOpen V, ℂ) := ∑ i : Fin (Module.finrank ℝ V), ψ₂ i
  have hsuppL : tsupport (ψL : ℝ × V → ℂ) ⊆ tsupport (ψ : ℝ × V → ℂ) := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closure
    have hsum : (ψL : ℝ × V → ℂ) z = ∑ i : Fin (Module.finrank ℝ V), ψ₂ i z := by
      dsimp only [ψL]; simp
    rw [Function.mem_support, hsum] at hz
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact hsupp₂ i (subset_tsupport _ hi)
  refine ⟨ψL, hsuppL, fun y ↦ SchwartzMap.ext fun x' ↦ ?_⟩
  rw [SchwartzMap.laplacian_eq_sum b, sum_apply, sliceTest_apply]
  have hsum : ψL (y, x') = ∑ i : Fin (Module.finrank ℝ V), ψ₂ i (y, x') := by
    dsimp only [ψL]; simp
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hψ₂ i y, sliceTest_apply]

private def helmStep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (u : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  u - ((4 * Real.pi ^ 2)⁻¹ : ℝ) • Δ u

private lemma fourier_helmStep_iter {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (N : ℕ) (u : 𝓢(V, ℂ)) (ξ' : V) :
    𝓕 (helmStep^[N] u) ξ' = ((1 + ‖ξ'‖ ^ 2) ^ N : ℝ) • 𝓕 u ξ' := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', helmStep]
    have hlin : 𝓕 (helmStep^[n] u - ((4 * Real.pi ^ 2)⁻¹ : ℝ) • Δ (helmStep^[n] u)) =
        𝓕 (helmStep^[n] u) - ((4 * Real.pi ^ 2)⁻¹ : ℝ) • 𝓕 (Δ (helmStep^[n] u)) := by
      change SchwartzMap.fourierTransformCLM ℝ _ = _
      rw [map_sub, map_smul]; rfl
    rw [hlin, sub_apply, smul_apply, SchwartzMap.fourier_laplacian_apply, ih]
    simp only [Complex.real_smul]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring

private lemma helmStep_iter_sliceTest {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (N : ℕ) (φ : 𝓓(halfProdOpen V, ℂ)) :
    ∃ φN : 𝓓(halfProdOpen V, ℂ),
      tsupport (φN : ℝ × V → ℂ) ⊆ tsupport (φ : ℝ × V → ℂ) ∧
      ∀ y : ℝ, helmStep^[N] (sliceTest φ y) = sliceTest φN y := by
  induction N with
  | zero => exact ⟨φ, Subset.rfl, fun _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨ψ, hsuppψ, hψ⟩ := ih
    obtain ⟨ψL, hsuppL, hL⟩ := sliceTest_laplacian_exists ψ
    let c : ℝ := (4 * Real.pi ^ 2)⁻¹
    let ψ' : 𝓓(halfProdOpen V, ℂ) := ψ - c • ψL
    have hsupp' : tsupport (ψ' : ℝ × V → ℂ) ⊆ tsupport (φ : ℝ × V → ℂ) := by
      refine closure_minimal (fun z hz ↦ ?_) isClosed_closure
      rw [Function.mem_support, show ψ' z = ψ z - c • ψL z by simp [ψ']] at hz
      by_cases h1 : ψ z = 0
      · have h2 : ψL z ≠ 0 := fun h2 ↦ hz (by simp [h1, h2])
        exact hsuppψ (hsuppL (subset_tsupport _ h2))
      · exact hsuppψ (subset_tsupport _ h1)
    refine ⟨ψ', hsupp', fun y ↦ ?_⟩
    rw [Function.iterate_succ_apply', hψ y, helmStep, hL y]
    ext x'
    simp [ψ', c, sliceTest_apply]

/-- Uniform rapid frequency decay of order $N$ and compact $y$-support of the tangential Fourier
slices $\xi' \mapsto \mathcal{F}(\varphi(y, \cdot))(\xi')$ for
$\varphi \in \mathcal{D}((0, \infty) \times V; \mathbb{C})$. -/
public lemma sliceTest_fourier_decay {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (N : ℕ) (φ : 𝓓(halfProdOpen V, ℂ)) :
    ∃ δ R C : ℝ, 0 < δ ∧ δ < R ∧ 0 ≤ C ∧
      (tsupport (φ : ℝ × V → ℂ) ⊆ Icc δ R ×ˢ closedBall 0 R) ∧
      (∀ y ∉ Icc δ R, sliceTest φ y = 0) ∧
      (∀ (y : ℝ) (ξ' : V),
        ‖𝓕 (sliceTest φ y) ξ'‖ ≤ C / (1 + ‖ξ'‖ ^ 2) ^ N) := by
  obtain ⟨δ, R, hδ, hδR, hsub⟩ := exists_support_cylinder_halfProd φ
  obtain ⟨φN, hsuppN, hφN⟩ := helmStep_iter_sliceTest N φ
  obtain ⟨M₀, hM₀⟩ := φN.hasCompactSupport.exists_bound_of_continuous φN.continuous
  let M : ℝ := max M₀ 0
  let Vol : ℝ := (volume (closedBall (0 : V) R)).toReal
  let C : ℝ := M * Vol
  refine ⟨δ, R, C, hδ, hδR, mul_nonneg (le_max_right M₀ 0) ENNReal.toReal_nonneg, hsub,
    fun y hy ↦ sliceTest_eq_zero_of_not_mem hsub hy, fun y ξ' ↦ ?_⟩
  let g : 𝓢(V, ℂ) := helmStep^[N] (sliceTest φ y)
  have hg_eq : ∀ x' : V, g x' = φN (y, x') := fun x' ↦ by
    dsimp only [g]; rw [hφN y, sliceTest_apply]
  have hg_supp : ∀ x' ∉ closedBall (0 : V) R, g x' = 0 := fun x' hx' ↦ by
    rw [hg_eq]; by_contra hne; exact hx' (hsub (hsuppN (subset_tsupport _ hne))).2
  have hg_bd : ∀ x' : V, ‖g x'‖ ≤ M := fun x' ↦ by
    rw [hg_eq]; exact (hM₀ (y, x')).trans (le_max_left M₀ 0)
  have hFg_le : ‖𝓕 g ξ'‖ ≤ C := by
    rw [SchwartzMap.fourier_coe]
    calc ‖𝓕 (g : V → ℂ) ξ'‖ ≤ ∫ x' : V, ‖g x'‖ := Real.norm_fourier_le_integral_norm _ _
      _ = ∫ x' in closedBall (0 : V) R, ‖g x'‖ := by
          rw [← integral_indicator measurableSet_closedBall]
          refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
          by_cases hx : x' ∈ closedBall (0 : V) R <;> simp [hx, hg_supp x']
      _ ≤ ∫ _x' in closedBall (0 : V) R, M :=
          setIntegral_mono_on (g.integrable.norm.integrableOn)
            (integrableOn_const (hs := measure_closedBall_lt_top.ne))
            measurableSet_closedBall fun x' _ ↦ hg_bd x'
      _ = C := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]; dsimp only [C, Vol]; ring
  have hden : 0 < (1 + ‖ξ'‖ ^ 2) ^ N := by positivity
  rw [le_div_iff₀ hden, mul_comm]
  have hFg : 𝓕 g ξ' = ((1 + ‖ξ'‖ ^ 2) ^ N : ℝ) • 𝓕 (sliceTest φ y) ξ' :=
    fourier_helmStep_iter N (sliceTest φ y) ξ'
  have hnorm : ‖𝓕 g ξ'‖ = (1 + ‖ξ'‖ ^ 2) ^ N * ‖𝓕 (sliceTest φ y) ξ'‖ := by
    rw [hFg, norm_smul, Real.norm_of_nonneg hden.le]
  linarith

public lemma continuous_sliceTest_toLp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ (∞ : ℝ≥0∞)) (φ : 𝓓(halfProdOpen V, ℂ)) :
    Continuous (fun y : ℝ ↦ (sliceTest φ y).toLp p (volume : Measure V)) := by
  obtain ⟨_, R, _, _, hsub⟩ := exists_support_cylinder_halfProd φ
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  let Vol : ℝ≥0∞ := volume (closedBall (0 : V) R)
  have hVol_ne : Vol ≠ ⊤ := measure_closedBall_lt_top.ne
  have huc : UniformContinuous (φ : ℝ × V → ℂ) :=
    φ.hasCompactSupport.uniformContinuous_of_continuous φ.continuous
  let cV : ℝ := (Vol ^ (1 / p.toReal)).toReal
  have hcV_nn : 0 ≤ cV := ENNReal.toReal_nonneg
  let η : ℝ := ε / (cV + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc η hη
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have hsub_ae :
      ⇑((sliceTest φ y).toLp p volume - (sliceTest φ y₀).toLp p volume)
      =ᵐ[volume] fun x' ↦ φ (y, x') - φ (y₀, x') := by
    filter_upwards [Lp.coeFn_sub ((sliceTest φ y).toLp p volume)
        ((sliceTest φ y₀).toLp p volume),
      (sliceTest φ y).coeFn_toLp p volume,
      (sliceTest φ y₀).coeFn_toLp p volume] with x' h0 h1 h2
    rw [h0, Pi.sub_apply, h1, h2, sliceTest_apply, sliceTest_apply]
  rw [eLpNorm_congr_ae hsub_ae]
  have hpt : ∀ x' : V, ‖φ (y, x') - φ (y₀, x')‖ ≤
      (closedBall (0 : V) R).indicator (fun _ ↦ η) x' := fun x' ↦ by
    by_cases hx : x' ∈ closedBall (0 : V) R
    · rw [indicator_of_mem hx]
      have hd : dist (y, x') (y₀, x') < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hy
      exact (dist_eq_norm (φ (y, x')) (φ (y₀, x')) ▸ hδ_uc hd).le
    · rw [indicator_of_notMem hx]
      have h1 : φ (y, x') = 0 := by
        by_contra hne; exact hx (hsub (subset_tsupport _ hne)).2
      have h2 : φ (y₀, x') = 0 := by
        by_contra hne; exact hx (hsub (subset_tsupport _ hne)).2
      simp [h1, h2]
  have hp0 : p ≠ 0 := by
    intro h; have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out; simp [h] at h1
  have he : eLpNorm (fun x' : V ↦ φ (y, x') - φ (y₀, x')) p volume ≤
      ENNReal.ofReal η * Vol ^ (1 / p.toReal) := by
    have hmeas : AEStronglyMeasurable (fun x' : V ↦ φ (y, x') - φ (y₀, x')) volume :=
      ((φ.continuous.comp (continuous_const.prodMk continuous_id)).sub
        (φ.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    calc eLpNorm (fun x' : V ↦ φ (y, x') - φ (y₀, x')) p volume
        ≤ eLpNorm ((closedBall (0 : V) R).indicator (fun _ : V ↦ η)) p volume :=
          eLpNorm_mono_real hmeas hpt
      _ = ENNReal.ofReal η * Vol ^ (1 / p.toReal) := by
          rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet hp0 hp_top]
          simp [Vol, Real.eNorm_eq_ofReal hη.le]
  have hfin : ENNReal.ofReal η * Vol ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hVol_ne)
  calc (eLpNorm (fun x' : V ↦ φ (y, x') - φ (y₀, x')) p volume).toReal
      ≤ (ENNReal.ofReal η * Vol ^ (1 / p.toReal)).toReal := ENNReal.toReal_mono hfin he
    _ = η * cV := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le]
    _ < η * (cV + 1) := by nlinarith
    _ = ε := div_mul_cancel₀ ε (by linarith)

public lemma continuous_fourier_sliceTest {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (φ : 𝓓(halfProdOpen V, ℂ)) :
    Continuous (fun p : ℝ × V ↦ 𝓕 (sliceTest φ p.1) p.2) := by
  obtain ⟨_, R, _, _, hsub⟩ := exists_support_cylinder_halfProd φ
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hMnn : 0 ≤ max M 0 := le_max_right M 0
  have hdom : Integrable (fun x' : V ↦
      (closedBall (0 : V) R).indicator (fun _ ↦ max M 0) x') volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have heq : (fun p : ℝ × V ↦ 𝓕 (sliceTest φ p.1) p.2) = fun p ↦
      ∫ x' : V,
        Complex.exp (↑(-2 * Real.pi * ⟪x', p.2⟫_ℝ) * Complex.I) * φ (p.1, x') := by
    ext p
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x' ↦ by simp [sliceTest_apply])
  rw [heq]
  refine continuous_of_dominated (bound := fun x' : V ↦
      (closedBall (0 : V) R).indicator (fun _ ↦ max M 0) x') ?_ ?_ hdom ?_
  · intro p
    exact ((by fun_prop : Continuous fun x' : V ↦
        Complex.exp (↑(-2 * Real.pi * ⟪x', p.2⟫_ℝ) * Complex.I)).mul
      (φ.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · intro p
    refine Eventually.of_forall fun x' ↦ ?_
    rw [norm_mul, Complex.norm_exp,
      show ((↑(-2 * Real.pi * ⟪x', p.2⟫_ℝ) : ℂ) * Complex.I).re = 0 by simp,
      Real.exp_zero, one_mul]
    by_cases hx : x' ∈ closedBall (0 : V) R
    · rw [indicator_of_mem hx]; exact (hM (p.1, x')).trans (le_max_left M 0)
    · rw [indicator_of_notMem hx]
      have h0 : φ (p.1, x') = 0 := by
        by_contra hne; exact hx (hsub (subset_tsupport _ hne)).2
      simp [h0]
  · refine Eventually.of_forall fun x' ↦
      (by fun_prop : Continuous fun p : ℝ × V ↦
        Complex.exp (↑(-2 * Real.pi * ⟪x', p.2⟫_ℝ) * Complex.I)).mul
      (φ.continuous.comp (continuous_fst.prodMk continuous_const))

end HalfProdSetup

/-! ### Section 2: Pointwise Fourier Formula, Slice Identification, and Hardy–Schur Bound -/

section PointwiseAndHardyBound

/-- Explicit pointwise Fourier integral for a boundary-layer symbol family `m x y ξ'` applied to a
test function `φ : 𝓓(halfProdOpen V, ℂ)`. -/
public def blTest {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : ℝ → ℝ → V → ℂ) (φ : 𝓓(halfProdOpen V, ℂ)) (z : ℝ × V) : ℂ :=
  ∫ y in Ioi (0 : ℝ), ∫ ξ' : V,
    Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * m z.1 y ξ' *
      𝓕 (sliceTest φ y) ξ'

public lemma blTest_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : ℝ → ℝ → V → ℂ) (φ : 𝓓(halfProdOpen V, ℂ)) (z : ℝ × V) :
    blTest m φ z = ∫ y in Ioi (0 : ℝ), ∫ ξ' : V,
      Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * m z.1 y ξ' *
        𝓕 (sliceTest φ y) ξ' := by
  unfold blTest; rfl

private def fourierMultPointwise {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : V → ℂ) (ψ : 𝓢(V, ℂ)) (x' : V) : ℂ :=
  ∫ ξ' : V,
    Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * m ξ' * 𝓕 ψ ξ'

private lemma norm_exp_two_pi_I_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x' ξ' : V) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)).re = 0 by simp,
    Real.exp_zero]

private lemma fourierMultPointwise_ae_eq_l2 {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] {m : V → ℂ} {B : ℝ}
    (hm_cont : ContinuousOn m {0}ᶜ) (hm_bd : ∀ ξ' ≠ 0, ‖m ξ'‖ ≤ B)
    (m' : Lp ℂ ∞ (volume : Measure V)) (hm' : m' =ᵐ[volume] m)
    (ψ : 𝓢(V, ℂ)) :
    fourierMultPointwise m ψ =ᵐ[volume] Lp.fourierMultiplierCLM ℂ m' (ψ.toLp 2 volume) := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : V)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hm_bd ξ₀ hξ₀)
  have hm_aesm : AEStronglyMeasurable m (volume : Measure V) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (s := ({0}ᶜ : Set V))
      (Measure.ae_ne (volume : Measure V) 0)]
    exact hm_cont.aestronglyMeasurable isOpen_compl_singleton.measurableSet
  have hFψ_int : Integrable (fun ξ' : V ↦ 𝓕 ψ ξ') volume := (𝓕 ψ).integrable
  have hP_cont : Continuous (fourierMultPointwise m ψ) := by
    refine continuous_of_dominated (bound := fun ξ' : V ↦ B * ‖𝓕 ψ ξ'‖) ?_ ?_
      (hFψ_int.norm.const_mul B) ?_
    · intro x'
      have h1 : Continuous (fun ξ' : V ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ))) := by fun_prop
      exact ((h1.aestronglyMeasurable.mul hm_aesm).mul (𝓕 ψ).continuous.aestronglyMeasurable)
    · intro x'
      filter_upwards [Measure.ae_ne (volume : Measure V) 0] with ξ' hξ'
      rw [norm_mul, norm_mul, norm_exp_two_pi_I_inner, one_mul]
      exact mul_le_mul_of_nonneg_right (hm_bd ξ' hξ') (norm_nonneg _)
    · filter_upwards [Measure.ae_ne (volume : Measure V) 0] with ξ' _
      fun_prop
  have hP_loc : LocallyIntegrable (fourierMultPointwise m ψ) (volume : Measure V) :=
    hP_cont.locallyIntegrable
  have hT_loc : LocallyIntegrable (Lp.fourierMultiplierCLM ℂ m' (ψ.toLp 2 volume))
      (volume : Measure V) :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  have hdiff_loc : LocallyIntegrableOn
      (fun x' ↦ fourierMultPointwise m ψ x' -
        Lp.fourierMultiplierCLM ℂ m' (ψ.toLp 2 volume) x')
      Set.univ (volume : Measure V) :=
    (hP_loc.sub hT_loc).locallyIntegrableOn Set.univ
  have hzero := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc
    fun η hη_cd hη_cs _ ↦ ?_
  · exact hzero.mono fun x' hx' ↦ sub_eq_zero.mp (hx' (mem_univ x'))
  let ηS : 𝓢(V, ℂ) :=
    (hη_cs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hη_cd)
  have hηS_apply : ∀ x' : V, ηS x' = (η x' : ℂ) := fun _ ↦ rfl
  have hη_smul : ∀ x' : V, η x' • (fourierMultPointwise m ψ x' -
      Lp.fourierMultiplierCLM ℂ m' (ψ.toLp 2 volume) x') =
      ⟪ηS x', fourierMultPointwise m ψ x'⟫_ℂ -
        ⟪ηS x', Lp.fourierMultiplierCLM ℂ m' (ψ.toLp 2 volume) x'⟫_ℂ := fun x' ↦ by
    rw [Complex.real_smul, RCLike.inner_apply, RCLike.inner_apply, hηS_apply, Complex.conj_ofReal]
    ring
  simp_rw [hη_smul]
  have hint1 : Integrable
      (fun x' : V ↦ ⟪ηS x', fourierMultPointwise m ψ x'⟫_ℂ) volume := by
    have hbd_P : ∀ x' : V,
        ‖fourierMultPointwise m ψ x'‖ ≤ B * ∫ ξ', ‖𝓕 ψ ξ'‖ := fun x' ↦ by
      have hae : ∀ᵐ ξ' : V,
          ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * m ξ' *
            𝓕 ψ ξ'‖ ≤ B * ‖𝓕 ψ ξ'‖ := by
        filter_upwards [Measure.ae_ne (volume : Measure V) 0] with ξ' hξ'
        rw [norm_mul, norm_mul, norm_exp_two_pi_I_inner, one_mul]
        exact mul_le_mul_of_nonneg_right (hm_bd ξ' hξ') (norm_nonneg _)
      have h1 : Continuous (fun ξ' : V ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ))) := by fun_prop
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono_ae ((hFψ_int.norm.const_mul B).mono'
        (((h1.aestronglyMeasurable.mul hm_aesm).mul
          (𝓕 ψ).continuous.aestronglyMeasurable).norm)
        (hae.mono fun _ h ↦ by rwa [norm_norm])) (hFψ_int.norm.const_mul B) hae
    refine (ηS.integrable.norm.mul_const (B * ∫ ξ', ‖𝓕 ψ ξ'‖)).mono'
      (ηS.continuous.aestronglyMeasurable.inner hP_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x' ↦ ?_)
    rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
    exact mul_le_mul_of_nonneg_left (hbd_P x') (norm_nonneg _)
  have hint2 : Integrable (fun x' : V ↦
      ⟪ηS x', Lp.fourierMultiplierCLM ℂ m' (ψ.toLp 2 volume) x'⟫_ℂ) volume := by
    refine Integrable.mono'
      ((ηS.memLp 2 volume).norm.integrable_mul
        (Lp.memLp (Lp.fourierMultiplierCLM ℂ m' (ψ.toLp 2 volume))).norm)
      (ηS.continuous.aestronglyMeasurable.inner (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x' ↦ ?_)
    rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]; exact le_rfl
  rw [integral_sub hint1 hint2, sub_eq_zero]
  have hprod_int : Integrable (fun p : V × V ↦
      star (ηS p.1) * (Complex.exp (2 * Real.pi * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)) *
        m p.2 * 𝓕 ψ p.2)) (volume.prod volume) := by
    refine (ηS.integrable.norm.mul_prod (hFψ_int.norm.const_mul B)).mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun p : V × V ↦
          star (ηS p.1)).aestronglyMeasurable).mul
        ((((by fun_prop : Continuous fun p : V × V ↦
            Complex.exp (2 * Real.pi * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))).aestronglyMeasurable).mul
          hm_aesm.comp_snd).mul
          (by fun_prop : Continuous fun p : V × V ↦ 𝓕 ψ p.2).aestronglyMeasurable)
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (Measure.ae_ne (volume : Measure V) 0)] with p hp
      rw [norm_mul, norm_star, norm_mul, norm_mul, norm_exp_two_pi_I_inner, one_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm_bd p.2 hp) (norm_nonneg _))
        (norm_nonneg _)
  have hLHS : ∫ x' : V, ⟪ηS x', fourierMultPointwise m ψ x'⟫_ℂ =
      ∫ ξ' : V, m ξ' * ⟪𝓕 ηS ξ', 𝓕 ψ ξ'⟫_ℂ := by
    calc ∫ x' : V, ⟪ηS x', fourierMultPointwise m ψ x'⟫_ℂ
        = ∫ x' : V, ∫ ξ' : V, star (ηS x') *
            (Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
              m ξ' * 𝓕 ψ ξ') := by
          refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
          dsimp only
          rw [RCLike.inner_apply, fourierMultPointwise, mul_comm, ← integral_const_mul]; rfl
      _ = ∫ ξ' : V, ∫ x' : V, star (ηS x') *
            (Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
              m ξ' * 𝓕 ψ ξ') := integral_integral_swap hprod_int
      _ = ∫ ξ' : V, m ξ' * ⟪𝓕 ηS ξ', 𝓕 ψ ξ'⟫_ℂ := by
          refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
          dsimp only
          rw [show (fun x' : V ↦ star (ηS x') *
                (Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * m ξ' * 𝓕 ψ ξ')) =
              fun x' ↦ (m ξ' * 𝓕 ψ ξ') * (star (ηS x') *
                Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ))) from funext fun _ ↦ by
                ring,
            integral_const_mul, RCLike.inner_apply]
          have hFconj : ∫ x' : V,
              star (ηS x') * Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) =
              star (𝓕 ηS ξ') := by
            rw [SchwartzMap.fourier_coe, Real.fourier_eq']
            change _ = Complex.conjCLE (∫ x' : V,
              Complex.exp (↑(-2 * Real.pi * ⟪x', ξ'⟫_ℝ) * Complex.I) • ηS x')
            rw [← Complex.conjCLE.integral_comp_comm]
            refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
            simp only [Complex.conjCLE_apply, smul_eq_mul, map_mul, ← Complex.exp_conj,
              Complex.conj_ofReal, Complex.conj_I, Complex.star_def, Complex.ofReal_mul,
              Complex.ofReal_neg, Complex.ofReal_ofNat, map_neg, map_ofNat]
            ring_nf
          rw [hFconj]; simp only [Complex.star_def]; ring
  rw [hLHS, show ∫ x' : V,
      ⟪ηS x', Lp.fourierMultiplierCLM ℂ m' (ψ.toLp 2 volume) x'⟫_ℂ =
      ⟪ηS.toLp 2 volume, Lp.fourierMultiplierCLM ℂ m' (ψ.toLp 2 volume)⟫_ℂ by
    rw [L2.inner_def]
    exact integral_congr_ae ((ηS.coeFn_toLp 2 volume).mono fun _ h ↦ by dsimp only; rw [h]),
    Lp.inner_fourierMultiplierCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [hm', (𝓕 ηS).coeFn_toLp 2 volume,
    (𝓕 ψ).coeFn_toLp 2 volume] with ξ' h1 h2 h3
  rw [h1, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, h2, h3]

private lemma lpNorm_inter_le {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {q r θ : ℝ} (hq : 1 < q) (hr : 1 < r)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hinv : q⁻¹ = θ * (2 : ℝ)⁻¹ + (1 - θ) * r⁻¹)
    {f : V → ℂ} (hf2 : MemLp f 2 μ) (hfr : MemLp f (ENNReal.ofReal r) μ) :
    lpNorm f (ENNReal.ofReal q) μ ≤
      lpNorm f 2 μ ^ θ * lpNorm f (ENNReal.ofReal r) μ ^ (1 - θ) := by
  have hqpos : 0 < q := by linarith
  have hrpos : 0 < r := by linarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let a : ℝ := 2 / (q * θ)
  let b : ℝ := r / (q * (1 - θ))
  have ha : 1 < a := by
    dsimp only [a]; rw [one_lt_div (by positivity)]
    have h1 : θ * (2 : ℝ)⁻¹ < q⁻¹ := by nlinarith [inv_pos.mpr hrpos]
    have h2 : q * (θ * (2 : ℝ)⁻¹) < q * q⁻¹ := mul_lt_mul_of_pos_left h1 hqpos
    rw [mul_inv_cancel₀ hqpos.ne'] at h2; linarith
  have hconj : a.HolderConjugate b := by
    rw [Real.holderConjugate_iff]
    refine ⟨ha, ?_⟩
    dsimp only [a, b]
    have h2 : q * θ / 2 + q * (1 - θ) / r =
        q * (θ * (2 : ℝ)⁻¹ + (1 - θ) * r⁻¹) := by ring
    calc (2 / (q * θ))⁻¹ + (r / (q * (1 - θ)))⁻¹
        = q * θ / 2 + q * (1 - θ) / r := by rw [inv_div, inv_div]
      _ = q * q⁻¹ := by rw [h2, ← hinv]
      _ = 1 := mul_inv_cancel₀ hqpos.ne'
  have hlint : ∫⁻ x : V, ‖f x‖ₑ ^ q ∂μ ≤
      (∫⁻ x : V, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (q * θ / 2) *
        (∫⁻ x : V, ‖f x‖ₑ ^ r ∂μ) ^ (q * (1 - θ) / r) := by
    have hpow : (fun x : V ↦ ‖f x‖ₑ ^ q) =
        fun x ↦ ‖f x‖ₑ ^ (q * θ) * ‖f x‖ₑ ^ (q * (1 - θ)) := by
      ext x
      rw [← ENNReal.rpow_add_of_nonneg (q * θ) (q * (1 - θ)) (by positivity) (by positivity)]
      congr 1; ring
    rw [hpow]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
      (hf2.aestronglyMeasurable.eNorm.pow_const _)
      (hf2.aestronglyMeasurable.eNorm.pow_const _)).trans_eq ?_
    congr 1
    · rw [one_div, inv_div]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.rpow_mul]; congr 1; dsimp only [a]; field_simp [hqpos.ne', hθ0.ne']
    · rw [one_div, inv_div]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.rpow_mul]; congr 1; dsimp only [b]; field_simp [hqpos.ne', h1θ.ne']
  have heLp : eLpNorm f (ENNReal.ofReal q) μ ≤
      (eLpNorm f 2 μ) ^ θ * (eLpNorm f (ENNReal.ofReal r) μ) ^ (1 - θ) := by
    have hq_ne : ENNReal.ofReal q ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    have hr_ne : ENNReal.ofReal r ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    have hmeas := hf2.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.ofReal_ne_top hmeas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne ENNReal.ofReal_ne_top hmeas,
      ENNReal.toReal_ofReal hqpos.le, ENNReal.toReal_ofReal hrpos.le,
      show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num]
    calc (∫⁻ x : V, ‖f x‖ₑ ^ q ∂μ) ^ (1 / q)
        ≤ ((∫⁻ x : V, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (q * θ / 2) *
            (∫⁻ x : V, ‖f x‖ₑ ^ r ∂μ) ^ (q * (1 - θ) / r)) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2 <;> field_simp [hqpos.ne', hrpos.ne']
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ0.le hf2.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg h1θ.le hfr.eLpNorm_ne_top)) heLp

/-- Strong-operator continuity of a jointly continuous Hardy–Mihlin multiplier family on any
fixed Schwartz function $\psi \in \mathcal{S}(V, \mathbb{C})$. -/
private lemma continuousOn_mihlin_family_schwartz {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] {N : ℕ} (hN : Module.finrank ℝ V < 2 * N)
    {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m : ℝ → ℝ → V → ℂ} {A : ℝ≥0}
    (hm_sm : ∀ x > 0, ∀ y > 0, ContDiffOn ℝ ∞ (m x y) {0}ᶜ)
    (hm_bd : ∀ x > 0, ∀ y > 0, ∀ k ≤ N, ∀ ξ' : V, ξ' ≠ 0 →
      ‖iteratedFDeriv ℝ k (m x y) ξ'‖ ≤ (A / (x + y)) / ‖ξ'‖ ^ k)
    (hm_cont : ContinuousOn (fun p : (ℝ × ℝ) × V ↦ m p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ ({0}ᶜ : Set V)))
    (K : ℝ → ℝ → Lp ℂ (ENNReal.ofReal q) (volume : Measure V) →L[ℂ]
      Lp ℂ (ENNReal.ofReal q) (volume : Measure V))
    (hK_sch : ∀ x > 0, ∀ y > 0, ∀ (m' : Lp ℂ ∞ (volume : Measure V)),
      m' =ᵐ[volume] m x y → ∀ ψ : 𝓢(V, ℂ),
        K x y (ψ.toLp (ENNReal.ofReal q) volume) =ᵐ[volume]
          Lp.fourierMultiplierCLM ℂ m' (ψ.toLp 2 volume))
    (ψ : 𝓢(V, ℂ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 (ψ.toLp (ENNReal.ofReal q) volume))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  intro p₀ hp₀
  have hx₀ : 0 < p₀.1 := hp₀.1
  have hy₀ : 0 < p₀.2 := hp₀.2
  have hU_open : IsOpen (Ioi (p₀.1 / 2) ×ˢ Ioi (p₀.2 / 2)) := isOpen_Ioi.prod isOpen_Ioi
  have hp₀_U : p₀ ∈ Ioi (p₀.1 / 2) ×ˢ Ioi (p₀.2 / 2) :=
    ⟨half_lt_self hx₀, half_lt_self hy₀⟩
  have hU_sub : Ioi (p₀.1 / 2) ×ˢ Ioi (p₀.2 / 2) ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    fun p hp ↦ ⟨lt_trans (half_pos hx₀) hp.1, lt_trans (half_pos hy₀) hp.2⟩
  let mInf : ℝ → ℝ → Lp ℂ ∞ (volume : Measure V) := fun x y ↦
    if h : 0 < x ∧ 0 < y then
      (memLp_top_of_contDiffOn_compl_zero (hm_sm x h.1 y h.2)
        (A := (A : ℝ) / (x + y)) fun ξ' hξ' ↦ by
          simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
            hm_bd x h.1 y h.2 0 (Nat.zero_le N) ξ' hξ').toLp (m x y)
    else 0
  have hmInf_ae : ∀ {x y : ℝ}, 0 < x → 0 < y →
      mInf x y =ᵐ[volume] m x y := fun hx hy ↦ by
    simp only [mInf, hx, hy, and_self, ↓reduceDIte]
    exact MemLp.coeFn_toLp _
  have hmInf_norm : ∀ p ∈ Ioi (p₀.1 / 2) ×ˢ Ioi (p₀.2 / 2),
      ‖mInf p.1 p.2‖ ≤ (A : ℝ) / (p₀.1 / 2 + p₀.2 / 2) := fun p hp ↦ by
    have hp' := hU_sub hp
    have hp1 : p₀.1 / 2 < p.1 := hp.1
    have hp2 : p₀.2 / 2 < p.2 := hp.2
    rw [Lp.norm_def, eLpNorm_congr_ae (hmInf_ae hp'.1 hp'.2),
      eLpNorm_exponent_top (memLp_top_of_contDiffOn_compl_zero (hm_sm p.1 hp'.1 p.2 hp'.2)
        (A := (A : ℝ) / (p.1 + p.2)) fun ξ' hξ' ↦ by
          simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
            hm_bd p.1 hp'.1 p.2 hp'.2 0 (Nat.zero_le N) ξ' hξ').aestronglyMeasurable]
    have hle : eLpNormEssSup (m p.1 p.2) volume ≤
        ENNReal.ofReal ((A : ℝ) / (p₀.1 / 2 + p₀.2 / 2)) := by
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [Measure.ae_ne (volume : Measure V) 0] with ξ' hξ'
      have h0 : ‖m p.1 p.2 ξ'‖ ≤ (A : ℝ) / (p.1 + p.2) := by
        simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
          hm_bd p.1 hp'.1 p.2 hp'.2 0 (Nat.zero_le N) ξ' hξ'
      have h1 : (A : ℝ) / (p.1 + p.2) ≤ (A : ℝ) / (p₀.1 / 2 + p₀.2 / 2) :=
        div_le_div_of_nonneg_left A.coe_nonneg (by linarith [hx₀, hy₀]) (by linarith)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h0.trans h1)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hp₀),
    tendsto_iff_seq_tendsto]
  intro s hs
  have hsU : ∀ᶠ n in atTop, s n ∈ Ioi (p₀.1 / 2) ×ˢ Ioi (p₀.2 / 2) :=
    hs.eventually (hU_open.mem_nhds hp₀_U)
  have hL2 : Tendsto (fun n : ℕ ↦
      Lp.fourierMultiplierCLM ℂ (mInf (s n).1 (s n).2) (ψ.toLp 2 volume)) atTop
      (𝓝 (Lp.fourierMultiplierCLM ℂ (mInf p₀.1 p₀.2) (ψ.toLp 2 volume))) := by
    refine Lp.tendsto_fourierMultiplierCLM_apply (C := (A : ℝ) / (p₀.1 / 2 + p₀.2 / 2))
      (hsU.mono fun n hn ↦ hmInf_norm (s n) hn) ?_ (ψ.toLp 2 volume)
    have hall : ∀ᵐ ξ' : V, ∀ n : ℕ,
        s n ∈ Ioi (p₀.1 / 2) ×ˢ Ioi (p₀.2 / 2) →
        mInf (s n).1 (s n).2 ξ' = m (s n).1 (s n).2 ξ' := by
      refine ae_all_iff.mpr fun n ↦ ?_
      by_cases hn : s n ∈ Ioi (p₀.1 / 2) ×ˢ Ioi (p₀.2 / 2)
      · have hn' := hU_sub hn
        exact (hmInf_ae hn'.1 hn'.2).mono fun ξ' hξ' _ ↦ hξ'
      · exact Eventually.of_forall fun _ h ↦ (hn h).elim
    filter_upwards [Measure.ae_ne (volume : Measure V) 0, hmInf_ae hx₀ hy₀, hall]
      with ξ' hξ' h0 hn_ae
    rw [h0]
    have hmem : ((p₀, ξ') : (ℝ × ℝ) × V) ∈
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ ({0}ᶜ : Set V) :=
      ⟨hp₀, hξ'⟩
    have hc := (hm_cont.continuousAt
      (((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_compl_singleton).mem_nhds hmem)).tendsto
    have hpt : Tendsto (fun n : ℕ ↦ m (s n).1 (s n).2 ξ') atTop (𝓝 (m p₀.1 p₀.2 ξ')) :=
      hc.comp (hs.prodMk_nhds tendsto_const_nhds)
    exact hpt.congr' (hsU.mono fun n hn ↦ (hn_ae n hn).symm)
  have hL2_norm : Tendsto (fun n : ℕ ↦
      ‖Lp.fourierMultiplierCLM ℂ (mInf (s n).1 (s n).2) (ψ.toLp 2 volume) -
        Lp.fourierMultiplierCLM ℂ (mInf p₀.1 p₀.2) (ψ.toLp 2 volume)‖) atTop (𝓝 0) := by
    have hsub := hL2.sub (tendsto_const_nhds (x :=
      Lp.fourierMultiplierCLM ℂ (mInf p₀.1 p₀.2) (ψ.toLp 2 volume)))
    simpa [sub_self] using hsub.norm
  have hL2_to_q : ∀ r θ : ℝ, 1 < r → 0 < θ → θ < 1 →
      q⁻¹ = θ * (2 : ℝ)⁻¹ + (1 - θ) * r⁻¹ →
      Tendsto (fun n : ℕ ↦ K (s n).1 (s n).2 (ψ.toLp (ENNReal.ofReal q) volume)) atTop
        (𝓝 (K p₀.1 p₀.2 (ψ.toLp (ENNReal.ofReal q) volume))) :=
      fun r θ hr hθ0 hθ1 hinv ↦ by
    have hpr : (1 : ℝ≥0∞) < ENNReal.ofReal r := ofReal_gt_one hr
    have : Fact (1 ≤ ENNReal.ofReal r) := ⟨hpr.le⟩
    obtain ⟨Cr, hCr⟩ := exists_mihlinMultiplierCLM_norm_le (V := V) (F := ℂ)
      hN hpr ENNReal.ofReal_ne_top
    let B : ℝ := 2 * (Cr : ℝ) * ((A : ℝ) / (p₀.1 / 2 + p₀.2 / 2)) *
      ‖ψ.toLp (ENNReal.ofReal r) volume‖
    have hB0 : 0 ≤ B := by dsimp only [B]; positivity
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hsU.mono fun n hn ↦ ?_)
      (by simpa [Real.zero_rpow hθ0.ne'] using
        (hL2_norm.rpow_const (Or.inr hθ0.le)).mul_const (B ^ (1 - θ)))
    have hn' := hU_sub hn
    have hn1 : p₀.1 / 2 < (s n).1 := hn.1
    have hn2 : p₀.2 / 2 < (s n).2 := hn.2
    let A_sn : ℝ≥0 := ⟨(A : ℝ) / ((s n).1 + (s n).2),
      div_nonneg A.coe_nonneg (add_pos hn'.1 hn'.2).le⟩
    let A_p0 : ℝ≥0 := ⟨(A : ℝ) / (p₀.1 + p₀.2),
      div_nonneg A.coe_nonneg (add_pos hx₀ hy₀).le⟩
    obtain ⟨Tr_n, ⟨hTr_n_norm, _, hTr_n_sch⟩, _⟩ := hCr (hm_sm (s n).1 hn'.1 (s n).2 hn'.2)
      (A := A_sn) (fun k hk ξ' hξ' ↦ hm_bd (s n).1 hn'.1 (s n).2 hn'.2 k hk ξ' hξ')
      (mInf (s n).1 (s n).2) (hmInf_ae hn'.1 hn'.2)
    obtain ⟨Tr_0, ⟨hTr_0_norm, _, hTr_0_sch⟩, _⟩ := hCr (hm_sm p₀.1 hx₀ p₀.2 hy₀)
      (A := A_p0) (fun k hk ξ' hξ' ↦ hm_bd p₀.1 hx₀ p₀.2 hy₀ k hk ξ' hξ')
      (mInf p₀.1 p₀.2) (hmInf_ae hx₀ hy₀)
    let f : V → ℂ := fun x' ↦
      K (s n).1 (s n).2 (ψ.toLp (ENNReal.ofReal q) volume) x' -
        K p₀.1 p₀.2 (ψ.toLp (ENNReal.ofReal q) volume) x'
    have hf_ae2 : f =ᵐ[volume]
        ⇑(Lp.fourierMultiplierCLM ℂ (mInf (s n).1 (s n).2) (ψ.toLp 2 volume) -
          Lp.fourierMultiplierCLM ℂ (mInf p₀.1 p₀.2) (ψ.toLp 2 volume)) := by
      filter_upwards [hK_sch (s n).1 hn'.1 (s n).2 hn'.2 _ (hmInf_ae hn'.1 hn'.2) ψ,
        hK_sch p₀.1 hx₀ p₀.2 hy₀ _ (hmInf_ae hx₀ hy₀) ψ,
        Lp.coeFn_sub (Lp.fourierMultiplierCLM ℂ (mInf (s n).1 (s n).2) (ψ.toLp 2 volume))
          (Lp.fourierMultiplierCLM ℂ (mInf p₀.1 p₀.2) (ψ.toLp 2 volume))] with x' h1 h2 h3
      dsimp only [f]; rw [h3, Pi.sub_apply, h1, h2]
    have hf_aer : f =ᵐ[volume] ⇑(Tr_n (ψ.toLp (ENNReal.ofReal r) volume) -
        Tr_0 (ψ.toLp (ENNReal.ofReal r) volume)) := by
      filter_upwards [hf_ae2, hTr_n_sch ψ, hTr_0_sch ψ,
        Lp.coeFn_sub (Lp.fourierMultiplierCLM ℂ (mInf (s n).1 (s n).2) (ψ.toLp 2 volume))
          (Lp.fourierMultiplierCLM ℂ (mInf p₀.1 p₀.2) (ψ.toLp 2 volume)),
        Lp.coeFn_sub (Tr_n (ψ.toLp (ENNReal.ofReal r) volume))
          (Tr_0 (ψ.toLp (ENNReal.ofReal r) volume))] with x' h1 h2 h3 h4 h5
      rw [h1, h4, h5, Pi.sub_apply, Pi.sub_apply, h2, h3]
    have hf_q : ‖K (s n).1 (s n).2 (ψ.toLp (ENNReal.ofReal q) volume) -
        K p₀.1 p₀.2 (ψ.toLp (ENNReal.ofReal q) volume)‖ =
        lpNorm f (ENNReal.ofReal q) volume := by
      rw [Lp.norm_def, ← toReal_eLpNorm]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub _ _))
    have hf2_norm : lpNorm f 2 volume =
        ‖Lp.fourierMultiplierCLM ℂ (mInf (s n).1 (s n).2) (ψ.toLp 2 volume) -
          Lp.fourierMultiplierCLM ℂ (mInf p₀.1 p₀.2) (ψ.toLp 2 volume)‖ := by
      rw [← toReal_eLpNorm, eLpNorm_congr_ae hf_ae2, ← Lp.norm_def]
    have hfr_norm : lpNorm f (ENNReal.ofReal r) volume ≤ B := by
      rw [← toReal_eLpNorm, eLpNorm_congr_ae hf_aer, ← Lp.norm_def]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖Tr_n (ψ.toLp (ENNReal.ofReal r) volume)‖ ≤
          (Cr : ℝ) * ((A : ℝ) / (p₀.1 / 2 + p₀.2 / 2)) *
            ‖ψ.toLp (ENNReal.ofReal r) volume‖ := by
        calc ‖Tr_n (ψ.toLp (ENNReal.ofReal r) volume)‖
            ≤ ‖Tr_n‖ * ‖ψ.toLp (ENNReal.ofReal r) volume‖ := le_opNorm _ _
          _ ≤ ((Cr : ℝ) * ((A : ℝ) / ((s n).1 + (s n).2))) *
                ‖ψ.toLp (ENNReal.ofReal r) volume‖ :=
              mul_le_mul_of_nonneg_right hTr_n_norm (norm_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left A.coe_nonneg (by linarith [hx₀, hy₀])
                (by linarith)) Cr.coe_nonneg) (norm_nonneg _)
      have h2 : ‖Tr_0 (ψ.toLp (ENNReal.ofReal r) volume)‖ ≤
          (Cr : ℝ) * ((A : ℝ) / (p₀.1 / 2 + p₀.2 / 2)) *
            ‖ψ.toLp (ENNReal.ofReal r) volume‖ := by
        calc ‖Tr_0 (ψ.toLp (ENNReal.ofReal r) volume)‖
            ≤ ‖Tr_0‖ * ‖ψ.toLp (ENNReal.ofReal r) volume‖ := le_opNorm _ _
          _ ≤ ((Cr : ℝ) * ((A : ℝ) / (p₀.1 + p₀.2))) *
                ‖ψ.toLp (ENNReal.ofReal r) volume‖ :=
              mul_le_mul_of_nonneg_right hTr_0_norm (norm_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left A.coe_nonneg (by linarith [hx₀, hy₀])
                (by linarith [hx₀, hy₀])) Cr.coe_nonneg) (norm_nonneg _)
      dsimp only [B]; linarith
    rw [hf_q]
    calc lpNorm f (ENNReal.ofReal q) volume
        ≤ lpNorm f 2 volume ^ θ * lpNorm f (ENNReal.ofReal r) volume ^ (1 - θ) :=
          lpNorm_inter_le hq hr hθ0 hθ1 hinv ((Lp.memLp _).ae_eq hf_ae2.symm)
            ((Lp.memLp _).ae_eq hf_aer.symm)
      _ ≤ ‖Lp.fourierMultiplierCLM ℂ (mInf (s n).1 (s n).2) (ψ.toLp 2 volume) -
            Lp.fourierMultiplierCLM ℂ (mInf p₀.1 p₀.2) (ψ.toLp 2 volume)‖ ^ θ *
            B ^ (1 - θ) := by
          rw [hf2_norm]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ENNReal.toReal_nonneg hfr_norm (by linarith))
            (Real.rpow_nonneg (norm_nonneg _) _)
  rcases lt_trichotomy q 2 with hq2 | hq2 | hq2
  · let r : ℝ := (1 + q) / 2
    have hden : 0 < r⁻¹ - (2 : ℝ)⁻¹ :=
      sub_pos.mpr (inv_strictAnti₀ (by dsimp only [r]; linarith) (by dsimp only [r]; linarith))
    refine hL2_to_q r ((r⁻¹ - q⁻¹) / (r⁻¹ - (2 : ℝ)⁻¹)) (by dsimp only [r]; linarith)
      (div_pos (sub_pos.mpr (inv_strictAnti₀ (by dsimp only [r]; linarith)
        (by dsimp only [r]; linarith))) hden)
      ((div_lt_one hden).mpr (sub_lt_sub_left (inv_strictAnti₀ (by linarith) hq2) _)) ?_
    have hr0 : r ≠ 0 := by dsimp only [r]; linarith
    have h2r : 2 - r ≠ 0 := by dsimp only [r]; linarith
    field_simp [hden.ne', hr0, (by linarith : q ≠ 0), h2r]; ring
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hL2_norm.congr' (hsU.mono fun n hn ↦ ?_)
    have hn' := hU_sub hn
    dsimp only
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal ((eLpNorm_congr_ae ?_).trans
      (congrArg (fun r ↦ eLpNorm _ r volume) (by rw [hq2, ENNReal.ofReal_ofNat])))
    filter_upwards [Lp.coeFn_sub
        (Lp.fourierMultiplierCLM ℂ (mInf (s n).1 (s n).2) (ψ.toLp 2 volume))
        (Lp.fourierMultiplierCLM ℂ (mInf p₀.1 p₀.2) (ψ.toLp 2 volume)),
      Lp.coeFn_sub (K (s n).1 (s n).2 (ψ.toLp (ENNReal.ofReal q) volume))
        (K p₀.1 p₀.2 (ψ.toLp (ENNReal.ofReal q) volume)),
      hK_sch (s n).1 hn'.1 (s n).2 hn'.2 _ (hmInf_ae hn'.1 hn'.2) ψ,
      hK_sch p₀.1 hx₀ p₀.2 hy₀ _ (hmInf_ae hx₀ hy₀) ψ] with x' h1 h2 h3 h4
    dsimp only [Function.comp_apply]
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]
  · let r : ℝ := q + 1
    have hden : 0 < (2 : ℝ)⁻¹ - r⁻¹ :=
      sub_pos.mpr (inv_strictAnti₀ (by norm_num) (by dsimp only [r]; linarith))
    refine hL2_to_q r ((q⁻¹ - r⁻¹) / ((2 : ℝ)⁻¹ - r⁻¹)) (by dsimp only [r]; linarith)
      (div_pos (sub_pos.mpr (inv_strictAnti₀ (by linarith) (by dsimp only [r]; linarith))) hden)
      ((div_lt_one hden).mpr (sub_lt_sub_right (inv_strictAnti₀ (by norm_num) hq2) _)) ?_
    have hr0 : r ≠ 0 := by dsimp only [r]; linarith
    have hr2 : r - 2 ≠ 0 := by dsimp only [r]; linarith
    field_simp [hden.ne', hr0, (by linarith : q ≠ 0), hr2]; ring

private lemma norm_fourierMultPointwise_le_of_decay {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] {N : ℕ} (hN : Module.finrank ℝ V < 2 * N)
    {m : ℝ → ℝ → V → ℂ} {A : ℝ≥0}
    (hm_sm : ∀ x > 0, ∀ y > 0, ContDiffOn ℝ ∞ (m x y) {0}ᶜ)
    (hm_bd : ∀ x > 0, ∀ y > 0, ∀ k ≤ N, ∀ ξ' : V, ξ' ≠ 0 →
      ‖iteratedFDeriv ℝ k (m x y) ξ'‖ ≤ (A / (x + y)) / ‖ξ'‖ ^ k)
    {φ : 𝓓(halfProdOpen V, ℂ)} {δ Cφ : ℝ} (hδ : 0 < δ)
    (hdecay : ∀ (y : ℝ) (ξ' : V),
      ‖𝓕 (sliceTest φ y) ξ'‖ ≤ Cφ / (1 + ‖ξ'‖ ^ 2) ^ N)
    {x y : ℝ} (hx : 0 < x) (hyδ : δ ≤ y) (x' : V) :
    ‖fourierMultPointwise (m x y) (sliceTest φ y) x'‖ ≤
      ∫ ξ' : V, ((A : ℝ) / δ) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ N) := by
  have hy0 : 0 < y := lt_of_lt_of_le hδ hyδ
  have hdom : Integrable (fun ξ' : V ↦ ((A : ℝ) / δ) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ N))
      volume :=
    ((integrable_inv_one_add_norm_sq_pow hN).const_mul (((A : ℝ) / δ) * Cφ)).congr
      (Eventually.of_forall fun ξ' ↦ by ring)
  have h2 : AEStronglyMeasurable (m x y) volume := by
    rw [← Measure.restrict_eq_self_of_ae_mem (s := ({0}ᶜ : Set V))
      (Measure.ae_ne (volume : Measure V) 0)]
    exact (hm_sm x hx y hy0).continuousOn.aestronglyMeasurable
      isOpen_compl_singleton.measurableSet
  have h1 : Continuous (fun ξ' : V ↦
      Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ))) := by fun_prop
  have hae_bd : ∀ᵐ ξ' : V,
      ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * m x y ξ' *
        𝓕 (sliceTest φ y) ξ'‖ ≤ ((A : ℝ) / δ) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ N) := by
    filter_upwards [Measure.ae_ne (volume : Measure V) 0] with ξ' hξ'
    rw [norm_mul, norm_mul, norm_exp_two_pi_I_inner, one_mul]
    have h0 : ‖m x y ξ'‖ ≤ (A : ℝ) / (x + y) := by
      simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
        hm_bd x hx y hy0 0 (Nat.zero_le N) ξ' hξ'
    have hm0 : ‖m x y ξ'‖ ≤ (A : ℝ) / δ :=
      h0.trans (div_le_div_of_nonneg_left A.coe_nonneg hδ (by linarith))
    exact mul_le_mul hm0 (hdecay y ξ') (norm_nonneg _) (by positivity)
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hdom hae_bd)
  refine hdom.mono' (((h1.aestronglyMeasurable.mul h2).mul
    (𝓕 (sliceTest φ y)).continuous.aestronglyMeasurable).norm) ?_
  filter_upwards [hae_bd] with ξ' hξ'
  rwa [norm_norm]

private lemma fourierMultPointwise_continuousOn {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] {N : ℕ} (hN : Module.finrank ℝ V < 2 * N)
    {m : ℝ → ℝ → V → ℂ} {A : ℝ≥0}
    (hm_sm : ∀ x > 0, ∀ y > 0, ContDiffOn ℝ ∞ (m x y) {0}ᶜ)
    (hm_bd : ∀ x > 0, ∀ y > 0, ∀ k ≤ N, ∀ ξ' : V, ξ' ≠ 0 →
      ‖iteratedFDeriv ℝ k (m x y) ξ'‖ ≤ (A / (x + y)) / ‖ξ'‖ ^ k)
    (hm_cont : ContinuousOn (fun p : (ℝ × ℝ) × V ↦ m p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ ({0}ᶜ : Set V)))
    {φ : 𝓓(halfProdOpen V, ℂ)} {δ R Cφ : ℝ} (hδ : 0 < δ)
    (hdecay : ∀ (y : ℝ) (ξ' : V),
      ‖𝓕 (sliceTest φ y) ξ'‖ ≤ Cφ / (1 + ‖ξ'‖ ^ 2) ^ N) :
    ContinuousOn (fun p : (ℝ × V) × ℝ ↦
        fourierMultPointwise (m p.1.1 p.2) (sliceTest φ p.2) p.1.2)
      ((Ioi (0 : ℝ) ×ˢ Set.univ) ×ˢ Icc δ R) := by
  have hdom_int : Integrable (fun ξ' : V ↦
      ((A : ℝ) / δ) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ N)) volume :=
    ((integrable_inv_one_add_norm_sq_pow hN).const_mul (((A : ℝ) / δ) * Cφ)).congr
      (Eventually.of_forall fun ξ' ↦ by ring)
  intro p₀ hp₀
  have hx₀ : 0 < p₀.1.1 := hp₀.1.1
  have hy₀ : 0 < p₀.2 := lt_of_lt_of_le hδ hp₀.2.1
  refine continuousWithinAt_of_dominated
    (bound := fun ξ' : V ↦ ((A : ℝ) / δ) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ N))
    ?_ ?_ hdom_int ?_
  · refine eventually_nhdsWithin_of_forall fun p hp ↦ ?_
    have h1 : Continuous (fun ξ' : V ↦
        Complex.exp (2 * Real.pi * Complex.I * (⟪p.1.2, ξ'⟫_ℝ : ℂ))) := by fun_prop
    have h2 : AEStronglyMeasurable (m p.1.1 p.2) volume := by
      rw [← Measure.restrict_eq_self_of_ae_mem (s := ({0}ᶜ : Set V))
        (Measure.ae_ne (volume : Measure V) 0)]
      exact (hm_sm p.1.1 hp.1.1 p.2 (lt_of_lt_of_le hδ hp.2.1)).continuousOn.aestronglyMeasurable
        isOpen_compl_singleton.measurableSet
    exact (h1.aestronglyMeasurable.mul h2).mul
      (𝓕 (sliceTest φ p.2)).continuous.aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun p hp ↦ ?_
    filter_upwards [Measure.ae_ne (volume : Measure V) 0] with ξ' hξ'
    rw [norm_mul, norm_mul, norm_exp_two_pi_I_inner, one_mul]
    have h0 : ‖m p.1.1 p.2 ξ'‖ ≤ (A : ℝ) / (p.1.1 + p.2) := by
      simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
        hm_bd p.1.1 hp.1.1 p.2 (lt_of_lt_of_le hδ hp.2.1) 0 (Nat.zero_le N) ξ' hξ'
    have hm0 : ‖m p.1.1 p.2 ξ'‖ ≤ (A : ℝ) / δ := by
      have hx : 0 < p.1.1 := hp.1.1
      exact h0.trans (div_le_div_of_nonneg_left A.coe_nonneg hδ (by linarith [hx, hp.2.1]))
    exact mul_le_mul hm0 (hdecay p.2 ξ') (norm_nonneg _) (by positivity)
  · filter_upwards [Measure.ae_ne (volume : Measure V) 0] with ξ' hξ'
    have hc1 : ContinuousWithinAt (fun p : (ℝ × V) × ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (⟪p.1.2, ξ'⟫_ℝ : ℂ)))
        ((Ioi (0 : ℝ) ×ˢ Set.univ) ×ˢ Icc δ R) p₀ := by fun_prop
    have hmem : (((p₀.1.1, p₀.2), ξ') : (ℝ × ℝ) × V) ∈
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ ({0}ᶜ : Set V) :=
      ⟨⟨hx₀, hy₀⟩, hξ'⟩
    have hopen := hm_cont.continuousAt
      (((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_compl_singleton).mem_nhds hmem)
    have hmap : ContinuousAt (fun p : (ℝ × V) × ℝ ↦ ((p.1.1, p.2), ξ')) p₀ := by
      fun_prop
    have hc2 : ContinuousWithinAt (fun p : (ℝ × V) × ℝ ↦ m p.1.1 p.2 ξ')
        ((Ioi (0 : ℝ) ×ˢ Set.univ) ×ˢ Icc δ R) p₀ :=
      (ContinuousAt.comp (f := fun p : (ℝ × V) × ℝ ↦ ((p.1.1, p.2), ξ'))
        hopen hmap).continuousWithinAt
    have hc3 : ContinuousWithinAt
        (fun p : (ℝ × V) × ℝ ↦ 𝓕 (sliceTest φ p.2) ξ')
        ((Ioi (0 : ℝ) ×ˢ Set.univ) ×ˢ Icc δ R) p₀ :=
      ((continuous_fourier_sliceTest φ).comp
        (continuous_snd.prodMk continuous_const)).continuousWithinAt
    exact (hc1.mul hc2).mul hc3

private lemma blTest_continuousOn_and_eq_Icc {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] {N : ℕ} (hN : Module.finrank ℝ V < 2 * N)
    {m : ℝ → ℝ → V → ℂ} {A : ℝ≥0}
    (hm_sm : ∀ x > 0, ∀ y > 0, ContDiffOn ℝ ∞ (m x y) {0}ᶜ)
    (hm_bd : ∀ x > 0, ∀ y > 0, ∀ k ≤ N, ∀ ξ' : V, ξ' ≠ 0 →
      ‖iteratedFDeriv ℝ k (m x y) ξ'‖ ≤ (A / (x + y)) / ‖ξ'‖ ^ k)
    {φ : 𝓓(halfProdOpen V, ℂ)} {δ R Cφ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ y ∉ Icc δ R, sliceTest φ y = 0)
    (hdecay : ∀ (y : ℝ) (ξ' : V),
      ‖𝓕 (sliceTest φ y) ξ'‖ ≤ Cφ / (1 + ‖ξ'‖ ^ 2) ^ N)
    (hinner_cont : ContinuousOn (fun p : (ℝ × V) × ℝ ↦
        fourierMultPointwise (m p.1.1 p.2) (sliceTest φ p.2) p.1.2)
      ((Ioi (0 : ℝ) ×ˢ Set.univ) ×ˢ Icc δ R)) :
    (∀ z : ℝ × V, blTest m φ z =
      ∫ y in Icc δ R, fourierMultPointwise (m z.1 y) (sliceTest φ y) z.2) ∧
    ContinuousOn (blTest m φ) (Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hbl_eq_Icc : ∀ z : ℝ × V, blTest m φ z =
      ∫ y in Icc δ R, fourierMultPointwise (m z.1 y) (sliceTest φ y) z.2 := fun z ↦ by
    rw [blTest, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Icc δ R
    · rw [indicator_of_mem hy, indicator_of_mem (lt_of_lt_of_le hδ hy.1)]; rfl
    · rw [indicator_of_notMem hy]
      by_cases hy0 : y ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hy0, hzero y hy]
        have hf0 : 𝓕 (0 : 𝓢(V, ℂ)) = 0 :=
          map_zero (SchwartzMap.fourierTransformCLM ℝ)
        simp [hf0]
      · rw [indicator_of_notMem hy0]
  refine ⟨hbl_eq_Icc, fun z₀ hz₀ ↦ ?_⟩
  rw [show blTest m φ = fun z ↦ ∫ y in Icc δ R,
      fourierMultPointwise (m z.1 y) (sliceTest φ y) z.2 from funext hbl_eq_Icc]
  let B₀ : ℝ := ∫ ξ' : V, ((A : ℝ) / δ) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ N)
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ B₀) ?_ ?_
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
  · refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
    have hmap : ContinuousOn (fun y : ℝ ↦ (z, y)) (Icc δ R) :=
      continuousOn_const.prodMk continuousOn_id
    exact (hinner_cont.comp hmap fun y hy ↦ ⟨hz, hy⟩).aestronglyMeasurable measurableSet_Icc
  · refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact norm_fourierMultPointwise_le_of_decay hN hm_sm hm_bd hδ hdecay hz.1 hy.1 z.2
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hmap : ContinuousOn (fun z : ℝ × V ↦ (z, y)) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
      continuousOn_id.prodMk continuousOn_const
    exact hinner_cont.comp hmap (fun z hz ↦ ⟨hz, hy⟩) z₀ hz₀

private lemma exists_inner_schwartz_clm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (ηS : 𝓢(V, ℂ)) :
    (∀ v : Lp ℂ (ENNReal.ofReal q) (volume : Measure V),
      Integrable (fun x' : V ↦ ⟪ηS x', v x'⟫_ℂ) volume) ∧
    ∃ Lη : Lp ℂ (ENNReal.ofReal q) (volume : Measure V) →L[ℂ] ℂ,
      ∀ v, Lη v = ∫ x' : V, ⟪ηS x', v x'⟫_ℂ := by
  let q' : ℝ := q / (q - 1)
  have hconj_q : q.HolderConjugate q' := Real.holderConjugate_iff.mpr ⟨hq, by
    dsimp only [q']; have hq0 : q ≠ 0 := by linarith
    have hq1 : q - 1 ≠ 0 := by linarith
    field_simp [hq0, hq1]; ring⟩
  have hconj_enn : (ENNReal.ofReal q').HolderTriple (ENNReal.ofReal q) 1 :=
    hconj_q.symm.ennrealOfReal
  have h_inner_int : ∀ v : Lp ℂ (ENNReal.ofReal q) (volume : Measure V),
      Integrable (fun x' ↦ ⟪ηS x', v x'⟫_ℂ) volume := fun v ↦ by
    refine Integrable.mono'
      ((ηS.memLp (ENNReal.ofReal q') volume).norm.integrable_mul (Lp.memLp v).norm)
      (ηS.continuous.aestronglyMeasurable.inner (Lp.aestronglyMeasurable v))
      (Eventually.of_forall fun x' ↦ ?_)
    rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]; exact le_rfl
  refine ⟨h_inner_int, LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x' : V, ⟪ηS x', v x'⟫_ℂ
      map_add' := fun v₁ v₂ ↦ by
        rw [← integral_add (h_inner_int v₁) (h_inner_int v₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add v₁ v₂] with x' hx'
        rw [hx', Pi.add_apply, inner_add_right]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c v] with x' hx'
        rw [hx', Pi.smul_apply, inner_smul_right] }
    (lpNorm ηS (ENNReal.ofReal q') volume) fun v ↦ ?_, fun _ ↦ rfl⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj_q.symm
    (Eventually.of_forall fun x' ↦ norm_nonneg (ηS x'))
    (Eventually.of_forall fun x' ↦ norm_nonneg (v x'))
    (ηS.memLp (ENNReal.ofReal q') volume).norm (Lp.memLp v).norm
  have heq : (fun x' : V ↦ ‖⟪ηS x', v x'⟫_ℂ‖) = fun x' ↦ ‖ηS x'‖ * ‖v x'‖ :=
    funext fun x' ↦ by rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
  rw [heq]
  refine hhold.trans_eq ?_
  have hlp_eq : ∀ {r : ℝ} (hr : 0 < r) {u : V → ℂ} (hu : AEStronglyMeasurable u volume),
      (∫ x' : V, ‖u x'‖ ^ r) ^ (1 / r) =
        (eLpNorm u (ENNReal.ofReal r) volume).toReal := fun {r} hr {u} hu ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
      ENNReal.ofReal_ne_top hu, ENNReal.toReal_ofReal hr.le, ← ENNReal.toReal_rpow]
    congr 1
    have hrm : AEStronglyMeasurable (fun x' : V ↦ ‖u x'‖ ^ r) volume :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hr.le).comp_aestronglyMeasurable hu.norm
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hrm]
    exact congrArg ENNReal.toReal (lintegral_congr fun x' ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm])
  rw [hlp_eq hconj_q.symm.pos ηS.continuous.aestronglyMeasurable, toReal_eLpNorm,
    hlp_eq (by linarith) (Lp.aestronglyMeasurable v), ← Lp.norm_def]

private lemma blTest_slice_ae_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {N : ℕ} (hN : Module.finrank ℝ V < 2 * N)
    {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m : ℝ → ℝ → V → ℂ} {A : ℝ≥0}
    (hm_sm : ∀ x > 0, ∀ y > 0, ContDiffOn ℝ ∞ (m x y) {0}ᶜ)
    (hm_bd : ∀ x > 0, ∀ y > 0, ∀ k ≤ N, ∀ ξ' : V, ξ' ≠ 0 →
      ‖iteratedFDeriv ℝ k (m x y) ξ'‖ ≤ (A / (x + y)) / ‖ξ'‖ ^ k)
    {φ : 𝓓(halfProdOpen V, ℂ)} {δ R Cφ : ℝ} (hδ : 0 < δ)
    (hdecay : ∀ (y : ℝ) (ξ' : V),
      ‖𝓕 (sliceTest φ y) ξ'‖ ≤ Cφ / (1 + ‖ξ'‖ ^ 2) ^ N)
    (hinner_cont : ContinuousOn (fun p : (ℝ × V) × ℝ ↦
        fourierMultPointwise (m p.1.1 p.2) (sliceTest φ p.2) p.1.2)
      ((Ioi (0 : ℝ) ×ˢ Set.univ) ×ˢ Icc δ R))
    (hbl_eq_Icc : ∀ z : ℝ × V, blTest m φ z =
      ∫ y in Icc δ R, fourierMultPointwise (m z.1 y) (sliceTest φ y) z.2)
    (hbl_cont : ContinuousOn (blTest m φ) (Ioi (0 : ℝ) ×ˢ Set.univ))
    {K : ℝ → ℝ → Lp ℂ (ENNReal.ofReal q) (volume : Measure V) →L[ℂ]
      Lp ℂ (ENNReal.ofReal q) (volume : Measure V)}
    (hK_sch : ∀ x > 0, ∀ y > 0, ∀ (m' : Lp ℂ ∞ (volume : Measure V)),
      m' =ᵐ[volume] m x y → ∀ ψ : 𝓢(V, ℂ),
        K x y (ψ.toLp (ENNReal.ofReal q) volume) =ᵐ[volume]
          Lp.fourierMultiplierCLM ℂ m' (ψ.toLp 2 volume))
    {g : ℝ → Lp ℂ (ENNReal.ofReal q) (volume : Measure V)}
    (hg_def : ∀ y, g y = (sliceTest φ y).toLp (ENNReal.ofReal q) volume)
    (hg_zero : ∀ y ∉ Icc δ R, g y = 0)
    (hKg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 (g p.2))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    (fun x' : V ↦ blTest m φ (x, x')) =ᵐ[volume]
      (∫ y in Ioi (0 : ℝ), K x y (g y) :
        Lp ℂ (ENNReal.ofReal q) (volume : Measure V)) := by
  have hpq : (1 : ℝ≥0∞) < ENNReal.ofReal q := ofReal_gt_one hq
  obtain ⟨uLp, huLp⟩ : ∃ uLp : Lp ℂ (ENNReal.ofReal q) (volume : Measure V),
      uLp = ∫ y in Ioi (0 : ℝ), K x y (g y) := ⟨_, rfl⟩
  rw [← huLp]
  have hP_cont : Continuous (fun x' : V ↦ blTest m φ (x, x')) :=
    continuousOn_univ.mp (hbl_cont.comp (f := fun x' : V ↦ (x, x'))
      (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ ⟨hx, trivial⟩)
  refine ae_eq_of_integral_contDiff_smul_eq hP_cont.locallyIntegrable
    ((Lp.memLp uLp).locallyIntegrable hpq.le) fun η hη_cd hη_cs ↦ ?_
  obtain ⟨ηS, hηS_apply⟩ : ∃ ηS : 𝓢(V, ℂ), ∀ x' : V, ηS x' = (η x' : ℂ) :=
    ⟨(hη_cs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hη_cd),
      fun _ ↦ rfl⟩
  have hsmul : ∀ (f : V → ℂ) (x' : V), η x' • f x' = ⟪ηS x', f x'⟫_ℂ := fun f x' ↦ by
    rw [Complex.real_smul, RCLike.inner_apply, hηS_apply, Complex.conj_ofReal, mul_comm]
  simp_rw [hsmul (fun x' ↦ blTest m φ (x, x')), hsmul (uLp : V → ℂ)]
  obtain ⟨_, Lη, hLη⟩ := exists_inner_schwartz_clm hq ηS
  have hK_int : IntegrableOn (fun y : ℝ ↦ K x y (g y)) (Ioi (0 : ℝ)) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have heq_ind : (Ioi (0 : ℝ)).indicator (fun y ↦ K x y (g y)) =
        (Icc δ R).indicator (fun y ↦ K x y (g y)) := funext fun y ↦ by
      by_cases hy : y ∈ Icc δ R
      · rw [indicator_of_mem hy, indicator_of_mem (lt_of_lt_of_le hδ hy.1)]
      · rw [indicator_of_notMem hy]
        by_cases hy0 : y ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hy0, hg_zero y hy, map_zero]
        · rw [indicator_of_notMem hy0]
    rw [heq_ind, integrable_indicator_iff measurableSet_Icc]
    have hmap : ContinuousOn (fun y : ℝ ↦ (x, y)) (Icc δ R) :=
      continuousOn_const.prodMk continuousOn_id
    exact (hKg_cont.comp hmap fun y hy ↦ ⟨hx, lt_of_lt_of_le hδ hy.1⟩).integrableOn_Icc
  have hL_comm : ∫ x' : V, ⟪ηS x', uLp x'⟫_ℂ =
      ∫ y in Ioi (0 : ℝ), ∫ x' : V, ⟪ηS x', K x y (g y) x'⟫_ℂ := by
    rw [← hLη uLp, huLp, ← Lη.integral_comp_comm hK_int]; simp_rw [hLη]
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ,
      B₀ = ∫ ξ' : V, ((A : ℝ) / δ) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ N) := ⟨_, rfl⟩
  have hprod_int : Integrable (fun p : V × ℝ ↦
      ⟪ηS p.1, fourierMultPointwise (m x p.2) (sliceTest φ p.2) p.1⟫_ℂ)
      ((volume : Measure V).prod ((volume : Measure ℝ).restrict (Icc δ R))) := by
    refine (ηS.integrable.norm.mul_prod (integrableOn_const (C := B₀)
      (hs := measure_Icc_lt_top.ne))).mono' ?_ ?_
    · have hmap : ContinuousOn (fun p : V × ℝ ↦ ((x, p.1), p.2)) (Set.univ ×ˢ Icc δ R) :=
        (continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd
      have hc : ContinuousOn (fun p : V × ℝ ↦
            fourierMultPointwise (m x p.2) (sliceTest φ p.2) p.1 * starRingEnd ℂ (ηS p.1))
          (Set.univ ×ˢ Icc δ R) :=
        (hinner_cont.comp hmap fun p hp ↦ ⟨⟨hx, trivial⟩, hp.2⟩).mul
          (Complex.continuous_conj.comp (ηS.continuous.comp continuous_fst)).continuousOn
      rw [← Measure.restrict_univ (μ := (volume : Measure V)), Measure.prod_restrict]
      exact (hc.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Icc)).congr
        (Eventually.of_forall fun p ↦ (RCLike.inner_apply _ _).symm)
    · refine (Measure.quasiMeasurePreserving_snd.ae
          (ae_restrict_mem measurableSet_Icc)).mono fun p hp ↦ ?_
      rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm, hB₀]
      exact mul_le_mul_of_nonneg_left
        (norm_fourierMultPointwise_le_of_decay hN hm_sm hm_bd hδ hdecay hx hp.1 p.1)
        (norm_nonneg _)
  rw [hL_comm]
  calc ∫ x' : V, ⟪ηS x', blTest m φ (x, x')⟫_ℂ
      = ∫ x' : V, ∫ y in Icc δ R,
          ⟪ηS x', fourierMultPointwise (m x y) (sliceTest φ y) x'⟫_ℂ := by
        refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
        dsimp only
        rw [hbl_eq_Icc (x, x'), RCLike.inner_apply, mul_comm, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [RCLike.inner_apply, mul_comm])
    _ = ∫ y in Icc δ R, ∫ x' : V,
          ⟪ηS x', fourierMultPointwise (m x y) (sliceTest φ y) x'⟫_ℂ :=
        integral_integral_swap hprod_int
    _ = ∫ y in Icc δ R, ∫ x' : V, ⟪ηS x', K x y (g y) x'⟫_ℂ := by
        refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
        have hy0 : 0 < y := lt_of_lt_of_le hδ hy.1
        have hm0 : ∀ ξ' : V, ξ' ≠ 0 → ‖m x y ξ'‖ ≤ (A : ℝ) / (x + y) := fun ξ' hξ' ↦ by
          simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
            hm_bd x hx y hy0 0 (Nat.zero_le N) ξ' hξ'
        obtain ⟨m', hm'⟩ : ∃ m' : Lp ℂ ∞ (volume : Measure V), m' =ᵐ[volume] m x y :=
          ⟨(memLp_top_of_contDiffOn_compl_zero (hm_sm x hx y hy0) hm0).toLp (m x y),
            MemLp.coeFn_toLp _⟩
        have hae := (fourierMultPointwise_ae_eq_l2 (hm_sm x hx y hy0).continuousOn hm0 m' hm'
          (sliceTest φ y)).trans (hK_sch x hx y hy0 m' hm' (sliceTest φ y)).symm
        rw [hg_def y]
        exact integral_congr_ae (hae.mono fun x' hx' ↦ by dsimp only; rw [hx'])
    _ = ∫ y in Ioi (0 : ℝ), ∫ x' : V, ⟪ηS x', K x y (g y) x'⟫_ℂ := by
        rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Icc δ R
        · rw [indicator_of_mem hy, indicator_of_mem (lt_of_lt_of_le hδ hy.1)]
        · rw [indicator_of_notMem hy]
          by_cases hy0 : y ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem hy0, hg_zero y hy, map_zero]
            have h0 : (fun x' : V ↦
                ⟪ηS x', (0 : Lp ℂ (ENNReal.ofReal q) volume) x'⟫_ℂ) =ᵐ[volume] fun _ ↦ 0 :=
              (Lp.coeFn_zero ℂ (ENNReal.ofReal q) volume).mono fun x' hx' ↦ by
                dsimp only; rw [hx', Pi.zero_apply, inner_zero_right]
            rw [integral_congr_ae h0, integral_zero]
          · rw [indicator_of_notMem hy0]

/-- Uniform Hardy–Schur $L^q(\mu_{\mathrm{half}}(V))$ bound for `blTest m φ` on test functions
$\varphi \in \mathcal{D}((0, \infty) \times V; \mathbb{C})$, for $1 < q < \infty$ and Mihlin
order $N$ with $\dim_{\mathbb{R}} V < 2N$. -/
public theorem blTest_memLp_and_lpNorm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] {N : ℕ} (hN : Module.finrank ℝ V < 2 * N) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℝ → ℝ → V → ℂ} {A : ℝ≥0},
      (∀ x > 0, ∀ y > 0, ContDiffOn ℝ ∞ (m x y) {0}ᶜ) →
      (∀ x > 0, ∀ y > 0, ∀ k ≤ N, ∀ ξ' : V, ξ' ≠ 0 →
        ‖iteratedFDeriv ℝ k (m x y) ξ'‖ ≤ (A / (x + y)) / ‖ξ'‖ ^ k) →
      ContinuousOn (fun p : (ℝ × ℝ) × V ↦ m p.1.1 p.1.2 p.2)
        ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ ({0}ᶜ : Set V)) →
      ∀ φ : 𝓓(halfProdOpen V, ℂ),
        MemLp (blTest m φ) (ENNReal.ofReal q) (μHalf V) ∧
        lpNorm (blTest m φ) (ENNReal.ofReal q) (μHalf V) ≤
          (C * (A : ℝ)) * lpNorm (φ : ℝ × V → ℂ) (ENNReal.ofReal q) (μHalf V) := by
  have hpq : (1 : ℝ≥0∞) < ENNReal.ofReal q := ofReal_gt_one hq
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hpq.le⟩
  obtain ⟨Cm, hCm⟩ := exists_mihlinMultiplierCLM_norm_le (V := V) (F := ℂ)
    hN hpq ENNReal.ofReal_ne_top
  let C : ℝ := ((Cm : ℝ) + 1) * (q ^ 2 / (q - 1))
  have hCpos : 0 < C := by
    dsimp only [C]
    have hq1 : 0 < q - 1 := sub_pos.mpr hq
    have hcm : 0 ≤ (Cm : ℝ) := Cm.coe_nonneg
    positivity
  refine ⟨C, hCpos, fun {m} {A} hm_sm hm_bd hm_cont φ ↦ ?_⟩
  obtain ⟨δ, R, Cφ, hδ, hδR, _, _, hzero, hdecay⟩ := sliceTest_fourier_decay N φ
  have hinner_cont :=
    fourierMultPointwise_continuousOn hN (R := R) hm_sm hm_bd hm_cont hδ hdecay
  obtain ⟨hbl_eq_Icc, hbl_cont⟩ :=
    blTest_continuousOn_and_eq_Icc hN hm_sm hm_bd hδ hzero hdecay hinner_cont
  have hbl_aesm : AEStronglyMeasurable (blTest m φ) (μHalf V) := by
    rw [μHalf_eq_restrict]
    exact hbl_cont.aestronglyMeasurable (halfProdOpen V).isOpen.measurableSet
  let K : ℝ → ℝ → Lp ℂ (ENNReal.ofReal q) (volume : Measure V) →L[ℂ]
      Lp ℂ (ENNReal.ofReal q) (volume : Measure V) := fun x y ↦
    if h : 0 < x ∧ 0 < y then
      let Axy : ℝ≥0 := ⟨(A : ℝ) / (x + y), div_nonneg A.coe_nonneg (add_pos h.1 h.2).le⟩
      let m' := (memLp_top_of_contDiffOn_compl_zero (hm_sm x h.1 y h.2)
        (A := (A : ℝ) / (x + y)) fun ξ' hξ' ↦ by
          simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
            hm_bd x h.1 y h.2 0 (Nat.zero_le N) ξ' hξ').toLp (m x y)
      (hCm (hm_sm x h.1 y h.2) (A := Axy)
        (fun k hk ξ' hξ' ↦ hm_bd x h.1 y h.2 k hk ξ' hξ') m' (MemLp.coeFn_toLp _)).choose
    else 0
  have hK_norm : ∀ x > 0, ∀ y > 0, ‖K x y‖ ≤ (((Cm : ℝ) + 1) * (A : ℝ)) / (x + y) :=
    fun x hx y hy ↦ by
      dsimp only [K]
      split_ifs with h
      · have hxy : 0 < x + y := add_pos hx hy
        let m0 := (memLp_top_of_contDiffOn_compl_zero (hm_sm x h.1 y h.2)
          (A := (A : ℝ) / (x + y)) fun ξ' hξ' ↦ by
            simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
              hm_bd x h.1 y h.2 0 (Nat.zero_le N) ξ' hξ').toLp (m x y)
        have hspec := (hCm (hm_sm x h.1 y h.2)
          (A := ⟨(A : ℝ) / (x + y), div_nonneg A.coe_nonneg hxy.le⟩)
          (fun k hk ξ' hξ' ↦ hm_bd x h.1 y h.2 k hk ξ' hξ') m0
          (MemLp.coeFn_toLp _)).choose_spec.1.1
        refine hspec.trans ?_
        change (Cm : ℝ) * ((A : ℝ) / (x + y)) ≤ ((Cm : ℝ) + 1) * (A : ℝ) / (x + y)
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by nlinarith [A.coe_nonneg]) hxy.le
      · exact absurd ⟨hx, hy⟩ h
  have hK_sch : ∀ x > 0, ∀ y > 0, ∀ (m' : Lp ℂ ∞ (volume : Measure V)),
      m' =ᵐ[volume] m x y → ∀ ψ : 𝓢(V, ℂ),
        K x y (ψ.toLp (ENNReal.ofReal q) volume) =ᵐ[volume]
          Lp.fourierMultiplierCLM ℂ m' (ψ.toLp 2 volume) := fun x hx y hy m' hm' ψ ↦ by
    dsimp only [K]
    split_ifs with h
    · let m0 := (memLp_top_of_contDiffOn_compl_zero (hm_sm x h.1 y h.2)
        (A := (A : ℝ) / (x + y)) fun ξ' hξ' ↦ by
          simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
            hm_bd x h.1 y h.2 0 (Nat.zero_le N) ξ' hξ').toLp (m x y)
      rw [← show m0 = m' from Lp.ext ((MemLp.coeFn_toLp _).trans hm'.symm)]
      exact (hCm (hm_sm x h.1 y h.2)
        (A := ⟨(A : ℝ) / (x + y), div_nonneg A.coe_nonneg (add_pos h.1 h.2).le⟩)
        (fun k hk ξ' hξ' ↦ hm_bd x h.1 y h.2 k hk ξ' hξ') m0
        (MemLp.coeFn_toLp _)).choose_spec.1.2.2 ψ
    · exact absurd ⟨hx, hy⟩ h
  let g : ℝ → Lp ℂ (ENNReal.ofReal q) (volume : Measure V) :=
    fun y ↦ (sliceTest φ y).toLp (ENNReal.ofReal q) volume
  have hg_zero : ∀ y ∉ Icc δ R, g y = 0 := fun y hy ↦ by
    dsimp only [g]; rw [hzero y hy]
    exact Lp.ext (((0 : 𝓢(V, ℂ)).coeFn_toLp _ _).trans (Lp.coeFn_zero _ _ _).symm)
  have hg_cont : Continuous g := continuous_sliceTest_toLp ENNReal.ofReal_ne_top φ
  have hg_mem : MemLp g (ENNReal.ofReal q) (volume.restrict (Ioi (0 : ℝ))) :=
    hg_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      fun y hy ↦ by by_contra hnot; exact hy (hg_zero y hnot))
  have hKg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 (g p.2))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    intro p₀ hp₀
    have hU_open : IsOpen (Ioi (p₀.1 / 2) ×ˢ Ioi (p₀.2 / 2)) := isOpen_Ioi.prod isOpen_Ioi
    have hp₀_U : p₀ ∈ Ioi (p₀.1 / 2) ×ˢ Ioi (p₀.2 / 2) :=
      ⟨half_lt_self hp₀.1, half_lt_self hp₀.2⟩
    have hK_fixed := continuousOn_mihlin_family_schwartz hN hq hm_sm hm_bd hm_cont K hK_sch
      (sliceTest φ p₀.2) p₀ hp₀
    rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hp₀),
      tendsto_iff_norm_sub_tendsto_zero] at hK_fixed ⊢
    let M₀ : ℝ := (((Cm : ℝ) + 1) * (A : ℝ)) / (p₀.1 / 2 + p₀.2 / 2)
    have hterm1 : Tendsto (fun p : ℝ × ℝ ↦ M₀ * ‖g p.2 - g p₀.2‖)
        (𝓝 p₀) (𝓝 0) := by
      simpa [sub_self] using (((hg_cont.tendsto p₀.2).comp continuous_snd.continuousAt).sub
        (tendsto_const_nhds (x := g p₀.2))).norm.const_mul M₀
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_of_mem (hU_open.mem_nhds hp₀_U) fun p hp ↦ ?_)
      (by simpa using hterm1.add hK_fixed)
    rw [show K p.1 p.2 (g p.2) - K p₀.1 p₀.2 (g p₀.2) =
        K p.1 p.2 (g p.2 - g p₀.2) + (K p.1 p.2 (g p₀.2) - K p₀.1 p₀.2 (g p₀.2)) by
      rw [map_sub]; abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (le_opNorm (K p.1 p.2) _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (hK_norm p.1 (lt_trans (half_pos hp₀.1) hp.1) p.2
      (lt_trans (half_pos hp₀.2) hp.2)).trans (div_le_div_of_nonneg_left (by positivity)
      (add_pos (half_pos hp₀.1) (half_pos hp₀.2)) (add_le_add hp.1.le hp.2.le))
  have hmeas_y : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      AEStronglyMeasurable (fun y ↦ K x y (g y)) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (hKg_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ ⟨hx, hy⟩).aestronglyMeasurable measurableSet_Ioi
  have hboch_eq_Icc : ∀ x > 0, ∫ y in Ioi (0 : ℝ), K x y (g y) =
      ∫ y in Icc δ R, K x y (g y) := fun x _ ↦ by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Icc δ R
    · rw [indicator_of_mem hy, indicator_of_mem (lt_of_lt_of_le hδ hy.1)]
    · rw [indicator_of_notMem hy]
      by_cases hy0 : y ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hy0, hg_zero y hy, map_zero]
      · rw [indicator_of_notMem hy0]
  have hmeas_x : AEStronglyMeasurable (fun x ↦ ∫ y in Ioi (0 : ℝ), K x y (g y))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ ∫ y in Icc δ R, K x y (g y)) (Ioi (0 : ℝ)) := by
      obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := δ) (b := R)).exists_bound_of_continuousOn
        hg_cont.continuousOn
      let B₁ : ℝ := (((Cm : ℝ) + 1) * (A : ℝ) / δ) * max Mg 0
      intro x₀ hx₀
      refine continuousWithinAt_of_dominated (bound := fun _ ↦ B₁) ?_ ?_
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
      · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
        have hmap : ContinuousOn (fun y : ℝ ↦ (x, y)) (Icc δ R) :=
          continuousOn_const.prodMk continuousOn_id
        exact (hKg_cont.comp hmap fun y hy ↦ ⟨hx, lt_of_lt_of_le hδ hy.1⟩).aestronglyMeasurable
          measurableSet_Icc
      · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        have hx' : 0 < x := hx
        refine (le_opNorm (K x y) (g y)).trans (mul_le_mul ?_
          ((hMg y hy).trans (le_max_left Mg 0)) (norm_nonneg _) (by positivity))
        exact (hK_norm x hx' y (lt_of_lt_of_le hδ hy.1)).trans
          (div_le_div_of_nonneg_left (by positivity) hδ (by linarith [hx', hy.1]))
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        have hmap : ContinuousOn (fun x : ℝ ↦ (x, y)) (Ioi (0 : ℝ)) :=
          continuousOn_id.prodMk continuousOn_const
        exact hKg_cont.comp hmap (fun x hx ↦ ⟨hx, lt_of_lt_of_le hδ hy.1⟩) x₀ hx₀
    exact (hcont.aestronglyMeasurable measurableSet_Ioi).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (hboch_eq_Icc x hx).symm)
  have hslice_ae : ∀ x > 0, (fun x' : V ↦ blTest m φ (x, x')) =ᵐ[volume]
      (∫ y in Ioi (0 : ℝ), K x y (g y) :
        Lp ℂ (ENNReal.ofReal q) (volume : Measure V)) := fun x hx ↦
    blTest_slice_ae_eq hN hq hm_sm hm_bd hδ hdecay hinner_cont hbl_eq_Icc hbl_cont
      hK_sch (fun _ ↦ rfl) hg_zero hKg_cont hx
  obtain ⟨hH_mem, hH_le⟩ := lpNorm_bochner_hardyKernel_le (q := q)
    (M := ((Cm : ℝ) + 1) * (A : ℝ)) hq (by positivity) hK_norm hg_mem hmeas_y hmeas_x
  have hiter_bl : eLpNorm (blTest m φ) (ENNReal.ofReal q) (μHalf V) =
      eLpNorm (fun x ↦ ∫ y in Ioi (0 : ℝ), K x y (g y)) (ENNReal.ofReal q)
        (volume.restrict (Ioi (0 : ℝ))) := by
    rw [μHalf, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hbl_aesm]
    refine (eLpNorm_congr_ae ?_).trans (eLpNorm_eNorm _ hmeas_x)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [eLpNorm_congr_ae (hslice_ae x hx), Lp.eNorm_def]
  have hiter_φ : eLpNorm (φ : ℝ × V → ℂ) (ENNReal.ofReal q) (μHalf V) =
      eLpNorm g (ENNReal.ofReal q) (volume.restrict (Ioi (0 : ℝ))) := by
    rw [μHalf, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm φ.continuous.aestronglyMeasurable]
    refine (eLpNorm_congr_ae (Eventually.of_forall fun y ↦ ?_)).trans
      (eLpNorm_eNorm g hg_mem.aestronglyMeasurable)
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae ((sliceTest φ y).coeFn_toLp (ENNReal.ofReal q) volume).symm
  refine ⟨by rw [MemLp, hiter_bl]; exact hH_mem.eLpNorm_lt_top, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, hiter_bl, hiter_φ, toReal_eLpNorm, toReal_eLpNorm]
  refine hH_le.trans_eq (by dsimp only [C]; ring)

end PointwiseAndHardyBound

end PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
