module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Analysis.PDE.CurvilinearCubeReg
import PaperLib.Analysis.PDE.CubeSineApprox
import PaperLib.Analysis.PDE.WeightedDirichletRegularity
import PaperLib.Analysis.PDE.WeightedDirichletSpectrum
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Smooth Boundary-Vanishing Graph-Norm Approximation on Curvilinear Cubes

This module combines the global $H^2(\Omega)$ regularity of Dirichlet eigenfunctions on smooth
curvilinear cubes (`PaperLib.Analysis.PDE.CurvilinearCubeReg`) with pullback to the open unit cube
$Q = (0, 1)^d$, $H^2(Q)$ convergence of the Dirichlet sine Fourier series
(`PaperLib.Analysis.PDE.CubeSineApprox`), and pushforward back to $\Omega = F((0, 1)^d)$ to
construct an $L^2(\Omega, \mathbb{C})$ Dirichlet Laplacian Hilbert basis with smooth compactly
supported boundary-vanishing graph-norm approximants under standard Lean axioms for all $d \ge 2$.

## Main results

* `PaperLib.exists_dirichletLaplacian_eigenbasis_curvilinearCube_highDim`: existence of a positive
  $L^2$-orthonormal Dirichlet Laplacian Hilbert basis with smooth compactly supported
  boundary-vanishing graph-norm approximants on smooth curvilinear cubes for $d \ge 2$.
-/

public section

noncomputable section

namespace PaperLib

open Bornology EllipticPDE Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
  Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Real

/-! ### Section 3: Pullback/Pushforward Graph-Norm Approximation and Complex Eigenbasis -/

section CurvilinearCubeBasis

/-- Second-order chain rule for a scalar `C^∞` function `f` composed with a global `C^∞` map `G`. -/
private lemma sndFDeriv_comp_apply {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hG : ContDiff ℝ ∞ G)
    {x : EuclideanSpace ℝ (Fin d)} (hx : G x ∈ U) (u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (f ∘ G)) x u v =
      fderiv ℝ (fderiv ℝ f) (G x) (fderiv ℝ G x u) (fderiv ℝ G x v) +
        fderiv ℝ f (G x) (fderiv ℝ (fderiv ℝ G) x u v) := by
  have hmem : G ⁻¹' U ∈ 𝓝 x := hG.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)
  have hf_at : ContDiffAt ℝ ∞ f (G x) := hf.contDiffAt (hU.mem_nhds hx)
  have hcomp_eq : (fun y ↦ fderiv ℝ (f ∘ G) y v) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f (G y) (fderiv ℝ G y v) := by
    filter_upwards [hmem] with y hy
    have h1 := fderiv_comp y ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      (hG.differentiable (by simp) y)
    rw [h1, ContinuousLinearMap.comp_apply]
  have hcomp_cd : ContDiffAt ℝ ∞ (f ∘ G) x := hf_at.comp x hG.contDiffAt
  have hcomp_df : DifferentiableAt ℝ (fderiv ℝ (f ∘ G)) x :=
    (hcomp_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiableAt (by simp)
  have hL : HasFDerivAt (fun y ↦ fderiv ℝ (f ∘ G) y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (f ∘ G)) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hcomp_df.hasFDerivAt
  have hf_df : DifferentiableAt ℝ (fderiv ℝ f) (G x) :=
    (hf_at.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiableAt (by simp)
  have hA : HasFDerivAt (fun y ↦ fderiv ℝ f (G y))
      ((fderiv ℝ (fderiv ℝ f) (G x)).comp (fderiv ℝ G x)) x :=
    hf_df.hasFDerivAt.comp x (hG.differentiable (by simp) x).hasFDerivAt
  have hG_df : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  have hB : HasFDerivAt (fun y ↦ fderiv ℝ G y v)
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).comp
        (fderiv ℝ (fderiv ℝ G) x)) x :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).hasFDerivAt.comp x
      hG_df.hasFDerivAt
  have hR := (hA.clm_apply hB).congr_of_eventuallyEq hcomp_eq
  have heq := congrArg (fun L ↦ L u) (hL.unique hR)
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, add_comm] using heq

/-- Positive lower bound on `|det (fderiv ℝ G x)|` on a compact set for a global `C^∞`
diffeomorphism `G : ℝ^d ≃ ℝ^d`. -/
private lemma exists_det_fderiv_pos_on_isCompact {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))
    (hG : ContDiff ℝ ∞ G) (hGinv : ContDiff ℝ ∞ G.symm)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∃ c > 0, ∀ x ∈ K, c ≤ |(fderiv ℝ G x).det| := by
  by_cases hKne : K.Nonempty
  · have hdet_cont : Continuous (fun x ↦ |(fderiv ℝ G x).det|) :=
      (ContinuousLinearMap.continuous_det.comp
        (hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous).abs
    obtain ⟨x₀, hx₀K, hx₀min⟩ := hK.exists_isMinOn hKne hdet_cont.continuousOn
    have hdet_ne : ∀ x, (fderiv ℝ G x).det ≠ 0 := fun x ↦ by
      have hcomp : (fderiv ℝ G.symm (G x)).comp (fderiv ℝ G x) = ContinuousLinearMap.id ℝ _ := by
        have h1 := ((hGinv.differentiable (by simp) (G x)).hasFDerivAt.comp x
          (hG.differentiable (by simp) x).hasFDerivAt)
        have hid : (G.symm ∘ G) = id := funext G.symm_apply_apply
        rw [hid] at h1
        exact h1.unique (hasFDerivAt_id x)
      have hmul : (fderiv ℝ G.symm (G x)).det * (fderiv ℝ G x).det = 1 := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
        change LinearMap.det ((fderiv ℝ G.symm (G x)).comp (fderiv ℝ G x)).toLinearMap = 1
        rw [hcomp]
        exact LinearMap.det_id
      intro h0
      rw [h0, mul_zero] at hmul
      exact zero_ne_one hmul
    exact ⟨|(fderiv ℝ G x₀).det|, abs_pos.mpr (hdet_ne x₀), fun x hx ↦ hx₀min hx⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, zero_lt_one, by simp [hKne]⟩

/-- Continuity on a set of a pointwise finite sum of `ContinuousOn` real functions. -/
private lemma continuousOn_finset_sum_pt {α : Type*} [TopologicalSpace α] {ι : Type}
    (s : Finset ι) {U : Set α} (F : ι → α → ℝ) (hF : ∀ k ∈ s, ContinuousOn (F k) U) :
    ContinuousOn (fun x ↦ ∑ k ∈ s, F k x) U := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a s ha ih =>
    simpa only [Finset.sum_cons, Function.comp_def] using
      continuous_add.comp_continuousOn ((hF a (Finset.mem_cons_self a s)).prodMk
        (ih fun k hk ↦ hF k (Finset.mem_cons_of_mem hk)))

/-- Pointwise finite sum of `MemLp` real functions is `MemLp`. -/
private lemma memLp_finset_sum_pt {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {ι : Type} (s : Finset ι) (F : ι → α → ℝ) (hF : ∀ k ∈ s, MemLp (F k) p μ) :
    MemLp (fun x ↦ ∑ k ∈ s, F k x) p μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ k ∈ Finset.cons a s ha, F k x) = F a + fun x ↦ ∑ k ∈ s, F k x by
      ext x; simp [Finset.sum_cons]]
    exact (hF a (Finset.mem_cons_self a s)).add (ih fun k hk ↦ hF k (Finset.mem_cons_of_mem hk))

/-- Pointwise finite sum of real sequences tending to `0` tends to `0`. -/
private lemma tendsto_finset_sum_zero {ι : Type} (s : Finset ι) (F : ι → ℕ → ℝ)
    (hF : ∀ k ∈ s, Tendsto (F k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ k ∈ s, F k n) atTop (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have h1 := (hF a (Finset.mem_cons_self a s)).add
      (ih fun k hk ↦ hF k (Finset.mem_cons_of_mem hk))
    rw [add_zero] at h1
    simpa only [Finset.sum_cons] using h1

/-- Pointwise finite sum of `Integrable` real functions is `Integrable`. -/
private lemma integrable_finset_sum_pt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type} (s : Finset ι) (F : ι → α → ℝ) (hF : ∀ k ∈ s, Integrable (F k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, F k x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ k ∈ Finset.cons a s ha, F k x) = F a + fun x ↦ ∑ k ∈ s, F k x by
      ext x; simp [Finset.sum_cons]]
    exact (hF a (Finset.mem_cons_self a s)).add (ih fun k hk ↦ hF k (Finset.mem_cons_of_mem hk))

/-- Integral of a pointwise finite sum of integrable real functions. -/
private lemma integral_finset_sum_pt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type} (s : Finset ι) (F : ι → α → ℝ) (hF : ∀ k ∈ s, Integrable (F k) μ) :
    ∫ x, ∑ k ∈ s, F k x ∂μ = ∑ k ∈ s, ∫ x, F k x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hF a (Finset.mem_cons_self a s))
      (integrable_finset_sum_pt s F fun k hk ↦ hF k (Finset.mem_cons_of_mem hk)),
      ih fun k hk ↦ hF k (Finset.mem_cons_of_mem hk)]

/-- Express the Laplacian as the trace of the second Fréchet derivative along an orthonormal
basis. -/
private lemma laplacian_eq_sum_sndFDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hdf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Laplacian.laplacian f x = ∑ i : Fin d, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := ((ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
  have hfun : (⇑(ContinuousLinearMap.apply ℝ ℝ (b i)) ∘ fderiv ℝ f) =
      fun y ↦ fderiv ℝ f y (b i) := funext fun _ ↦ rfl
  rw [hfun] at h
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
    congrArg (fun L ↦ L (b i)) h

/-- Complexify a real `L²` Hilbert basis into a complex `L²` Hilbert basis whose elements are
`(basisR k : ℂ)`. -/
private lemma complexify_hilbertBasis {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (basisR : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) :
    ∃ eC : HilbertBasis ℕ ℂ (Lp ℂ 2 μ),
      ∀ k : ℕ, (eC k : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] fun x ↦ (basisR k x : ℂ) := by
  let liftC : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := Complex.ofRealCLM.compLpL 2 μ
  have hliftC_ae : ∀ f : Lp ℝ 2 μ, (liftC f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ]
      fun x ↦ (f x : ℂ) := fun f ↦ Complex.ofRealCLM.coeFn_compLp f
  have hliftC_inner : ∀ f g : Lp ℝ 2 μ, ⟪liftC f, liftC g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := fun f g ↦ by
    rw [L2.inner_def, L2.inner_def]
    have h1 : ∫ x, ⟪liftC f x, liftC g x⟫_ℂ ∂μ = ∫ x, ((⟪f x, g x⟫_ℝ : ℝ) : ℂ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hliftC_ae f, hliftC_ae g] with x hf hg
      rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, Complex.conj_ofReal, conj_trivial]
      push_cast; rfl
    rw [h1]
    exact Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner f g)
  have horthoC : Orthonormal ℂ (fun k ↦ liftC (basisR k)) := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [hliftC_inner, orthonormal_iff_ite.mp basisR.orthonormal j k]
    split_ifs <;> simp
  have hbotC : (Submodule.span ℂ (Set.range fun k ↦ liftC (basisR k)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    let fRe : Lp ℝ 2 μ := Complex.reCLM.compLp f
    let fIm : Lp ℝ 2 μ := Complex.imCLM.compLp f
    have hRe0 : fRe = 0 := by
      apply basisR.repr.injective; rw [map_zero]; ext k
      rw [lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
      have h0 : ⟪liftC (basisR k), f⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨k, rfl⟩)
      have hre : (⟪liftC (basisR k), f⟫_ℂ).re = ⟪basisR k, fRe⟫_ℝ := by
        rw [L2.inner_def, L2.inner_def]
        have hcomp := Complex.reCLM.integral_comp_comm
          (L2.integrable_inner (𝕜 := ℂ) (liftC (basisR k)) f)
        rw [← Complex.reCLM_apply, ← hcomp]
        refine integral_congr_ae ?_
        filter_upwards [hliftC_ae (basisR k), Complex.reCLM.coeFn_compLp f] with x h1 h2
        rw [Complex.reCLM_apply, h1, h2, Complex.reCLM_apply, RCLike.inner_apply,
          RCLike.inner_apply, Complex.conj_ofReal, conj_trivial, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [← hre, h0, Complex.zero_re]
    have hIm0 : fIm = 0 := by
      apply basisR.repr.injective; rw [map_zero]; ext k
      rw [lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
      have h0 : ⟪liftC (basisR k), f⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨k, rfl⟩)
      have him : (⟪liftC (basisR k), f⟫_ℂ).im = ⟪basisR k, fIm⟫_ℝ := by
        rw [L2.inner_def, L2.inner_def]
        have hcomp := Complex.imCLM.integral_comp_comm
          (L2.integrable_inner (𝕜 := ℂ) (liftC (basisR k)) f)
        rw [← Complex.imCLM_apply, ← hcomp]
        refine integral_congr_ae ?_
        filter_upwards [hliftC_ae (basisR k), Complex.imCLM.coeFn_compLp f] with x h1 h2
        rw [Complex.imCLM_apply, h1, h2, Complex.imCLM_apply, RCLike.inner_apply,
          RCLike.inner_apply, Complex.conj_ofReal, conj_trivial, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      rw [← him, h0, Complex.zero_im]
    refine Lp.ext ?_
    have hre_ae : (fRe : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] 0 := by
      rw [hRe0]; exact Lp.coeFn_zero ℝ 2 μ
    have him_ae : (fIm : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] 0 := by
      rw [hIm0]; exact Lp.coeFn_zero ℝ 2 μ
    filter_upwards [Complex.reCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp f,
      hre_ae, him_ae, Lp.coeFn_zero ℂ 2 μ] with x h1 h2 h3 h4 h5
    rw [h5]
    exact Complex.ext (by rw [← Complex.reCLM_apply, ← h1, h3]; rfl)
      (by rw [← Complex.imCLM_apply, ← h2, h4]; rfl)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot horthoC hbotC, fun k ↦ ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot horthoC hbotC]
  exact hliftC_ae (basisR k)

/-- For a bounded open domain `Ω`, a weak Dirichlet eigenfunction `u ∈ W^{1,2}_0(Ω)` with smooth
interior representative `g ∈ C^∞(Ω)` and global `L²(Ω)` Hessian satisfies `-Δ g = lam * g`
pointwise on `Ω`. -/
private lemma eigenfun_neg_laplacian_eq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2} {lam : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hweak : ∀ v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (hg_cd : ContDiffOn ℝ ∞ g Ω)
    (hug : (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] g)
    (hd2g_mem : ∀ i j : Fin d,
      MemLp (fun x ↦ fderiv ℝ (fderiv ℝ g) x
        (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j))
        2 (volume.restrict (Ω : Set _))) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -Laplacian.laplacian g x = lam * g x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let μΩ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Ω : Set _)
  have hΩ_fin : IsFiniteMeasure μΩ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hΔg_mem : MemLp (Laplacian.laplacian g) 2 μΩ := by
    have hsum : MemLp (fun x ↦ ∑ i : Fin d, fderiv ℝ (fderiv ℝ g) x (b i) (b i)) 2 μΩ :=
      memLp_finset_sum_pt Finset.univ
        (fun i x ↦ fderiv ℝ (fderiv ℝ g) x (b i) (b i)) fun i _ ↦ hd2g_mem i i
    refine hsum.ae_eq ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hdf : DifferentiableAt ℝ (fderiv ℝ g) x :=
      ((hg_cd.contDiffAt (Ω.isOpen.mem_nhds hx)).fderiv_right (m := (∞ : WithTop ℕ∞))
        (by simp)).differentiableAt (by simp)
    exact (laplacian_eq_sum_sndFDeriv b hdf).symm
  have hae : (fun x ↦ -Laplacian.laplacian g x) =ᵐ[μΩ] fun x ↦ lam * g x := by
    have hlamg_mem : MemLp (fun x ↦ lam * g x) 2 μΩ :=
      ((Lp.memLp (W1p.value (u : W1p volume Ω 2))).const_mul lam).ae_eq
        (hug.mono fun _ h ↦ by simp [h])
    refine ae_eq_of_forall_integral_inner_eq
      (IntegrableOn.locallyIntegrableOn (hΔg_mem.neg.integrable one_le_two))
      (IntegrableOn.locallyIntegrableOn (hlamg_mem.integrable one_le_two)) fun η ↦ ?_
    let η_w1 : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 :=
      ⟨W1p.ofTestFunctionₗ volume Ω 2 η, W1p.ofTestFunctionₗ_mem_w1p0Submodule η⟩
    have hgreen := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
      (hg_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hug hΔg_mem η_w1
    have hwk := hweak η_w1
    have hL : ∫ x, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) x, -Laplacian.laplacian g x⟫_ℝ =
        ∫ x in (Ω : Set _), -Laplacian.laplacian g x * W1p.value (η_w1 : W1p volume Ω 2) x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have : (η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (η.tsupport_subset h)
        simp [this]]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) η] with x hx
      dsimp only [η_w1]
      rw [hx, RCLike.inner_apply, conj_trivial]
    have hR : ∫ x, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) x, lam * g x⟫_ℝ =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (η_w1 : W1p volume Ω 2)⟫_ℝ := by
      rw [L2.inner_def, ← integral_const_mul,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have : (η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hx (η.tsupport_subset h)
          simp [this]]
      refine integral_congr_ae ?_
      filter_upwards [hug, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) η] with x h1 h2
      dsimp only [η_w1]
      rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]; ring
    rw [hL, hR, ← hgreen, hwk]
  have hΔ_cont : ContinuousOn (fun x ↦ -Laplacian.laplacian g x) Ω := by
    have hsum_cont : ContinuousOn
        (fun x ↦ -∑ i : Fin d, fderiv ℝ (fderiv ℝ g) x (b i) (b i)) Ω := by
      have hd2 := (hg_cd.fderiv_of_isOpen Ω.isOpen (m := (⊤ : ℕ∞))
        (by simp)).fderiv_of_isOpen Ω.isOpen (m := (⊤ : ℕ∞)) (by simp)
      exact (continuousOn_finset_sum_pt Finset.univ
        (fun i x ↦ fderiv ℝ (fderiv ℝ g) x (b i) (b i)) fun i _ ↦
        ((hd2.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn).neg
    refine hsum_cont.congr fun x hx ↦ ?_
    have hdf : DifferentiableAt ℝ (fderiv ℝ g) x :=
      ((hg_cd.contDiffAt (Ω.isOpen.mem_nhds hx)).fderiv_right (m := (∞ : WithTop ℕ∞))
        (by simp)).differentiableAt (by simp)
    rw [laplacian_eq_sum_sndFDeriv b hdf]
  exact Measure.eqOn_open_of_ae_eq hae Ω.isOpen hΔ_cont
    (continuousOn_const.mul hg_cd.continuousOn)

/-- For a bounded open domain `Ω`, a smooth interior representative `g ∈ C^∞(Ω)` of a function
`u ∈ W^{1,2}_0(Ω)` has all classical coordinate partial derivatives `∂_i g ∈ L²(Ω)`. -/
private lemma eigenfun_d1_memLp {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cd : ContDiffOn ℝ ∞ g Ω)
    (hug : (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] g) :
    ∀ i : Fin d, MemLp (fun x ↦ fderiv ℝ g x (EuclideanSpace.basisFun (Fin d) ℝ i))
      2 (volume.restrict (Ω : Set _)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let μΩ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Ω : Set _)
  have hΩ_fin : IsFiniteMeasure μΩ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  intro i
  have h1_mem : MemLp (fun x ↦ ⟪W1p.gradient (u : W1p volume Ω 2) x, b i⟫_ℝ) 2 μΩ :=
    (Lp.memLp (W1p.gradient (u : W1p volume Ω 2))).norm.mono'
      ((Lp.aestronglyMeasurable _).inner aestronglyMeasurable_const)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        calc |⟪W1p.gradient (u : W1p volume Ω 2) x, b i⟫_ℝ|
            ≤ ‖W1p.gradient (u : W1p volume Ω 2) x‖ * ‖b i‖ := abs_real_inner_le_norm _ _
          _ = ‖W1p.gradient (u : W1p volume Ω 2) x‖ := by rw [b.orthonormal.1 i, mul_one])
  have hae : (fun x ↦ ⟪W1p.gradient (u : W1p volume Ω 2) x, b i⟫_ℝ) =ᵐ[μΩ]
      fun x ↦ fderiv ℝ g x (b i) := by
    have hd1_cont : ContinuousOn (fun x ↦ fderiv ℝ g x (b i)) Ω :=
      ((hg_cd.fderiv_of_isOpen Ω.isOpen (m := (⊤ : ℕ∞)) (by simp)).clm_apply
        contDiffOn_const).continuousOn
    refine ae_eq_of_forall_integral_inner_eq
      (IntegrableOn.locallyIntegrableOn (h1_mem.integrable one_le_two))
      (hd1_cont.locallyIntegrableOn Ω.isOpen.measurableSet) fun η ↦ ?_
    have hη_lip : ∃ L, LipschitzWith L (η : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (η.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).lipschitzWith_of_hasCompactSupport
        η.hasCompactSupport one_ne_zero
    obtain ⟨Lη, hLη⟩ := hη_lip
    have hibp_g := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) Ω.isOpen
      (hg_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hLη
      η.hasCompactSupport η.tsupport_subset (b i)
    have hibp_u := W1p.setIntegral_lineDeriv_mul_value_eq_neg (by simp : (2 : ℝ≥0∞) ≠ ⊤)
      (u : W1p volume Ω 2) hLη η.hasCompactSupport η.tsupport_subset (b i)
    have hL : ∫ x, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) x,
        ⟪W1p.gradient (u : W1p volume Ω 2) x, b i⟫_ℝ⟫_ℝ =
        ∫ x in (Ω : Set _), (η : EuclideanSpace ℝ (Fin d) → ℝ) x *
          ⟪W1p.gradient (u : W1p volume Ω 2) x, b i⟫_ℝ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have : (η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (η.tsupport_subset h)
        simp [this]]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hR : ∫ x, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) x, fderiv ℝ g x (b i)⟫_ℝ =
        -(∫ x in (Ω : Set _),
          lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x (b i) * g x) := by
      have hcomp0 : ∫ x in (Ω : Set _),
          lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x (b i) * g x =
          ∫ x, lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x (b i) * g x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have h0 : lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x (b i) = 0 :=
            lineDeriv_of_notMem_tsupport (fun h ↦ hx (η.tsupport_subset h)) (b i)
          simp [h0]
      rw [hcomp0]
      have h2 : ∫ x, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) x, fderiv ℝ g x (b i)⟫_ℝ =
          ∫ x, (η : EuclideanSpace ℝ (Fin d) → ℝ) x * fderiv ℝ g x (b i) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
      rw [h2]; linarith
    have hu_eq_g : ∫ x in (Ω : Set _),
        lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x (b i) *
          W1p.value (u : W1p volume Ω 2) x =
        ∫ x in (Ω : Set _), lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x (b i) * g x :=
      integral_congr_ae (hug.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hL, hR, ← hu_eq_g]
    linarith [hibp_u]
  exact h1_mem.ae_eq hae

/-- Pull back a `W^{1,2}_0(Ω) ∩ H²(Ω) ∩ C^∞(Ω)` function along a global `C^∞` diffeomorphism
`Ftilde : Q ≃ Ω` to the open unit cube `Q = (0, 1)^d`. -/
private lemma pullback_h2_on_unitCube {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (Ftilde : EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))
    (hFtilde_cd : ContDiff ℝ ∞ Ftilde) (hFtilde_inv_cd : ContDiff ℝ ∞ Ftilde.symm)
    (hFtilde_maps : MapsTo Ftilde (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _)
      (Ω : Set _))
    (hFtilde_inv_maps : MapsTo Ftilde.symm (Ω : Set _)
      (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _))
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cd : ContDiffOn ℝ ∞ g Ω)
    (hug : (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] g)
    (hd1g_mem : ∀ i : Fin d,
      MemLp (fun x ↦ fderiv ℝ g x (EuclideanSpace.basisFun (Fin d) ℝ i))
        2 (volume.restrict (Ω : Set _)))
    (hd2g_mem : ∀ i j : Fin d,
      MemLp (fun x ↦ fderiv ℝ (fderiv ℝ g) x
        (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j))
        2 (volume.restrict (Ω : Set _))) :
    let Q : Opens (EuclideanSpace ℝ (Fin d)) := openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)
    let w : EuclideanSpace ℝ (Fin d) → ℝ := g ∘ Ftilde
    ∃ utilde : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Q 2,
      ContDiffOn ℝ ∞ w Q ∧
      (W1p.value (utilde : W1p volume Q 2) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Q : Set _)] w ∧
      (∀ a : Fin d, MemLp (fun y ↦ fderiv ℝ w y (EuclideanSpace.basisFun (Fin d) ℝ a))
        2 (volume.restrict (Q : Set _))) ∧
      (∀ a c' : Fin d, MemLp (fun y ↦ fderiv ℝ (fderiv ℝ w) y
        (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c'))
        2 (volume.restrict (Q : Set _))) := by
  intro Q w
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let μΩ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Ω : Set _)
  have hQ_cl_cpt : IsCompact (closure (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isBounded_openBox _ _).isCompact_closure
  obtain ⟨cF, hcF_pos, hdetF⟩ :=
    exists_det_fderiv_pos_on_isCompact Ftilde hFtilde_cd hFtilde_inv_cd hQ_cl_cpt
  obtain ⟨LF, hLF_bd⟩ := hQ_cl_cpt.exists_bound_of_continuousOn
    (hFtilde_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.continuousOn
  have hLF_Q : ∀ y ∈ (Q : Set _), ‖fderiv ℝ Ftilde y‖ ≤ max LF 0 := fun y hy ↦
    (hLF_bd y (subset_closure hy)).trans (le_max_left _ _)
  let u_pb_w1 : W1p volume Q 2 :=
    W1p.compL Ftilde (by simp : (2 : ℝ≥0∞) ≠ ⊤)
      (hFtilde_cd.differentiable (by simp)).differentiableOn
      Ftilde.injective.injOn hFtilde_maps hLF_Q hcF_pos
      (fun y hy ↦ hdetF y (subset_closure hy)) (u : W1p volume Ω 2)
  have hu_pb_mem : u_pb_w1 ∈ w1p0Submodule volume Q 2 :=
    W1p.compL_mem_w1p0Submodule_of_leftInvOn Ftilde (by simp : (2 : ℝ≥0∞) ≠ ⊤)
      (hFtilde_cd.differentiable (by simp)).differentiableOn
      Ftilde.injective.injOn hFtilde_maps hLF_Q hcF_pos
      (fun y hy ↦ hdetF y (subset_closure hy))
      hFtilde_inv_cd.continuous.continuousOn hFtilde_inv_maps
      (fun y _ ↦ Ftilde.symm_apply_apply y) u.2
  let utilde : W1p0 volume Q 2 := ⟨u_pb_w1, hu_pb_mem⟩
  have hw_cd : ContDiffOn ℝ ∞ w Q := hg_cd.comp hFtilde_cd.contDiffOn hFtilde_maps
  have hmap_Q : (volume.restrict (Q : Set _)).map Ftilde ≤ (ENNReal.ofReal cF)⁻¹ • μΩ :=
    map_restrict_le_smul_restrict_of_differentiableOn volume Q.isOpen
      (hFtilde_cd.differentiable (by simp)).differentiableOn Ftilde.injective.injOn hFtilde_maps
      hcF_pos (fun y hy ↦ hdetF y (subset_closure hy))
  have huw : (W1p.value (utilde : W1p volume Q 2) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Q : Set _)] w := by
    have hcomp_ae := ae_comp_of_map_absolutelyContinuous
      (hFtilde_cd.continuous.continuousOn.aemeasurable Q.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul hmap_Q) hug
    exact (W1p.value_compL_ae Ftilde (by simp : (2 : ℝ≥0∞) ≠ ⊤)
      (hFtilde_cd.differentiable (by simp)).differentiableOn
      Ftilde.injective.injOn hFtilde_maps hLF_Q hcF_pos
      (fun y hy ↦ hdetF y (subset_closure hy)) (u : W1p volume Ω 2)).trans hcomp_ae
  have hmemLp_pb : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp f 2 μΩ →
      MemLp (f ∘ Ftilde) 2 (volume.restrict (Q : Set _)) := fun {f} hf ↦ by
    have hsmul : MemLp f 2 ((volume.restrict (Q : Set _)).map Ftilde) :=
      (hf.smul_measure (ENNReal.inv_ne_top.mpr
        (ENNReal.ofReal_pos.mpr hcF_pos).ne')).mono_measure hmap_Q
    exact hsmul.comp_of_map
      (hFtilde_cd.continuous.continuousOn.aemeasurable Q.isOpen.measurableSet)
  have hmul_cont_Q : ∀ {αf f : EuclideanSpace ℝ (Fin d) → ℝ},
      Continuous αf → MemLp f 2 (volume.restrict (Q : Set _)) →
      MemLp (fun y ↦ αf y * f y) 2 (volume.restrict (Q : Set _)) := fun {αf f} hα hf ↦ by
    obtain ⟨Mα, hMα⟩ := hQ_cl_cpt.exists_bound_of_continuousOn hα.continuousOn
    refine (hf.norm.const_mul (max Mα 0)).mono'
      (hα.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hMα y (subset_closure hy)).trans (le_max_left _ _))
      (norm_nonneg _)
  have hd1w_mem : ∀ a : Fin d, MemLp (fun y ↦ fderiv ℝ w y (b a)) 2
      (volume.restrict (Q : Set _)) := fun a ↦ by
    have hsum : MemLp (fun y ↦ ∑ i : Fin d,
        ⟪fderiv ℝ Ftilde y (b a), b i⟫_ℝ * fderiv ℝ g (Ftilde y) (b i)) 2
        (volume.restrict (Q : Set _)) :=
      memLp_finset_sum_pt Finset.univ
        (fun i y ↦ ⟪fderiv ℝ Ftilde y (b a), b i⟫_ℝ * fderiv ℝ g (Ftilde y) (b i)) fun i _ ↦
        hmul_cont_Q
          (((hFtilde_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply
            continuous_const).inner continuous_const)
          (hmemLp_pb (hd1g_mem i))
    refine hsum.ae_eq ?_
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with y hy
    have hcomp := fderiv_comp y
      ((hg_cd.contDiffAt (Ω.isOpen.mem_nhds (hFtilde_maps hy))).differentiableAt (by simp))
      (hFtilde_cd.differentiable (by simp) y)
    rw [hcomp, ContinuousLinearMap.comp_apply]
    have hexp : fderiv ℝ Ftilde y (b a) =
        ∑ i : Fin d, ⟪fderiv ℝ Ftilde y (b a), b i⟫_ℝ • b i := by
      simpa [real_inner_comm] using (b.sum_repr' (fderiv ℝ Ftilde y (b a))).symm
    conv_rhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have hd2w_mem : ∀ a c' : Fin d, MemLp (fun y ↦ fderiv ℝ (fderiv ℝ w) y (b a) (b c')) 2
      (volume.restrict (Q : Set _)) := fun a c' ↦ by
    have ht1 : MemLp (fun y ↦ ∑ i : Fin d, ∑ j : Fin d,
        (⟪fderiv ℝ Ftilde y (b a), b i⟫_ℝ * ⟪fderiv ℝ Ftilde y (b c'), b j⟫_ℝ) *
          fderiv ℝ (fderiv ℝ g) (Ftilde y) (b i) (b j)) 2 (volume.restrict (Q : Set _)) :=
      memLp_finset_sum_pt Finset.univ
        (fun i y ↦ ∑ j : Fin d,
          (⟪fderiv ℝ Ftilde y (b a), b i⟫_ℝ * ⟪fderiv ℝ Ftilde y (b c'), b j⟫_ℝ) *
            fderiv ℝ (fderiv ℝ g) (Ftilde y) (b i) (b j)) fun i _ ↦
        memLp_finset_sum_pt Finset.univ
          (fun j y ↦ (⟪fderiv ℝ Ftilde y (b a), b i⟫_ℝ * ⟪fderiv ℝ Ftilde y (b c'), b j⟫_ℝ) *
            fderiv ℝ (fderiv ℝ g) (Ftilde y) (b i) (b j)) fun j _ ↦
          hmul_cont_Q
            ((((hFtilde_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply
              continuous_const).inner continuous_const).mul
              (((hFtilde_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply
                continuous_const).inner continuous_const))
            (hmemLp_pb (hd2g_mem i j))
    have ht2 : MemLp (fun y ↦ ∑ i : Fin d,
        ⟪fderiv ℝ (fderiv ℝ Ftilde) y (b a) (b c'), b i⟫_ℝ * fderiv ℝ g (Ftilde y) (b i)) 2
        (volume.restrict (Q : Set _)) :=
      memLp_finset_sum_pt Finset.univ
        (fun i y ↦ ⟪fderiv ℝ (fderiv ℝ Ftilde) y (b a) (b c'), b i⟫_ℝ *
          fderiv ℝ g (Ftilde y) (b i)) fun i _ ↦
        hmul_cont_Q
          ((((hFtilde_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right
            (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const |>.clm_apply
            continuous_const).inner continuous_const)
          (hmemLp_pb (hd1g_mem i))
    refine (ht1.add ht2).ae_eq ?_
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with y hy
    rw [Pi.add_apply, sndFDeriv_comp_apply Ω.isOpen hg_cd hFtilde_cd (hFtilde_maps hy) (b a) (b c')]
    congr 1
    · let v1 : EuclideanSpace ℝ (Fin d) := fderiv ℝ Ftilde y (b a)
      let v2 : EuclideanSpace ℝ (Fin d) := fderiv ℝ Ftilde y (b c')
      have hv1 : v1 = ∑ i : Fin d, ⟪v1, b i⟫_ℝ • b i := by
        simpa [real_inner_comm] using (b.sum_repr' v1).symm
      have hv2 : v2 = ∑ j : Fin d, ⟪v2, b j⟫_ℝ • b j := by
        simpa [real_inner_comm] using (b.sum_repr' v2).symm
      symm
      calc fderiv ℝ (fderiv ℝ g) (Ftilde y) v1 v2
          = fderiv ℝ (fderiv ℝ g) (Ftilde y) (∑ i : Fin d, ⟪v1, b i⟫_ℝ • b i) v2 :=
            congrArg (fun u ↦ fderiv ℝ (fderiv ℝ g) (Ftilde y) u v2) hv1
        _ = (∑ i : Fin d, ⟪v1, b i⟫_ℝ • fderiv ℝ (fderiv ℝ g) (Ftilde y) (b i)) v2 := by
            rw [map_sum]; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
        _ = ∑ i : Fin d, ⟪v1, b i⟫_ℝ * fderiv ℝ (fderiv ℝ g) (Ftilde y) (b i) v2 := by
            rw [FunLike.coe_sum, Finset.sum_apply]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply, smul_eq_mul]
        _ = ∑ i : Fin d, ∑ j : Fin d, (⟪v1, b i⟫_ℝ * ⟪v2, b j⟫_ℝ) *
              fderiv ℝ (fderiv ℝ g) (Ftilde y) (b i) (b j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            calc ⟪v1, b i⟫_ℝ * fderiv ℝ (fderiv ℝ g) (Ftilde y) (b i) v2
                = ⟪v1, b i⟫_ℝ * fderiv ℝ (fderiv ℝ g) (Ftilde y) (b i)
                    (∑ j : Fin d, ⟪v2, b j⟫_ℝ • b j) :=
                  congrArg (fun u ↦ ⟪v1, b i⟫_ℝ * fderiv ℝ (fderiv ℝ g) (Ftilde y) (b i) u) hv2
              _ = ∑ j : Fin d, (⟪v1, b i⟫_ℝ * ⟪v2, b j⟫_ℝ) *
                    fderiv ℝ (fderiv ℝ g) (Ftilde y) (b i) (b j) := by
                  rw [map_sum, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; ring
    · have hexp : fderiv ℝ (fderiv ℝ Ftilde) y (b a) (b c') =
          ∑ i : Fin d, ⟪fderiv ℝ (fderiv ℝ Ftilde) y (b a) (b c'), b i⟫_ℝ • b i := by
        simpa [real_inner_comm] using (b.sum_repr' (fderiv ℝ (fderiv ℝ Ftilde) y (b a) (b c'))).symm
      conv_rhs => rw [hexp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  exact ⟨utilde, hw_cd, huw, hd1w_mem, hd2w_mem⟩

/-- Pointwise chain-rule and Cauchy–Schwarz bound on `(-Δ(w₁ ∘ G) x + Δ(w₂ ∘ G) x)²` in terms of
the first and second partial derivatives of `w₁ - w₂` at `G x`. -/
private lemma laplacian_comp_sub_sq_le {d : ℕ}
    {Q : Opens (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hG : ContDiff ℝ ∞ G)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hw₁ : ContDiff ℝ ∞ w₁) (hw₂ : ContDiffOn ℝ ∞ w₂ Q)
    {x : EuclideanSpace ℝ (Fin d)} (hxQ : G x ∈ (Q : Set _))
    {A1 A2 : ℝ} (hA1_nn : 0 ≤ A1) (hA1 : ‖fderiv ℝ G x‖ ≤ A1)
    (hA2 : ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ A2) :
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    (Laplacian.laplacian (w₁ ∘ G) x - Laplacian.laplacian (w₂ ∘ G) x) ^ 2 ≤
      (((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + (d : ℝ))) * (max (A1 ^ 2) A2) ^ 2) *
        ((∑ a : Fin d, ∑ c' : Fin d,
            (fderiv ℝ (fderiv ℝ w₁) (G x) (b a) (b c') -
              fderiv ℝ (fderiv ℝ w₂) (G x) (b a) (b c')) ^ 2) +
         (∑ a : Fin d, (fderiv ℝ w₁ (G x) (b a) - fderiv ℝ w₂ (G x) (b a)) ^ 2)) := by
  intro b
  have hdf1 : DifferentiableAt ℝ (fderiv ℝ (w₁ ∘ G)) x :=
    ((hw₁.comp hG).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  have hcomp2_cd : ContDiffAt ℝ ∞ (w₂ ∘ G) x :=
    (hw₂.contDiffAt (Q.isOpen.mem_nhds hxQ)).comp x hG.contDiffAt
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ (w₂ ∘ G)) x :=
    (hcomp2_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiableAt (by simp)
  rw [laplacian_eq_sum_sndFDeriv b hdf1, laplacian_eq_sum_sndFDeriv b hdf2,
    ← Finset.sum_sub_distrib]
  have hterm_diff : ∀ i : Fin d,
      fderiv ℝ (fderiv ℝ (w₁ ∘ G)) x (b i) (b i) -
        fderiv ℝ (fderiv ℝ (w₂ ∘ G)) x (b i) (b i) =
      (∑ a : Fin d, ∑ c' : Fin d,
        (⟪fderiv ℝ G x (b i), b a⟫_ℝ * ⟪fderiv ℝ G x (b i), b c'⟫_ℝ) *
          (fderiv ℝ (fderiv ℝ w₁) (G x) (b a) (b c') -
            fderiv ℝ (fderiv ℝ w₂) (G x) (b a) (b c'))) +
      (∑ a : Fin d,
        ⟪fderiv ℝ (fderiv ℝ G) x (b i) (b i), b a⟫_ℝ *
          (fderiv ℝ w₁ (G x) (b a) - fderiv ℝ w₂ (G x) (b a))) := fun i ↦ by
    rw [sndFDeriv_comp_apply Q.isOpen hw₁.contDiffOn hG hxQ (b i) (b i),
      sndFDeriv_comp_apply Q.isOpen hw₂ hG hxQ (b i) (b i)]
    have hexp1 : fderiv ℝ G x (b i) = ∑ a : Fin d, ⟪fderiv ℝ G x (b i), b a⟫_ℝ • b a := by
      simpa [real_inner_comm] using (b.sum_repr' (fderiv ℝ G x (b i))).symm
    have hexp2 : fderiv ℝ (fderiv ℝ G) x (b i) (b i) =
        ∑ a : Fin d, ⟪fderiv ℝ (fderiv ℝ G) x (b i) (b i), b a⟫_ℝ • b a := by
      simpa [real_inner_comm] using (b.sum_repr' (fderiv ℝ (fderiv ℝ G) x (b i) (b i))).symm
    have hlin2 : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        fderiv ℝ (fderiv ℝ f) (G x) (fderiv ℝ G x (b i)) (fderiv ℝ G x (b i)) =
        ∑ a : Fin d, ∑ c' : Fin d,
          (⟪fderiv ℝ G x (b i), b a⟫_ℝ * ⟪fderiv ℝ G x (b i), b c'⟫_ℝ) *
            fderiv ℝ (fderiv ℝ f) (G x) (b a) (b c') := fun f ↦ by
      let v : EuclideanSpace ℝ (Fin d) := fderiv ℝ G x (b i)
      have hv : v = ∑ a : Fin d, ⟪v, b a⟫_ℝ • b a := hexp1
      calc fderiv ℝ (fderiv ℝ f) (G x) v v
          = fderiv ℝ (fderiv ℝ f) (G x) (∑ a : Fin d, ⟪v, b a⟫_ℝ • b a) v := by
              exact congrArg (fun u ↦ fderiv ℝ (fderiv ℝ f) (G x) u v) hv
        _ = (∑ a : Fin d, ⟪v, b a⟫_ℝ • fderiv ℝ (fderiv ℝ f) (G x) (b a)) v := by
              rw [map_sum]; congr 1
              exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
        _ = ∑ a : Fin d, ⟪v, b a⟫_ℝ * fderiv ℝ (fderiv ℝ f) (G x) (b a) v := by
              rw [FunLike.coe_sum, Finset.sum_apply]
              exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_apply, smul_eq_mul]
        _ = ∑ a : Fin d, ∑ c' : Fin d, (⟪v, b a⟫_ℝ * ⟪v, b c'⟫_ℝ) *
              fderiv ℝ (fderiv ℝ f) (G x) (b a) (b c') := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              calc ⟪v, b a⟫_ℝ * fderiv ℝ (fderiv ℝ f) (G x) (b a) v
                  = ⟪v, b a⟫_ℝ * fderiv ℝ (fderiv ℝ f) (G x) (b a)
                      (∑ c' : Fin d, ⟪v, b c'⟫_ℝ • b c') :=
                    congrArg (fun u ↦ ⟪v, b a⟫_ℝ * fderiv ℝ (fderiv ℝ f) (G x) (b a) u) hv
                _ = ∑ c' : Fin d, (⟪v, b a⟫_ℝ * ⟪v, b c'⟫_ℝ) *
                      fderiv ℝ (fderiv ℝ f) (G x) (b a) (b c') := by
                    rw [map_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun c' _ ↦ by rw [map_smul, smul_eq_mul]; ring
    have hlin1 : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        fderiv ℝ f (G x) (fderiv ℝ (fderiv ℝ G) x (b i) (b i)) =
        ∑ a : Fin d, ⟪fderiv ℝ (fderiv ℝ G) x (b i) (b i), b a⟫_ℝ * fderiv ℝ f (G x) (b a) :=
      fun f ↦ by
        conv_lhs => rw [hexp2]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hlin2 w₁, hlin2 w₂, hlin1 w₁, hlin1 w₂]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  simp_rw [hterm_diff]
  have hbi_norm : ∀ i : Fin d, ‖b i‖ = 1 := fun i ↦ b.orthonormal.1 i
  let M_c : ℝ := max (A1 ^ 2) A2
  have hcoef1 : ∀ (i a c' : Fin d),
      |⟪fderiv ℝ G x (b i), b a⟫_ℝ * ⟪fderiv ℝ G x (b i), b c'⟫_ℝ| ≤ M_c := fun i a c' ↦ by
    have h1 : ∀ u : Fin d, |⟪fderiv ℝ G x (b i), b u⟫_ℝ| ≤ A1 := fun u ↦
      calc |⟪fderiv ℝ G x (b i), b u⟫_ℝ|
          ≤ ‖fderiv ℝ G x (b i)‖ * ‖b u‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ G x‖ * ‖b i‖) * ‖b u‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ G x).le_opNorm _) (norm_nonneg _)
        _ = ‖fderiv ℝ G x‖ := by rw [hbi_norm i, hbi_norm u, mul_one, mul_one]
        _ ≤ A1 := hA1
    rw [abs_mul]
    exact (mul_le_mul (h1 a) (h1 c') (abs_nonneg _) hA1_nn).trans
      (by rw [← sq]; exact le_max_left _ _)
  have hcoef2 : ∀ (i a : Fin d),
      |⟪fderiv ℝ (fderiv ℝ G) x (b i) (b i), b a⟫_ℝ| ≤ M_c := fun i a ↦ by
    have h1 : |⟪fderiv ℝ (fderiv ℝ G) x (b i) (b i), b a⟫_ℝ| ≤ A2 :=
      calc |⟪fderiv ℝ (fderiv ℝ G) x (b i) (b i), b a⟫_ℝ|
          ≤ ‖fderiv ℝ (fderiv ℝ G) x (b i) (b i)‖ * ‖b a‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ G) x (b i)‖ * ‖b i‖) * ‖b a‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ G) x (b i)).le_opNorm _)
              (norm_nonneg _)
        _ ≤ ((‖fderiv ℝ (fderiv ℝ G) x‖ * ‖b i‖) * ‖b i‖) * ‖b a‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              ((fderiv ℝ (fderiv ℝ G) x).le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ G) x‖ := by rw [hbi_norm i, hbi_norm a, mul_one, mul_one, mul_one]
        _ ≤ A2 := hA2
    exact h1.trans (le_max_right _ _)
  let S2 : ℝ := ∑ a : Fin d, ∑ c' : Fin d,
    (fderiv ℝ (fderiv ℝ w₁) (G x) (b a) (b c') - fderiv ℝ (fderiv ℝ w₂) (G x) (b a) (b c')) ^ 2
  let S1 : ℝ := ∑ a : Fin d, (fderiv ℝ w₁ (G x) (b a) - fderiv ℝ w₂ (G x) (b a)) ^ 2
  have hterm_sq : ∀ i : Fin d,
      ((∑ a : Fin d, ∑ c' : Fin d,
          (⟪fderiv ℝ G x (b i), b a⟫_ℝ * ⟪fderiv ℝ G x (b i), b c'⟫_ℝ) *
            (fderiv ℝ (fderiv ℝ w₁) (G x) (b a) (b c') -
              fderiv ℝ (fderiv ℝ w₂) (G x) (b a) (b c'))) +
        (∑ a : Fin d,
          ⟪fderiv ℝ (fderiv ℝ G) x (b i) (b i), b a⟫_ℝ *
            (fderiv ℝ w₁ (G x) (b a) - fderiv ℝ w₂ (G x) (b a)))) ^ 2 ≤
      ((d : ℝ) ^ 2 + (d : ℝ)) * M_c ^ 2 * (S2 + S1) := fun i ↦ by
    have habs_le : |(∑ a : Fin d, ∑ c' : Fin d,
          (⟪fderiv ℝ G x (b i), b a⟫_ℝ * ⟪fderiv ℝ G x (b i), b c'⟫_ℝ) *
            (fderiv ℝ (fderiv ℝ w₁) (G x) (b a) (b c') -
              fderiv ℝ (fderiv ℝ w₂) (G x) (b a) (b c'))) +
        (∑ a : Fin d,
          ⟪fderiv ℝ (fderiv ℝ G) x (b i) (b i), b a⟫_ℝ *
            (fderiv ℝ w₁ (G x) (b a) - fderiv ℝ w₂ (G x) (b a)))| ≤
        M_c * ((∑ a : Fin d, ∑ c' : Fin d,
          |fderiv ℝ (fderiv ℝ w₁) (G x) (b a) (b c') -
            fderiv ℝ (fderiv ℝ w₂) (G x) (b a) (b c')|) +
          (∑ a : Fin d, |fderiv ℝ w₁ (G x) (b a) - fderiv ℝ w₂ (G x) (b a)|)) := by
      have h1 : |∑ a : Fin d, ∑ c' : Fin d,
          (⟪fderiv ℝ G x (b i), b a⟫_ℝ * ⟪fderiv ℝ G x (b i), b c'⟫_ℝ) *
            (fderiv ℝ (fderiv ℝ w₁) (G x) (b a) (b c') -
              fderiv ℝ (fderiv ℝ w₂) (G x) (b a) (b c'))| ≤
          M_c * ∑ a : Fin d, ∑ c' : Fin d,
            |fderiv ℝ (fderiv ℝ w₁) (G x) (b a) (b c') -
              fderiv ℝ (fderiv ℝ w₂) (G x) (b a) (b c')| := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c' _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hcoef1 i a c') (abs_nonneg _)
      have h2 : |∑ a : Fin d,
          ⟪fderiv ℝ (fderiv ℝ G) x (b i) (b i), b a⟫_ℝ *
            (fderiv ℝ w₁ (G x) (b a) - fderiv ℝ w₂ (G x) (b a))| ≤
          M_c * ∑ a : Fin d, |fderiv ℝ w₁ (G x) (b a) - fderiv ℝ w₂ (G x) (b a)| := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hcoef2 i a) (abs_nonneg _)
      calc _ ≤ _ + _ := abs_add_le _ _
        _ ≤ M_c * _ + M_c * _ := add_le_add h1 h2
        _ = _ := by ring
    let fsum : (Fin d × Fin d) ⊕ Fin d → ℝ := Sum.elim
      (fun p ↦ |fderiv ℝ (fderiv ℝ w₁) (G x) (b p.1) (b p.2) -
        fderiv ℝ (fderiv ℝ w₂) (G x) (b p.1) (b p.2)|)
      (fun a ↦ |fderiv ℝ w₁ (G x) (b a) - fderiv ℝ w₂ (G x) (b a)|)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset ((Fin d × Fin d) ⊕ Fin d)) (fun _ ↦ (1 : ℝ)) fsum
    have hsum1 : (∑ _ : (Fin d × Fin d) ⊕ Fin d, (1 : ℝ) ^ 2) = (d : ℝ) ^ 2 + (d : ℝ) := by
      simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, sq]
    have hsum_f : (∑ z : (Fin d × Fin d) ⊕ Fin d, (1 : ℝ) * fsum z) =
        (∑ a : Fin d, ∑ c' : Fin d,
          |fderiv ℝ (fderiv ℝ w₁) (G x) (b a) (b c') -
            fderiv ℝ (fderiv ℝ w₂) (G x) (b a) (b c')|) +
        (∑ a : Fin d, |fderiv ℝ w₁ (G x) (b a) - fderiv ℝ w₂ (G x) (b a)|) := by
      simp [fsum, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hsum_sq : (∑ z : (Fin d × Fin d) ⊕ Fin d, (fsum z) ^ 2) = S2 + S1 := by
      simp [fsum, S2, S1, Fintype.sum_sum_type, Fintype.sum_prod_type, sq_abs]
    rw [hsum1, hsum_f, hsum_sq] at hcs
    calc _ = |_| ^ 2 := (sq_abs _).symm
      _ ≤ (M_c * _) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ = M_c ^ 2 * (_ ^ 2) := mul_pow _ _ 2
      _ ≤ M_c ^ 2 * (((d : ℝ) ^ 2 + (d : ℝ)) * (S2 + S1)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by ring
  have hcs_i := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ ↦ (1 : ℝ))
    (fun i ↦ (∑ a : Fin d, ∑ c' : Fin d,
        (⟪fderiv ℝ G x (b i), b a⟫_ℝ * ⟪fderiv ℝ G x (b i), b c'⟫_ℝ) *
          (fderiv ℝ (fderiv ℝ w₁) (G x) (b a) (b c') -
            fderiv ℝ (fderiv ℝ w₂) (G x) (b a) (b c'))) +
      (∑ a : Fin d,
        ⟪fderiv ℝ (fderiv ℝ G) x (b i) (b i), b a⟫_ℝ *
          (fderiv ℝ w₁ (G x) (b a) - fderiv ℝ w₂ (G x) (b a))))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs_i
  calc _ ≤ (d : ℝ) * ∑ i : Fin d, _ ^ 2 := hcs_i
    _ ≤ (d : ℝ) * ∑ _i : Fin d, ((d : ℝ) ^ 2 + (d : ℝ)) * M_c ^ 2 * (S2 + S1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_sq i) (Nat.cast_nonneg _)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [M_c, S2, S1]
        ring

/-- Given an `H²(Q)` approximating sequence `wSeq → w = g ∘ Ftilde` vanishing on `∂Q`, push
forward and cut off outside `Ω` to obtain a smooth compactly supported complex function `φ`
vanishing on `∂Ω` approximating the complexified eigenfunction `eC` in the graph norm of `-Δ`. -/
private lemma pushforward_graph_approx {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Ftilde : EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))
    (hFtilde_cd : ContDiff ℝ ∞ Ftilde) (hFtilde_inv_cd : ContDiff ℝ ∞ Ftilde.symm)
    (hFtilde_maps : MapsTo Ftilde (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _)
      (Ω : Set _))
    (hFtilde_inv_maps : MapsTo Ftilde.symm (Ω : Set _)
      (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _))
    {eC : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {lam : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (heC_ae : (eC : EuclideanSpace ℝ (Fin d) → ℂ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ (g x : ℂ))
    (hg_mem : MemLp g 2 (volume.restrict (Ω : Set _)))
    (hΔg_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -Laplacian.laplacian g x = lam * g x)
    (hw_cd : ContDiffOn ℝ ∞ (g ∘ Ftilde) (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)))
    (hw_mem : MemLp (g ∘ Ftilde) 2
      (volume.restrict (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _)))
    (hd1w_mem : ∀ a : Fin d,
      MemLp (fun y ↦ fderiv ℝ (g ∘ Ftilde) y (EuclideanSpace.basisFun (Fin d) ℝ a))
        2 (volume.restrict (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _)))
    (hd2w_mem : ∀ a c' : Fin d,
      MemLp (fun y ↦ fderiv ℝ (fderiv ℝ (g ∘ Ftilde)) y
        (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c'))
        2 (volume.restrict (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _)))
    (wSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hwSeq_cd : ∀ N, ContDiff ℝ (⊤ : ℕ∞) (wSeq N))
    (hwSeq_fr : ∀ N, ∀ y ∈ frontier (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _),
      wSeq N y = 0)
    (hwSeq_L2 : Tendsto (fun N ↦
      ∫ y in (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _),
        (wSeq N y - (g ∘ Ftilde) y) ^ 2) atTop (𝓝 0))
    (hwSeq_d1 : ∀ a : Fin d, Tendsto (fun N ↦
      ∫ y in (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _),
        (fderiv ℝ (wSeq N) y (EuclideanSpace.basisFun (Fin d) ℝ a) -
          fderiv ℝ (g ∘ Ftilde) y (EuclideanSpace.basisFun (Fin d) ℝ a)) ^ 2) atTop (𝓝 0))
    (hwSeq_d2 : ∀ a c' : Fin d, Tendsto (fun N ↦
      ∫ y in (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _),
        (fderiv ℝ (fderiv ℝ (wSeq N)) y
          (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c') -
          fderiv ℝ (fderiv ℝ (g ∘ Ftilde)) y
          (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c')) ^ 2)
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
      HasCompactSupport φ ∧
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), φ x = 0) ∧
      ∃ (hφ : MemLp φ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (hΔφ : MemLp (fun x ↦ -Laplacian.laplacian φ x) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        ‖hφ.toLp φ - eC‖ < ε ∧
        ‖hΔφ.toLp (fun x ↦ -Laplacian.laplacian φ x) - (lam : ℂ) • eC‖ < ε := by
  let Q : Opens (EuclideanSpace ℝ (Fin d)) := openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let μΩ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Ω : Set _)
  let w : EuclideanSpace ℝ (Fin d) → ℝ := g ∘ Ftilde
  have hQ_cl_cpt : IsCompact (closure (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isBounded_openBox _ _).isCompact_closure
  have hΩ_cl_cpt : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hΩ_bdd.isCompact_closure
  obtain ⟨cFinv, hcFinv_pos, hdetFinv⟩ :=
    exists_det_fderiv_pos_on_isCompact Ftilde.symm hFtilde_inv_cd hFtilde_cd hΩ_cl_cpt
  have hmap_Ω : μΩ.map Ftilde.symm ≤ (ENNReal.ofReal cFinv)⁻¹ • volume.restrict (Q : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume Ω.isOpen
      (hFtilde_inv_cd.differentiable (by simp)).differentiableOn Ftilde.symm.injective.injOn
      hFtilde_inv_maps hcFinv_pos (fun x hx ↦ hdetFinv x (subset_closure hx))
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let Rcut : ℝ := max R₀ 0 + 1
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := Rcut
      rOut := Rcut + 1
      rIn_pos := by dsimp only [Rcut]; positivity
      rIn_lt_rOut := by linarith }
  have hΩ_ball : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) Rcut := fun x hx ↦ by
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp (hR₀ hx)).trans_lt
      (by dsimp only [Rcut]; linarith [le_max_left R₀ 0])
  let φR : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun N x ↦ χ x * wSeq N (Ftilde.symm x)
  have hφR_cd : ∀ N, ContDiff ℝ (⊤ : ℕ∞) (φR N) := fun N ↦
    χ.contDiff.mul ((hwSeq_cd N).comp hFtilde_inv_cd)
  have hφR_cs : ∀ N, HasCompactSupport (φR N) := fun N ↦ χ.hasCompactSupport.mul_right
  have hφR_fr : ∀ N, ∀ x ∈ frontier (Ω : Set _), φR N x = 0 := fun N x hx ↦ by
    have hfrQ : Ftilde.symm x ∈ frontier (Q : Set (EuclideanSpace ℝ (Fin d))) := by
      let H : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
        { toEquiv := Ftilde
          continuous_toFun := hFtilde_cd.continuous
          continuous_invFun := hFtilde_inv_cd.continuous }
      have himg : H '' (Q : Set _) = (Ω : Set _) := by
        ext z
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact hFtilde_maps hy,
          fun hz ↦ ⟨Ftilde.symm z, hFtilde_inv_maps hz, Ftilde.apply_symm_apply z⟩⟩
      rw [← himg, ← H.image_frontier] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have : Ftilde.symm x = y := by rw [← hyx]; exact Ftilde.symm_apply_apply y
      rw [this]; exact hy
    simp [φR, hwSeq_fr N _ hfrQ]
  have hpush_int : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, (∀ y, 0 ≤ h y) →
      IntegrableOn h (Q : Set _) →
      ∫ x in (Ω : Set _), h (Ftilde.symm x) ≤ cFinv⁻¹ * ∫ y in (Q : Set _), h y :=
    fun {h} hnn hint ↦ by
      have hqmp : QuasiMeasurePreserving Ftilde.symm μΩ (volume.restrict (Q : Set _)) :=
        ⟨hFtilde_inv_cd.continuous.measurable.aemeasurable,
          Measure.absolutelyContinuous_of_le_smul hmap_Ω⟩
      have hnn_eq : ∫ x in (Ω : Set _), h (Ftilde.symm x) =
          (∫⁻ x, ENNReal.ofReal (h (Ftilde.symm x)) ∂μΩ).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ hnn _)
          (hint.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
      have hnn_Q : ∫ y in (Q : Set _), h y =
          (∫⁻ y, ENNReal.ofReal (h y) ∂(volume.restrict (Q : Set _))).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hint.aestronglyMeasurable
      have hle_lin : ∫⁻ x, ENNReal.ofReal (h (Ftilde.symm x)) ∂μΩ ≤
          (ENNReal.ofReal cFinv)⁻¹ * ∫⁻ y, ENNReal.ofReal (h y) ∂(volume.restrict (Q : Set _)) := by
        have hmeas_ofReal : AEMeasurable (fun y ↦ ENNReal.ofReal (h y)) (μΩ.map Ftilde.symm) :=
          (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
            hint.aestronglyMeasurable.aemeasurable).mono_ac
              (Measure.absolutelyContinuous_of_le_smul hmap_Ω)
        rw [← lintegral_map' hmeas_ofReal hFtilde_inv_cd.continuous.measurable.aemeasurable]
        exact (lintegral_mono' hmap_Ω le_rfl).trans_eq (lintegral_smul_measure _ _)
      rw [hnn_eq, hnn_Q]
      have hfin_rhs : (ENNReal.ofReal cFinv)⁻¹ *
          ∫⁻ y, ENNReal.ofReal (h y) ∂(volume.restrict (Q : Set _)) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcFinv_pos).ne')
          ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mp hint.hasFiniteIntegral).ne
      have hto := ENNReal.toReal_mono hfin_rhs hle_lin
      rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hcFinv_pos.le] at hto
  have hφR_L2 : Tendsto (fun N ↦ ∫ x in (Ω : Set _), (φR N x - g x) ^ 2) atTop (𝓝 0) := by
    have hlim_L2 : Tendsto
        (fun N ↦ cFinv⁻¹ * ∫ y in (Q : Set _), (wSeq N y - w y) ^ 2) atTop (𝓝 0) := by
      rw [← mul_zero cFinv⁻¹]
      exact tendsto_const_nhds.mul hwSeq_L2
    refine squeeze_zero (fun N ↦ setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ ↦ sq_nonneg _)
      (fun N ↦ ?_) hlim_L2
    have hcongr : ∫ x in (Ω : Set _), (φR N x - g x) ^ 2 =
        ∫ x in (Ω : Set _), (wSeq N (Ftilde.symm x) - w (Ftilde.symm x)) ^ 2 := by
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
      have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hΩ_ball x hx))
      simp [φR, w, hχ1, Ftilde.apply_symm_apply x]
    rw [hcongr]
    have hint_Q : IntegrableOn (fun y ↦ (wSeq N y - w y) ^ 2) (Q : Set _) := by
      have hwSeqN_mem : MemLp (wSeq N) 2 (volume.restrict (Q : Set _)) :=
        (hwSeq_cd N).continuous.continuousOn.memLp_restrict_of_subset_isCompact
          hQ_cl_cpt Q.isOpen.measurableSet subset_closure 2
      exact (hwSeqN_mem.sub hw_mem).integrable_sq
    exact hpush_int (fun _ ↦ sq_nonneg _) hint_Q
  obtain ⟨M1_inv, hM1_inv⟩ := hΩ_cl_cpt.exists_bound_of_continuousOn
    (hFtilde_inv_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.continuousOn
  obtain ⟨M2_inv, hM2_inv⟩ := hΩ_cl_cpt.exists_bound_of_continuousOn
    ((hFtilde_inv_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right
      (m := (⊤ : ℕ∞)) (by simp)).continuous.continuousOn
  set A1 : ℝ := max M1_inv 0
  set A2 : ℝ := max M2_inv 0
  let C_lap : ℝ := ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + (d : ℝ))) * (max (A1 ^ 2) A2) ^ 2
  have hΔφR_L2 : Tendsto (fun N ↦ ∫ x in (Ω : Set _),
      (-Laplacian.laplacian (φR N) x - lam * g x) ^ 2) atTop (𝓝 0) := by
    have hrhs_lim : Tendsto (fun N ↦ (C_lap * cFinv⁻¹) *
        ((∑ a : Fin d, ∑ c' : Fin d, ∫ y in (Q : Set _),
            (fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') -
              fderiv ℝ (fderiv ℝ w) y (b a) (b c')) ^ 2) +
         (∑ a : Fin d, ∫ y in (Q : Set _),
            (fderiv ℝ (wSeq N) y (b a) - fderiv ℝ w y (b a)) ^ 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N ↦ ∑ a : Fin d, ∑ c' : Fin d, ∫ y in (Q : Set _),
          (fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') -
            fderiv ℝ (fderiv ℝ w) y (b a) (b c')) ^ 2) atTop (𝓝 0) :=
        tendsto_finset_sum_zero Finset.univ
          (fun a N ↦ ∑ c' : Fin d, ∫ y in (Q : Set _),
            (fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') -
              fderiv ℝ (fderiv ℝ w) y (b a) (b c')) ^ 2)
          fun a _ ↦ tendsto_finset_sum_zero Finset.univ
            (fun c' N ↦ ∫ y in (Q : Set _),
              (fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') -
                fderiv ℝ (fderiv ℝ w) y (b a) (b c')) ^ 2)
            fun c' _ ↦ hwSeq_d2 a c'
      have h2 : Tendsto (fun N ↦ ∑ a : Fin d, ∫ y in (Q : Set _),
          (fderiv ℝ (wSeq N) y (b a) - fderiv ℝ w y (b a)) ^ 2) atTop (𝓝 0) :=
        tendsto_finset_sum_zero Finset.univ
          (fun a N ↦ ∫ y in (Q : Set _),
            (fderiv ℝ (wSeq N) y (b a) - fderiv ℝ w y (b a)) ^ 2)
          fun a _ ↦ hwSeq_d1 a
      rw [← mul_zero (C_lap * cFinv⁻¹), ← add_zero (0 : ℝ)]
      exact tendsto_const_nhds.mul (h1.add h2)
    refine squeeze_zero (fun N ↦ setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ ↦ sq_nonneg _)
      (fun N ↦ ?_) hrhs_lim
    let H_Q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      (∑ a : Fin d, ∑ c' : Fin d,
          (fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') -
            fderiv ℝ (fderiv ℝ w) y (b a) (b c')) ^ 2) +
      (∑ a : Fin d, (fderiv ℝ (wSeq N) y (b a) - fderiv ℝ w y (b a)) ^ 2)
    have hI2 : ∀ a c' : Fin d, IntegrableOn (fun y ↦
        (fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') - fderiv ℝ (fderiv ℝ w) y (b a) (b c')) ^ 2)
        (Q : Set _) := fun a c' ↦
      ((((((hwSeq_cd N).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const |>.clm_apply
        continuous_const).continuousOn.memLp_restrict_of_subset_isCompact
        hQ_cl_cpt Q.isOpen.measurableSet subset_closure 2).sub (hd2w_mem a c')).integrable_sq
    have hI1 : ∀ a : Fin d, IntegrableOn (fun y ↦
        (fderiv ℝ (wSeq N) y (b a) - fderiv ℝ w y (b a)) ^ 2) (Q : Set _) := fun a ↦
      (((((hwSeq_cd N).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply
        continuous_const).continuousOn.memLp_restrict_of_subset_isCompact
        hQ_cl_cpt Q.isOpen.measurableSet subset_closure 2).sub (hd1w_mem a)).integrable_sq
    have hI2_sum : IntegrableOn (fun y ↦ ∑ a : Fin d, ∑ c' : Fin d,
        (fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') - fderiv ℝ (fderiv ℝ w) y (b a) (b c')) ^ 2)
        (Q : Set _) :=
      integrable_finset_sum_pt Finset.univ
        (fun a y ↦ ∑ c' : Fin d,
          (fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') - fderiv ℝ (fderiv ℝ w) y (b a) (b c')) ^ 2)
        fun a _ ↦ integrable_finset_sum_pt Finset.univ
          (fun c' y ↦ (fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') -
            fderiv ℝ (fderiv ℝ w) y (b a) (b c')) ^ 2) fun c' _ ↦ hI2 a c'
    have hI1_sum : IntegrableOn (fun y ↦ ∑ a : Fin d,
        (fderiv ℝ (wSeq N) y (b a) - fderiv ℝ w y (b a)) ^ 2) (Q : Set _) :=
      integrable_finset_sum_pt Finset.univ
        (fun a y ↦ (fderiv ℝ (wSeq N) y (b a) - fderiv ℝ w y (b a)) ^ 2) fun a _ ↦ hI1 a
    have hHQ_int : IntegrableOn H_Q (Q : Set _) := hI2_sum.add hI1_sum
    have hHQ_nn : ∀ y, 0 ≤ H_Q y := fun y ↦
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hLHS_int :
        IntegrableOn (fun x ↦ (-Laplacian.laplacian (φR N) x - lam * g x) ^ 2) (Ω : Set _) := by
      have h1 : MemLp (fun x ↦ -Laplacian.laplacian (φR N) x) 2 μΩ :=
        ((hφR_cd N).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuous_laplacian.neg.continuousOn
          |>.memLp_restrict_of_subset_isCompact hΩ_cl_cpt Ω.isOpen.measurableSet subset_closure 2
      exact (h1.sub (hg_mem.const_mul lam)).integrable_sq
    have hRHS_int : IntegrableOn (fun x ↦ C_lap * H_Q (Ftilde.symm x)) (Ω : Set _) := by
      have hcomp_int : IntegrableOn (fun x ↦ H_Q (Ftilde.symm x)) (Ω : Set _) := by
        have hsmul := (hHQ_int.smul_measure (ENNReal.inv_ne_top.mpr
          (ENNReal.ofReal_pos.mpr hcFinv_pos).ne')).mono_measure hmap_Ω
        exact hsmul.comp_measurable hFtilde_inv_cd.continuous.measurable
      exact hcomp_int.const_mul C_lap
    have hpt : ∀ x ∈ (Ω : Set _),
        (-Laplacian.laplacian (φR N) x - lam * g x) ^ 2 ≤ C_lap * H_Q (Ftilde.symm x) := by
      intro x hx
      have hχ_ev : φR N =ᶠ[𝓝 x] (wSeq N ∘ Ftilde.symm) := by
        filter_upwards [χ.eventuallyEq_one_of_mem_ball (hΩ_ball x hx)] with y hy
        simp [φR, hy]
      have hlap_eq : Laplacian.laplacian (φR N) x = Laplacian.laplacian (wSeq N ∘ Ftilde.symm) x :=
        (InnerProductSpace.laplacian_congr_nhds hχ_ev).self_of_nhds
      have hg_eq : g = w ∘ Ftilde.symm := funext fun z ↦ by simp [w, Ftilde.apply_symm_apply z]
      rw [← hΔg_eq x hx, hlap_eq]
      have hsub_sq : (-Laplacian.laplacian (wSeq N ∘ Ftilde.symm) x -
          -Laplacian.laplacian g x) ^ 2 =
          (Laplacian.laplacian (wSeq N ∘ Ftilde.symm) x -
            Laplacian.laplacian (w ∘ Ftilde.symm) x) ^ 2 := by
        rw [← hg_eq]; ring
      rw [hsub_sq]
      exact laplacian_comp_sub_sq_le hFtilde_inv_cd (hwSeq_cd N) hw_cd (hFtilde_inv_maps hx)
        (le_max_right _ _) ((hM1_inv x (subset_closure hx)).trans (le_max_left _ _))
        ((hM2_inv x (subset_closure hx)).trans (le_max_left _ _))
    have hmono := setIntegral_mono_on hLHS_int hRHS_int Ω.isOpen.measurableSet hpt
    rw [integral_const_mul] at hmono
    have hpush := hpush_int hHQ_nn hHQ_int
    have hClap_nn : 0 ≤ C_lap := by dsimp only [C_lap]; positivity
    have hHQ_expand : ∫ y in (Q : Set _), H_Q y =
        (∑ a : Fin d, ∑ c' : Fin d, ∫ y in (Q : Set _),
          (fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') -
            fderiv ℝ (fderiv ℝ w) y (b a) (b c')) ^ 2) +
        (∑ a : Fin d, ∫ y in (Q : Set _),
          (fderiv ℝ (wSeq N) y (b a) - fderiv ℝ w y (b a)) ^ 2) := by
      dsimp only [H_Q]
      rw [integral_add hI2_sum hI1_sum,
        integral_finset_sum_pt Finset.univ
          (fun a y ↦ ∑ c' : Fin d,
            (fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') -
              fderiv ℝ (fderiv ℝ w) y (b a) (b c')) ^ 2)
          (fun a _ ↦ integrable_finset_sum_pt Finset.univ
            (fun c' y ↦ (fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') -
              fderiv ℝ (fderiv ℝ w) y (b a) (b c')) ^ 2) fun c' _ ↦ hI2 a c'),
        integral_finset_sum_pt Finset.univ
          (fun a y ↦ (fderiv ℝ (wSeq N) y (b a) - fderiv ℝ w y (b a)) ^ 2)
          fun a _ ↦ hI1 a]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ integral_finset_sum_pt Finset.univ
        (fun c' y ↦ (fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') -
          fderiv ℝ (fderiv ℝ w) y (b a) (b c')) ^ 2) fun c' _ ↦ hI2 a c'
    calc ∫ x in (Ω : Set _), (-Laplacian.laplacian (φR N) x - lam * g x) ^ 2
        ≤ C_lap * ∫ x in (Ω : Set _), H_Q (Ftilde.symm x) := hmono
      _ ≤ C_lap * (cFinv⁻¹ * ∫ y in (Q : Set _), H_Q y) := mul_le_mul_of_nonneg_left hpush hClap_nn
      _ = (C_lap * cFinv⁻¹) * ∫ y in (Q : Set _), H_Q y := by ring
      _ = _ := by rw [hHQ_expand]
  rw [Metric.tendsto_atTop] at hφR_L2 hΔφR_L2
  obtain ⟨N₁, hN₁⟩ := hφR_L2 (ε ^ 2) (sq_pos_of_pos hε)
  obtain ⟨N₂, hN₂⟩ := hΔφR_L2 (ε ^ 2) (sq_pos_of_pos hε)
  let N := max N₁ N₂
  have h1_lt : ∫ x in (Ω : Set _), (φR N x - g x) ^ 2 < ε ^ 2 := by
    have h := hN₁ N (le_max_left N₁ N₂)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ ↦ sq_nonneg _)] at h
    exact h
  have h2_lt : ∫ x in (Ω : Set _), (-Laplacian.laplacian (φR N) x - lam * g x) ^ 2 < ε ^ 2 := by
    have h := hN₂ N (le_max_right N₁ N₂)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ ↦ sq_nonneg _)] at h
    exact h
  let φ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (φR N x : ℂ)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := Complex.ofRealCLM.contDiff.comp (hφR_cd N)
  have hφ_cs : HasCompactSupport φ := (hφR_cs N).comp_left Complex.ofReal_zero
  have hφ_fr : ∀ x ∈ frontier (Ω : Set _), φ x = 0 := fun x hx ↦ by simp [φ, hφR_fr N x hx]
  have hφ_mem : MemLp φ 2 μΩ :=
    hφ_cd.continuous.continuousOn.memLp_restrict_of_subset_isCompact
      hΩ_cl_cpt Ω.isOpen.measurableSet subset_closure 2
  have hΔφ_eq : ∀ x, Laplacian.laplacian φ x = (Laplacian.laplacian (φR N) x : ℂ) := fun x ↦ by
    have hc : ContDiffAt ℝ 2 (φR N) x :=
      ((hφR_cd N).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
    change Laplacian.laplacian (Complex.ofRealCLM ∘ φR N) x =
      (Complex.ofRealCLM ∘ Laplacian.laplacian (φR N)) x
    exact hc.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  have hΔφ_mem : MemLp (fun x ↦ -Laplacian.laplacian φ x) 2 μΩ :=
    (hφ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuous_laplacian.neg.continuousOn
      |>.memLp_restrict_of_subset_isCompact hΩ_cl_cpt Ω.isOpen.measurableSet subset_closure 2
  refine ⟨φ, hφ_cd, hφ_cs, hφ_fr, hφ_mem, hΔφ_mem, ?_, ?_⟩
  · have hnorm_sq : ‖hφ_mem.toLp φ - eC‖ ^ 2 = ∫ x in (Ω : Set _), (φR N x - g x) ^ 2 := by
      have h1 : ‖hφ_mem.toLp φ - eC‖ ^ 2 =
          (⟪hφ_mem.toLp φ - eC, hφ_mem.toLp φ - eC⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
      rw [h1, L2.inner_def]
      have hcomp := Complex.reCLM.integral_comp_comm
        (L2.integrable_inner (𝕜 := ℂ) (hφ_mem.toLp φ - eC) (hφ_mem.toLp φ - eC))
      rw [← Complex.reCLM_apply, ← hcomp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hφ_mem.toLp φ) eC, hφ_mem.coeFn_toLp, heC_ae]
        with x hsub hφx hekx
      rw [Complex.reCLM_apply, hsub, Pi.sub_apply, hφx, hekx, RCLike.inner_apply]
      simp [φ, sq]
    nlinarith [norm_nonneg (hφ_mem.toLp φ - eC)]
  · have hnorm_sq : ‖hΔφ_mem.toLp (fun x ↦ -Laplacian.laplacian φ x) - (lam : ℂ) • eC‖ ^ 2 =
        ∫ x in (Ω : Set _), (-Laplacian.laplacian (φR N) x - lam * g x) ^ 2 := by
      have h1 : ‖hΔφ_mem.toLp (fun x ↦ -Laplacian.laplacian φ x) - (lam : ℂ) • eC‖ ^ 2 =
          (⟪hΔφ_mem.toLp (fun x ↦ -Laplacian.laplacian φ x) - (lam : ℂ) • eC,
            hΔφ_mem.toLp (fun x ↦ -Laplacian.laplacian φ x) - (lam : ℂ) • eC⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
      rw [h1, L2.inner_def]
      have hcomp := Complex.reCLM.integral_comp_comm
        (L2.integrable_inner (𝕜 := ℂ)
          (hΔφ_mem.toLp (fun x ↦ -Laplacian.laplacian φ x) - (lam : ℂ) • eC)
          (hΔφ_mem.toLp (fun x ↦ -Laplacian.laplacian φ x) - (lam : ℂ) • eC))
      rw [← Complex.reCLM_apply, ← hcomp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
        (hΔφ_mem.toLp (fun x ↦ -Laplacian.laplacian φ x)) ((lam : ℂ) • eC),
        hΔφ_mem.coeFn_toLp, Lp.coeFn_smul (lam : ℂ) eC, heC_ae] with x hsub hΔx hsmul hekx
      rw [Complex.reCLM_apply, hsub, Pi.sub_apply, hΔx, hsmul, Pi.smul_apply, smul_eq_mul,
        hekx, hΔφ_eq x, RCLike.inner_apply]
      simp [sq]
    nlinarith [norm_nonneg (hΔφ_mem.toLp (fun x ↦ -Laplacian.laplacian φ x) - (lam : ℂ) • eC)]

/-- For constant unit weight `ρ = 1`, `weightedValueL` coincides with `W1p.value`. -/
private lemma weightedValueL_one_eq_value {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (z : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2) :
    weightedValueL (Omega := Ω) (fun _ ↦ (1 : ℝ)) continuous_const 1
      (zero_lt_one.le.trans le_rfl) (fun _ _ ↦ le_rfl) z = W1p.value z.1 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_weightedValueL (Omega := Ω) (fun _ ↦ (1 : ℝ)) continuous_const 1
    (zero_lt_one.le.trans le_rfl) (fun _ _ ↦ le_rfl) z] with x hx
  rw [hx, Real.sqrt_one, one_mul]

/-- Replacing `scalarEllipticMatrix (fun _ ↦ 1)` with `fun _ ↦ 1` in `energyFormH1`. -/
private lemma energyFormH1_scalarEllipticMatrix_one {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2) :
    energyFormH1 (scalarEllipticMatrix (fun _ ↦ (1 : ℝ))) 0 0 u v =
      energyFormH1 (fun _ ↦ 1) 0 0 u v := by
  have hsc : scalarEllipticMatrix (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) =
      fun _ ↦ 1 := funext fun x ↦ by rw [scalarEllipticMatrix_def, one_smul]
  exact congrFun (congrFun (congrFun (congrFun (congrArg energyFormH1 hsc) 0) 0) u) v

/-- Rewrite `lam * ⟪f, g⟫_ℝ` on `L²(Ω)` as the Bochner integral
`∫ x in Ω, (lam * 1 * f x) * g x`. -/
private lemma mul_inner_L2_eq_integral {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))} (lam : ℝ)
    (f g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))) :
    lam * ⟪f, g⟫_ℝ = ∫ x in Ω, (lam * (1 : ℝ) * f x) * g x := by
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring

/-- Unweighted specialization of `exists_weighted_dirichlet_eigenbasis` for an abstract bounded
nonempty open set `Ω`, keeping `Ω` opaque during `energyFormH1` and `weightedValueL` rewrites. -/
private lemma exists_unweighted_dirichlet_eigenbasis {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))).Nonempty) :
    ∃ (basisR : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))))
      (lam : ℕ → ℝ)
      (u : ℕ → W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2),
      (∀ k, 0 < lam k) ∧
      (∀ k, W1p.value (u k).1 = basisR k) ∧
      (∀ (k : ℕ) (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2),
        energyFormH1 (fun _ ↦ 1) 0 0 (u k).1 v.1 =
          lam k * ⟪W1p.value (u k).1, W1p.value v.1⟫_ℝ) ∧
      (∀ (k : ℕ) (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2),
        energyFormH1 (scalarEllipticMatrix (fun _ ↦ (1 : ℝ))) 0 0 (u k).1 v.1 =
          ∫ x in Ω, (lam k * (1 : ℝ) * W1p.value (u k).1 x) * W1p.value v.1 x) := by
  have hspec := exists_weighted_dirichlet_eigenbasis (Omega := Ω) hΩ_bdd hΩ_ne
    (σ := fun _ ↦ (1 : ℝ)) (ρ := fun _ ↦ (1 : ℝ))
    (lam_σ := 1) (Lam_σ := 1) (ρ_min := 1) (ρ_max := 1)
    continuous_const continuous_const zero_lt_one le_rfl zero_lt_one le_rfl
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
  rcases hspec with ⟨basisR, lam, u, hlam0, hlam_mono, _, hu_val, hu_weak, _⟩
  have hu_weak' : ∀ (k : ℕ) (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k).1 v.1 =
        lam k * ⟪W1p.value (u k).1, W1p.value v.1⟫_ℝ :=
    fun k v ↦
      ((energyFormH1_scalarEllipticMatrix_one (u k).1 v.1).symm.trans (hu_weak k v)).trans
        (congrArg (lam k * ·)
          (congrArg₂ (inner ℝ) (weightedValueL_one_eq_value (u k)) (weightedValueL_one_eq_value v)))
  exact ⟨basisR, lam, u,
    fun k ↦ lt_of_lt_of_le hlam0 (hlam_mono (Nat.zero_le k)),
    fun k ↦ (weightedValueL_one_eq_value (u k)).symm.trans (hu_val k),
    hu_weak',
    fun k v ↦ (energyFormH1_scalarEllipticMatrix_one (u k).1 v.1).trans
      ((hu_weak' k v).trans (mul_inner_L2_eq_integral (lam k) (W1p.value (u k).1)
        (W1p.value v.1)))⟩

/-- **Dirichlet Laplacian eigenbasis with smooth boundary-vanishing graph-norm approximants on
smooth curvilinear cubes ($d \ge 2$)**: under standard Lean axioms, for every dimension `d ≥ 2` and
global `C^∞` diffeomorphism `F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)`, there exists a Hilbert
basis `e` of `L²(F '' (0, 1)^d, ℂ)` with strictly positive eigenvalues `lam k > 0` such that each
eigenfunction `e k` is approximable in the graph norm of `-Δ` by smooth compactly supported
functions `φ : ℝ^d → ℂ` vanishing on `frontier (F '' (0, 1)^d)`. -/
theorem exists_dirichletLaplacian_eigenbasis_curvilinearCube_highDim
    {d : ℕ} (hd : 2 ≤ d)
    (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm) :
    ∃ (e : HilbertBasis ℕ ℂ
        (Lp ℂ 2 (volume.restrict (F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1}))))
      (lam : ℕ → ℝ),
      (∀ k : ℕ, 0 < lam k) ∧
      (∀ (k : ℕ) (ε : ℝ), 0 < ε →
        ∃ φ : EuclideanSpace ℝ (Fin d) → ℂ,
          ContDiff ℝ (⊤ : ℕ∞) φ ∧
          HasCompactSupport φ ∧
          (∀ x ∈ frontier (F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1}),
            φ x = 0) ∧
          ∃ (hφ : MemLp φ 2
              (volume.restrict (F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1})))
            (hΔφ : MemLp (fun x ↦ -Laplacian.laplacian φ x) 2
              (volume.restrict (F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1}))),
            ‖hφ.toLp φ - e k‖ < ε ∧
            ‖hΔφ.toLp (fun x ↦ -Laplacian.laplacian φ x) - (lam k : ℂ) • e k‖ < ε) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let Q : Opens (EuclideanSpace ℝ (Fin (m + 1))) := openBox (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)
  let Ftilde : EuclideanSpace ℝ (Fin (m + 1)) ≃ EuclideanSpace ℝ (Fin (m + 1)) :=
    (WithLp.equiv 2 (Fin (m + 1) → ℝ)).trans F
  have hFtilde_cd : ContDiff ℝ ∞ Ftilde :=
    hF.comp (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).toContinuousLinearMap.contDiff
  have hFtilde_inv_cd : ContDiff ℝ ∞ Ftilde.symm :=
    (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap.contDiff.comp hFinv
  let Ωset : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    F '' {η : Fin (m + 1) → ℝ | ∀ j : Fin (m + 1), η j ∈ Set.Ioo (0 : ℝ) 1}
  have hΩ_open : IsOpen Ωset := by
    have hEq : Ωset = F.symm ⁻¹' (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Ioo (0 : ℝ) 1) := by
      ext x
      simp only [Ωset, Set.mem_image, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨by rintro ⟨η, hη, rfl⟩; simpa using hη, fun hx ↦ ⟨F.symm x, hx, F.apply_symm_apply x⟩⟩
    rw [hEq]
    exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage hFinv.continuous
  let Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Ωset, hΩ_open⟩
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
    have hsub : Ωset ⊆ F '' (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1) := by
      rintro x ⟨η, hη, rfl⟩; exact ⟨η, fun j _ ↦ Set.Ioo_subset_Icc_self (hη j), rfl⟩
    exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image hF.continuous).isBounded.subset hsub
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))).Nonempty :=
    ⟨F (fun _ ↦ (1 / 2 : ℝ)), fun _ ↦ (1 / 2 : ℝ), fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩
  have hFtilde_maps : MapsTo Ftilde (Q : Set _) (Ω : Set _) := fun y hy ↦
    ⟨WithLp.equiv 2 (Fin (m + 1) → ℝ) y, fun j ↦ (mem_openBox_iff _ _ y).mp hy j, rfl⟩
  have hFtilde_inv_maps : MapsTo Ftilde.symm (Ω : Set _) (Q : Set _) := by
    rintro x ⟨η, hη, rfl⟩
    have h1 : Ftilde.symm (F η) = (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm η := by
      dsimp only [Ftilde]; simp
    rw [h1]
    exact (mem_openBox_iff _ _ _).mpr fun j ↦ hη j
  obtain ⟨basisR, lam, u, hlam_pos, hu_val', hu_weak', hu_int⟩ :=
    exists_unweighted_dirichlet_eigenbasis hΩ_bdd hΩ_ne
  obtain ⟨eC, heC_ae⟩ := complexify_hilbertBasis basisR
  refine ⟨eC, lam, hlam_pos, fun k ε hε ↦ ?_⟩
  obtain ⟨g, B_bd, _, hg_cd, hug, hg_bd⟩ :=
    exists_contDiffOn_and_abs_le_of_weighted_eigen hΩ_bdd contDiff_const contDiff_const
      zero_lt_one le_rfl zero_le_one (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun _ _ ↦ by norm_num) (hu_int k)
  have hd2g_mem := memLp_sndFDeriv_of_dirichlet_eigenfun_curvilinearCube hd F hF hFinv
    (Ω := Ω) rfl (hlam_pos k) (hu_weak' k) hg_cd hug hg_bd
  have hΔg_eq := eigenfun_neg_laplacian_eq hΩ_bdd (hu_weak' k) hg_cd hug hd2g_mem
  have hd1g_mem := eigenfun_d1_memLp hΩ_bdd hg_cd hug
  obtain ⟨utilde, hw_cd, huw, hd1w_mem, hd2w_mem⟩ :=
    pullback_h2_on_unitCube Ftilde hFtilde_cd hFtilde_inv_cd hFtilde_maps hFtilde_inv_maps
      hg_cd hug hd1g_mem hd2g_mem
  obtain ⟨wSeq, hwSeq_cd, hwSeq_fr, hwSeq_L2, hwSeq_d1, hwSeq_d2⟩ :=
    exists_unitCube_sine_h2_approx (by omega : 1 ≤ m + 1) hw_cd huw hd1w_mem hd2w_mem
  have heC_g : (eC k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ (g x : ℂ) := by
    have hbk_g : (basisR k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] g := by
      rw [← hu_val' k]; exact hug
    filter_upwards [heC_ae k, hbk_g] with x h1 h2
    rw [h1, h2]
  have hg_mem : MemLp g 2 (volume.restrict (Ω : Set _)) :=
    (Lp.memLp (W1p.value (u k : W1p volume Ω 2))).ae_eq hug
  have hw_mem : MemLp (g ∘ Ftilde) 2 (volume.restrict (Q : Set _)) :=
    (Lp.memLp (W1p.value (utilde : W1p volume Q 2))).ae_eq huw
  exact pushforward_graph_approx hΩ_bdd Ftilde hFtilde_cd hFtilde_inv_cd hFtilde_maps
    hFtilde_inv_maps heC_g hg_mem hΔg_eq hw_cd hw_mem hd1w_mem hd2w_mem
    wSeq hwSeq_cd hwSeq_fr hwSeq_L2 hwSeq_d1 hwSeq_d2 hε

end CurvilinearCubeBasis

end PaperLib
