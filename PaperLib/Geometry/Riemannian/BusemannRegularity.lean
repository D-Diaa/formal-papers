/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BarrierLaplacian
public import TauCeti.Analysis.PDE.Regularity.Smooth

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic

/-!
# Smoothness, Harmonicity, and Parallel Gradient of Busemann Functions

Elliptic regularity and Bochner identity for Busemann functions on a complete connected
boundaryless `C^∞` Riemannian manifold of dimension `n + 1` with `Ric ≥ 0` containing a geodesic
line:

* Variable-coefficient Green's identity and `H¹` boundary comparison for divergence-form elliptic
  operators `div(a ∇u)` with `C¹` coefficients `a`.
* Exterior-sphere Gaussian barriers establishing continuous attainment of Dirichlet boundary data
  for weak solutions on coordinate balls.
* Smoothness and harmonicity of locally Lipschitz barrier-harmonic functions (combining the weak
  Dirichlet problem, interior `C^∞` regularity, exterior barriers, and the barrier minimum
  principle).
* Smoothness, harmonicity, unit-length gradient `‖∇b₊‖ = 1`, and parallel gradient `∇(∇b₊) = 0`
  for the Busemann function `b₊` of a geodesic line via Bochner's formula.

## Main declarations
* `TauCeti.contMDiffAt_and_laplaceBeltrami_eq_zero_of_isBarrierSuperharmonic_of_lipschitz`:
  any locally Lipschitz function that is both barrier-superharmonic and barrier-subharmonic is
  `C^∞` and harmonic.
* `TauCeti.contMDiff_busemannFun_and_laplaceBeltrami_eq_zero`: `b₊` is `C^∞` and `Δ b₊ = 0`.
* `TauCeti.norm_mgradient_busemannFun_eq_one`: `‖∇b₊‖ = 1` everywhere.
* `TauCeti.leviCivitaConnection_mgradient_busemannFun_eq_zero`: `∇(∇b₊) = 0` everywhere.
-/

public noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Filter Function InnerProductSpace Manifold
open MeasureTheory Metric Module Set TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal
open scoped RealInnerProductSpace Topology

namespace TauCeti

/-! ### 1. Variable-coefficient Green's identity and Sobolev boundary comparison -/

section VariableElliptic

variable {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

private theorem matrixBilinearForm_basisFun_apply (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) (i : ι) :
    matrixBilinearForm A (EuclideanSpace.basisFun ι ℝ i) v = ∑ j, A i j * v j := by
  classical
  rw [matrixBilinearForm_apply, EuclideanSpace.basisFun_apply]
  simp only [dotProduct, Matrix.mulVec]
  rw [Finset.sum_eq_single i]
  · change (EuclideanSpace.single i (1 : ℝ)) i * _ = _
    simp only [PiLp.single_apply, ite_true, one_mul]
  · intro k _ hki
    have h0 : (EuclideanSpace.single i (1 : ℝ)) k = 0 := by simp [hki]
    change (EuclideanSpace.single i (1 : ℝ)) k * _ = 0
    rw [h0, zero_mul]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem contDiffOn_matrixBilinearForm_basisFun_gradient
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega)
    (hg : ContDiffOn ℝ 2 g Omega) (i : ι) :
    ContDiffOn ℝ 1 (fun y ↦ matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i) (∇ g y))
      Omega := by
  have hgrad : ContDiffOn ℝ 1 (∇ g) Omega :=
    (toDual ℝ (EuclideanSpace ℝ ι)).symm.contDiff.comp_contDiffOn
      (hg.fderiv_of_isOpen Omega.isOpen (by norm_num))
  have hfun : (fun y ↦ matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i) (∇ g y)) =
      fun y ↦ ∑ j, a y i j * (∇ g y) j :=
    funext fun y ↦ matrixBilinearForm_basisFun_apply (a y) (∇ g y) i
  rw [hfun]
  refine ContDiffOn.sum fun j _ ↦ (ha i j).mul ?_
  exact (EuclideanSpace.proj j).contDiff.comp_contDiffOn hgrad

private theorem continuousOn_divMatrixGradient_var {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {g : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega)
    (hg : ContDiffOn ℝ 2 g Omega) :
    ContinuousOn (divMatrixGradient a g) Omega := by
  have hdef : divMatrixGradient a g = fun x ↦
      ∑ i, lineDeriv ℝ (fun y ↦ matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i) (∇ g y))
        x (EuclideanSpace.basisFun ι ℝ i) :=
    funext fun x ↦ divMatrixGradient_def a g x
  rw [hdef]
  refine continuousOn_finsetSum _ fun i _ ↦ ?_
  have hi := contDiffOn_matrixBilinearForm_basisFun_gradient ha hg i
  exact ((hi.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
    (continuousOn_const (c := EuclideanSpace.basisFun ι ℝ i))).congr fun x hx ↦
      ((hi.differentiableOn one_ne_zero).differentiableAt
        (Omega.isOpen.mem_nhds hx)).lineDeriv_eq_fderiv

private theorem integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient_var
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega)
    (hg : ContDiffOn ℝ 2 g Omega) (φ : 𝓓(Omega, ℝ)) :
    ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x) ∂mu =
      -∫ x, φ x * divMatrixGradient a g x ∂mu := by
  let b := EuclideanSpace.basisFun ι ℝ
  let q : ι → EuclideanSpace ℝ ι → ℝ := fun i y ↦ matrixBilinearForm (a y) (b i) (∇ g y)
  have hq : ∀ i, ContDiffOn ℝ 1 (q i) Omega :=
    fun i ↦ contDiffOn_matrixBilinearForm_basisFun_gradient ha hg i
  have hqd : ∀ i, LocallyIntegrableOn (fun x ↦ lineDeriv ℝ (q i) x (b i)) Omega mu := fun i ↦
    (((hq i).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
      continuousOn_const).congr (fun x hx ↦
        ((hq i).differentiableOn one_ne_zero |>.differentiableAt
          (Omega.isOpen.mem_nhds hx)).lineDeriv_eq_fderiv)
      |>.locallyIntegrableOn Omega.isOpen.measurableSet
  have hqweak : ∀ i, HasWeakLineDerivOn mu Omega (q i)
      (fun x ↦ lineDeriv ℝ (q i) x (b i)) (b i) := fun i ↦
    hasWeakLineDerivOn_of_hasLineDerivAt
      ((hq i).continuousOn.locallyIntegrableOn Omega.isOpen.measurableSet) (hqd i)
      (fun x hx ↦ ((hq i).differentiableOn one_ne_zero |>.differentiableAt
        (Omega.isOpen.mem_nhds hx)).lineDifferentiableAt.hasLineDerivAt)
  calc
    ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x) ∂mu
      = ∑ i, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (b i) * q i x ∂mu := by
        have hint : ∀ i, Integrable
            (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (b i) * q i x) mu := fun i ↦ by
          simpa only [smul_eq_mul] using
            integrable_lineDeriv_smul_of_locallyIntegrableOn (hqweak i).locallyIntegrableOn φ (b i)
        rw [← integral_finsetSum _ (fun i _ ↦ hint i)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hφd : ∀ v, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x v =
            fderiv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x v := fun v ↦
          (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
        simpa only [hφd, ← inner_gradient_left] using
          (sum_inner_mul_matrixBilinearForm (A := a x)
            (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x)).symm
    _ = -∫ x, φ x * divMatrixGradient a g x ∂mu := by
        simp_rw [← smul_eq_mul, (hqweak _).integral_lineDeriv_smul_eq_neg_integral_smul φ]
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _
          (fun i _ ↦ φ.integrable_smul (hqd i))]
        refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
        dsimp only
        rw [divMatrixGradient_def, smul_eq_mul, Finset.mul_sum]
        simp only [smul_eq_mul, b, q]

private theorem energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient_var
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega)
    (hg : ContDiffOn ℝ 2 g Omega) {u : W1p mu Omega 2}
    (hug : W1p.value u =ᵐ[mu.restrict Omega] g) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      -∫ x in Omega, φ x * divMatrixGradient a g x ∂mu := by
  have hweak := (W1p.hasWeakFDerivOn u).congr_ae hug
  have hderiv := hweak.ae_eq (hasWeakFDerivOn_gradient_of_contDiffOn
    (μ := mu) (hg.of_le one_le_two))
  have hgrad : W1p.gradient u =ᵐ[mu.restrict Omega] ∇ g :=
    hderiv.mono fun x hx ↦ innerSL_inj.mp hx
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc
    ∫ x in Omega, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x) (W1p.gradient u x) ∂mu =
        ∫ x in Omega, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
          (∇ g x) ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad, gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx hφx
      rw [W1p.gradient_ofTestFunctionₗ, hφx, hx]
    _ = ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x) ∂mu :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [gradient_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), map_zero, zero_apply]
    _ = -∫ x, φ x * divMatrixGradient a g x ∂mu :=
      integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient_var ha hg φ
    _ = -∫ x in Omega, φ x * divMatrixGradient a g x ∂mu := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ by simp [φ.zero_on_compl hx])]

private theorem divMatrixGradient_eq_zero_of_forall_energyFormH1_eq_zero_var
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega)
    (hg : ContDiffOn ℝ 2 g Omega) {u : W1p mu Omega 2}
    (hug : W1p.value u =ᵐ[mu.restrict Omega] g)
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) = 0) :
    ∀ x ∈ Omega, divMatrixGradient a g x = 0 := by
  have hD := continuousOn_divMatrixGradient_var ha hg
  have hDl : LocallyIntegrableOn (divMatrixGradient a g) Omega mu :=
    hD.locallyIntegrableOn Omega.isOpen.measurableSet
  have hzero : ∀ᵐ x ∂mu, x ∈ Omega → divMatrixGradient a g x = 0 := by
    refine Omega.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hDl
      fun φ hφ hφc hφs ↦ ?_
    let ψ : 𝓓(Omega, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    have he := energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient_var ha hg hug ψ
    rw [hu ψ, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ by simp [ψ.zero_on_compl hx])] at he
    have hψ : (ψ : EuclideanSpace ℝ ι → ℝ) = φ := TestFunction.coe_mk
    simp only [hψ] at he
    simpa only [smul_eq_mul] using neg_eq_zero.mp he.symm
  have hae : divMatrixGradient a g =ᵐ[mu.restrict Omega] 0 :=
    (ae_restrict_iff' Omega.isOpen.measurableSet).2 hzero
  exact Measure.eqOn_open_of_ae_eq hae Omega.isOpen hD continuousOn_const

private theorem energyFormH1_eq_neg_setIntegral_divMatrixGradient_of_mem_w1p0
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega)
    (hg : ContDiffOn ℝ 2 g Omega) {u : W1p mu Omega 2}
    (hug : W1p.value u =ᵐ[mu.restrict Omega] g)
    (hDlp : MemLp (fun x ↦ -divMatrixGradient a g x) 2 (mu.restrict Omega))
    (v : W1p0 mu Omega 2) :
    energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, (-divMatrixGradient a g x) * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  let fLp : Lp ℝ 2 (mu.restrict Omega) := hDlp.toLp (fun x ↦ -divMatrixGradient a g x)
  have hf_ae : (fLp : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ -divMatrixGradient a g x := hDlp.coeFn_toLp
  have hall : ∀ v' : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v' : W1p mu Omega 2) =
      ∫ x in Omega, fLp x * W1p.value (v' : W1p mu Omega 2) x ∂mu := by
    refine (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff fLp u).2 fun φ ↦ ?_
    change energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) = _
    rw [energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient_var ha hg hug φ,
      ← integral_neg]
    refine integral_congr_ae (hf_ae.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx]
    ring
  rw [hall v]
  exact integral_congr_ae (hf_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])

private theorem posPart_sub_mem_w1p0Submodule_of_le_on_frontier
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {w U V : W1p volume Omega 2}
    (hwU : w - U ∈ w1p0Submodule volume Omega 2)
    {u_c v : EuclideanSpace ℝ ι → ℝ}
    (hU : W1p.value U =ᵐ[volume.restrict Omega] u_c)
    (hV : W1p.value V =ᵐ[volume.restrict Omega] v)
    (hu_c : ContinuousOn u_c (closure (Omega : Set (EuclideanSpace ℝ ι))))
    (hv : ContinuousOn v (closure (Omega : Set (EuclideanSpace ℝ ι))))
    (hfr : ∀ z ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)), u_c z ≤ v z) :
    W1p.posPart (by norm_num) (w - V) ∈ w1p0Submodule volume Omega 2 := by
  have hclosed : IsClosed {y : W1p volume Omega 2 |
      W1p.posPart (by norm_num) (y + (U - V)) ∈ w1p0Submodule volume Omega 2} :=
    (w1p0Submodule volume Omega 2).isClosed.preimage
      ((W1p.continuous_posPart (by norm_num)).comp (continuous_id.add continuous_const))
  have hsub : w - V = (w - U) + (U - V) := by abel
  rw [hsub]
  refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hwU
  let g : EuclideanSpace ℝ ι → ℝ := fun z ↦ max (φ z + (u_c z - v z)) 0
  have hg_cont : ContinuousOn g (closure (Omega : Set (EuclideanSpace ℝ ι))) :=
    (φ.contDiff.continuous.continuousOn.add (hu_c.sub hv)).sup continuousOn_const
  have hg_zero : ∀ z ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)), g z = 0 := fun z hz ↦ by
    have hnot : z ∉ (Omega : Set (EuclideanSpace ℝ ι)) := fun hmem ↦
      hz.2 (Omega.isOpen.interior_eq.symm ▸ hmem)
    have hφ0 : φ z = 0 := φ.zero_on_compl hnot
    have hle := hfr z hz
    dsimp only [g]
    rw [hφ0, zero_add, max_eq_right (sub_nonpos.mpr hle)]
  have hval_ae : W1p.value (W1p.posPart (by norm_num)
      (W1p.ofTestFunctionₗ volume Omega 2 φ + (U - V))) =ᵐ[volume.restrict Omega] g := by
    rw [W1p.value_posPart]
    filter_upwards
      [Lp.coeFn_posPart (W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ + (U - V))),
      W1p.value_add_ae (W1p.ofTestFunctionₗ volume Omega 2 φ) (U - V),
      W1p.value_ofTestFunctionₗ_ae (p := 2) φ, W1p.value_sub_ae U V, hU, hV] with
      x hpos hadd hφ hsub' hxU hxV
    rw [hpos, hadd, Pi.add_apply, hφ, hsub', Pi.sub_apply, hxU, hxV]
  exact W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hb hg_cont hg_zero hval_ae

private theorem leOn_open_of_ae_le {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {h v : EuclideanSpace ℝ ι → ℝ} (hh : ContinuousOn h U) (hv : ContinuousOn v U)
    (hae : ∀ᵐ x ∂volume.restrict U, h x ≤ v x) :
    ∀ x ∈ U, h x ≤ v x := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {y ∈ U | v y < h y} := by
    have hsub : ContinuousOn (fun y ↦ h y - v y) U := hh.sub hv
    simpa only [Set.inter_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, sub_pos] using
      hsub.isOpen_inter_preimage hU (isOpen_Ioi (a := (0 : ℝ)))
  have hpos : 0 < volume {y ∈ U | v y < h y} := hopen.measure_pos volume ⟨x, hx, hlt⟩
  have hzero : volume {y ∈ U | v y < h y} = 0 := by
    have hmeas : volume ({y | ¬ h y ≤ v y} ∩ U) = 0 := by
      rw [← Measure.restrict_apply' hU.measurableSet]
      rwa [ae_iff] at hae
    have hsub : {y ∈ U | v y < h y} ⊆ {y | ¬ h y ≤ v y} ∩ U :=
      fun y hy ↦ ⟨not_le.mpr hy.2, hy.1⟩
    exact measure_mono_null hsub hmeas
  exact hpos.ne' hzero

end VariableElliptic

/-! ### 2. Exterior-sphere barriers and smoothness of Lipschitz barrier-harmonic functions -/

section BarrierRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {n : ℕ}

private theorem exists_exterior_gaussian_barrier (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {z₀ z₁ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall z₀ R ⊆ coordTarget I hdim α) (hz₁ : z₁ ∈ sphere z₀ R) :
    ∃ (W : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (α_g : ℝ),
      0 < α_g ∧ ContDiff ℝ ∞ W ∧ W z₁ = 0 ∧
      (∀ z ∈ closedBall z₀ R, 0 ≤ W z) ∧
      (∀ z ∈ closedBall z₀ R, ∀ δ : ℝ, 0 < δ → δ ≤ ‖z - z₁‖ →
        Real.exp (-α_g * (R / 2) ^ 2) -
          Real.exp (-α_g * ((R / 2) ^ 2 + (3 / 2) * δ ^ 2)) ≤ W z) ∧
      (∀ z ∈ closedBall z₀ R, divMatrixGradient (chartDivMatrix I hdim α) W z ≤ 0) := by
  have hz₁_norm : ‖z₁ - z₀‖ = R := by rwa [mem_sphere, dist_eq_norm] at hz₁
  set e : EuclideanSpace ℝ (Fin (n + 1)) := R⁻¹ • (z₁ - z₀)
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hz₁_norm, inv_mul_cancel₀ hR.ne']
  have hz₁_eq : z₁ - z₀ = R • e := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  set y_ext : EuclideanSpace ℝ (Fin (n + 1)) := z₀ + (3 * R / 2) • e
  have hdist_sq_id : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      ‖z - y_ext‖ ^ 2 - (R / 2) ^ 2 =
        (3 / 2) * ‖z - z₁‖ ^ 2 + (1 / 2) * (R ^ 2 - ‖z - z₀‖ ^ 2) := fun z ↦ by
    have h1 : z - y_ext = (z - z₀) - (3 * R / 2) • e := by dsimp only [y_ext]; abel
    have h2 : z - z₁ = (z - z₀) - R • e := by
      rw [← hz₁_eq]; abel
    have hsq1 : ‖z - y_ext‖ ^ 2 =
        ‖z - z₀‖ ^ 2 - 3 * R * ⟪z - z₀, e⟫ + (3 * R / 2) ^ 2 := by
      rw [h1, norm_sub_sq_real, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * R / 2),
        he, mul_one, real_inner_smul_right]
      ring
    have hsq2 : ‖z - z₁‖ ^ 2 = ‖z - z₀‖ ^ 2 - 2 * R * ⟪z - z₀, e⟫ + R ^ 2 := by
      rw [h2, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hR.le, he, mul_one,
        real_inner_smul_right]
      ring
    linarith
  have hnorm_bounds : ∀ z ∈ closedBall z₀ R,
      R / 2 ≤ ‖z - y_ext‖ ∧ ‖z - y_ext‖ ≤ 5 * R / 2 := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hsq_le : ‖z - z₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (z - z₀)]
    have hid := hdist_sq_id z
    have hlo_sq : (R / 2) ^ 2 ≤ ‖z - y_ext‖ ^ 2 := by nlinarith [sq_nonneg ‖z - z₁‖]
    have hhi : ‖z - y_ext‖ ≤ 5 * R / 2 := by
      have hsub' : z - y_ext = (z - z₀) - (3 * R / 2) • e := by dsimp only [y_ext]; abel
      rw [hsub']
      calc ‖(z - z₀) - (3 * R / 2) • e‖
          ≤ ‖z - z₀‖ + ‖(3 * R / 2) • e‖ := norm_sub_le _ _
        _ = ‖z - z₀‖ + 3 * R / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]
        _ ≤ 5 * R / 2 := by linarith
    exact ⟨by nlinarith [norm_nonneg (z - y_ext)], hhi⟩
  obtain ⟨lam, Λ, β, hlam, hA, htr, hb⟩ :=
    exists_nondivergence_bounds_on_compact hdim α (isCompact_closedBall z₀ R) hsub
  set α_g : ℝ := max 1 ((2 * |Λ| + 5 * R * |β|) / (4 * lam * (R / 2) ^ 2))
  have hα_pos : 0 < α_g := zero_lt_one.trans_le (le_max_left _ _)
  have hα_big : 2 * |Λ| + 5 * R * |β| ≤ 4 * lam * (R / 2) ^ 2 * α_g := by
    have hd_pos : 0 < 4 * lam * (R / 2) ^ 2 := by positivity
    have hle : (2 * |Λ| + 5 * R * |β|) / (4 * lam * (R / 2) ^ 2) ≤ α_g := le_max_right _ _
    rwa [div_le_iff₀' hd_pos] at hle
  set W : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
    Real.exp (-α_g * (R / 2) ^ 2) - Real.exp (-α_g * ‖z - y_ext‖ ^ 2)
  refine ⟨W, α_g, hα_pos, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.sub
      ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp)
  · have h1 := hdist_sq_id z₁
    rw [sub_self, norm_zero, hz₁_norm] at h1
    have hsq : ‖z₁ - y_ext‖ ^ 2 = (R / 2) ^ 2 := by linarith
    simp [W, hsq]
  · intro z hz
    obtain ⟨hlo, -⟩ := hnorm_bounds z hz
    have hsq : (R / 2) ^ 2 ≤ ‖z - y_ext‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have hexp : Real.exp (-α_g * ‖z - y_ext‖ ^ 2) ≤ Real.exp (-α_g * (R / 2) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    dsimp only [W]
    linarith
  · intro z hz δ hδ hδ_le
    rw [mem_closedBall, dist_eq_norm] at hz
    have hsq0 : ‖z - z₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (z - z₀)]
    have hsq1 : δ ^ 2 ≤ ‖z - z₁‖ ^ 2 := pow_le_pow_left₀ hδ.le hδ_le 2
    have hlb : (R / 2) ^ 2 + (3 / 2) * δ ^ 2 ≤ ‖z - y_ext‖ ^ 2 := by
      linarith [hdist_sq_id z]
    have hexp : Real.exp (-α_g * ‖z - y_ext‖ ^ 2) ≤
        Real.exp (-α_g * ((R / 2) ^ 2 + (3 / 2) * δ ^ 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    dsimp only [W]
    linarith
  · intro z hz
    have hW_c2 : ContDiffAt ℝ 2 W z :=
      (contDiff_const.sub
        ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp)).contDiffAt
    rw [divMatrixGradient_chartDivMatrix_eq_mul_nondivergence hdim α (hsub hz) hW_c2]
    set g_exp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun w ↦ Real.exp (-α_g * ‖w - y_ext‖ ^ 2)
    have hfd_W : fderiv ℝ W = fun w ↦ -fderiv ℝ g_exp w := by
      ext w v
      have h1 : fderiv ℝ W w = fderiv ℝ (fun u ↦ -g_exp u) w := by
        have : W = fun u ↦ Real.exp (-α_g * (R / 2) ^ 2) + (-g_exp u) := by
          ext u; simp [W, g_exp, sub_eq_add_neg]
        rw [this, fderiv_const_add]
      rw [h1, fderiv_fun_neg]
    have hfd2_W : fderiv ℝ (fderiv ℝ W) z = -fderiv ℝ (fderiv ℝ g_exp) z := by
      rw [hfd_W, fderiv_fun_neg]
    have hfd1_W : fderiv ℝ W z = -fderiv ℝ g_exp z := congrFun hfd_W z
    rw [hfd1_W, hfd2_W]
    have hneg_sum :
        ∑ i, ∑ j, chartMetricInv I hdim α z i j *
            (-fderiv ℝ (fderiv ℝ g_exp) z) (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) +
          (-fderiv ℝ g_exp z) (chartDrift I hdim α z) =
        -(∑ i, ∑ j, chartMetricInv I hdim α z i j *
            fderiv ℝ (fderiv ℝ g_exp) z (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) +
          fderiv ℝ g_exp z (chartDrift I hdim α z)) := by
      simp only [neg_apply, mul_neg, Finset.sum_neg_distrib]
      ring
    rw [hneg_sum, sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq]
    obtain ⟨hlo, hhi⟩ := hnorm_bounds z hz
    have hQ : lam * (R / 2) ^ 2 ≤ (chartMetricInv I hdim α z).toQuadraticForm' (z - y_ext) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) hlam.le).trans
        (hA z hz (z - y_ext))
    have hinner : ⟪z - y_ext, chartDrift I hdim α z⟫ ≤ (5 * R / 2) * |β| :=
      (real_inner_le_norm _ _).trans (mul_le_mul hhi ((hb z hz).trans (le_abs_self β))
        (norm_nonneg _) (by positivity))
    have htr_le : (chartMetricInv I hdim α z).trace ≤ |Λ| :=
      (htr z hz).trans (le_abs_self Λ)
    have hcoef_nn : 0 ≤ 4 * α_g ^ 2 * (chartMetricInv I hdim α z).toQuadraticForm' (z - y_ext) -
        2 * α_g * (chartMetricInv I hdim α z).trace -
        2 * α_g * ⟪z - y_ext, chartDrift I hdim α z⟫ := by
      nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 4 * α_g ^ 2),
        mul_le_mul_of_nonneg_left hα_big hα_pos.le,
        mul_le_mul_of_nonneg_left htr_le (by positivity : (0 : ℝ) ≤ 2 * α_g),
        mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 * α_g)]
    have hprod_nn : 0 ≤
        (4 * α_g ^ 2 * (chartMetricInv I hdim α z).toQuadraticForm' (z - y_ext) -
          2 * α_g * (chartMetricInv I hdim α z).trace -
          2 * α_g * ⟪z - y_ext, chartDrift I hdim α z⟫) *
        Real.exp (-α_g * ‖z - y_ext‖ ^ 2) :=
      mul_nonneg hcoef_nn (Real.exp_pos _).le
    have hρ_pos : 0 < chartDensityCoord I hdim α z := chartDensityCoord_pos hdim α (hsub hz)
    nlinarith

private theorem exists_w1p_of_lipschitzOn_ball {ι : Type*} [Fintype ι]
    {z₀ : EuclideanSpace ℝ ι} {R : ℝ} (hR : 0 < R) {K : ℝ≥0}
    {u_c : EuclideanSpace ℝ ι → ℝ} (hlip : LipschitzOnWith K u_c (ball z₀ (2 * R))) :
    ∃ U : W1p volume (⟨ball z₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2,
      W1p.value U =ᵐ[volume.restrict (ball z₀ R)] u_c := by
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball z₀ R, isOpen_ball⟩
  have hB_sub : (B : Set (EuclideanSpace ℝ ι)) ⊆ ball z₀ (2 * R) :=
    ball_subset_ball (by linarith)
  have hB_bdd : Bornology.IsBounded (B : Set (EuclideanSpace ℝ ι)) := isBounded_ball
  let _ : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hB_bdd.measure_lt_top.ne
  have hloc : LocallyLipschitzOn (B : Set (EuclideanSpace ℝ ι)) u_c := fun x hx ↦
    ⟨K, ball z₀ (2 * R), nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hB_sub hx)), hlip⟩
  have hweak : HasWeakFDerivOn volume B u_c (fderiv ℝ u_c) := hloc.hasWeakFDerivOn_fderiv
  have hu_mem : MemLp u_c 2 (volume.restrict (B : Set (EuclideanSpace ℝ ι))) := by
    have hcont : ContinuousOn u_c (B : Set (EuclideanSpace ℝ ι)) := hloc.continuousOn
    refine MemLp.of_bound (hcont.aestronglyMeasurable isOpen_ball.measurableSet)
      (|u_c z₀| + (K : ℝ) * R) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    have hdist : dist (u_c x) (u_c z₀) ≤ (K : ℝ) * dist x z₀ :=
      hlip.dist_le_mul x (hB_sub hx) z₀ (mem_ball_self (by linarith))
    rw [Real.norm_eq_abs]
    rw [Real.dist_eq] at hdist
    have hxR : dist x z₀ ≤ R := (mem_ball.mp hx).le
    have habs : |u_c x| - |u_c z₀| ≤ |u_c x - u_c z₀| := abs_sub_abs_le_abs_sub _ _
    nlinarith [K.coe_nonneg]
  have hD_mem : MemLp (fderiv ℝ u_c) 2 (volume.restrict (B : Set (EuclideanSpace ℝ ι))) := by
    refine MemLp.of_bound (measurable_fderiv ℝ u_c).aestronglyMeasurable (K : ℝ) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds (hB_sub hx)) hlip
  obtain ⟨U, hU, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_mem hD_mem hweak
  exact ⟨U, hU⟩

private theorem exists_w1p_of_contDiff {ι : Type*} [Fintype ι]
    {z₀ : EuclideanSpace ℝ ι} {R : ℝ}
    {v : EuclideanSpace ℝ ι → ℝ} (hv : ContDiff ℝ ∞ v) :
    ∃ V : W1p volume (⟨ball z₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2,
      W1p.value V =ᵐ[volume.restrict (ball z₀ R)] v := by
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball z₀ R, isOpen_ball⟩
  have hB_bdd : Bornology.IsBounded (B : Set (EuclideanSpace ℝ ι)) := isBounded_ball
  let _ : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hB_bdd.measure_lt_top.ne
  have hKc : IsCompact (closedBall z₀ R) := isCompact_closedBall z₀ R
  obtain ⟨M₀, hM₀⟩ := hKc.exists_bound_of_continuousOn hv.continuous.continuousOn
  have hv_mem : MemLp v 2 (volume.restrict (B : Set (EuclideanSpace ℝ ι))) := by
    refine MemLp.of_bound hv.continuous.aestronglyMeasurable M₀ ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact hM₀ x (ball_subset_closedBall hx)
  have hfd_cont : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
  obtain ⟨M₁, hM₁⟩ := hKc.exists_bound_of_continuousOn hfd_cont.continuousOn
  have hD_mem : MemLp (fderiv ℝ v) 2 (volume.restrict (B : Set (EuclideanSpace ℝ ι))) := by
    refine MemLp.of_bound hfd_cont.aestronglyMeasurable M₁ ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact hM₁ x (ball_subset_closedBall hx)
  have hweak : HasWeakFDerivOn volume B v (fderiv ℝ v) := by
    have hgrad := hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := B)
      (hv.of_le (by simp)).contDiffOn
    refine hgrad.congr_ae_deriv (ae_of_all _ fun x ↦ ?_)
    ext w
    rw [innerSL_apply_apply, inner_gradient_left]
  obtain ⟨V, hV, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hv_mem hD_mem hweak
  exact ⟨V, hV⟩

private theorem continuousOn_closedBall_extension {ι : Type*} [Fintype ι]
    {z₀ : EuclideanSpace ℝ ι} {R : ℝ} {h u_c h_ext : EuclideanSpace ℝ ι → ℝ}
    (h_in : ∀ z ∈ ball z₀ R, h_ext z = h z)
    (h_out : ∀ z ∈ sphere z₀ R, h_ext z = u_c z)
    (hh : ContinuousOn h (ball z₀ R)) (hu_c : ContinuousOn u_c (closedBall z₀ R))
    (hbdy : ∀ z₁ ∈ sphere z₀ R, Tendsto h (𝓝[ball z₀ R] z₁) (𝓝 (u_c z₁))) :
    ContinuousOn h_ext (closedBall z₀ R) := by
  intro z hz
  by_cases hzb : z ∈ ball z₀ R
  · have hev : h_ext =ᶠ[𝓝 z] h := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
      exact h_in w hw
    exact ((hh.continuousAt (isOpen_ball.mem_nhds hzb)).congr hev.symm).continuousWithinAt
  · have hzs : z ∈ sphere z₀ R := by
      rw [mem_sphere]; rw [mem_closedBall] at hz; rw [mem_ball] at hzb; linarith
    rw [ContinuousWithinAt, h_out z hzs]
    have hsplit : closedBall z₀ R = ball z₀ R ∪ sphere z₀ R :=
      (ball_union_sphere (x := z₀) (ε := R)).symm
    rw [hsplit, nhdsWithin_union]
    refine tendsto_sup.mpr ⟨?_, ?_⟩
    · refine (hbdy z hzs).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (h_in w hw).symm
    · have hu_sph : Tendsto u_c (𝓝[sphere z₀ R] z) (𝓝 (u_c z)) :=
        (hu_c z hz).mono_left (nhdsWithin_mono z sphere_subset_closedBall)
      refine hu_sph.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (h_out w hw).symm

/-- Pure Euclidean weak comparison against a smooth supersolution `v` (`div(a ∇v) ≤ 0`) on a ball
`B = ball z₀ R` for a weak `a`-harmonic function `w` with boundary data `u_c`. -/
private theorem harmonic_le_barrier_on_ball_euc
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} {U_a : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hsubR : closedBall z₀ R ⊆ U_a)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha_inf : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U_a)
    {u_c h v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {s : ℝ}
    {U w : W1p volume (⟨ball z₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (volume.restrict (ball z₀ R)))
    {C_coerc : ℝ} (hC_coerc : 0 < C_coerc)
    (hlower : ∀ φ : W1p0 volume (⟨ball z₀ R, isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      C_coerc * ‖φ‖ ^ 2 ≤ energyFormH1 a 0 0
        (φ : W1p volume (⟨ball z₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
        (φ : W1p volume (⟨ball z₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2))
    (hwU : w - U ∈ w1p0Submodule volume
      (⟨ball z₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
    (hw_eq : ∀ φ : W1p0 volume (⟨ball z₀ R, isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 a 0 0 w
        (φ : W1p volume (⟨ball z₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) = 0)
    (hU : (W1p.value U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict (ball z₀ R)] u_c)
    (hwh : (W1p.value w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict (ball z₀ R)] h)
    (hu_c_cont : ContinuousOn u_c (closedBall z₀ R))
    (hh_cont : ContinuousOn h (ball z₀ R))
    (hv_sm : ContDiff ℝ ∞ v)
    (hle_cb : ∀ z ∈ closedBall z₀ R, s * u_c z ≤ v z)
    (hdiv_v : ∀ z ∈ closedBall z₀ R, divMatrixGradient a v z ≤ 0) :
    ∀ z ∈ ball z₀ R, s * h z ≤ v z := by
  let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball z₀ R, isOpen_ball⟩
  have hB_sub : (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ U_a :=
    ball_subset_closedBall.trans hsubR
  have hB_bdd : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) := isBounded_ball
  let _ : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hB_bdd.measure_lt_top.ne
  have ha_c1 : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) B := fun i j ↦
    ((ha_inf i j).mono hB_sub).of_le (by simp)
  obtain ⟨V, hV⟩ := exists_w1p_of_contDiff (z₀ := z₀) (R := R) hv_sm
  have hD_cont : ContinuousOn (fun z ↦ -divMatrixGradient a v z) (closedBall z₀ R) := by
    have hD_t := continuousOn_divMatrixGradient_var (Omega := U_a)
      (fun i j ↦ (ha_inf i j).of_le (by simp))
      (hv_sm.of_le (by simp)).contDiffOn
    exact (hD_t.mono hsubR).neg
  obtain ⟨M_D, hM_D⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hD_cont
  have hD_lp : MemLp (fun z ↦ -divMatrixGradient a v z) 2 (volume.restrict (B : Set _)) := by
    refine MemLp.of_bound
      ((hD_cont.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet)
      M_D ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    exact hM_D z (ball_subset_closedBall hz)
  have hsw_sub : s • w - s • U ∈ w1p0Submodule volume B 2 := by
    rw [← smul_sub]
    exact (w1p0Submodule volume B 2).toSubmodule.smul_mem s hwU
  have hsU_ae : W1p.value (s • U) =ᵐ[volume.restrict (B : Set _)] fun z ↦ s * u_c z := by
    have hsmul : W1p.value (s • U) = s • W1p.value U := by
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    rw [hsmul]
    filter_upwards [Lp.coeFn_smul s (W1p.value U), hU] with z hz1 hz2
    rw [hz1, Pi.smul_apply, smul_eq_mul, hz2]
  have hpos_mem : W1p.posPart (by norm_num) (s • w - V) ∈ w1p0Submodule volume B 2 :=
    posPart_sub_mem_w1p0Submodule_of_le_on_frontier hB_bdd hsw_sub hsU_ae hV
      (continuousOn_const.mul (hu_c_cont.mono Metric.closure_ball_subset_closedBall))
      hv_sm.continuous.continuousOn
      fun z hz ↦ hle_cb z (sphere_subset_closedBall (frontier_ball_subset_sphere hz))
  have hnonpos : ∀ᵐ z ∂volume.restrict (B : Set _), W1p.value (s • w - V) z ≤ 0 := by
    refine value_nonpos_of_energyFormH1_nonpos hpos_mem hC_coerc hlower fun φ hφ_nn ↦ ?_
    have hV_eq := energyFormH1_eq_neg_setIntegral_divMatrixGradient_of_mem_w1p0
      (mu := volume) (Omega := B) hcoeff ha_c1 (hv_sm.of_le (by simp)).contDiffOn hV hD_lp φ
    have hsub_eq := energyFormH1_sub_left (mu := volume) (Omega := B) (b := 0) (c := 0)
      hcoeff (s • w) (φ : W1p volume B 2) V
    rw [hsub_eq, energyFormH1_smul_left, hw_eq φ, mul_zero, zero_sub, hV_eq]
    have hint_nn : 0 ≤ ∫ z in B, (-divMatrixGradient a v z) *
        W1p.value (φ : W1p volume B 2) z := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hφ_nn, ae_restrict_mem isOpen_ball.measurableSet] with z hzφ hzB
      exact mul_nonneg (neg_nonneg.mpr (hdiv_v z (ball_subset_closedBall hzB))) hzφ
    linarith
  have hae_le : ∀ᵐ z ∂volume.restrict (B : Set _), s * h z ≤ v z := by
    have hsw_ae : W1p.value (s • w) =ᵐ[volume.restrict (B : Set _)] fun z ↦ s * h z := by
      have hsmul : W1p.value (s • w) = s • W1p.value w := by
        rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
      rw [hsmul]
      filter_upwards [Lp.coeFn_smul s (W1p.value w), hwh] with z hz1 hz2
      rw [hz1, Pi.smul_apply, smul_eq_mul, hz2]
    filter_upwards [hnonpos, W1p.value_sub_ae (s • w) V, hsw_ae, hV] with z h1 h2 h3 h4
    rw [h2, Pi.sub_apply, h3, h4] at h1
    linarith
  exact leOn_open_of_ae_le isOpen_ball (continuousOn_const.mul hh_cont)
    hv_sm.continuous.continuousOn hae_le

/-- Pure Euclidean Dirichlet problem on a ball `B = ball z₀ R` for a smooth uniformly elliptic
matrix field `a` with Lipschitz boundary data `u_c`: produces an interior `C^∞` solution `h`
satisfying `div(a ∇h) = 0` on `B` and weak comparison against smooth supersolutions. -/
private theorem exists_smooth_dirichlet_solution_on_ball_euc
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R) {K : ℝ≥0}
    {U_a : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hsubR : closedBall z₀ R ⊆ U_a)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (hUE_cb : UniformlyEllipticOn (closedBall z₀ R) a lam Lam)
    (ha_inf : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U_a)
    {u_c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hlip : LipschitzOnWith K u_c (ball z₀ (2 * R))) :
    ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ ∞ h (ball z₀ R) ∧
      (∀ z ∈ ball z₀ R, divMatrixGradient a h z = 0) ∧
      ∀ (s : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        ContDiff ℝ ∞ v →
        (∀ z ∈ closedBall z₀ R, s * u_c z ≤ v z) →
        (∀ z ∈ closedBall z₀ R, divMatrixGradient a v z ≤ 0) →
        ∀ z ∈ ball z₀ R, s * h z ≤ v z := by
  let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball z₀ R, isOpen_ball⟩
  have hB_sub : (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ U_a :=
    ball_subset_closedBall.trans hsubR
  have hB_bdd : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) := isBounded_ball
  let _ : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hB_bdd.measure_lt_top.ne
  obtain ⟨U, hU⟩ := exists_w1p_of_lipschitzOn_ball hR hlip
  have hUE_B : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam := by
    rw [uniformlyEllipticOn_iff] at hUE_cb ⊢
    exact ⟨hUE_cb.1, hUE_cb.2.1, fun x hx ↦ hUE_cb.2.2 (ball_subset_closedBall hx)⟩
  have ha_cont : ContinuousOn a (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    change ContinuousOn (fun x i j ↦ a x i j) (B : Set (EuclideanSpace ℝ (Fin (n + 1))))
    rw [continuousOn_pi]
    intro i
    rw [continuousOn_pi]
    intro j
    exact ((ha_inf i j).mono hB_sub).continuousOn
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin (n + 1) → Fin (n + 1) → ℝ))
  have ha_meas : AEStronglyMeasurable a (volume.restrict (B : Set _)) :=
    ha_cont.aestronglyMeasurable isOpen_ball.measurableSet
  have ha_c1 : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) B := fun i j ↦
    ((ha_inf i j).mono hB_sub).of_le (by simp)
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hUE_B.upper_nonneg ha_meas
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx η ξ ↦ hUE_B.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hcoerc_L0 := hUE_B.isCoercive_energyFormH1L0_of_subset_ball ha_meas
    (b := 0) (c := 0) aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) (z := z₀) (R := R) Subset.rfl (by simpa using hUE_B.pos) hcoeff
  obtain ⟨C_coerc, hC_coerc, hcoerc_bound⟩ := hcoerc_L0
  have hlower : ∀ v : W1p0 volume B 2,
      C_coerc * ‖v‖ ^ 2 ≤ energyFormH1 a 0 0 (v : W1p volume B 2) (v : W1p volume B 2) := fun v ↦ by
    have h1 := hcoerc_bound v
    rw [energyFormH1L0_apply] at h1
    linarith [show C_coerc * ‖v‖ ^ 2 = C_coerc * ‖v‖ * ‖v‖ by ring]
  obtain ⟨w, ⟨hwU, hw_eq_raw⟩, -⟩ :=
    hUE_B.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball ha_meas
      (b := 0) (c := 0) aestronglyMeasurable_const aestronglyMeasurable_const
      (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)
      (fun _ _ ↦ le_rfl) (z := z₀) (R := R) Subset.rfl (by simpa using hUE_B.pos) 0 U
  have hw_eq : ∀ v : W1p0 volume B 2, energyFormH1 a 0 0 w (v : W1p volume B 2) = 0 := fun v ↦ by
    simpa only [zero_apply] using hw_eq_raw v
  have hw_zero : ∀ v : W1p0 volume B 2,
      energyFormH1 a 0 0 w (v : W1p volume B 2) =
        ∫ x in B, (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x *
          W1p.value (v : W1p volume B 2) x := fun v ↦ by
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using hw_eq v
  obtain ⟨h, hh_sm, hwh⟩ := hUE_B.exists_contDiffOn_ae_eq_of_contDiffOn
    (fun i j ↦ (ha_inf i j).mono hB_sub) contDiffOn_const contDiffOn_const
    (fun x hx ↦ ⟨B, hx, fun k ↦ ⟨0, by
      rw [← Wkp.valueL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict B.carrier)⟩⟩)
    hw_zero
  have hh_div : ∀ z ∈ ball z₀ R, divMatrixGradient a h z = 0 :=
    divMatrixGradient_eq_zero_of_forall_energyFormH1_eq_zero_var ha_c1 (hh_sm.of_le (by simp)) hwh
      fun φ ↦ hw_eq ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume) (p := 2) φ⟩
  have hu_c_cont : ContinuousOn u_c (closedBall z₀ R) :=
    (hlip.mono (closedBall_subset_ball (by linarith))).continuousOn
  refine ⟨h, hh_sm, hh_div, fun s v hv_sm hle_cb hdiv_v ↦ ?_⟩
  exact harmonic_le_barrier_on_ball_euc hsubR ha_inf hcoeff hC_coerc hlower hwU hw_eq hU hwh
    hu_c_cont hh_sm.continuousOn hv_sm hle_cb hdiv_v

/-- Boundary continuity of the Dirichlet solution `h` on `ball z₀ R` at every boundary point
`z₁ ∈ sphere z₀ R`, combining exterior Gaussian barriers with weak supersolution comparison. -/
private theorem tendsto_harmonic_at_sphere
    (hdim : Module.finrank ℝ E = n + 1) (p : M) {R : ℝ} (hR : 0 < R) {K : ℝ≥0}
    (hsubR : closedBall (coordToEuc I hdim p p) R ⊆ coordTarget I hdim p)
    {u_c h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hlip : LipschitzOnWith K u_c (ball (coordToEuc I hdim p p) (2 * R)))
    (hcmp : ∀ (s : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      ContDiff ℝ ∞ v →
      (∀ z ∈ closedBall (coordToEuc I hdim p p) R, s * u_c z ≤ v z) →
      (∀ z ∈ closedBall (coordToEuc I hdim p p) R,
        divMatrixGradient (chartDivMatrix I hdim p) v z ≤ 0) →
      ∀ z ∈ ball (coordToEuc I hdim p p) R, s * h z ≤ v z) :
    ∀ z₁ ∈ sphere (coordToEuc I hdim p p) R,
      Tendsto h (𝓝[ball (coordToEuc I hdim p p) R] z₁) (𝓝 (u_c z₁)) := by
  set z₀ := coordToEuc I hdim p p
  set a := chartDivMatrix I hdim p
  intro z₁ hz₁
  obtain ⟨W, α_g, hα_pos, hW_sm, hW_z₁, hW_nn, hW_lb, hW_div⟩ :=
    exists_exterior_gaussian_barrier hdim p hR hsubR hz₁
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := (ε / 2) / ((K : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  set m_δ : ℝ := Real.exp (-α_g * (R / 2) ^ 2) -
    Real.exp (-α_g * ((R / 2) ^ 2 + (3 / 2) * δ ^ 2))
  have hm_pos : 0 < m_δ := by
    have hexp : Real.exp (-α_g * ((R / 2) ^ 2 + (3 / 2) * δ ^ 2)) <
        Real.exp (-α_g * (R / 2) ^ 2) :=
      Real.exp_lt_exp.mpr (by nlinarith [sq_pos_of_pos hδ_pos])
    dsimp only [m_δ]
    linarith
  set C_b : ℝ := ((K : ℝ) * (2 * R)) / m_δ
  have hC_nn : 0 ≤ C_b := by positivity
  have habs_le : ∀ z ∈ closedBall z₀ R, |u_c z - u_c z₁| ≤ ε / 2 + C_b * W z := fun z hz ↦ by
    have hlip_z : |u_c z - u_c z₁| ≤ (K : ℝ) * ‖z - z₁‖ := by
      have hd := hlip.dist_le_mul z (closedBall_subset_ball (by linarith) hz)
        z₁ (closedBall_subset_ball (by linarith) (sphere_subset_closedBall hz₁))
      rwa [Real.dist_eq, dist_eq_norm] at hd
    by_cases hnear : ‖z - z₁‖ ≤ δ
    · have h1 : (K : ℝ) * ‖z - z₁‖ ≤ ε / 2 := by
        have h2 : (K : ℝ) * δ ≤ ε / 2 := by
          dsimp only [δ]
          have hK1 : 0 < (K : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_le_iff₀ hK1]
          nlinarith [K.coe_nonneg]
        exact (mul_le_mul_of_nonneg_left hnear K.coe_nonneg).trans h2
      have h3 : 0 ≤ C_b * W z := mul_nonneg hC_nn (hW_nn z hz)
      linarith
    · push Not at hnear
      have hW_ge : m_δ ≤ W z := hW_lb z hz δ hδ_pos hnear.le
      have hdiam : ‖z - z₁‖ ≤ 2 * R := by
        have htri := dist_triangle z z₀ z₁
        rw [dist_eq_norm z z₁, dist_comm z₀ z₁, mem_sphere.mp hz₁] at htri
        linarith [mem_closedBall.mp hz]
      have hCW : (K : ℝ) * (2 * R) ≤ C_b * W z := by
        have h1 : (K : ℝ) * (2 * R) = C_b * m_δ := by
          dsimp only [C_b]
          field_simp [hm_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left hW_ge hC_nn
      have hK2R : (K : ℝ) * ‖z - z₁‖ ≤ (K : ℝ) * (2 * R) :=
        mul_le_mul_of_nonneg_left hdiam K.coe_nonneg
      linarith
  have hdiv_lin : ∀ (c : ℝ), ∀ z ∈ closedBall z₀ R,
      divMatrixGradient a (fun w ↦ c + C_b * W w) z ≤ 0 := fun c z hz ↦ by
    have ha_diff : ∀ i j, DifferentiableAt ℝ (fun w ↦ a w i j) z := fun i j ↦
      ((contDiffOn_chartDivMatrix_entry hdim p i j).contDiffAt
        ((isOpen_coordTarget hdim p).mem_nhds (hsubR hz))).differentiableAt (by simp)
    have hW_c2 : ContDiffAt ℝ 2 W z := hW_sm.contDiffAt.of_le (by simp)
    have hv_c2 : ContDiffAt ℝ 2 (fun w ↦ c + C_b * W w) z :=
      contDiffAt_const.add (contDiffAt_const.mul hW_c2)
    rw [divMatrixGradient_eq_nondivergence ha_diff hv_c2]
    have hfd1 : fderiv ℝ (fun w ↦ c + C_b * W w) = C_b • fderiv ℝ W := by
      ext w v
      rw [fderiv_const_add, fderiv_const_mul (hW_sm.differentiable (by simp) w),
        Pi.smul_apply, smul_apply]
    have hfd2 : fderiv ℝ (fderiv ℝ (fun w ↦ c + C_b * W w)) z =
        C_b • fderiv ℝ (fderiv ℝ W) z := by
      rw [hfd1]
      exact fderiv_const_smul (R := ℝ) (c := C_b)
        ((hW_sm.fderiv_right (m := 1) (by simp)).differentiable (by simp) z)
    have hfd1_z : fderiv ℝ (fun w ↦ c + C_b * W w) z = C_b • fderiv ℝ W z := congrFun hfd1 z
    rw [hfd1_z, hfd2]
    have hscale :
        ∑ i, ∑ j, a z i j * (C_b • fderiv ℝ (fderiv ℝ W) z)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ j, (∑ i, fderiv ℝ (fun w ↦ a w i j) z (EuclideanSpace.single i 1)) *
            (C_b • fderiv ℝ W z) (EuclideanSpace.single j 1) =
        C_b * divMatrixGradient a W z := by
      rw [divMatrixGradient_eq_nondivergence ha_diff hW_c2, mul_add, Finset.mul_sum,
        Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [smul_apply, smul_eq_mul]
        ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [smul_apply, smul_eq_mul]
        ring
    rw [hscale]
    exact mul_nonpos_of_nonneg_of_nonpos hC_nn (hW_div z hz)
  have hupper : ∀ z ∈ ball z₀ R, h z ≤ u_c z₁ + ε / 2 + C_b * W z := fun z hz ↦ by
    have h1 := hcmp 1 (fun w ↦ (u_c z₁ + ε / 2) + C_b * W w)
      (contDiff_const.add (contDiff_const.mul hW_sm))
      (fun w hw ↦ by
        have habs := (abs_le.mp (habs_le w hw)).2
        linarith)
      (hdiv_lin (u_c z₁ + ε / 2)) z hz
    simpa only [one_mul] using h1
  have hlower_h : ∀ z ∈ ball z₀ R, u_c z₁ - ε / 2 - C_b * W z ≤ h z := fun z hz ↦ by
    have h1 := hcmp (-1) (fun w ↦ (-u_c z₁ + ε / 2) + C_b * W w)
      (contDiff_const.add (contDiff_const.mul hW_sm))
      (fun w hw ↦ by
        have habs := (abs_le.mp (habs_le w hw)).1
        linarith)
      (hdiv_lin (-u_c z₁ + ε / 2)) z hz
    linarith
  have hW_small : ∀ᶠ z in 𝓝 z₁, C_b * W z < ε / 2 := by
    have hcont : ContinuousAt (fun z ↦ C_b * W z) z₁ :=
      continuousAt_const.mul hW_sm.continuous.continuousAt
    have h0 : C_b * W z₁ < ε / 2 := by rw [hW_z₁, mul_zero]; positivity
    exact hcont.eventually (gt_mem_nhds h0)
  filter_upwards [nhdsWithin_le_nhds hW_small, self_mem_nhdsWithin] with z hzW hzB
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hlower_h z hzB], by linarith [hupper z hzB]⟩

/-- Transporting a `C^∞` divergence-free function `h` on `ball z₀ R` back to `M` via
`coordToEuc` yields a `C^∞` harmonic function on the image of `ball z₀ R`. -/
private theorem contMDiffAt_and_laplaceBeltrami_comp_coordToEuc_eq_zero
    (hdim : Module.finrank ℝ E = n + 1) (p : M) {R : ℝ}
    (hB_sub : ball (coordToEuc I hdim p p) R ⊆ coordTarget I hdim p)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hh_sm : ContDiffOn ℝ ∞ h (ball (coordToEuc I hdim p p) R))
    (hh_div : ∀ z ∈ ball (coordToEuc I hdim p p) R,
      divMatrixGradient (chartDivMatrix I hdim p) h z = 0)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ ball (coordToEuc I hdim p p) R) :
    ContMDiffAt I 𝓘(ℝ) ∞ (h ∘ coordToEuc I hdim p) (coordFromEuc I hdim p z) ∧
      laplaceBeltrami I (h ∘ coordToEuc I hdim p) (coordFromEuc I hdim p z) = 0 := by
  set a := chartDivMatrix I hdim p
  set hM : M → ℝ := h ∘ coordToEuc I hdim p
  have hy_src : coordFromEuc I hdim p z ∈ (chartAt H p).source :=
    coordFromEuc_mem_chart_source hdim (hB_sub hz)
  have hhM_sm : ContMDiffAt I 𝓘(ℝ) ∞ hM (coordFromEuc I hdim p z) := by
    have hh_at : ContDiffAt ℝ ∞ h (coordToEuc I hdim p (coordFromEuc I hdim p z)) := by
      rw [coordToEuc_coordFromEuc hdim (hB_sub hz)]
      exact hh_sm.contDiffAt (isOpen_ball.mem_nhds hz)
    exact contMDiffAt_comp_coordToEuc hdim hy_src hh_at
  refine ⟨hhM_sm, ?_⟩
  have h1 := chartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim p hy_src
    (hhM_sm.of_le (by simp))
  rw [coordToEuc_coordFromEuc hdim (hB_sub hz)] at h1
  have hcomp_ev : hM ∘ coordFromEuc I hdim p =ᶠ[𝓝 z] h := by
    filter_upwards [(isOpen_coordTarget hdim p).mem_nhds (hB_sub hz)] with w hw
    simp only [hM, Function.comp_apply, coordToEuc_coordFromEuc hdim hw]
  have ha_diff : ∀ i j, DifferentiableAt ℝ (fun w ↦ a w i j) z := fun i j ↦
    ((contDiffOn_chartDivMatrix_entry hdim p i j).contDiffAt
      ((isOpen_coordTarget hdim p).mem_nhds (hB_sub hz))).differentiableAt (by simp)
  have hh_c2 : ContDiffAt ℝ 2 h z := (hh_sm.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp)
  have hM_c2 : ContDiffAt ℝ 2 (hM ∘ coordFromEuc I hdim p) z :=
    hh_c2.congr_of_eventuallyEq hcomp_ev
  have hdiv_eq : divMatrixGradient a (hM ∘ coordFromEuc I hdim p) z =
      divMatrixGradient a h z := by
    rw [divMatrixGradient_eq_nondivergence ha_diff hM_c2,
      divMatrixGradient_eq_nondivergence ha_diff hh_c2, hcomp_ev.fderiv_eq]
    have hfd_ev : fderiv ℝ (hM ∘ coordFromEuc I hdim p) =ᶠ[𝓝 z] fderiv ℝ h :=
      hcomp_ev.eventuallyEq_nhds.mono fun _ hw ↦ hw.fderiv_eq
    rw [hfd_ev.fderiv_eq]
  rw [hdiv_eq, hh_div z hz] at h1
  have hρ_pos : 0 < chartVolumeDensity (I := I) p (coordFromEuc I hdim p z) :=
    chartVolumeDensity_pos (I := I) p hy_src
  exact (mul_eq_zero.mp h1).resolve_left hρ_pos.ne'

/-- **Smoothness and harmonicity of locally Lipschitz barrier-harmonic functions.**
If `u : M → ℝ` is both barrier-superharmonic and barrier-subharmonic (`IsBarrierSuperharmonic I u`
and `IsBarrierSuperharmonic I (-u)`), and `u ∘ coordFromEuc p` is Lipschitz on a ball around
`coordToEuc p p`, then `u` is `C^∞` at `p` and satisfies `laplaceBeltrami I u p = 0`. -/
theorem contMDiffAt_and_laplaceBeltrami_eq_zero_of_isBarrierSuperharmonic_of_lipschitz
    (hdim : Module.finrank ℝ E = n + 1) {u : M → ℝ}
    (hu_sup : IsBarrierSuperharmonic I u) (hu_sub : IsBarrierSuperharmonic I (-u))
    {p : M} {R : ℝ} (hR : 0 < R) {K : ℝ≥0}
    (hsub2 : closedBall (coordToEuc I hdim p p) (2 * R) ⊆ coordTarget I hdim p)
    (hlip : LipschitzOnWith K (u ∘ coordFromEuc I hdim p)
      (ball (coordToEuc I hdim p p) (2 * R))) :
    ContMDiffAt I 𝓘(ℝ) ∞ u p ∧ laplaceBeltrami I u p = 0 := by
  classical
  set z₀ := coordToEuc I hdim p p
  set a := chartDivMatrix I hdim p
  set u_c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := u ∘ coordFromEuc I hdim p
  let U_a : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨coordTarget I hdim p, isOpen_coordTarget hdim p⟩
  have hsubR : closedBall z₀ R ⊆ coordTarget I hdim p :=
    (closedBall_subset_closedBall (by linarith)).trans hsub2
  have hB_sub : ball z₀ R ⊆ coordTarget I hdim p := ball_subset_closedBall.trans hsubR
  -- Step 1–2: Solve the Dirichlet problem for `a` on `ball z₀ R` with boundary data `u_c`.
  obtain ⟨lam, Lam, hUE_cb⟩ :=
    exists_uniformlyEllipticOn_chartDivMatrix hdim p (isCompact_closedBall z₀ R) hsubR
  obtain ⟨h, hh_sm, hh_div, hcmp⟩ :=
    exists_smooth_dirichlet_solution_on_ball_euc hR (U_a := U_a) hsubR hUE_cb
      (fun i j ↦ contDiffOn_chartDivMatrix_entry hdim p i j) hlip
  -- Step 3: Continuous attainment of boundary values `u_c` on `sphere z₀ R` via exterior barriers.
  have hu_c_cont : ContinuousOn u_c (closedBall z₀ R) :=
    (hlip.mono (closedBall_subset_ball (by linarith))).continuousOn
  have hbdy : ∀ z₁ ∈ sphere z₀ R, Tendsto h (𝓝[ball z₀ R] z₁) (𝓝 (u_c z₁)) :=
    tendsto_harmonic_at_sphere hdim p hR hsubR hlip hcmp
  -- Step 4: Extend `h` continuously to `closedBall z₀ R` and apply the barrier minimum principle.
  set h_ext : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ if z ∈ ball z₀ R then h z else u_c z
  have h_ext_cont : ContinuousOn h_ext (closedBall z₀ R) :=
    continuousOn_closedBall_extension (fun z hz ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot hz).elim)
      (fun z hz ↦ by
        have hnot : z ∉ ball z₀ R := by rw [mem_ball]; rw [mem_sphere] at hz; linarith
        exact ite_eq_right_iff.mpr fun hmem ↦ (hnot hmem).elim)
      hh_sm.continuousOn hu_c_cont hbdy
  set hM : M → ℝ := h ∘ coordToEuc I hdim p
  have hhM_sm : ∀ z ∈ ball z₀ R, ContMDiffAt I 𝓘(ℝ) ∞ hM (coordFromEuc I hdim p z) := fun z hz ↦
    (contMDiffAt_and_laplaceBeltrami_comp_coordToEuc_eq_zero hdim p hB_sub hh_sm hh_div hz).1
  have hhM_lap : ∀ z ∈ ball z₀ R, laplaceBeltrami I hM (coordFromEuc I hdim p z) = 0 := fun z hz ↦
    (contMDiffAt_and_laplaceBeltrami_comp_coordToEuc_eq_zero hdim p hB_sub hh_sm hh_div hz).2
  have hu_ge_h : ∀ z ∈ closedBall z₀ R, 0 ≤ u_c z - h_ext z := by
    refine nonneg_of_barrierSuperharmonic_on_ball hdim hR hsubR (hu_c_cont.sub h_ext_cont)
      (fun z hz ε hε ↦ ?_) (fun z hz ↦ ?_)
    · obtain ⟨g, hg_sm, hg_val, hg_ge, hg_lap⟩ := hu_sup.2 (coordFromEuc I hdim p z) ε hε
      refine ⟨g + (-1 : ℝ) • hM,
        hg_sm.add (contMDiffAt_const.mul ((hhM_sm z hz).of_le (by simp))), ?_, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM, Function.comp_apply,
          coordToEuc_coordFromEuc hdim (hB_sub hz), h_ext, hz, ↓reduceIte, hg_val, u_c]
        ring
      · have hcont_from : ContinuousAt (coordFromEuc I hdim p) z :=
          (contMDiffOn_coordFromEuc hdim p).continuousOn.continuousAt
            ((isOpen_coordTarget hdim p).mem_nhds (hB_sub hz))
        filter_upwards [isOpen_ball.mem_nhds hz, hcont_from.eventually hg_ge] with w hw hgw
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM, Function.comp_apply,
          coordToEuc_coordFromEuc hdim (hB_sub hw), h_ext, hw, ↓reduceIte, u_c]
        linarith
      · rw [laplaceBeltrami_add_smul_of_contMDiffAt hdim hg_sm ((hhM_sm z hz).of_le (by simp)),
          hhM_lap z hz, mul_zero, add_zero]
        exact hg_lap
    · have hnot : z ∉ ball z₀ R := by rw [mem_ball]; rw [mem_sphere] at hz; linarith
      rw [show h_ext z = u_c z from ite_eq_right_iff.mpr fun hmem ↦ (hnot hmem).elim, sub_self]
  have hh_ge_u : ∀ z ∈ closedBall z₀ R, 0 ≤ h_ext z - u_c z := by
    refine nonneg_of_barrierSuperharmonic_on_ball hdim hR hsubR (h_ext_cont.sub hu_c_cont)
      (fun z hz ε hε ↦ ?_) (fun z hz ↦ ?_)
    · obtain ⟨g, hg_sm, hg_val, hg_ge, hg_lap⟩ := hu_sub.2 (coordFromEuc I hdim p z) ε hε
      refine ⟨g + (1 : ℝ) • hM,
        hg_sm.add (contMDiffAt_const.mul ((hhM_sm z hz).of_le (by simp))), ?_, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM, Function.comp_apply,
          coordToEuc_coordFromEuc hdim (hB_sub hz), h_ext, hz, ↓reduceIte, hg_val, u_c,
          Pi.neg_apply]
        ring
      · have hcont_from : ContinuousAt (coordFromEuc I hdim p) z :=
          (contMDiffOn_coordFromEuc hdim p).continuousOn.continuousAt
            ((isOpen_coordTarget hdim p).mem_nhds (hB_sub hz))
        filter_upwards [isOpen_ball.mem_nhds hz, hcont_from.eventually hg_ge] with w hw hgw
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM, Function.comp_apply,
          coordToEuc_coordFromEuc hdim (hB_sub hw), h_ext, hw, ↓reduceIte, u_c, Pi.neg_apply] at *
        linarith
      · rw [laplaceBeltrami_add_smul_of_contMDiffAt hdim hg_sm ((hhM_sm z hz).of_le (by simp)),
          hhM_lap z hz, mul_zero, add_zero]
        exact hg_lap
    · have hnot : z ∉ ball z₀ R := by rw [mem_ball]; rw [mem_sphere] at hz; linarith
      rw [show h_ext z = u_c z from ite_eq_right_iff.mpr fun hmem ↦ (hnot hmem).elim, sub_self]
  -- Step 5: `u = h ∘ coordToEuc p` near `p`, giving `C^∞` regularity and `Δ u(p) = 0`.
  have hu_eq_hM : u =ᶠ[𝓝 p] hM := by
    have hp_src : p ∈ (chartAt H p).source := mem_chart_source H p
    have hto_cont : ContinuousAt (coordToEuc I hdim p) p :=
      (contMDiffOn_coordToEuc hdim p).continuousOn.continuousAt
        ((chartAt H p).open_source.mem_nhds hp_src)
    filter_upwards [(chartAt H p).open_source.mem_nhds hp_src,
      hto_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hR))] with x hx_src hx_ball
    have hx_b : coordToEuc I hdim p x ∈ ball z₀ R := hx_ball
    have h1 := hu_ge_h (coordToEuc I hdim p x) (ball_subset_closedBall hx_b)
    have h2 := hh_ge_u (coordToEuc I hdim p x) (ball_subset_closedBall hx_b)
    have hext_eq : h_ext (coordToEuc I hdim p x) = h (coordToEuc I hdim p x) :=
      ite_eq_left_iff.mpr fun hnot ↦ (hnot hx_b).elim
    have huc_eq : u_c (coordToEuc I hdim p x) = u x := by
      simp only [u_c, Function.comp_apply, coordFromEuc_coordToEuc hdim hx_src]
    rw [hext_eq, huc_eq] at h1 h2
    dsimp only [hM, Function.comp_apply]
    linarith
  have hz₀_ball : z₀ ∈ ball z₀ R := mem_ball_self hR
  have hp_eq : coordFromEuc I hdim p z₀ = p :=
    coordFromEuc_coordToEuc hdim (mem_chart_source H p)
  have hhM_p : ContMDiffAt I 𝓘(ℝ) ∞ hM p := by
    simpa only [hp_eq] using hhM_sm z₀ hz₀_ball
  have hu_sm : ContMDiffAt I 𝓘(ℝ) ∞ u p := hhM_p.congr_of_eventuallyEq hu_eq_hM
  have hu_lap : laplaceBeltrami I u p = 0 := by
    have hlap_eq : laplaceBeltrami I u p = laplaceBeltrami I hM p := by
      have hp_src : p ∈ (chartAt H p).source := mem_chart_source H p
      have hρ_pos : 0 < chartVolumeDensity (I := I) p p := chartVolumeDensity_pos (I := I) p hp_src
      have h1 := chartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim p hp_src
        (hu_sm.of_le (by simp))
      have h2 := chartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim p hp_src
        (hhM_p.of_le (by simp))
      have hcomp_ev : u ∘ coordFromEuc I hdim p =ᶠ[𝓝 z₀] hM ∘ coordFromEuc I hdim p := by
        have hfrom_cont : ContinuousAt (coordFromEuc I hdim p) z₀ :=
          (contMDiffOn_coordFromEuc hdim p).continuousOn.continuousAt
            ((isOpen_coordTarget hdim p).mem_nhds (hB_sub hz₀_ball))
        rw [← hp_eq] at hu_eq_hM
        exact hfrom_cont.eventually hu_eq_hM
      have ha_diff : ∀ i j, DifferentiableAt ℝ (fun w ↦ a w i j) z₀ := fun i j ↦
        ((contDiffOn_chartDivMatrix_entry hdim p i j).contDiffAt
          ((isOpen_coordTarget hdim p).mem_nhds (hB_sub hz₀_ball))).differentiableAt (by simp)
      have hu_c2 : ContDiffAt ℝ 2 (u ∘ coordFromEuc I hdim p) z₀ :=
        contDiffAt_comp_coordFromEuc hdim (hB_sub hz₀_ball)
          (by rw [hp_eq]; exact hu_sm.of_le (by simp))
      have hM_c2 : ContDiffAt ℝ 2 (hM ∘ coordFromEuc I hdim p) z₀ :=
        contDiffAt_comp_coordFromEuc hdim (hB_sub hz₀_ball)
          (by rw [hp_eq]; exact hhM_p.of_le (by simp))
      have hdiv : divMatrixGradient a (u ∘ coordFromEuc I hdim p) z₀ =
          divMatrixGradient a (hM ∘ coordFromEuc I hdim p) z₀ := by
        rw [divMatrixGradient_eq_nondivergence ha_diff hu_c2,
          divMatrixGradient_eq_nondivergence ha_diff hM_c2, hcomp_ev.fderiv_eq]
        have hfd_ev : fderiv ℝ (u ∘ coordFromEuc I hdim p) =ᶠ[𝓝 z₀]
            fderiv ℝ (hM ∘ coordFromEuc I hdim p) :=
          hcomp_ev.eventuallyEq_nhds.mono fun _ hw ↦ hw.fderiv_eq
        rw [hfd_ev.fderiv_eq]
      exact mul_left_cancel₀ hρ_pos.ne' (h1.trans (hdiv.trans h2.symm))
    rw [hlap_eq, ← hp_eq]
    exact hhM_lap z₀ hz₀_ball
  exact ⟨hu_sm, hu_lap⟩

end BarrierRegularity

/-! ### 3. Smoothness, unit gradient, and parallel gradient of the Busemann function -/

section BusemannParallel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {n : ℕ}

/-- **Smoothness and harmonicity of the Busemann function of a geodesic line.**
On a complete connected boundaryless `C^∞` Riemannian manifold of dimension `n + 1` with `Ric ≥ 0`,
the Busemann function `b₊ = busemannFun γ` of a geodesic line `γ` is `C^∞` and harmonic
everywhere. -/
theorem contMDiff_busemannFun_and_laplaceBeltrami_eq_zero
    (hdim : Module.finrank ℝ E = n + 1)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {γ : ℝ → M} (hγ : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|) :
    ContMDiff I 𝓘(ℝ) ∞ (busemannFun γ) ∧ ∀ x : M, laplaceBeltrami I (busemannFun γ) x = 0 := by
  have hγ_pos : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t| :=
    fun s t _ _ ↦ hγ s t
  have hγ_neg : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ (-s)) (γ (-t)) = |s - t| :=
    fun s t _ _ ↦ by
      rw [hγ (-s) (-t), show -s - -t = -(s - t) by ring, abs_neg]
  have hsup : IsBarrierSuperharmonic I (busemannFun γ) :=
    isBarrierSuperharmonic_busemannFun hRic hγ_pos
  have hsub : IsBarrierSuperharmonic I (-busemannFun γ) := by
    have hsum := busemannFun_add_reverse_eq_zero (I := I) hdim hRic hγ
    have heq : -busemannFun γ = busemannFun (fun t ↦ γ (-t)) := funext fun x ↦ by
      have hx := hsum x
      simp only [Pi.neg_apply]
      linarith
    rw [heq]
    exact isBarrierSuperharmonic_busemannFun hRic hγ_neg
  have hpoint : ∀ p : M, ContMDiffAt I 𝓘(ℝ) ∞ (busemannFun γ) p ∧
      laplaceBeltrami I (busemannFun γ) p = 0 := fun p ↦ by
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    set z₀ := coordToEuc I hdim p p
    have hz₀_mem : z₀ ∈ coordTarget I hdim p :=
      coordToEuc_mem_coordTarget hdim (mem_chart_source H p)
    have hfrom_c1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I 1
        (coordFromEuc I hdim p) z₀ :=
      ((contMDiffOn_coordFromEuc hdim p).of_le (by simp)).contMDiffAt
        ((isOpen_coordTarget hdim p).mem_nhds hz₀_mem)
    obtain ⟨r₁, hr₁, C, hC⟩ :=
      IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt (I := I) hfrom_c1
    obtain ⟨r₂, hr₂, hr₂_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_coordTarget hdim p) z₀ hz₀_mem
    set R : ℝ := min (r₁ / 3) (r₂ / 3)
    have hR : 0 < R := lt_min (by positivity) (by positivity)
    have hsub2 : closedBall z₀ (2 * R) ⊆ coordTarget I hdim p :=
      (closedBall_subset_ball (by linarith [min_le_right (r₁ / 3) (r₂ / 3)])).trans hr₂_sub
    have hball_r₁ : ball z₀ (2 * R) ⊆ ball z₀ r₁ :=
      ball_subset_ball (by linarith [min_le_left (r₁ / 3) (r₂ / 3)])
    have hlip : LipschitzOnWith (1 * C)
        (busemannFun γ ∘ coordFromEuc I hdim p) (ball z₀ (2 * R)) :=
      (lipschitzWith_busemannFun hγ_pos).comp_lipschitzOnWith (hC.mono hball_r₁)
    exact contMDiffAt_and_laplaceBeltrami_eq_zero_of_isBarrierSuperharmonic_of_lipschitz
      hdim hsup hsub hR hsub2 hlip
  exact ⟨fun p ↦ (hpoint p).1, fun p ↦ (hpoint p).2⟩

/-- **Unit gradient of the Busemann function.**
Under the hypotheses of `contMDiff_busemannFun_and_laplaceBeltrami_eq_zero`, the Riemannian
gradient of `busemannFun γ` has unit norm at every point. -/
theorem norm_mgradient_busemannFun_eq_one
    (hdim : Module.finrank ℝ E = n + 1)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {γ : ℝ → M} (hγ : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|) :
    ∀ x : M, ‖mgradient I (busemannFun γ) x‖ = 1 := by
  have hγ_pos : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t| :=
    fun s t _ _ ↦ hγ s t
  have hb_sm : ContMDiff I 𝓘(ℝ) ∞ (busemannFun γ) :=
    (contMDiff_busemannFun_and_laplaceBeltrami_eq_zero hdim hRic hγ).1
  intro x
  have hexp_univ : expDomain I M x = univ :=
    (Manifold.expDomain_eq_univ_iff (I := I) (M := M) (p := x)).mpr
      (isGeodesicallyCompleteAt_of_completeSpace x)
  have hderiv_exp : ∀ v : TangentSpace I x,
      HasDerivAt (fun t : ℝ ↦ busemannFun γ (riemannianExp I M x (t • v)))
        (inner ℝ (mgradient I (busemannFun γ) x) v) 0 := fun v ↦ by
    let c : ℝ → M := fun t ↦ riemannianExp I M x (t • v)
    have hJ : geodesicInterval I M x v = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
    have hc_eq : c = maximalGeodesic I M x v := funext fun t ↦ riemannianExp_smul x v t
    have hc_geo : IsGeodesicCurve I c := by
      rw [hc_eq, ← isGeodesicCurveOn_univ, ← hJ]
      exact (isGeodesicCurveOnFrom_maximalGeodesic x v).isGeodesicCurveOn
    have hc0 : c 0 = x := by simp [c]
    have hvel0 : curveVelocity I c 0 = v := by
      have hvel := (isGeodesicCurveOnFrom_maximalGeodesic x v).velocity_heq
      rw [hJ, curveVelocityWithin_univ, ← hc_eq] at hvel
      exact eq_of_heq hvel
    have hc_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I c 0 :=
      (((isGeodesicCurveOn_univ.mpr hc_geo).contMDiffOn).contMDiffAt
        univ_mem).mdifferentiableAt (by simp)
    have hd := hasDerivAt_comp_curve ((hb_sm (c 0)).mdifferentiableAt (by simp))
      (hasMFDerivAt_curveVelocity hc_mdiff)
    rw [hc0, hvel0, inner_mgradient] at *
    exact hd
  -- Upper bound: `‖∇b(x)‖ ≤ 1` from 1-Lipschitzness along `t ↦ exp_x(t ∇b(x))`.
  have hle : ‖mgradient I (busemannFun γ) x‖ ≤ 1 := by
    set v := mgradient I (busemannFun γ) x
    have hd := hderiv_exp v
    have hslope := hd.tendsto_slope_zero_right
    have hle_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ • (busemannFun γ (riemannianExp I M x (t • v)) -
          busemannFun γ (riemannianExp I M x ((0 : ℝ) • v))) ≤ ‖v‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_smul, riemannianExp_zero, smul_eq_mul]
      have hlip := abs_busemannFun_sub_le hγ_pos (riemannianExp I M x (t • v)) x
      have hdist : dist (riemannianExp I M x (t • v)) x ≤ t * ‖v‖ := by
        rw [dist_comm]
        calc dist x (riemannianExp I M x (t • v))
            ≤ ‖t • v‖ := dist_riemannianExp_le x (t • v)
          _ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
      have hdiff :
          busemannFun γ (riemannianExp I M x (t • v)) - busemannFun γ x ≤ t * ‖v‖ :=
        (le_abs_self _).trans (hlip.trans hdist)
      calc t⁻¹ * (busemannFun γ (riemannianExp I M x (t • v)) - busemannFun γ x)
          ≤ t⁻¹ * (t * ‖v‖) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.le)
        _ = ‖v‖ := by field_simp [ht.ne']
    have hsq_le : inner ℝ v v ≤ ‖v‖ :=
      le_of_tendsto hslope (by simpa only [zero_add] using hle_slope)
    rw [real_inner_self_eq_norm_sq] at hsq_le
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      nlinarith
  -- Lower bound: `1 ≤ ‖∇b(x)‖` from the asymptotic ray `σ` at `x`.
  have hge : 1 ≤ ‖mgradient I (busemannFun γ) x‖ := by
    obtain ⟨u, hu1, -, -, -, -, hσ_buse, -⟩ := exists_asymptoticRay (I := I) hγ_pos x
    have hd := hderiv_exp u
    have hslope := hd.tendsto_slope_zero_right
    have heq_slope : (fun _ : ℝ ↦ (-1 : ℝ)) =ᶠ[𝓝[>] (0 : ℝ)] fun t : ℝ ↦
        t⁻¹ • (busemannFun γ (riemannianExp I M x ((0 + t) • u)) -
          busemannFun γ (riemannianExp I M x ((0 : ℝ) • u))) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, zero_smul, riemannianExp_zero, hσ_buse t ht.le, smul_eq_mul]
      field_simp [ht.ne']
      ring
    have hlim_neg1 : Tendsto (fun t : ℝ ↦
        t⁻¹ • (busemannFun γ (riemannianExp I M x ((0 + t) • u)) -
          busemannFun γ (riemannianExp I M x ((0 : ℝ) • u)))) (𝓝[>] 0) (𝓝 (-1)) :=
      tendsto_const_nhds.congr' heq_slope
    have hinner_neg1 : inner ℝ (mgradient I (busemannFun γ) x) u = -1 :=
      tendsto_nhds_unique hslope hlim_neg1
    have hcs := abs_real_inner_le_norm (mgradient I (busemannFun γ) x) u
    rw [hinner_neg1, abs_neg, abs_one, hu1, mul_one] at hcs
    exact hcs
  exact le_antisymm hle hge

/-- **Parallel gradient of the Busemann function via Bochner's formula.**
Under the hypotheses of `contMDiff_busemannFun_and_laplaceBeltrami_eq_zero`, the Riemannian
gradient `mgradient I (busemannFun γ)` is parallel for the Levi-Civita connection. -/
theorem leviCivitaConnection_mgradient_busemannFun_eq_zero
    (hdim : Module.finrank ℝ E = n + 1)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {γ : ℝ → M} (hγ : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|) :
    ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M) (mgradient I (busemannFun γ)) x v = 0 := by
  obtain ⟨hb_sm, hb_lap⟩ := contMDiff_busemannFun_and_laplaceBeltrami_eq_zero hdim hRic hγ
  have hnorm1 := norm_mgradient_busemannFun_eq_one (I := I) hdim hRic hγ
  intro x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hboch := laplaceBeltrami_norm_sq_mgradient hb_sm x b
  have hnorm_fun : (fun y ↦ ‖mgradient I (busemannFun γ) y‖ ^ 2) = fun _ ↦ (1 : ℝ) :=
    funext fun y ↦ by rw [hnorm1 y, one_pow]
  have hlap_const : laplaceBeltrami I (fun _ : M ↦ (1 : ℝ)) x = 0 := by
    rw [laplaceBeltrami_eq_sum_hessian I _ x b]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hessian_def, mgradient_const, (leviCivitaConnection I M).zero, Pi.zero_apply,
      zero_apply, inner_zero_left]
  have hlap_fun : laplaceBeltrami I (busemannFun γ) = fun _ ↦ (0 : ℝ) := funext hb_lap
  rw [hnorm_fun, hlap_const, hlap_fun, mvfderiv_const, zero_apply,
    mul_zero, add_zero] at hboch
  have hric_nn : 0 ≤ (leviCivitaConnection I M).ricciTensor x
      (mgradient I (busemannFun γ) x) (mgradient I (busemannFun γ) x) := hRic x _
  have hsum_nn : 0 ≤ ∑ i, ∑ j, hessian I (busemannFun γ) x (b i) (b j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_zero : ∑ i, ∑ j, hessian I (busemannFun γ) x (b i) (b j) ^ 2 = 0 := by linarith
  have hhess_zero : ∀ i j, hessian I (busemannFun γ) x (b i) (b j) = 0 := fun i j ↦ by
    have hi : ∑ j', hessian I (busemannFun γ) x (b i) (b j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero i (Finset.mem_univ i)
    have hij : hessian I (busemannFun γ) x (b i) (b j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  have hbasis_zero : ∀ i,
      (leviCivitaConnection I M) (mgradient I (busemannFun γ)) x (b i) = 0 := fun i ↦ by
    rw [← b.sum_repr' ((leviCivitaConnection I M) (mgradient I (busemannFun γ)) x (b i))]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : inner ℝ (b j) ((leviCivitaConnection I M) (mgradient I (busemannFun γ)) x (b i)) =
        0 := by
      rw [real_inner_comm, ← hessian_def]
      exact hhess_zero i j
    rw [hj, zero_smul]
  intro v
  rw [← b.sum_repr' v, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, hbasis_zero i, smul_zero]

end BusemannParallel

end TauCeti

end
