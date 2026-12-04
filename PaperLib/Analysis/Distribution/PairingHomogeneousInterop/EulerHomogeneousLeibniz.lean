/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Distribution.ComplexPairing
public import PaperLib.Analysis.Distribution.Homogeneous.Dilation
public import PaperLib.Analysis.Distribution.Homogeneous.Euler
public import PaperLib.Analysis.Distribution.Leibniz
public import TauCeti.Analysis.Distribution.SmulLeft
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Complex Pairing, Homogeneous Euler Calculus, and Leibniz Order Bridge

This module bridges complex distributional pairing (`Distribution.complexPairing`), positive
homogeneity and radial Euler calculus (`Distribution.IsPosHomogeneous`, `Distribution.eulerOp`),
smooth-multiplier Leibniz calculus (`Distribution.smulLeftCLM`), local finite order bounds on
compact sets, and Dirac delta homogeneity on real normed spaces and Euclidean spaces.

All declarations in this module hold under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.DistributionInterop.eulerFun`: radial Euler derivative `x ↦ fderiv ℝ g x x`
  of a scalar function `g : E → ℝ`.
* `PaperLib.Analysis.DistributionInterop.HasCompactOrderBound`: compact-support seminorm bound
  of order `N` for real-paired distributions `T : 𝓓'(Ω, F)`.
* `PaperLib.Analysis.DistributionInterop.HasCompactComplexOrderBound`: compact-support seminorm
  bound of order `N` for complex-paired distributions `T : 𝓓'(Ω, ℂ)`.
* `PaperLib.Analysis.DistributionInterop.complexDiracDelta`: complex-valued Dirac delta
  distribution pushed forward along `Complex.ofRealCLM`.

## Main results

* Complex-pairing and homothety characterizations of positive homogeneity and functoriality under
  continuous linear postcomposition, complex scaling, and conjugation
  (`isPosHomogeneous_iff_complexPairing`, `isPosHomogeneous_iff_complexPairing_homothety`,
  `isPosHomogeneous_mapCLM`, `isPosHomogeneous_complex_smul`, `isPosHomogeneous_conj`).
* Degree-shift calculus under directional differentiation and smooth homogeneous multiplication
  (`homogeneous_iterate_lineDerivOp_degree_shift`,
  `homogeneous_lineDerivOp_complexPairing_scale`, `lineDerivFun_isPosHomogeneous`,
  `leibniz_homogeneous_degree_shift`).
* Euler operator calculus, complex-pairing eigenvalue characterization, Euler–Leibniz product rule,
  and directional-derivative commutator (`complexPairing_eulerOp`, `eulerOp_mapCLM`,
  `eulerOp_smulLeftCLM`, `eulerOp_lineDerivOp_comm`,
  `eulerOperator_complexPairing_eigenvalue_iff_homogeneous`).
* Compact distributional order stability under smooth multipliers and directional derivatives
  (`hasCompactOrderBound_iff_complex`, `leibniz_smoothMultiplier_order_preserved`,
  `leibniz_smoothMultiplier_complexOrder_preserved`, `lineDerivOp_order_le_succ`,
  `iteratedLineDerivOp_order_le_add`, `leibniz_lineDerivOp_smulLeftCLM_order_bound`).
* Dirac delta degree `-d` homogeneity, Euler eigenvalues, and sharp compact order bounds
  (`diracDelta_euclidean_homogeneous_minusDim`, `complexDiracDelta_zero_homogeneous_minusDim`,
  `eulerOp_diracDelta_zero`, `eulerOp_complexDiracDelta_zero`,
  `eulerOp_iteratedLineDerivOp_diracDelta_zero`, `hasCompactOrderBound_diracDelta`,
  `hasCompactOrderBound_smulLeftCLM_diracDelta`, `hasCompactOrderBound_lineDerivOp_diracDelta`,
  `not_hasCompactOrderBound_zero_lineDerivOp_diracDelta`).

## References

* J. J. Duistermaat and J. A. C. Kolk, *Distributions: Theory and Applications*, Birkhäuser, 2010,
  `doi:10.1007/978-0-8176-4675-2`.
* I. M. Gel'fand and G. E. Shilov, *Generalized Functions, Volume 1: Properties and Operations*,
  AMS Chelsea Publishing, 2016, `doi:10.1090/chel/377`.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in
  Mathematics, Springer, 2003, `doi:10.1007/978-3-642-61497-2`.
* R. P. Kanwal, *Generalized Functions: Theory and Technique*, 2nd ed., Birkhäuser, 1997,
  `doi:10.1007/978-1-4684-0035-9`.
-/

public section

noncomputable section

open Complex Filter Metric Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv Topology

namespace PaperLib.Analysis.DistributionInterop

/-! ### Section 1: Complex-Pairing Characterization & Degree-Shift Calculus -/

section ComplexPairingHomogeneity

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {Ω : Opens E} {n : ℕ∞}

private lemma postcompCLM_dilateCLM {G G' : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (L : G →L[ℝ] G') {r : ℝ} (hr : r ≠ 0) (hΩ : Set.MapsTo (fun x : E ↦ r • x) Ω Ω)
    (φ : 𝓓^{n}(Ω, G)) :
    TestFunction.postcompCLM (𝕜 := ℝ) L (TestFunction.dilateCLM hr hΩ φ) =
      TestFunction.dilateCLM hr hΩ (TestFunction.postcompCLM (𝕜 := ℝ) L φ) := by
  ext x
  simp

/-- Complex-pairing characterization of positive homogeneity: a complex-valued distribution
`T : 𝓓'^{n}(Ω, ℂ)` on an open cone `Ω` is positively homogeneous of degree `deg : ℝ` if and only
if for every `r > 0` and complex test function `φ : 𝓓^{n}(Ω, ℂ)`,
`T.complexPairing (dilateCLM hr.ne' (hΩ hr) φ) =
  (r ^ (finrank ℝ E + deg) : ℂ) * T.complexPairing φ`. -/
theorem isPosHomogeneous_iff_complexPairing (hΩ : Distribution.IsOpenCone Ω) (deg : ℝ)
    (T : 𝓓'^{n}(Ω, ℂ)) :
    Distribution.IsPosHomogeneous hΩ deg T ↔
      ∀ ⦃r : ℝ⦄ (hr : 0 < r) (φ : 𝓓^{n}(Ω, ℂ)),
        T.complexPairing (TestFunction.dilateCLM hr.ne' (hΩ hr) φ) =
          ((r ^ ((Module.finrank ℝ E : ℝ) + deg) : ℝ) : ℂ) * T.complexPairing φ := by
  rw [Distribution.isPosHomogeneous_iff_apply]
  constructor
  · intro hT r hr φ
    simp only [Distribution.complexPairing_apply, postcompCLM_dilateCLM, hT hr, real_smul]
    ring
  · intro hT r hr φ
    have h := hT hr (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)
    have hcomm :
        TestFunction.dilateCLM hr.ne' (hΩ hr)
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) =
          TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
            (TestFunction.dilateCLM hr.ne' (hΩ hr) φ) :=
      (postcompCLM_dilateCLM Complex.ofRealCLM hr.ne' (hΩ hr) φ).symm
    rw [hcomm, Distribution.complexPairing_postcompCLM_ofRealCLM,
      Distribution.complexPairing_postcompCLM_ofRealCLM] at h
    simpa [real_smul] using h

/-- Geometric homothety characterization of positive homogeneity via `complexPairing`:
`T` is positively homogeneous of degree `deg` iff
`(homothetyPullbackCLM hr (hΩ hr) T).complexPairing φ = (r ^ deg : ℂ) * T.complexPairing φ`
for all `r > 0` and `φ : 𝓓(Ω, ℂ)`. -/
theorem isPosHomogeneous_iff_complexPairing_homothety (hΩ : Distribution.IsOpenCone Ω) (deg : ℝ)
    (T : 𝓓'(Ω, ℂ)) :
    Distribution.IsPosHomogeneous hΩ deg T ↔
      ∀ ⦃r : ℝ⦄ (hr : 0 < r) (φ : 𝓓(Ω, ℂ)),
        (Distribution.homothetyPullbackCLM hr (hΩ hr) T).complexPairing φ =
          ((r ^ deg : ℝ) : ℂ) * T.complexPairing φ := by
  rw [isPosHomogeneous_iff_complexPairing hΩ deg T]
  have hhom_pair : ∀ ⦃r : ℝ⦄ (hr : 0 < r) (φ : 𝓓(Ω, ℂ)),
      (Distribution.homothetyPullbackCLM hr (hΩ hr) T).complexPairing φ =
        ((r ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) *
          T.complexPairing (TestFunction.dilateCLM hr.ne' (hΩ hr) φ) := by
    intro r hr φ
    have h1 : (Distribution.homothetyPullbackCLM hr (hΩ hr) T : 𝓓'(Ω, ℂ)) =
        (((r ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ)) •
          Distribution.dilateCLM hr.ne' (hΩ hr) T := by
      ext ψ
      simp [Distribution.homothetyPullbackCLM_def, real_smul]
    have hdil : (Distribution.dilateCLM hr.ne' (hΩ hr) T).complexPairing φ =
        T.complexPairing (TestFunction.dilateCLM hr.ne' (hΩ hr) φ) := by
      rw [Distribution.dilateCLM_def, Distribution.complexPairing_transportCLM,
        TestFunction.dilateCLM_def]
    rw [h1, Distribution.complexPairing_smul, hdil]
  constructor
  · intro hT r hr φ
    rw [hhom_pair hr φ, hT hr, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hr,
      neg_add_cancel_left]
  · intro hT r hr φ
    have h1 := congrArg (((r ^ (Module.finrank ℝ E : ℝ) : ℝ) : ℂ) * ·) (hT hr φ)
    rw [hhom_pair hr φ, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hr, add_neg_cancel,
      Real.rpow_zero, Complex.ofReal_one, one_mul, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add hr] at h1
    exact h1

/-- Postcomposition with a continuous `ℝ`-linear map `A : F →L[ℝ] F'` preserves positive
homogeneity of degree `deg`. -/
theorem isPosHomogeneous_mapCLM (A : F →L[ℝ] F') {hΩ : Distribution.IsOpenCone Ω} {deg : ℝ}
    {T : 𝓓'^{n}(Ω, F)} (hT : Distribution.IsPosHomogeneous hΩ deg T) :
    Distribution.IsPosHomogeneous hΩ deg (Distribution.mapCLM A T) := by
  rw [Distribution.isPosHomogeneous_iff_apply] at hT ⊢
  intro r hr φ
  rw [Distribution.mapCLM_apply, hT hr, map_smul, Distribution.mapCLM_apply]

/-- Complex scalar multiplication preserves positive homogeneity of degree `deg` on
`𝓓'^{n}(Ω, ℂ)`. -/
theorem isPosHomogeneous_complex_smul {hΩ : Distribution.IsOpenCone Ω} {deg : ℝ}
    {T : 𝓓'^{n}(Ω, ℂ)} (hT : Distribution.IsPosHomogeneous hΩ deg T) (c : ℂ) :
    Distribution.IsPosHomogeneous hΩ deg (c • T) := by
  rw [isPosHomogeneous_iff_complexPairing] at hT ⊢
  intro r hr φ
  rw [Distribution.complexPairing_smul, hT hr, Distribution.complexPairing_smul]
  ring

/-- Distributional value-wise complex conjugation `mapCLM conjCLE` preserves positive homogeneity of
degree `deg`. -/
theorem isPosHomogeneous_conj {hΩ : Distribution.IsOpenCone Ω} {deg : ℝ}
    {T : 𝓓'^{n}(Ω, ℂ)} (hT : Distribution.IsPosHomogeneous hΩ deg T) :
    Distribution.IsPosHomogeneous hΩ deg
      (Distribution.mapCLM Complex.conjCLE.toContinuousLinearMap T) :=
  isPosHomogeneous_mapCLM Complex.conjCLE.toContinuousLinearMap hT

/-- Repeated directional differentiation `(∂_{v})^[k] T` along a single direction `v : E` shifts
the degree of positive homogeneity down by `k`. -/
theorem homogeneous_iterate_lineDerivOp_degree_shift {hΩ : Distribution.IsOpenCone Ω} {deg : ℝ}
    {T : 𝓓'(Ω, F)} (hT : Distribution.IsPosHomogeneous hΩ deg T) (v : E) (k : ℕ) :
    Distribution.IsPosHomogeneous hΩ (deg - k) ((LineDeriv.lineDerivOp v)^[k] T) := by
  simpa using hT.iteratedLineDerivOp (fun _ : Fin k ↦ v)

/-- Complex-pairing scaling law for directional derivatives of positively homogeneous complex
distributions: `(∂_{v} T).complexPairing (dilateCLM hr.ne' (hΩ hr) φ) =
(r ^ (finrank ℝ E + deg - 1) : ℂ) * (∂_{v} T).complexPairing φ`. -/
theorem homogeneous_lineDerivOp_complexPairing_scale {hΩ : Distribution.IsOpenCone Ω} {deg : ℝ}
    {T : 𝓓'(Ω, ℂ)} (hT : Distribution.IsPosHomogeneous hΩ deg T) (v : E)
    {r : ℝ} (hr : 0 < r) (φ : 𝓓(Ω, ℂ)) :
    (∂_{v} T).complexPairing (TestFunction.dilateCLM hr.ne' (hΩ hr) φ) =
      ((r ^ ((Module.finrank ℝ E : ℝ) + deg - 1) : ℝ) : ℂ) * (∂_{v} T).complexPairing φ := by
  have h := (isPosHomogeneous_iff_complexPairing hΩ (deg - 1) (∂_{v} T)).1
    (hT.lineDerivOp v) hr φ
  simpa [add_sub_assoc] using h

/-- If `g : E → ℝ` is differentiable and positively homogeneous of degree `μ`
(`g (r • x) = r ^ μ * g x` for `r > 0`), then its directional derivative
`Distribution.lineDerivFun v g` is positively homogeneous of degree `μ - 1`. -/
theorem lineDerivFun_isPosHomogeneous {g : E → ℝ} {μ : ℝ} (hg : Differentiable ℝ g)
    (hhom : ∀ ⦃r : ℝ⦄, 0 < r → ∀ x, g (r • x) = r ^ μ * g x) (v : E) :
    ∀ ⦃r : ℝ⦄, 0 < r → ∀ x,
      Distribution.lineDerivFun v g (r • x) = r ^ (μ - 1) * Distribution.lineDerivFun v g x := by
  intro r hr x
  have h1 : HasFDerivAt (fun y : E ↦ g (r • y))
      ((fderiv ℝ g (r • x)).comp (r • ContinuousLinearMap.id ℝ E)) x :=
    (hg (r • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  have h2 : HasFDerivAt (fun y : E ↦ r ^ μ * g y) (r ^ μ • fderiv ℝ g x) x :=
    (hg x).hasFDerivAt.const_smul (r ^ μ)
  have hfun : (fun y : E ↦ g (r • y)) = fun y : E ↦ r ^ μ * g y := funext (hhom hr)
  have hfderiv : (fderiv ℝ g (r • x)).comp (r • ContinuousLinearMap.id ℝ E) =
      r ^ μ • fderiv ℝ g x :=
    h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hfun)))
  have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hfderiv
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, map_smul] at hv
  rw [Distribution.lineDerivFun_apply, Distribution.lineDerivFun_apply, Real.rpow_sub_one hr.ne']
  have hdiv := congrArg (· / r) hv
  rw [mul_div_cancel_left₀ _ hr.ne'] at hdiv
  rw [hdiv]
  ring

/-- Leibniz-homogeneity bridge: when `g : E → ℝ` is `C^∞` and positively homogeneous of degree `μ`,
and `T : 𝓓'(Ω, F)` is positively homogeneous of degree `deg` on an open cone `Ω`, then
`(hg.lineDerivFun v) • T`, `g • (∂_{v} T)`, and `∂_{v} (g • T)` are all positively homogeneous of
degree `deg + μ - 1` and satisfy `∂_{v} (g • T) = (∂_{v} g) • T + g • (∂_{v} T)`. -/
theorem leibniz_homogeneous_degree_shift {hΩ : Distribution.IsOpenCone Ω} {deg μ : ℝ}
    {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hhom : ∀ ⦃r : ℝ⦄, 0 < r → ∀ x, g (r • x) = r ^ μ * g x)
    {T : 𝓓'(Ω, F)} (hT : Distribution.IsPosHomogeneous hΩ deg T) (v : E) :
    Distribution.IsPosHomogeneous hΩ (deg + μ - 1)
        (Distribution.smulLeftCLM (hg.lineDerivFun v) T) ∧
      Distribution.IsPosHomogeneous hΩ (deg + μ - 1)
        (Distribution.smulLeftCLM hg (∂_{v} T)) ∧
      Distribution.IsPosHomogeneous hΩ (deg + μ - 1)
        (∂_{v} (Distribution.smulLeftCLM hg T)) ∧
      ∂_{v} (Distribution.smulLeftCLM hg T) =
        Distribution.smulLeftCLM (hg.lineDerivFun v) T +
          Distribution.smulLeftCLM hg (∂_{v} T) := by
  have h1 : Distribution.IsPosHomogeneous hΩ (deg + μ - 1)
      (Distribution.smulLeftCLM (hg.lineDerivFun v) T) := by
    rw [add_sub_assoc]
    exact hT.smulLeftCLM (hg.lineDerivFun v)
      (lineDerivFun_isPosHomogeneous (hg.differentiable (by simp)) hhom v)
  have h2 : Distribution.IsPosHomogeneous hΩ (deg + μ - 1)
      (Distribution.smulLeftCLM hg (∂_{v} T)) := by
    rw [show deg + μ - 1 = (deg - 1) + μ by ring]
    exact (hT.lineDerivOp v).smulLeftCLM hg hhom
  have hleib := Distribution.lineDerivOp_smulLeftCLM hg T v
  have h3 : Distribution.IsPosHomogeneous hΩ (deg + μ - 1)
      (∂_{v} (Distribution.smulLeftCLM hg T)) := by
    rw [hleib]
    exact h1.add h2
  exact ⟨h1, h2, h3, hleib⟩

end ComplexPairingHomogeneity

/-! ### Section 2: Euler Operator Eigenvalue Characterization, Commutator & Leibniz Rule -/

section EulerCalculus

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {Ω : Opens E}

/-- Radial Euler derivative of a scalar function `g : E → ℝ`, defined by
`eulerFun g x = fderiv ℝ g x x`. -/
@[expose] def eulerFun (g : E → ℝ) : E → ℝ :=
  fun x ↦ fderiv ℝ g x x

/-- Pointwise evaluation of `eulerFun`. -/
@[grind =]
theorem eulerFun_apply (g : E → ℝ) (x : E) :
    eulerFun g x = fderiv ℝ g x x := rfl

/-- If `g : E → ℝ` is smooth (`C^∞`), then `eulerFun g` is smooth (`C^∞`). -/
@[fun_prop]
theorem contDiff_eulerFun {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (eulerFun g) :=
  (contDiff_infty_iff_fderiv.mp hg).2.clm_apply contDiff_id

/-- Finite-basis expansion of `eulerFun`: for any finite basis `b` of `E`,
`eulerFun g x = ∑ i, b.coord i x * Distribution.lineDerivFun (b i) g x`. -/
theorem eulerFun_eq_sum_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (g : E → ℝ) (x : E) :
    eulerFun g x = ∑ i, b.coord i x * Distribution.lineDerivFun (b i) g x := by
  rw [eulerFun_apply]
  have hsum : (∑ i, b.coord i x • b i) = x := b.sum_repr x
  have hlin : fderiv ℝ g x x = fderiv ℝ g x (∑ i, b.coord i x • b i) := by rw [hsum]
  rw [hlin, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, Distribution.lineDerivFun_apply]

/-- Complex-pairing Euler operator identity:
`(Distribution.eulerOp T).complexPairing φ =
  -T.complexPairing (TestFunction.eulerCLM φ + (Module.finrank ℝ E : ℝ) • φ)`. -/
theorem complexPairing_eulerOp (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (Distribution.eulerOp T).complexPairing φ =
      -T.complexPairing (TestFunction.eulerCLM φ + (Module.finrank ℝ E : ℝ) • φ) := by
  have heuler_post : ∀ (L : ℂ →L[ℝ] ℝ) (ψ : 𝓓(Ω, ℂ)),
      TestFunction.postcompCLM (𝕜 := ℝ) L (TestFunction.eulerCLM ψ) =
        TestFunction.eulerCLM (TestFunction.postcompCLM (𝕜 := ℝ) L ψ) := by
    intro L ψ
    ext x
    rw [TestFunction.postcompCLM_apply, Function.comp_apply, TestFunction.eulerCLM_apply,
      TestFunction.eulerCLM_apply, TestFunction.postcompCLM_apply]
    have hψ : DifferentiableAt ℝ (ψ : E → ℂ) x := ψ.contDiff.differentiable (by simp) x
    have hf : fderiv ℝ (L ∘ (ψ : E → ℂ)) x = L.comp (fderiv ℝ (ψ : E → ℂ) x) :=
      (L.hasFDerivAt.comp x hψ.hasFDerivAt).fderiv
    rw [hf, ContinuousLinearMap.comp_apply]
  have hsmul_post : ∀ (L : ℂ →L[ℝ] ℝ) (c : ℝ) (ψ : 𝓓(Ω, ℂ)),
      TestFunction.postcompCLM (𝕜 := ℝ) L (c • ψ) =
        c • TestFunction.postcompCLM (𝕜 := ℝ) L ψ := by
    intro L c ψ
    ext x
    simp
  simp only [Distribution.complexPairing_apply, Distribution.eulerOp_apply, map_add,
    heuler_post, hsmul_post]
  ring

/-- Postcomposition with a continuous `ℝ`-linear map `A : F →L[ℝ] F'` commutes with
`Distribution.eulerOp`. -/
@[simp]
theorem eulerOp_mapCLM (A : F →L[ℝ] F') (T : 𝓓'(Ω, F)) :
    Distribution.eulerOp (Distribution.mapCLM A T) =
      Distribution.mapCLM A (Distribution.eulerOp T) := by
  ext φ
  simp [Distribution.eulerOp_apply]

private lemma testFunction_eulerCLM_smulLeftCLM {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (φ : 𝓓(Ω, ℝ)) :
    TestFunction.eulerCLM (TestFunction.smulLeftCLM hg φ) =
      TestFunction.smulLeftCLM (contDiff_eulerFun hg) φ +
        TestFunction.smulLeftCLM hg (TestFunction.eulerCLM φ) := by
  ext x
  have hgx : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  have hφx : DifferentiableAt ℝ (φ : E → ℝ) x := φ.contDiff.differentiable (by simp) x
  rw [TestFunction.eulerCLM_apply, TestFunction.coe_smulLeftCLM]
  change fderiv ℝ (fun y ↦ g y • φ y) x x = _
  rw [fderiv_fun_smul hgx hφx]
  simp [eulerFun_apply, add_comm]

/-- Distributional Euler–Leibniz product rule: for every smooth multiplier
`hg : ContDiff ℝ (⊤ : ℕ∞) g` and distribution `T : 𝓓'(Ω, F)`, `eulerOp (smulLeftCLM hg T)` equals
`smulLeftCLM (contDiff_eulerFun hg) T + smulLeftCLM hg (eulerOp T)`. -/
theorem eulerOp_smulLeftCLM {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (T : 𝓓'(Ω, F)) :
    Distribution.eulerOp (Distribution.smulLeftCLM hg T) =
      Distribution.smulLeftCLM (contDiff_eulerFun hg) T +
        Distribution.smulLeftCLM hg (Distribution.eulerOp T) := by
  ext φ
  have h1 : TestFunction.smulLeftCLM hg (TestFunction.eulerCLM φ + (Module.finrank ℝ E : ℝ) • φ) =
      TestFunction.eulerCLM (TestFunction.smulLeftCLM hg φ) +
        (Module.finrank ℝ E : ℝ) • TestFunction.smulLeftCLM hg φ -
        TestFunction.smulLeftCLM (contDiff_eulerFun hg) φ := by
    rw [map_add, map_smul, testFunction_eulerCLM_smulLeftCLM hg φ]
    abel
  rw [Distribution.eulerOp_apply, Distribution.smulLeftCLM_apply, h1, map_sub, map_add, map_smul,
    add_apply, Distribution.smulLeftCLM_apply, Distribution.smulLeftCLM_apply,
    Distribution.eulerOp_apply, map_add, map_smul]
  abel

/-- Commutator of the radial Euler operator and directional differentiation on `𝓓'(Ω, F)` in finite
dimension: `Distribution.eulerOp (∂_{v} T) = ∂_{v} (Distribution.eulerOp T) - ∂_{v} T`. -/
theorem eulerOp_lineDerivOp_comm [FiniteDimensional ℝ E] (T : 𝓓'(Ω, F)) (v : E) :
    Distribution.eulerOp (∂_{v} T) = ∂_{v} (Distribution.eulerOp T) - ∂_{v} T := by
  let b := Module.Basis.ofVectorSpace ℝ E
  rw [Distribution.eulerOp_eq_sum_basis b (∂_{v} T), Distribution.eulerOp_eq_sum_basis b T,
    LineDeriv.lineDerivOp_sum]
  have hterm : ∀ i,
      Distribution.smulLeftCLM (LinearMap.toContinuousLinearMap (b.coord i)).contDiff
        (∂_{v} (∂_{b i} T)) =
      ∂_{v} (Distribution.smulLeftCLM (LinearMap.toContinuousLinearMap (b.coord i)).contDiff
        (∂_{b i} T)) -
      b.coord i v • (∂_{b i} T) := by
    intro i
    let L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
    have hleib :
        ∂_{v} (Distribution.smulLeftCLM L.contDiff (∂_{b i} T)) =
          L v • (∂_{b i} T) +
            Distribution.smulLeftCLM L.contDiff (∂_{v} (∂_{b i} T)) :=
      Distribution.lineDerivOp_smulLeftCLM_clm L (∂_{b i} T) v
    have hL : L v = b.coord i v := rfl
    rw [hL, add_comm] at hleib
    exact eq_sub_of_add_eq hleib.symm
  have hswap : ∀ i,
      Distribution.smulLeftCLM (LinearMap.toContinuousLinearMap (b.coord i)).contDiff
        (∂_{b i} (∂_{v} T)) =
      Distribution.smulLeftCLM (LinearMap.toContinuousLinearMap (b.coord i)).contDiff
        (∂_{v} (∂_{b i} T)) := by
    intro i
    rw [Distribution.lineDerivOp_comm T (b i) v]
  have hsum_comm : (∑ i, Distribution.smulLeftCLM
      (LinearMap.toContinuousLinearMap (b.coord i)).contDiff (∂_{b i} (∂_{v} T))) =
      ∑ i, Distribution.smulLeftCLM
      (LinearMap.toContinuousLinearMap (b.coord i)).contDiff (∂_{v} (∂_{b i} T)) :=
    Finset.sum_congr rfl fun i _ ↦ hswap i
  have hsum_term :
      (∑ i, Distribution.smulLeftCLM (LinearMap.toContinuousLinearMap (b.coord i)).contDiff
        (∂_{v} (∂_{b i} T))) =
      ∑ i, (∂_{v} (Distribution.smulLeftCLM (LinearMap.toContinuousLinearMap (b.coord i)).contDiff
        (∂_{b i} T)) - b.coord i v • (∂_{b i} T)) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum_comm, hsum_term, Finset.sum_sub_distrib]
  congr 1
  have hv_sum : (∑ i, b.coord i v • b i) = v := b.sum_repr v
  have hderiv_sum : (∑ i, b.coord i v • ∂_{b i} T) = ∂_{v} T := by
    conv_rhs => rw [← hv_sum]
    rw [LineDeriv.lineDerivOp_left_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LineDeriv.lineDerivOp_left_smul]
  exact hderiv_sum

/-- Complex-pairing form of Euler's homogeneous distribution theorem: `T : 𝓓'(Ω, ℂ)` is
positively homogeneous of degree `deg` iff for all `φ : 𝓓(Ω, ℂ)`,
`T.complexPairing (TestFunction.eulerCLM φ) =
  -(((Module.finrank ℝ E : ℝ) + deg : ℝ) : ℂ) * T.complexPairing φ`. -/
theorem eulerOperator_complexPairing_eigenvalue_iff_homogeneous
    (hΩ : Distribution.IsOpenCone Ω) (deg : ℝ) (T : 𝓓'(Ω, ℂ)) :
    (∀ φ : 𝓓(Ω, ℂ),
      T.complexPairing (TestFunction.eulerCLM φ) =
        -(((Module.finrank ℝ E : ℝ) + deg : ℝ) : ℂ) * T.complexPairing φ) ↔
      Distribution.IsPosHomogeneous hΩ deg T := by
  rw [Distribution.isPosHomogeneous_iff_eulerOp_eq_smul hΩ deg T]
  constructor
  · intro h
    ext φ
    have hC := h (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)
    have heul : TestFunction.eulerCLM (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) =
        TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (TestFunction.eulerCLM φ) := by
      ext x
      rw [TestFunction.eulerCLM_apply, TestFunction.postcompCLM_apply,
        TestFunction.postcompCLM_apply, Function.comp_apply, TestFunction.eulerCLM_apply]
      have hφ : DifferentiableAt ℝ (φ : E → ℝ) x := φ.contDiff.differentiable (by simp) x
      have hf : fderiv ℝ (Complex.ofRealCLM ∘ (φ : E → ℝ)) x =
          Complex.ofRealCLM.comp (fderiv ℝ (φ : E → ℝ) x) :=
        (Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
      rw [hf, ContinuousLinearMap.comp_apply]
    rw [heul, Distribution.complexPairing_postcompCLM_ofRealCLM,
      Distribution.complexPairing_postcompCLM_ofRealCLM] at hC
    have hR : T (TestFunction.eulerCLM φ) = -((Module.finrank ℝ E : ℝ) + deg) * T φ := by
      simpa using hC
    rw [Distribution.eulerOp_apply, map_add, map_smul, hR, smul_apply, real_smul, real_smul]
    ring
  · intro hE φ
    have hc := congrArg (fun S : 𝓓'(Ω, ℂ) ↦ S.complexPairing φ) hE
    have hsmul : (deg • T).complexPairing φ = ((deg : ℝ) : ℂ) * T.complexPairing φ := by
      have h1 : (deg • T : 𝓓'(Ω, ℂ)) = ((deg : ℝ) : ℂ) • T := by
        ext ψ
        simp [real_smul]
      rw [h1, Distribution.complexPairing_smul]
    have hdim : T.complexPairing ((Module.finrank ℝ E : ℝ) • φ) =
        (((Module.finrank ℝ E : ℝ) : ℂ) * T.complexPairing φ) := by
      have h1 : ((Module.finrank ℝ E : ℝ) • φ : 𝓓(Ω, ℂ)) =
          (((Module.finrank ℝ E : ℝ) : ℂ)) • φ := by
        ext x
        simp [real_smul]
      rw [h1, map_smul, smul_eq_mul]
    rw [complexPairing_eulerOp, map_add, hsmul, hdim] at hc
    push_cast at hc ⊢
    linear_combination -hc

end EulerCalculus

/-! ### Section 3: Compact Distributional Order & Smooth-Multiplier Leibniz Continuity -/

section CompactOrder

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {Ω : Opens E}

/-- A distribution `T : 𝓓'(Ω, F)` has order at most `N` on `K : Set E` if there exists `C ≥ 0` such
that `‖T φ‖ ≤ C * M` for every test function `φ : 𝓓(Ω, ℝ)` with `tsupport φ ⊆ K` whose derivatives
up to order `N` are uniformly bounded by `M ≥ 0`. -/
def HasCompactOrderBound (T : 𝓓'(Ω, F)) (K : Set E) (N : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓(Ω, ℝ), tsupport (φ : E → ℝ) ⊆ K → ∀ M : ℝ, 0 ≤ M →
    (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i (φ : E → ℝ) x‖ ≤ M) → ‖T φ‖ ≤ C * M

/-- Complex-pairing order bound on `K : Set E` of order at most `N` for `T : 𝓓'(Ω, ℂ)`. -/
def HasCompactComplexOrderBound (T : 𝓓'(Ω, ℂ)) (K : Set E) (N : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓(Ω, ℂ), tsupport (φ : E → ℂ) ⊆ K → ∀ M : ℝ, 0 ≤ M →
    (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i (φ : E → ℂ) x‖ ≤ M) → ‖T.complexPairing φ‖ ≤ C * M

/-- Definitional characterization of `HasCompactOrderBound`. -/
theorem hasCompactOrderBound_iff (T : 𝓓'(Ω, F)) (K : Set E) (N : ℕ) :
    HasCompactOrderBound T K N ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓(Ω, ℝ), tsupport (φ : E → ℝ) ⊆ K → ∀ M : ℝ, 0 ≤ M →
        (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i (φ : E → ℝ) x‖ ≤ M) → ‖T φ‖ ≤ C * M := Iff.rfl

/-- Definitional characterization of `HasCompactComplexOrderBound`. -/
theorem hasCompactComplexOrderBound_iff (T : 𝓓'(Ω, ℂ)) (K : Set E) (N : ℕ) :
    HasCompactComplexOrderBound T K N ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓(Ω, ℂ), tsupport (φ : E → ℂ) ⊆ K → ∀ M : ℝ, 0 ≤ M →
        (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i (φ : E → ℂ) x‖ ≤ M) →
          ‖T.complexPairing φ‖ ≤ C * M := Iff.rfl

/-- Monotonicity of `HasCompactOrderBound` in the derivative order `N`. -/
theorem HasCompactOrderBound.mono_order {T : 𝓓'(Ω, F)} {K : Set E} {N₁ N₂ : ℕ}
    (h : HasCompactOrderBound T K N₁) (hN : N₁ ≤ N₂) :
    HasCompactOrderBound T K N₂ := by
  obtain ⟨C, hC, hT⟩ := h
  exact ⟨C, hC, fun φ hφ M hM hφM ↦ hT φ hφ M hM fun i hi x ↦ hφM i (hi.trans hN) x⟩

/-- Anti-monotonicity of `HasCompactOrderBound` in the support set `K`. -/
theorem HasCompactOrderBound.mono_set {T : 𝓓'(Ω, F)} {K₁ K₂ : Set E} {N : ℕ}
    (h : HasCompactOrderBound T K₂ N) (hK : K₁ ⊆ K₂) :
    HasCompactOrderBound T K₁ N := by
  obtain ⟨C, hC, hT⟩ := h
  exact ⟨C, hC, fun φ hφ M hM hφM ↦ hT φ (hφ.trans hK) M hM hφM⟩

/-- The zero distribution has compact order `0` on every set `K`. -/
theorem hasCompactOrderBound_zero (K : Set E) :
    HasCompactOrderBound (0 : 𝓓'(Ω, F)) K 0 :=
  ⟨0, le_rfl, fun _ _ M _ _ ↦ by simp⟩

/-- Closure of `HasCompactOrderBound` under addition (taking the maximum of the two orders). -/
theorem HasCompactOrderBound.add {T₁ T₂ : 𝓓'(Ω, F)} {K : Set E} {N₁ N₂ : ℕ}
    (h₁ : HasCompactOrderBound T₁ K N₁) (h₂ : HasCompactOrderBound T₂ K N₂) :
    HasCompactOrderBound (T₁ + T₂) K (max N₁ N₂) := by
  obtain ⟨C₁, hC₁, hT₁⟩ := h₁.mono_order (le_max_left N₁ N₂)
  obtain ⟨C₂, hC₂, hT₂⟩ := h₂.mono_order (le_max_right N₁ N₂)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun φ hφ M hM hφM ↦ ?_⟩
  calc ‖(T₁ + T₂) φ‖ = ‖T₁ φ + T₂ φ‖ := rfl
    _ ≤ ‖T₁ φ‖ + ‖T₂ φ‖ := norm_add_le _ _
    _ ≤ C₁ * M + C₂ * M := add_le_add (hT₁ φ hφ M hM hφM) (hT₂ φ hφ M hM hφM)
    _ = (C₁ + C₂) * M := by ring

/-- Closure of `HasCompactOrderBound` under negation. -/
theorem HasCompactOrderBound.neg {T : 𝓓'(Ω, F)} {K : Set E} {N : ℕ}
    (h : HasCompactOrderBound T K N) :
    HasCompactOrderBound (-T) K N := by
  obtain ⟨C, hC, hT⟩ := h
  exact ⟨C, hC, fun φ hφ M hM hφM ↦ by simpa using hT φ hφ M hM hφM⟩

/-- Closure of `HasCompactOrderBound` under real scalar multiplication. -/
theorem HasCompactOrderBound.smul {T : 𝓓'(Ω, F)} {K : Set E} {N : ℕ}
    (h : HasCompactOrderBound T K N) (c : ℝ) :
    HasCompactOrderBound (c • T) K N := by
  obtain ⟨C, hC, hT⟩ := h
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun φ hφ M hM hφM ↦ ?_⟩
  calc ‖(c • T) φ‖ = ‖c‖ * ‖T φ‖ := norm_smul c (T φ)
    _ ≤ ‖c‖ * (C * M) := mul_le_mul_of_nonneg_left (hT φ hφ M hM hφM) (norm_nonneg c)
    _ = (‖c‖ * C) * M := by ring

/-- Postcomposition with a continuous `ℝ`-linear map `A : F →L[ℝ] F'` preserves
`HasCompactOrderBound`. -/
theorem HasCompactOrderBound.mapCLM {T : 𝓓'(Ω, F)} {K : Set E} {N : ℕ}
    (h : HasCompactOrderBound T K N) (A : F →L[ℝ] F') :
    HasCompactOrderBound (Distribution.mapCLM A T) K N := by
  obtain ⟨C, hC, hT⟩ := h
  refine ⟨‖A‖ * C, mul_nonneg (norm_nonneg A) hC, fun φ hφ M hM hφM ↦ ?_⟩
  calc ‖Distribution.mapCLM A T φ‖ = ‖A (T φ)‖ := rfl
    _ ≤ ‖A‖ * ‖T φ‖ := A.le_opNorm (T φ)
    _ ≤ ‖A‖ * (C * M) := mul_le_mul_of_nonneg_left (hT φ hφ M hM hφM) (norm_nonneg A)
    _ = (‖A‖ * C) * M := by ring

/-- Every distribution `T : 𝓓'(Ω, F)` admits a finite compact order bound on every compact
`K ⊆ Ω`. -/
theorem exists_hasCompactOrderBound (T : 𝓓'(Ω, F)) {K : Set E} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ N : ℕ, HasCompactOrderBound T K N := by
  obtain ⟨N, C, hC, hT⟩ := T.exists_norm_apply_le (K := ⟨K, hKc⟩) hKΩ
  exact ⟨N, C, hC, hT⟩

/-- Exact order-preserving equivalence between `HasCompactOrderBound` and
`HasCompactComplexOrderBound` for `T : 𝓓'(Ω, ℂ)`. -/
theorem hasCompactOrderBound_iff_complex (T : 𝓓'(Ω, ℂ)) (K : Set E) (N : ℕ) :
    HasCompactOrderBound T K N ↔ HasCompactComplexOrderBound T K N := by
  constructor
  · rintro ⟨C, hC, hT⟩
    refine ⟨2 * C, by positivity, fun φ hφ M hM hφM ↦ ?_⟩
    have hpart (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
        ‖T (TestFunction.postcompCLM (𝕜 := ℝ) L φ)‖ ≤ C * M := by
      refine hT _ ?_ M hM fun i hi x ↦ ?_
      · rw [TestFunction.postcompCLM_apply]
        exact (tsupport_comp_subset (map_zero L) φ).trans hφ
      · rw [TestFunction.postcompCLM_apply]
        calc ‖iteratedFDeriv ℝ i (L ∘ φ) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ i φ x‖ :=
              L.norm_iteratedFDeriv_comp_left φ.contDiff.contDiffAt (by exact_mod_cast le_top)
          _ ≤ 1 * M := mul_le_mul hL (hφM i hi x) (norm_nonneg _) zero_le_one
          _ = M := one_mul M
    have hcomp : T.complexPairing φ =
        T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM φ) +
          Complex.I * T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM φ) :=
      T.complexPairing_apply φ
    rw [hcomp]
    calc ‖T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM φ) +
            Complex.I * T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM φ)‖
        ≤ ‖T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM φ)‖ +
            ‖Complex.I * T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM φ)‖ :=
          norm_add_le _ _
      _ ≤ C * M + C * M := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact add_le_add (hpart _ Complex.reCLM_norm.le) (hpart _ Complex.imCLM_norm.le)
      _ = 2 * C * M := by ring
  · rintro ⟨C, hC, hT⟩
    refine ⟨C, hC, fun φ hφ M hM hφM ↦ ?_⟩
    let ψ : 𝓓(Ω, ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ
    have hψ_supp : tsupport (ψ : E → ℂ) ⊆ K := by
      rw [TestFunction.postcompCLM_apply]
      exact (tsupport_comp_subset (map_zero Complex.ofRealCLM) φ).trans hφ
    have hψ_bound : ∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i (ψ : E → ℂ) x‖ ≤ M := by
      intro i hi x
      rw [TestFunction.postcompCLM_apply]
      calc ‖iteratedFDeriv ℝ i (Complex.ofRealCLM ∘ φ) x‖
          ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ i φ x‖ :=
            Complex.ofRealCLM.norm_iteratedFDeriv_comp_left φ.contDiff.contDiffAt
              (by exact_mod_cast le_top)
        _ ≤ 1 * M := mul_le_mul Complex.ofRealCLM_norm.le (hφM i hi x) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    have hval : T φ = T.complexPairing ψ := (T.complexPairing_postcompCLM_ofRealCLM φ).symm
    rw [hval]
    exact hT ψ hψ_supp M hM hψ_bound

private lemma exists_uniform_bound_iteratedFDeriv_on_compact {g : E → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {K : Set E} (hK : IsCompact K) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ N, ∀ x ∈ K, ‖iteratedFDeriv ℝ j g x‖ ≤ B := by
  induction N with
  | zero =>
    by_cases hne : K.Nonempty
    · obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn hne hg.continuous.norm.continuousOn
      refine ⟨‖g x₀‖, norm_nonneg _, fun j hj x hx ↦ ?_⟩
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      rw [norm_iteratedFDeriv_zero]
      exact hmax hx
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨0, le_rfl, fun _ _ _ hx ↦ False.elim hx⟩
  | succ N ih =>
    obtain ⟨B₁, hB₁, h1⟩ := ih
    have hcont : Continuous (fun x ↦ ‖iteratedFDeriv ℝ (N + 1) g x‖) :=
      (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    by_cases hne : K.Nonempty
    · obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
      refine ⟨max B₁ ‖iteratedFDeriv ℝ (N + 1) g x₀‖, le_trans hB₁ (le_max_left _ _),
        fun j hj x hx ↦ ?_⟩
      rcases Nat.of_le_succ hj with hjN | rfl
      · exact (h1 j hjN x hx).trans (le_max_left _ _)
      · exact (hmax hx).trans (le_max_right _ _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨B₁, hB₁, fun _ _ _ hx ↦ False.elim hx⟩

/-- Smooth multipliers preserve compact distributional order: for every compact `K : Set E`, order
`N : ℕ`, smooth multiplier `hg : ContDiff ℝ (⊤ : ℕ∞) g`, and distribution `T : 𝓓'(Ω, F)`,
`HasCompactOrderBound T K N → HasCompactOrderBound (Distribution.smulLeftCLM hg T) K N`. -/
theorem leibniz_smoothMultiplier_order_preserved {K : Set E} (hK : IsCompact K) (N : ℕ)
    {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {T : 𝓓'(Ω, F)}
    (hT : HasCompactOrderBound T K N) :
    HasCompactOrderBound (Distribution.smulLeftCLM hg T) K N := by
  obtain ⟨C, hC, hTbound⟩ := hT
  obtain ⟨B, hB, hgbound⟩ := exists_uniform_bound_iteratedFDeriv_on_compact hg hK N
  refine ⟨C * (2 ^ N * B), by positivity, fun φ hφ M hM hφM ↦ ?_⟩
  rw [Distribution.smulLeftCLM_apply]
  have h1 : ‖T (TestFunction.smulLeftCLM hg φ)‖ ≤ C * (2 ^ N * B * M) := by
    refine hTbound _ ((TestFunction.tsupport_smulLeftCLM_subset hg φ).trans
      (Set.inter_subset_right.trans hφ)) (2 ^ N * B * M) (by positivity) fun i hi x ↦ ?_
    rw [TestFunction.coe_smulLeftCLM]
    by_cases hx : x ∈ tsupport (φ : E → ℝ)
    · have hxK : x ∈ K := hφ hx
      refine (norm_iteratedFDeriv_smul_le hg φ.contDiff x (by exact_mod_cast le_top)).trans ?_
      calc ∑ j ∈ Finset.range (i + 1),
            (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j g x‖ * ‖iteratedFDeriv ℝ (i - j) (φ : E → ℝ) x‖
          ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B * M := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hg_le : ‖iteratedFDeriv ℝ j g x‖ ≤ B := hgbound j (hji.trans hi) x hxK
            have hφ_le : ‖iteratedFDeriv ℝ (i - j) (φ : E → ℝ) x‖ ≤ M :=
              hφM (i - j) ((Nat.sub_le i j).trans hi) x
            have hprod_le :
                ‖iteratedFDeriv ℝ j g x‖ * ‖iteratedFDeriv ℝ (i - j) (φ : E → ℝ) x‖ ≤ B * M :=
              mul_le_mul hg_le hφ_le (norm_nonneg _) hB
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
        _ = (2 ^ i : ℝ) * B * M := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
            push_cast
            ring
        _ ≤ 2 ^ N * B * M := by
            have hpow : (2 : ℝ) ^ i ≤ 2 ^ N :=
              pow_le_pow_right₀ (by norm_num) hi
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow hB) hM
    · have hzero : iteratedFDeriv ℝ i (g • (φ : E → ℝ)) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (tsupport_smul_subset_right g (φ : E → ℝ) (tsupport_iteratedFDeriv_subset i hm))
      rw [hzero, norm_zero]
      positivity
  calc ‖T (TestFunction.smulLeftCLM hg φ)‖ ≤ C * (2 ^ N * B * M) := h1
    _ = C * (2 ^ N * B) * M := by ring

/-- Smooth multipliers preserve compact complex-pairing order. -/
theorem leibniz_smoothMultiplier_complexOrder_preserved {K : Set E} (hK : IsCompact K) (N : ℕ)
    {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {T : 𝓓'(Ω, ℂ)}
    (hT : HasCompactComplexOrderBound T K N) :
    HasCompactComplexOrderBound (Distribution.smulLeftCLM hg T) K N :=
  (hasCompactOrderBound_iff_complex _ K N).1
    (leibniz_smoothMultiplier_order_preserved hK N hg
      ((hasCompactOrderBound_iff_complex T K N).2 hT))

/-- Directional differentiation increases compact distributional order by at most `1`. -/
theorem lineDerivOp_order_le_succ {T : 𝓓'(Ω, F)} {K : Set E} {N : ℕ}
    (hT : HasCompactOrderBound T K N) (v : E) :
    HasCompactOrderBound (∂_{v} T) K (N + 1) := by
  obtain ⟨C, hC, hTbound⟩ := hT
  refine ⟨C * ‖v‖, mul_nonneg hC (norm_nonneg v), fun φ hφ M hM hφM ↦ ?_⟩
  rw [Distribution.lineDerivOp_apply_apply, map_neg, norm_neg]
  have h1 : ‖T (∂_{v} φ)‖ ≤ C * (‖v‖ * M) := by
    refine hTbound (∂_{v} φ) ((TestFunction.tsupport_lineDerivOp_subset φ v).trans hφ)
      (‖v‖ * M) (mul_nonneg (norm_nonneg v) hM) fun i hi x ↦ ?_
    have hfun : ((∂_{v} φ : 𝓓(Ω, ℝ)) : E → ℝ) = fun y ↦ fderiv ℝ (φ : E → ℝ) y v :=
      funext fun y ↦ TestFunction.lineDerivOp_apply_eq_fderiv φ v y
    rw [hfun]
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (φ : E → ℝ) := φ.contDiff
    have hmin : minSmoothness ℝ (i + 1) ≤ (⊤ : ℕ∞) := by simp
    calc ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ (φ : E → ℝ) y v) x‖
        ≤ ‖iteratedFDeriv ℝ (i + 1) (φ : E → ℝ) x‖ * ‖v‖ :=
          hcd.norm_iteratedFDeriv_fderiv_apply_le hmin v x
      _ ≤ M * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hφM (i + 1) (Nat.succ_le_succ hi) x) (norm_nonneg v)
      _ = ‖v‖ * M := mul_comm M ‖v‖
  calc ‖T (∂_{v} φ)‖ ≤ C * (‖v‖ * M) := h1
    _ = (C * ‖v‖) * M := (mul_assoc C ‖v‖ M).symm

/-- Iterated directional differentiation along `m : Fin k → E` increases compact distributional
order by at most `k`. -/
theorem iteratedLineDerivOp_order_le_add {T : 𝓓'(Ω, F)} {K : Set E} {N : ℕ}
    (hT : HasCompactOrderBound T K N) {k : ℕ} (m : Fin k → E) :
    HasCompactOrderBound (∂^{m} T) K (N + k) := by
  induction k generalizing T N with
  | zero => simpa using hT
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    have h1 : HasCompactOrderBound (∂^{Fin.tail m} (∂_{m 0} T)) K ((N + 1) + k) :=
      ih (lineDerivOp_order_le_succ hT (m 0)) (Fin.tail m)
    have h2 : HasCompactOrderBound (∂^{Fin.tail m} (∂_{m 0} T)) K (N + (k + 1)) := by
      rwa [add_assoc, add_comm 1 k, ← add_assoc] at h1
    have hcomm : ∀ {j : ℕ} (S : 𝓓'(Ω, F)) (v : E) (n : Fin j → E),
        ∂^{n} (∂_{v} S) = ∂_{v} (∂^{n} S) := by
      intro j
      induction j with
      | zero => intro _ _ _; rfl
      | succ j ihj =>
        intro S v n
        rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
          ihj S v (Fin.tail n), Distribution.lineDerivOp_comm]
    rwa [hcomm] at h2

/-- Combined Leibniz–order estimate: if `T : 𝓓'(Ω, F)` has compact order `N` on a compact `K`,
and `g : E → ℝ` is `C^∞`, then `∂_{v} (Distribution.smulLeftCLM hg T)` has compact order `N + 1`
on `K`. -/
theorem leibniz_lineDerivOp_smulLeftCLM_order_bound {K : Set E} (hK : IsCompact K) (N : ℕ)
    {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {T : 𝓓'(Ω, F)}
    (hT : HasCompactOrderBound T K N) (v : E) :
    HasCompactOrderBound (∂_{v} (Distribution.smulLeftCLM hg T)) K (N + 1) :=
  lineDerivOp_order_le_succ (leibniz_smoothMultiplier_order_preserved hK N hg hT) v

end CompactOrder

/-! ### Section 4: Dirac Delta Exact Degree `-d` Homogeneity, Euler Eigenvalue & Order Bridge -/

section DiracBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {n : ℕ∞}

/-- Explicit Euclidean `ℝ^d` (`EuclideanSpace ℝ (Fin d)`) specialization: on an open cone `Ω`,
`delta 0 : 𝓓'^{n}(Ω, ℝ)` is positively homogeneous of exact degree `-(d : ℝ)`. -/
theorem diracDelta_euclidean_homogeneous_minusDim {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (hΩ : Distribution.IsOpenCone Ω) :
    Distribution.IsPosHomogeneous hΩ (-(d : ℝ))
      (Distribution.delta (0 : EuclideanSpace ℝ (Fin d)) : 𝓓'^{n}(Ω, ℝ)) := by
  simpa [finrank_euclideanSpace_fin] using
    Distribution.isPosHomogeneous_delta_zero (E := EuclideanSpace ℝ (Fin d)) (Ω := Ω) (n := n) hΩ

/-- Complex-valued Dirac delta distribution at `a : E`, defined by pushing forward the real Dirac
delta `Distribution.delta a` along `Complex.ofRealCLM : ℝ →L[ℝ] ℂ`. -/
@[expose] def complexDiracDelta (a : E) : 𝓓'^{n}(Ω, ℂ) :=
  Distribution.mapCLM Complex.ofRealCLM (Distribution.delta a : 𝓓'^{n}(Ω, ℝ))

/-- Pointwise evaluation of `complexDiracDelta` on a real test function `φ : 𝓓^{n}(Ω, ℝ)`. -/
@[simp, grind =]
theorem complexDiracDelta_apply (a : E) (φ : 𝓓^{n}(Ω, ℝ)) :
    (complexDiracDelta a : 𝓓'^{n}(Ω, ℂ)) φ = ((φ a : ℝ) : ℂ) := rfl

/-- Complex-pairing evaluation of `complexDiracDelta` on a complex test function
`φ : 𝓓^{n}(Ω, ℂ)`. -/
@[simp]
theorem complexPairing_complexDiracDelta (a : E) (φ : 𝓓^{n}(Ω, ℂ)) :
    (complexDiracDelta a : 𝓓'^{n}(Ω, ℂ)).complexPairing φ = φ a :=
  Distribution.complexPairing_mapCLM_ofRealCLM_delta a φ

/-- On an open cone `Ω`, `complexDiracDelta 0 : 𝓓'^{n}(Ω, ℂ)` is positively homogeneous of exact
degree `-(Module.finrank ℝ E : ℝ)`. -/
theorem complexDiracDelta_zero_homogeneous_minusDim (hΩ : Distribution.IsOpenCone Ω) :
    Distribution.IsPosHomogeneous hΩ (-(Module.finrank ℝ E : ℝ))
      (complexDiracDelta (0 : E) : 𝓓'^{n}(Ω, ℂ)) :=
  isPosHomogeneous_mapCLM Complex.ofRealCLM (Distribution.isPosHomogeneous_delta_zero hΩ)

/-- Exact Euler eigenvalue identity for the real Dirac delta at `0`:
`Distribution.eulerOp (Distribution.delta (0 : E)) =
  (-(Module.finrank ℝ E : ℝ)) • Distribution.delta (0 : E)`. -/
theorem eulerOp_diracDelta_zero :
    Distribution.eulerOp (Distribution.delta (0 : E) : 𝓓'(Ω, ℝ)) =
      (-(Module.finrank ℝ E : ℝ)) • (Distribution.delta (0 : E) : 𝓓'(Ω, ℝ)) := by
  ext φ
  rw [Distribution.eulerOp_apply, map_add, map_smul, smul_apply,
    Distribution.delta_apply, Distribution.delta_apply, TestFunction.eulerCLM_apply]
  have hf0 : fderiv ℝ (φ : E → ℝ) (0 : E) (0 : E) = 0 := map_zero _
  rw [hf0, zero_add, smul_eq_mul, smul_eq_mul, neg_mul]

/-- Exact Euler eigenvalue identity for `complexDiracDelta 0`. -/
theorem eulerOp_complexDiracDelta_zero :
    Distribution.eulerOp (complexDiracDelta (0 : E) : 𝓓'(Ω, ℂ)) =
      (-(Module.finrank ℝ E : ℝ)) • (complexDiracDelta (0 : E) : 𝓓'(Ω, ℂ)) := by
  unfold complexDiracDelta
  rw [eulerOp_mapCLM, eulerOp_diracDelta_zero, map_smul]

/-- Exact Euler eigenvalue identity for `k`-th iterated directional derivatives of `delta 0`:
`Distribution.eulerOp (∂^{m} (delta 0)) = (-(finrank ℝ E : ℝ) - k) • ∂^{m} (delta 0)`. -/
theorem eulerOp_iteratedLineDerivOp_diracDelta_zero [FiniteDimensional ℝ E]
    {k : ℕ} (m : Fin k → E) :
    Distribution.eulerOp (∂^{m} (Distribution.delta (0 : E) : 𝓓'(Ω, ℝ))) =
      (-(Module.finrank ℝ E : ℝ) - k) • ∂^{m} (Distribution.delta (0 : E) : 𝓓'(Ω, ℝ)) := by
  induction k with
  | zero =>
    simpa using eulerOp_diracDelta_zero (Ω := Ω)
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, eulerOp_lineDerivOp_comm, ih (Fin.tail m),
      LineDeriv.lineDerivOp_smul]
    set D := ∂_{m 0} (∂^{Fin.tail m} (Distribution.delta (0 : E) : 𝓓'(Ω, ℝ)))
    have h1 : D = (1 : ℝ) • D := (one_smul ℝ D).symm
    conv_lhs => rhs; rw [h1]
    rw [← sub_smul]
    congr 1
    push_cast
    ring

/-- The Dirac delta `Distribution.delta a` has compact order `0` on every set `K : Set E`. -/
theorem hasCompactOrderBound_diracDelta (a : E) (K : Set E) :
    HasCompactOrderBound (Distribution.delta a : 𝓓'(Ω, ℝ)) K 0 := by
  refine ⟨1, zero_le_one, fun φ _ M _ hφM ↦ ?_⟩
  rw [Distribution.delta_apply, one_mul]
  simpa [norm_iteratedFDeriv_zero] using hφM 0 le_rfl a

/-- Smooth multiples `Distribution.smulLeftCLM hg (Distribution.delta a)` have compact order `0` on
every compact set `K : Set E`. -/
theorem hasCompactOrderBound_smulLeftCLM_diracDelta {K : Set E} (hK : IsCompact K)
    {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a : E) :
    HasCompactOrderBound
      (Distribution.smulLeftCLM hg (Distribution.delta a : 𝓓'(Ω, ℝ))) K 0 :=
  leibniz_smoothMultiplier_order_preserved hK 0 hg (hasCompactOrderBound_diracDelta a K)

/-- First directional derivatives `∂_{v} (Distribution.delta a)` have compact order `1` on every
set `K : Set E`. -/
theorem hasCompactOrderBound_lineDerivOp_diracDelta (a v : E) (K : Set E) :
    HasCompactOrderBound (∂_{v} (Distribution.delta a : 𝓓'(Ω, ℝ))) K 1 :=
  lineDerivOp_order_le_succ (hasCompactOrderBound_diracDelta a K) v

end DiracBridge

/-! ### Section 5: Non-Vacuity & Sharpness Witnesses -/

section Witnesses

-- Positive witness in `ℝ^3` (`EuclideanSpace ℝ (Fin 3)`): `delta 0` on `(⊤ : Opens _)` is
-- nonzero, positively homogeneous of exact degree `-3`, satisfies
-- `eulerOp (delta 0) = (-3 : ℝ) • delta 0`, and has compact order `0` on the closed unit ball
-- `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1`.
example :
    let T : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) := Distribution.delta 0
    T ≠ 0 ∧
      Distribution.IsPosHomogeneous Distribution.isOpenCone_top (-3) T ∧
      Distribution.eulerOp T = (-3 : ℝ) • T ∧
      HasCompactOrderBound T (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 := by
  intro T
  have hne : T ≠ 0 := Distribution.delta_ne_zero_of_mem trivial
  have hhom : Distribution.IsPosHomogeneous Distribution.isOpenCone_top (-3) T := by
    simpa using diracDelta_euclidean_homogeneous_minusDim
      (d := 3) (n := ⊤) (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Distribution.isOpenCone_top
  have heul : Distribution.eulerOp T = (-3 : ℝ) • T :=
    (Distribution.isPosHomogeneous_iff_eulerOp_eq_smul Distribution.isOpenCone_top (-3) T).1 hhom
  have hord : HasCompactOrderBound T (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 :=
    hasCompactOrderBound_diracDelta 0 _
  exact ⟨hne, hhom, heul, hord⟩

private noncomputable def unitIntervalLinearBump : 𝓓((⊤ : Opens ℝ), ℝ) :=
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  TestFunction.smulLeftCLM contDiff_id ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩

private lemma unitIntervalLinearBump_tsupport :
    tsupport (unitIntervalLinearBump : ℝ → ℝ) ⊆ Set.Icc (-1 : ℝ) 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hsub : tsupport (unitIntervalLinearBump : ℝ → ℝ) ⊆ tsupport (b : ℝ → ℝ) := by
    change tsupport ((TestFunction.smulLeftCLM contDiff_id
      (⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩ : 𝓓((⊤ : Opens ℝ), ℝ))) : ℝ → ℝ) ⊆
      tsupport (b : ℝ → ℝ)
    exact (TestFunction.tsupport_smulLeftCLM_subset _ _).trans Set.inter_subset_right
  refine hsub.trans ?_
  rw [b.tsupport_eq, Real.closedBall_eq_Icc]
  intro x hx
  have hx' : -(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 := by
    simpa [show b.rOut = 1 / 2 from rfl] using hx
  exact ⟨by linarith, by linarith⟩

private lemma unitIntervalLinearBump_deriv_zero :
    deriv (unitIntervalLinearBump : ℝ → ℝ) 0 = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hrIn : (0 : ℝ) < 1 / 4 := by norm_num
  have hev : (unitIntervalLinearBump : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hrIn] with x hx
    have hbx : b x = 1 := b.one_of_mem_closedBall hx
    rw [unitIntervalLinearBump, TestFunction.smulLeftCLM_apply]
    change x * b x = x
    rw [hbx, mul_one]
  exact ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hev).deriv

private lemma unitIntervalLinearBump_bound_zero :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ x : ℝ, ‖unitIntervalLinearBump x‖ ≤ M₀ := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    unitIntervalLinearBump.continuous.norm.continuousOn
  refine ⟨max ‖unitIntervalLinearBump x₀‖ 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport (unitIntervalLinearBump : ℝ → ℝ)
  · exact (hmax (unitIntervalLinearBump_tsupport hx)).trans (le_max_left _ 1)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    positivity

private noncomputable def rescaledLinearBump (n : ℕ) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  TestFunction.dilateCLM (r := ((n + 1 : ℝ)⁻¹)) (by positivity) (fun _ _ ↦ trivial)
    unitIntervalLinearBump

private lemma rescaledLinearBump_apply (n : ℕ) (x : ℝ) :
    rescaledLinearBump n x = unitIntervalLinearBump ((n + 1 : ℝ) * x) := by
  have h := TestFunction.dilateCLM_apply (Ω := (⊤ : Opens ℝ)) (V := (⊤ : Opens ℝ)) (n := ⊤)
    (F := ℝ) (r := ((n + 1 : ℝ)⁻¹)) (by positivity) (fun _ _ ↦ trivial) unitIntervalLinearBump x
  rw [inv_inv, smul_eq_mul] at h
  exact h

private lemma rescaledLinearBump_tsupport (n : ℕ) :
    tsupport (rescaledLinearBump n : ℝ → ℝ) ⊆ Set.Icc (-1 : ℝ) 1 := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  rw [Function.mem_support, rescaledLinearBump_apply] at hx
  have hmem := unitIntervalLinearBump_tsupport (subset_tsupport _ hx)
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [Set.mem_Icc] at hmem ⊢
  constructor <;> nlinarith

private lemma rescaledLinearBump_deriv_zero (n : ℕ) :
    deriv (rescaledLinearBump n : ℝ → ℝ) 0 = n + 1 := by
  have hfun : (rescaledLinearBump n : ℝ → ℝ) =
      (unitIntervalLinearBump : ℝ → ℝ) ∘ fun x : ℝ ↦ (n + 1 : ℝ) * x :=
    funext (rescaledLinearBump_apply n)
  rw [hfun]
  have h1 : HasDerivAt (unitIntervalLinearBump : ℝ → ℝ) 1 ((n + 1 : ℝ) * 0) := by
    rw [mul_zero, ← unitIntervalLinearBump_deriv_zero]
    exact (unitIntervalLinearBump.contDiff.differentiable (by simp) 0).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ ↦ (n + 1 : ℝ) * x) (n + 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (n + 1 : ℝ)
  simpa using (h1.comp 0 h2).deriv

/-- Negative sharpness witness for `HasCompactOrderBound`: the first derivative `∂_{1} (delta 0)`
on `(⊤ : Opens ℝ)` does NOT have order `0` on `Set.Icc (-1 : ℝ) 1`, even though by
`hasCompactOrderBound_lineDerivOp_diracDelta` it has order `1`. -/
theorem not_hasCompactOrderBound_zero_lineDerivOp_diracDelta :
    ¬ HasCompactOrderBound (∂_{(1 : ℝ)} (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)))
      (Set.Icc (-1 : ℝ) 1) 0 := by
  rintro ⟨C, _, hbound⟩
  obtain ⟨M₀, hM₀, hsup⟩ := unitIntervalLinearBump_bound_zero
  obtain ⟨n, hn⟩ := exists_nat_gt (C * M₀)
  have hle : ‖(∂_{(1 : ℝ)} (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)))
      (rescaledLinearBump n)‖ ≤ C * M₀ := by
    refine hbound (rescaledLinearBump n) (rescaledLinearBump_tsupport n) M₀ hM₀.le
      fun i hi x ↦ ?_
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [norm_iteratedFDeriv_zero, rescaledLinearBump_apply]
    exact hsup ((n + 1 : ℝ) * x)
  have heval : ‖(∂_{(1 : ℝ)} (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)))
      (rescaledLinearBump n)‖ = n + 1 := by
    rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.delta_apply,
      TestFunction.lineDerivOp_one_apply_eq_deriv, rescaledLinearBump_deriv_zero,
      norm_neg, Real.norm_of_nonneg (by positivity)]
  linarith

end Witnesses

end PaperLib.Analysis.DistributionInterop

end

end
