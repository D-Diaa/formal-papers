/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ExtensibleCurrent.Basic
public import PaperLib.Analysis.ExtensibleCurrent.HalfSpaceDbar
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.Regularization
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Compactly Supported Newtonian Parametrix on Complex Euclidean Space

This module constructs the compactly supported Newtonian parametrix `E = χ · G` for the complex
quarter-Laplacian `□₀ := ∑ j, ∂_{z_j} ∂_{\bar z_j} = Δ / 4` on `EuclideanSpace ℂ (Fin n)` for
`1 ≤ n`, unifying the planar logarithmic fundamental solution (`n = 1`) and the higher-dimensional
Newtonian fundamental solution (`n ≥ 2`).

## Main declarations

* **Laplacian–Wirtinger bridge**:
  `Complex.laplacian_eq_four_mul_sum_wirtingerDeriv_conjWirtingerDeriv`.
* **Compactly supported Newtonian parametrix and smooth remainder**:
  `Complex.compactParametrixBump`, `Complex.compactParametrixKernel`,
  `Complex.compactParametrixKernel_neg`, `Complex.tsupport_compactParametrixKernel_subset`,
  `Complex.integrable_compactParametrixKernel`, `Complex.contDiffOn_compactParametrixKernel`,
  `Complex.exists_norm_iteratedFDeriv_compactParametrixKernel_le`,
  `Complex.compactParametrixRemainder`, `Complex.tsupport_compactParametrixRemainder_subset`.
* **Convolution operators on test functions and global scalar distributions**:
  `Complex.parametrixConvTestCLM`, `Complex.remainderConvTestCLM`,
  `Complex.testWirtingerDerivCLM`, `Complex.testConjWirtingerDerivCLM`,
  `Complex.sum_testWirtingerDeriv_conjWirtingerDeriv_parametrixConvTestCLM`,
  `Complex.parametrixConvDistCLM`, `Complex.remainderDistCLM`,
  `Complex.distWirtingerDerivCLM`, `Complex.distConjWirtingerDerivCLM`,
  `Complex.sum_distWirtingerDeriv_conjWirtingerDeriv_parametrixConvDistCLM`,
  `Complex.remainderDistCLM_eq_integral_smooth`.
* **Off-support smoothness and locally polynomial growth on the complex upper half-space**:
  `Complex.exists_smooth_polyGrowth_of_parametrixConvDist_vanish_on_halfSpace`.
-/

public section

noncomputable section

open Complex Filter Finset InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions Pointwise RealInnerProductSpace Topology

namespace Complex

/-! ### 1. Real-Euclidean identification and Laplacian–Wirtinger bridge -/

section RealEuclidean

/-- Standard real orthonormal basis `(e_0, i e_0, ..., e_{n-1}, i e_{n-1})` of
`EuclideanSpace ℂ (Fin n)`. -/
private def complexRealOrthonormalBasis (n : ℕ) :
    OrthonormalBasis (Fin (2 * n)) ℝ (EuclideanSpace ℂ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).map
    (TauCeti.complexEuclideanRealLinearIsometryEquiv n).symm

private lemma complexRealOrthonormalBasis_apply {n : ℕ} (j : Fin n) (a : Fin 2) :
    complexRealOrthonormalBasis n (Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (j, a))) =
      if a = 0 then EuclideanSpace.single j (1 : ℂ) else I • EuclideanSpace.single j (1 : ℂ) := by
  apply (TauCeti.complexEuclideanRealLinearIsometryEquiv n).injective
  simp only [complexRealOrthonormalBasis, OrthonormalBasis.map_apply,
    LinearIsometryEquiv.apply_symm_apply, EuclideanSpace.basisFun_apply]
  ext k
  obtain ⟨⟨j', a'⟩, rfl⟩ := (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))).surjective k
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, Equiv.trans_apply, finCongr_apply,
      TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_finProdFinEquiv,
      PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul] <;>
    (by_cases hj : j' = j
     · subst hj; fin_cases a' <;> simp
     · simp [hj])

/-- Pointwise identity `4 * ∂_v ∂̄_v u(z) = D²u(z)(v, v) + D²u(z)(i v, i v)` for any `C²`
function `u : V → ℂ` on a complex normed space. -/
private lemma four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_fderiv_fderiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {u : V → ℂ} {z : V} (hu : ContDiffAt ℝ 2 u z) (v : V) :
    4 * TauCeti.wirtingerDeriv (fun w ↦ TauCeti.conjWirtingerDeriv u w v) z v =
      fderiv ℝ (fderiv ℝ u) z v v + fderiv ℝ (fderiv ℝ u) z (I • v) (I • v) := by
  rw [TauCeti.wirtingerDeriv_apply, (hu.hasFDerivAt_conjWirtingerDeriv_apply v).fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    hu.isSymmSndFDerivAt (by simp) (I • v) v]
  ring_nf; simp [Complex.I_sq]

/-- On `EuclideanSpace ℂ (Fin n)`, the real Laplacian of a `C²` complex-valued function equals
`4 * ∑ j, ∂/∂z_j (∂/∂\bar{z}_j u)`. -/
theorem laplacian_eq_four_mul_sum_wirtingerDeriv_conjWirtingerDeriv {n : ℕ}
    {u : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hu : ContDiffAt ℝ 2 u z) :
    Δ u z =
      4 * ∑ j : Fin n,
        TauCeti.wirtingerDeriv
          (fun w ↦ TauCeti.conjWirtingerDeriv u w (EuclideanSpace.single j 1)) z
          (EuclideanSpace.single j 1) := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u (complexRealOrthonormalBasis n)) z]
  let e : Fin n × Fin 2 ≃ Fin (2 * n) := finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, e, Equiv.trans_apply, finCongr_apply,
    complexRealOrthonormalBasis_apply, ↓reduceIte, one_ne_zero,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦
    (four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_fderiv_fderiv hu _).symm

/-- For `n = 1`, `EuclideanSpace ℂ (Fin 1)` is linearly isometric (over `ℝ`) to `ℂ`. -/
private def euclideanFinOneEquivComplex : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := fun z ↦ z.ofLp 0
      invFun := fun w ↦ EuclideanSpace.single 0 w
      left_inv := fun z ↦ by ext i; fin_cases i; simp
      right_inv := fun _ ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' := fun z ↦ by change ‖z.ofLp 0‖ = ‖z‖; simp [EuclideanSpace.norm_eq]

private lemma locallyIntegrable_comp_linearIsometryEquiv
    {E E' F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] [NormedAddCommGroup F]
    (e : E ≃ₗᵢ[ℝ] E') {f : E' → F} (hf : LocallyIntegrable f) :
    LocallyIntegrable (f ∘ e) :=
  locallyIntegrable_iff.mpr fun K hK ↦ by
    have hcomp := (e.measurePreserving.integrableOn_comp_preimage
      e.toMeasurableEquiv.measurableEmbedding (f := f) (s := e '' K)).mpr
      (hf.integrableOn_isCompact (hK.image e.continuous))
    simpa only [LinearIsometryEquiv.coe_toMeasurableEquiv, Set.preimage_image_eq K e.injective]
      using hcomp

end RealEuclidean

/-! ### 2. Unified compactly supported Newtonian parametrix and smooth remainder -/

section ParametrixKernel

/-- Smooth radial cutoff bump function on `EuclideanSpace ℂ (Fin n)` equal to `1` on
`closedBall 0 (1 / 2)` and supported in `closedBall 0 1`. -/
def compactParametrixBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℂ (Fin n)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

@[simp]
theorem compactParametrixBump_rIn (n : ℕ) : (compactParametrixBump n).rIn = 1 / 2 := by rfl

@[simp]
theorem compactParametrixBump_rOut (n : ℕ) : (compactParametrixBump n).rOut = 1 := by rfl

private def rawQuarterLaplacianKernel (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  if h : n = 1 then -4 * TauCeti.planarNewtonianKernel (euclideanFinOneEquivComplex (h ▸ z))
  else -4 * TauCeti.newtonianKernel (2 * n) (TauCeti.complexEuclideanRealLinearIsometryEquiv n z)

private lemma rawQuarterLaplacianKernel_eq_one (z : EuclideanSpace ℂ (Fin 1)) :
    rawQuarterLaplacianKernel 1 z =
      -4 * TauCeti.planarNewtonianKernel (euclideanFinOneEquivComplex z) := by
  simp [rawQuarterLaplacianKernel]

private lemma rawQuarterLaplacianKernel_eq_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (z : EuclideanSpace ℂ (Fin n)) : rawQuarterLaplacianKernel n z =
      -4 * TauCeti.newtonianKernel (2 * n)
        (TauCeti.complexEuclideanRealLinearIsometryEquiv n z) := by
  simp [rawQuarterLaplacianKernel, show n ≠ 1 by omega]

private lemma rawQuarterLaplacianKernel_neg (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    rawQuarterLaplacianKernel n (-z) = rawQuarterLaplacianKernel n z := by
  unfold rawQuarterLaplacianKernel; split_ifs with h
  · subst h; simp
  · rw [map_neg]
    exact congrArg (-4 * ·) (by
      simpa using TauCeti.newtonianKernel_sub_comm (2 * n) 0
        (TauCeti.complexEuclideanRealLinearIsometryEquiv n z))

private lemma contDiffOn_rawQuarterLaplacianKernel (n : ℕ) :
    ContDiffOn ℝ ∞ (rawQuarterLaplacianKernel n) ({0}ᶜ : Set (EuclideanSpace ℂ (Fin n))) :=
  fun z hz ↦ ContDiffAt.contDiffWithinAt <| by
    have hzne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
    by_cases h1 : n = 1
    · subst h1
      rw [funext rawQuarterLaplacianKernel_eq_one]
      have hne : euclideanFinOneEquivComplex z ≠ 0 :=
        fun h0 ↦ hzne (euclideanFinOneEquivComplex.injective (h0.trans (map_zero _).symm))
      exact contDiffAt_const.mul ((TauCeti.contDiffAt_planarNewtonianKernel hne).comp z
        euclideanFinOneEquivComplex.toContinuousLinearEquiv.contDiff.contDiffAt)
    · rw [show rawQuarterLaplacianKernel n = fun w ↦
          -4 * (((2 * n : ℝ) * ((2 * n : ℝ) - 2) *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin (2 * n))) 1))⁻¹ *
            ‖w‖ ^ (2 - ((2 * n : ℕ) : ℝ))) from
          funext fun w ↦ by simp [rawQuarterLaplacianKernel, h1, TauCeti.newtonianKernel_def]]
      exact contDiffAt_const.mul (contDiffAt_const.mul
        ((contDiffAt_norm ℝ hzne).rpow_const_of_ne (norm_ne_zero_iff.mpr hzne)))

private lemma laplacian_rawQuarterLaplacianKernel {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ≠ 0) : Δ (rawQuarterLaplacianKernel n) z = 0 := by
  by_cases h1 : n = 1
  · subst h1
    have hne : euclideanFinOneEquivComplex z ≠ 0 :=
      fun h0 ↦ hz (euclideanFinOneEquivComplex.injective (h0.trans (map_zero _).symm))
    rw [show rawQuarterLaplacianKernel 1 =
        (-4 : ℝ) • (TauCeti.planarNewtonianKernel ∘ euclideanFinOneEquivComplex) from
        funext fun w ↦ by simp [rawQuarterLaplacianKernel_eq_one],
      laplacian_smul (-4 : ℝ) ((TauCeti.contDiffAt_planarNewtonianKernel hne).comp z
        euclideanFinOneEquivComplex.toContinuousLinearEquiv.contDiff.contDiffAt),
      TauCeti.laplacian_comp_linearIsometryEquiv_right euclideanFinOneEquivComplex,
      Function.comp_apply, TauCeti.laplacian_planarNewtonianKernel, smul_zero]
  · let e := TauCeti.complexEuclideanRealLinearIsometryEquiv n
    have hne : e z ≠ 0 := fun h0 ↦ hz (e.injective (h0.trans (map_zero _).symm))
    rw [show rawQuarterLaplacianKernel n =
        (-4 : ℝ) • (TauCeti.newtonianKernel (2 * n) ∘ e) from
        funext fun w ↦ by simp [rawQuarterLaplacianKernel, h1, e],
      laplacian_smul (-4 : ℝ) ((TauCeti.contDiffAt_newtonianKernel (2 * n) hne).comp z
        e.toContinuousLinearEquiv.contDiff.contDiffAt),
      TauCeti.laplacian_comp_linearIsometryEquiv_right e,
      Function.comp_apply, TauCeti.laplacian_newtonianKernel (2 * n) hne, smul_zero]

private lemma locallyIntegrable_rawQuarterLaplacianKernel (n : ℕ) :
    LocallyIntegrable (rawQuarterLaplacianKernel n) := by
  by_cases h1 : n = 1
  · subst h1
    rw [show rawQuarterLaplacianKernel 1 =
        fun z ↦ (-4 : ℝ) • (TauCeti.planarNewtonianKernel ∘ euclideanFinOneEquivComplex) z from
        funext fun z ↦ by simp [rawQuarterLaplacianKernel_eq_one]]
    exact (locallyIntegrable_comp_linearIsometryEquiv euclideanFinOneEquivComplex
      TauCeti.locallyIntegrable_planarNewtonianKernel).smul (-4 : ℝ)
  · let e := TauCeti.complexEuclideanRealLinearIsometryEquiv n
    rw [show rawQuarterLaplacianKernel n =
        fun z ↦ (-4 : ℝ) • (TauCeti.newtonianKernel (2 * n) ∘ e) z from
        funext fun z ↦ by simp [rawQuarterLaplacianKernel, h1, e]]
    exact (locallyIntegrable_comp_linearIsometryEquiv e
      (TauCeti.locallyIntegrable_newtonianKernel (2 * n))).smul (-4 : ℝ)

/-- Distributional identity `∫ z, (Δ f z) * rawQuarterLaplacianKernel n z = 4 * f 0` for any
real `C²` compactly supported function `f` on `EuclideanSpace ℂ (Fin n)` (`1 ≤ n`). -/
private lemma integral_laplacian_mul_rawQuarterLaplacianKernel {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℂ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∫ z, Δ f z * rawQuarterLaplacianKernel n z = 4 * f 0 := by
  have htransfer {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
      [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
      (e : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] E') (K' : E' → ℝ)
      (hK' : ∀ z, rawQuarterLaplacianKernel n z = -4 * K' (e z))
      (hid : ∀ g : E' → ℝ, ContDiff ℝ 2 g → HasCompactSupport g → ∫ y, Δ g y * K' y = -g 0) :
      ∫ z, Δ f z * rawQuarterLaplacianKernel n z = 4 * f 0 := by
    let g : E' → ℝ := f ∘ e.symm
    have hlap : ∀ z, Δ g (e z) = Δ f z := fun z ↦ by
      simpa [show g ∘ e = f from funext fun w ↦ by simp [g]] using
        (congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right e g) z).symm
    have hmp : MeasurePreserving e.toMeasurableEquiv volume volume := e.measurePreserving
    calc ∫ z, Δ f z * rawQuarterLaplacianKernel n z
        = ∫ z, -4 * (Δ g (e.toMeasurableEquiv z) * K' (e.toMeasurableEquiv z)) :=
          integral_congr_ae (ae_of_all _ fun z ↦ by
            dsimp only; rw [hK', LinearIsometryEquiv.coe_toMeasurableEquiv, hlap z]; ring)
      _ = ∫ y, -4 * (Δ g y * K' y) := hmp.integral_comp' (g := fun y : E' ↦ -4 * (Δ g y * K' y))
      _ = -4 * ∫ y, Δ g y * K' y := integral_const_mul _ _
      _ = 4 * f 0 := by
          rw [hid g (hf.comp e.symm.toContinuousLinearEquiv.contDiff)
            (hc.comp_homeomorph e.symm.toHomeomorph)]; simp [g]
  by_cases h1 : n = 1
  · subst h1
    exact htransfer euclideanFinOneEquivComplex TauCeti.planarNewtonianKernel
      rawQuarterLaplacianKernel_eq_one fun _ ↦ TauCeti.integral_laplacian_mul_planarNewtonianKernel
  · exact htransfer (TauCeti.complexEuclideanRealLinearIsometryEquiv n)
      (TauCeti.newtonianKernel (2 * n))
      (rawQuarterLaplacianKernel_eq_of_two_le (n := n) (by omega))
      fun _ ↦ TauCeti.integral_laplacian_mul_newtonianKernel (n := 2 * n) (by omega) (by omega)

/-- The **compactly supported Newtonian parametrix kernel** `E = χ · G_n` on
`EuclideanSpace ℂ (Fin n)`, where `χ = compactParametrixBump n` is `1` on `closedBall 0 (1 / 2)`
and supported in `closedBall 0 1`, and `G_n` is the fundamental solution of the complex
quarter-Laplacian `□₀ = ∑ j, ∂_{z_j} ∂_{\bar z_j} = Δ / 4` (for `1 ≤ n`). -/
def compactParametrixKernel (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  compactParametrixBump n z * rawQuarterLaplacianKernel n z

private theorem compactParametrixKernel_eq_mul (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    compactParametrixKernel n z =
      compactParametrixBump n z * rawQuarterLaplacianKernel n z := rfl

/-- Explicit defining formula of `compactParametrixKernel` in dimension `n = 1`. -/
theorem compactParametrixKernel_one_def (z : EuclideanSpace ℂ (Fin 1)) :
    compactParametrixKernel 1 z =
      compactParametrixBump 1 z * (-4 * TauCeti.planarNewtonianKernel (z.ofLp 0)) := by
  rw [compactParametrixKernel_eq_mul, rawQuarterLaplacianKernel_eq_one]; rfl

/-- Explicit defining formula of `compactParametrixKernel` in dimensions `2 ≤ n`. -/
theorem compactParametrixKernel_def_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (z : EuclideanSpace ℂ (Fin n)) :
    compactParametrixKernel n z =
      compactParametrixBump n z *
        (-4 * TauCeti.newtonianKernel (2 * n)
          (TauCeti.complexEuclideanRealLinearIsometryEquiv n z)) := by
  rw [compactParametrixKernel_eq_mul, rawQuarterLaplacianKernel_eq_of_two_le hn]

/-- The compactly supported parametrix kernel is even: `E (-z) = E z`. -/
@[simp]
theorem compactParametrixKernel_neg (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    compactParametrixKernel n (-z) = compactParametrixKernel n z := by
  rw [compactParametrixKernel_eq_mul, compactParametrixKernel_eq_mul,
    (compactParametrixBump n).neg z, rawQuarterLaplacianKernel_neg]

/-- The compactly supported parametrix kernel is supported in the closed unit ball
`closedBall 0 1`. -/
theorem tsupport_compactParametrixKernel_subset (n : ℕ) :
    tsupport (compactParametrixKernel n) ⊆ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  (tsupport_mul_subset_left (f := (compactParametrixBump n : EuclideanSpace ℂ (Fin n) → ℝ))
    (g := rawQuarterLaplacianKernel n)).trans (by rw [(compactParametrixBump n).tsupport_eq]; simp)

/-- The compactly supported parametrix kernel has compact support. -/
theorem hasCompactSupport_compactParametrixKernel (n : ℕ) :
    HasCompactSupport (compactParametrixKernel n) :=
  (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_compactParametrixKernel_subset n)

/-- The compactly supported parametrix kernel is globally integrable on
`EuclideanSpace ℂ (Fin n)`. -/
theorem integrable_compactParametrixKernel (n : ℕ) :
    Integrable (compactParametrixKernel n) :=
  ((locallyIntegrable_rawQuarterLaplacianKernel n).integrable_smul_left_of_hasCompactSupport
    (compactParametrixBump n).continuous (compactParametrixBump n).hasCompactSupport).congr
    (ae_of_all _ fun z ↦ (compactParametrixKernel_eq_mul n z).symm)

/-- Away from the origin, the compactly supported parametrix kernel is `C^∞`. -/
theorem contDiffOn_compactParametrixKernel (n : ℕ) :
    ContDiffOn ℝ ∞ (compactParametrixKernel n) ({0}ᶜ : Set (EuclideanSpace ℂ (Fin n))) :=
  (compactParametrixBump n).contDiff.contDiffOn.mul (contDiffOn_rawQuarterLaplacianKernel n)

private lemma exists_norm_iteratedFDeriv_rawQuarterLaplacianKernel_one_le (k : ℕ) :
    ∃ C ≥ 0, ∀ z : EuclideanSpace ℂ (Fin 1), z ≠ 0 → ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (rawQuarterLaplacianKernel 1) z‖ ≤ C * (1 + ‖z‖⁻¹ ^ (2 * 1 + k)) := by
  cases k with
  | zero =>
    refine ⟨4 * (2 * Real.pi)⁻¹, by positivity, fun z hz hz1 ↦ ?_⟩
    have hnpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hlog_le : |Real.log ‖z‖| ≤ ‖z‖⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos hnpos.le hz1), ← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hnpos)).trans (by linarith)
    have hpow : ‖z‖⁻¹ ≤ ‖z‖⁻¹ ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_left ((one_le_inv₀ hnpos).mpr hz1)
        (inv_nonneg.mpr hnpos.le)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, rawQuarterLaplacianKernel_eq_one,
      TauCeti.planarNewtonianKernel_def, LinearIsometryEquiv.norm_map, abs_mul, abs_mul,
      abs_neg, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [hlog_le, hpow]) (by positivity)
  | succ m =>
    let g := fderiv ℝ (rawQuarterLaplacianKernel 1)
    have hg_cd : ContDiffOn ℝ (m : ℕ) g ({0}ᶜ : Set (EuclideanSpace ℂ (Fin 1))) :=
      ((contDiffOn_rawQuarterLaplacianKernel 1).of_le (m := ((m + 1 : ℕ) : WithTop ℕ∞))
        (by simp)).fderiv_of_isOpen isOpen_compl_singleton (by norm_cast)
    have hg_hom : ∀ t : ℝ, 0 < t → ∀ ξ : EuclideanSpace ℂ (Fin 1), ξ ≠ 0 →
        g (t • ξ) = t ^ (-1 : ℤ) • g ξ := fun t ht ξ hξ ↦ by
      have hdiff (w : EuclideanSpace ℂ (Fin 1)) (hw : w ≠ 0) :
          g w = (-4 : ℝ) •
            ((fderiv ℝ TauCeti.planarNewtonianKernel (euclideanFinOneEquivComplex w)).comp
              euclideanFinOneEquivComplex.toContinuousLinearEquiv.toContinuousLinearMap) := by
        have hw' : euclideanFinOneEquivComplex w ≠ 0 :=
          fun h0 ↦ hw (euclideanFinOneEquivComplex.injective (h0.trans (map_zero _).symm))
        have hd := ((TauCeti.hasFDerivAt_planarNewtonianKernel hw').comp w
          euclideanFinOneEquivComplex.toContinuousLinearEquiv.hasFDerivAt).const_mul (-4 : ℝ)
        rw [show g w = fderiv ℝ (rawQuarterLaplacianKernel 1) w from rfl,
          show rawQuarterLaplacianKernel 1 =
            fun y ↦ (-4 : ℝ) * (TauCeti.planarNewtonianKernel ∘ euclideanFinOneEquivComplex) y from
            funext rawQuarterLaplacianKernel_eq_one, hd.fderiv,
          (TauCeti.hasFDerivAt_planarNewtonianKernel hw').fderiv]
      rw [hdiff (t • ξ) (smul_ne_zero ht.ne' hξ), hdiff ξ hξ]
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul,
        TauCeti.fderiv_planarNewtonianKernel_apply, norm_smul, Real.norm_of_nonneg ht.le,
        real_inner_smul_left, smul_eq_mul, zpow_neg_one]
      have htne : t ≠ 0 := ht.ne'; field_simp
    obtain ⟨A, hA⟩ := TauCeti.exists_norm_iteratedFDeriv_le_mul_zpow_of_smul_eq hg_cd hg_hom
    refine ⟨A, A.2, fun z hz hz1 ↦ ?_⟩
    have h1 : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hz)).mpr hz1
    rw [show ‖iteratedFDeriv ℝ (m + 1) (rawQuarterLaplacianKernel 1) z‖ =
        ‖iteratedFDeriv ℝ m g z‖ from norm_iteratedFDeriv_fderiv.symm]
    refine (hA m le_rfl z hz).trans ?_
    rw [show (-1 : ℤ) - (m : ℤ) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
    exact mul_le_mul_of_nonneg_left
      (by linarith [pow_le_pow_right₀ h1 (show m + 1 ≤ 2 * 1 + (m + 1) by omega)]) A.2

private lemma exists_norm_iteratedFDeriv_rawQuarterLaplacianKernel_ge_two_le
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∃ C ≥ 0, ∀ z : EuclideanSpace ℂ (Fin n), z ≠ 0 → ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (rawQuarterLaplacianKernel n) z‖ ≤ C * (1 + ‖z‖⁻¹ ^ (2 * n + k)) := by
  have hhom : ∀ t : ℝ, 0 < t → ∀ ξ : EuclideanSpace ℂ (Fin n), ξ ≠ 0 →
      rawQuarterLaplacianKernel n (t • ξ) = t ^ ((2 : ℤ) - (2 * n : ℕ)) •
        rawQuarterLaplacianKernel n ξ := fun t ht ξ _ ↦ by
    rw [rawQuarterLaplacianKernel_eq_of_two_le hn, rawQuarterLaplacianKernel_eq_of_two_le hn,
      map_smul, TauCeti.newtonianKernel_smul, Real.norm_of_nonneg ht.le, smul_eq_mul,
      show t ^ (2 - ((2 * n : ℕ) : ℝ)) = t ^ ((2 : ℤ) - (2 * n : ℕ)) by
        rw [← Real.rpow_intCast]; congr 1; push_cast; ring]
    ring
  obtain ⟨A, hA⟩ := TauCeti.exists_norm_iteratedFDeriv_le_mul_zpow_of_smul_eq
    ((contDiffOn_rawQuarterLaplacianKernel n).of_le (m := (k : ℕ)) (by simp)) hhom
  refine ⟨A, A.2, fun z hz hz1 ↦ ?_⟩
  have h1 : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hz)).mpr hz1
  refine (hA k le_rfl z hz).trans ?_
  rw [show ((2 : ℤ) - (2 * n : ℕ)) - (k : ℤ) = -((2 * n - 2 + k : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, ← inv_pow]
  exact mul_le_mul_of_nonneg_left
    (by linarith [pow_le_pow_right₀ h1 (show 2 * n - 2 + k ≤ 2 * n + k by omega)]) A.2

/-- Explicit inverse-power derivative bounds for the compactly supported parametrix kernel:
for every `k : ℕ`, there exists `C ≥ 0` such that for all `z ≠ 0`,
`‖iteratedFDeriv ℝ k (compactParametrixKernel n) z‖ ≤ C * (1 + ‖z‖⁻¹ ^ (2 * n + k))`. -/
theorem exists_norm_iteratedFDeriv_compactParametrixKernel_le (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    ∃ C ≥ 0, ∀ z : EuclideanSpace ℂ (Fin n), z ≠ 0 →
      ‖iteratedFDeriv ℝ k (compactParametrixKernel n) z‖ ≤ C * (1 + ‖z‖⁻¹ ^ (2 * n + k)) := by
  have hraw : ∀ j : ℕ, ∃ C ≥ 0, ∀ z : EuclideanSpace ℂ (Fin n), z ≠ 0 → ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j (rawQuarterLaplacianKernel n) z‖ ≤ C * (1 + ‖z‖⁻¹ ^ (2 * n + j)) :=
    fun j ↦ by
      by_cases h1 : n = 1
      · subst h1; exact exists_norm_iteratedFDeriv_rawQuarterLaplacianKernel_one_le j
      · exact exists_norm_iteratedFDeriv_rawQuarterLaplacianKernel_ge_two_le (by omega) j
  choose Cg hCg0 hCg using hraw
  have hbump : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : EuclideanSpace ℂ (Fin n),
      ‖iteratedFDeriv ℝ i (compactParametrixBump n : EuclideanSpace ℂ (Fin n) → ℝ) z‖ ≤ M :=
    fun i ↦ by
      obtain ⟨M, hM⟩ := ((compactParametrixBump n).contDiff.continuous_iteratedFDeriv
        (m := i) (by exact_mod_cast le_top)).bounded_above_of_compact_support
        ((compactParametrixBump n).hasCompactSupport.iteratedFDeriv i)
      exact ⟨max M 0, le_max_right _ _, fun z ↦ (hM z).trans (le_max_left _ _)⟩
  choose M hM0 hM using hbump
  let C : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M i * Cg (k - i)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0 i)) (hCg0 (k - i))
  refine ⟨C, hC0, fun z hz ↦ ?_⟩
  by_cases hz1 : ‖z‖ ≤ 1
  · have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℂ (Fin n))) := isOpen_compl_singleton
    have hzm : z ∈ ({0}ᶜ : Set (EuclideanSpace ℂ (Fin n))) := Set.mem_compl_singleton_iff.mpr hz
    have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ)
      (compactParametrixBump n).contDiff.contDiffOn (contDiffOn_rawQuarterLaplacianKernel n)
      hopen.uniqueDiffOn hzm (n := k) (by simp)
    rw [iteratedFDerivWithin_of_isOpen k hopen hzm] at hle
    rw [show compactParametrixKernel n = fun w ↦
      (compactParametrixBump n : EuclideanSpace ℂ (Fin n) → ℝ) w *
        rawQuarterLaplacianKernel n w from funext (compactParametrixKernel_eq_mul n)]
    refine hle.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hopen hzm,
      iteratedFDerivWithin_of_isOpen (k - i) hopen hzm]
    have h1 : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hz)).mpr hz1
    have hpow : 1 + ‖z‖⁻¹ ^ (2 * n + (k - i)) ≤ 1 + ‖z‖⁻¹ ^ (2 * n + k) := by gcongr; omega
    calc (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (compactParametrixBump n : EuclideanSpace ℂ (Fin n) → ℝ) z‖ *
          ‖iteratedFDeriv ℝ (k - i) (rawQuarterLaplacianKernel n) z‖
        ≤ (k.choose i : ℝ) * M i * (Cg (k - i) * (1 + ‖z‖⁻¹ ^ (2 * n + (k - i)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hM i z) (Nat.cast_nonneg _))
            (hCg (k - i) z hz hz1) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hM0 i))
      _ ≤ (k.choose i : ℝ) * M i * (Cg (k - i) * (1 + ‖z‖⁻¹ ^ (2 * n + k))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (hCg0 (k - i)))
            (mul_nonneg (Nat.cast_nonneg _) (hM0 i))
      _ = _ := by ring
  · have hnot : z ∉ tsupport (compactParametrixKernel n) := fun hmem ↦
      hz1 (mem_closedBall_zero_iff.mp (tsupport_compactParametrixKernel_subset n hmem))
    rw [Function.notMem_support.mp fun h ↦ hnot (support_iteratedFDeriv_subset k h), norm_zero]
    exact mul_nonneg hC0 (by positivity)

/-- Pointwise remainder function `R = (1 / 4) * Δ (compactParametrixKernel n)` away from `0`
(and `0` at `0`), vanishing outside `{1 / 2 ≤ ‖z‖ ≤ 1}` and smooth everywhere. -/
private def compactParametrixRemainderFun (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  if ‖z‖ < 1 / 2 then 0 else (1 / 4 : ℝ) * Δ (compactParametrixKernel n) z

private lemma compactParametrixRemainderFun_eq_of_gt {n : ℕ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : 1 / 4 < ‖z‖) :
    compactParametrixRemainderFun n z = (1 / 4 : ℝ) * Δ (compactParametrixKernel n) z := by
  unfold compactParametrixRemainderFun
  split_ifs with hlt
  · have hev : compactParametrixKernel n =ᶠ[𝓝 z] rawQuarterLaplacianKernel n := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)] with w hw
      have hw1 : (compactParametrixBump n : EuclideanSpace ℂ (Fin n) → ℝ) w = 1 :=
        (compactParametrixBump n).one_of_mem_closedBall
          (by simpa [compactParametrixBump_rIn] using ball_subset_closedBall hw)
      rw [compactParametrixKernel_eq_mul, hw1, one_mul]
    rw [(laplacian_congr_nhds hev).eq_of_nhds,
      laplacian_rawQuarterLaplacianKernel (norm_pos_iff.mp (by linarith)), mul_zero]
  · rfl

private lemma compactParametrixRemainderFun_eq_zero_of_lt {n : ℕ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ < 1 / 2) :
    compactParametrixRemainderFun n z = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hz h

private lemma contDiff_compactParametrixRemainderFun (n : ℕ) :
    ContDiff ℝ ∞ (compactParametrixRemainderFun n) :=
  contDiff_iff_contDiffAt.mpr fun z ↦ by
    by_cases hz : ‖z‖ < 1 / 2
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
      exact compactParametrixRemainderFun_eq_zero_of_lt (mem_ball_zero_iff.mp hw)
    · have hev : compactParametrixRemainderFun n =ᶠ[𝓝 z]
          fun w ↦ (1 / 4 : ℝ) * Δ (compactParametrixKernel n) w := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show 1 / 4 < ‖z‖ by linarith)] with w hw
        exact compactParametrixRemainderFun_eq_of_gt hw
      have hD1 : ContDiffOn ℝ ∞ (fderiv ℝ (compactParametrixKernel n)) ({0}ᶜ) :=
        (contDiffOn_compactParametrixKernel n).fderiv_of_isOpen isOpen_compl_singleton (by simp)
      have hD2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (compactParametrixKernel n))) ({0}ᶜ) :=
        hD1.fderiv_of_isOpen isOpen_compl_singleton (by simp)
      have hΔcd : ContDiffAt ℝ ∞ (Δ (compactParametrixKernel n)) z := by
        rw [show Δ (compactParametrixKernel n) =
          TauCeti.traceL ∘ fderiv ℝ (fderiv ℝ (compactParametrixKernel n)) from
          funext (TauCeti.laplacian_eq_traceL _)]
        exact (TauCeti.traceL.contDiff.comp_contDiffOn hD2).contDiffAt
          (isOpen_compl_singleton.mem_nhds (norm_pos_iff.mp (by linarith)))
      exact (contDiffAt_const.mul hΔcd).congr_of_eventuallyEq hev

private lemma tsupport_compactParametrixRemainderFun_subset (n : ℕ) :
    tsupport (compactParametrixRemainderFun n) ⊆
      {z : EuclideanSpace ℂ (Fin n) | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
  closure_minimal (fun z hz ↦ ⟨by_contra fun hlt ↦
      hz (compactParametrixRemainderFun_eq_zero_of_lt (not_le.mp hlt)),
    by_contra fun hgt ↦ by
      have hz1 : 1 < ‖z‖ := not_le.mp hgt
      have hnot : z ∉ tsupport (compactParametrixKernel n) := fun hmem ↦
        hz1.not_ge (mem_closedBall_zero_iff.mp (tsupport_compactParametrixKernel_subset n hmem))
      have hΔ0 : Δ (compactParametrixKernel n) z = 0 :=
        Function.notMem_support.mp fun h ↦
          hnot (TauCeti.tsupport_laplacian_subset _ (subset_tsupport _ h))
      exact hz (by rw [compactParametrixRemainderFun_eq_of_gt (by linarith), hΔ0, mul_zero])⟩)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))

private lemma compactParametrixRemainderFun_neg (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    compactParametrixRemainderFun n (-z) = compactParametrixRemainderFun n z := by
  unfold compactParametrixRemainderFun
  rw [norm_neg]
  split_ifs
  · rfl
  · have hΔ := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℂ (Fin n)))
      (compactParametrixKernel n)) z
    rw [show (compactParametrixKernel n ∘
        (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℂ (Fin n)))) =
        compactParametrixKernel n from funext (compactParametrixKernel_neg n)] at hΔ
    change Δ (compactParametrixKernel n) z = Δ (compactParametrixKernel n) (-z) at hΔ
    rw [← hΔ]

/-- The smooth compactly supported **parametrix remainder** `R ∈ 𝓓(⊤, ℝ)` supported in the
closed annulus `{1 / 2 ≤ ‖z‖ ≤ 1}`, satisfying `□₀ E = δ₀ + R` in the sense of distributions. -/
def compactParametrixRemainder (n : ℕ) :
    𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℝ) where
  toFun := compactParametrixRemainderFun n
  contDiff' := contDiff_compactParametrixRemainderFun n
  hasCompactSupport' :=
    ((isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun _ hz ↦ mem_closedBall_zero_iff.mpr hz.2).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_compactParametrixRemainderFun_subset n)
  tsupport_subset' := subset_univ _

theorem compactParametrixRemainder_def (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    compactParametrixRemainder n z =
      if ‖z‖ < 1 / 2 then 0 else (1 / 4 : ℝ) * Δ (compactParametrixKernel n) z := by rfl

/-- The parametrix remainder is even: `R (-z) = R z`. -/
@[simp]
theorem compactParametrixRemainder_neg (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    compactParametrixRemainder n (-z) = compactParametrixRemainder n z :=
  compactParametrixRemainderFun_neg n z

/-- The parametrix remainder is supported in the closed annulus `{1 / 2 ≤ ‖z‖ ≤ 1}`. -/
theorem tsupport_compactParametrixRemainder_subset (n : ℕ) :
    tsupport (compactParametrixRemainder n : EuclideanSpace ℂ (Fin n) → ℝ) ⊆
      {z : EuclideanSpace ℂ (Fin n) | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
  tsupport_compactParametrixRemainderFun_subset n

/-- Integration-by-parts identity for the compactly supported parametrix on real test functions:
`(1 / 4) ∫ (Δ f) · E = f 0 + ∫ f · R`. -/
private lemma quarter_integral_laplacian_mul_compactParametrixKernel {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℂ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (1 / 4 : ℝ) * ∫ z, Δ f z * compactParametrixKernel n z =
      f 0 + ∫ z, f z * compactParametrixRemainder n z := by
  let χ₁ : ContDiffBump (0 : EuclideanSpace ℂ (Fin n)) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  let f₁ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ χ₁ z * f z
  let f₂ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ (1 - χ₁ z) * f z
  have hf₁ : ContDiff ℝ ∞ f₁ := χ₁.contDiff.mul hf
  have hf₂ : ContDiff ℝ ∞ f₂ := (contDiff_const.sub χ₁.contDiff).mul hf
  have hcf₁ : HasCompactSupport f₁ := hc.mul_left
  have hcf₂ : HasCompactSupport f₂ := hc.mul_left
  have hΔ_split : ∀ z, Δ f z = Δ f₁ z + Δ f₂ z := fun z ↦ by
    rw [show f = f₁ + f₂ from funext fun w ↦ by change f w = χ₁ w * f w + (1 - χ₁ w) * f w; ring]
    exact (hf₁.of_le (m := 2) (by simp)).contDiffAt.laplacian_add
      (hf₂.of_le (m := 2) (by simp)).contDiffAt
  have hpart1 : ∫ z, Δ f₁ z * compactParametrixKernel n z = 4 * f 0 := by
    have heq : (fun z ↦ Δ f₁ z * compactParametrixKernel n z) =
        fun z ↦ Δ f₁ z * rawQuarterLaplacianKernel n z := funext fun z ↦ by
      by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (3 / 8)
      · have hχ1 : (compactParametrixBump n : EuclideanSpace ℂ (Fin n) → ℝ) z = 1 :=
          (compactParametrixBump n).one_of_mem_closedBall
            (by rw [compactParametrixBump_rIn]; exact closedBall_subset_closedBall (by norm_num) hz)
        rw [compactParametrixKernel_eq_mul, hχ1, one_mul]
      · have hnot : z ∉ tsupport f₁ := fun hmem ↦ hz <|
          ((tsupport_mul_subset_left (f := (χ₁ : EuclideanSpace ℂ (Fin n) → ℝ)) (g := f)).trans
            (by rw [χ₁.tsupport_eq])) hmem
        simp [Function.notMem_support.mp fun h ↦
          hnot (TauCeti.tsupport_laplacian_subset f₁ (subset_tsupport _ h))]
    rw [heq, integral_laplacian_mul_rawQuarterLaplacianKernel hn
      (hf₁.of_le (m := 2) (by simp)) hcf₁]
    simp [f₁, χ₁.one_of_mem_closedBall (mem_closedBall_self (by norm_num))]
  have hf₂_supp : tsupport f₂ ⊆ ({0}ᶜ : Set (EuclideanSpace ℂ (Fin n))) :=
    (closure_minimal (fun z hz ↦ by
        change 1 / 4 ≤ ‖z‖; by_contra hlt
        exact hz (by simp [f₂, χ₁.one_of_mem_closedBall
          (by simpa [χ₁, mem_closedBall_zero_iff] using (not_le.mp hlt).le)]))
      (isClosed_le continuous_const continuous_norm)).trans fun z hz h0 ↦ by
        have hz' : 1 / 4 ≤ ‖z‖ := hz; rw [Set.mem_singleton_iff.mp h0, norm_zero] at hz'; linarith
  let φ₂ : 𝓓((⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens (EuclideanSpace ℂ (Fin n))), ℝ) :=
    ⟨f₂, hf₂, hcf₂, hf₂_supp⟩
  have hgreen : ∫ z, Δ f₂ z * compactParametrixKernel n z =
      ∫ z, f₂ z * Δ (compactParametrixKernel n) z := by
    simpa [φ₂, smul_eq_mul] using ((contDiffOn_compactParametrixKernel n).of_le
      (m := 2) (by simp)).integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ₂
  have hpart2 : (1 / 4 : ℝ) * ∫ z, Δ f₂ z * compactParametrixKernel n z =
      ∫ z, f z * compactParametrixRemainder n z := by
    rw [hgreen, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    by_cases hz : ‖z‖ < 1 / 2
    · have hR0 : compactParametrixRemainder n z = 0 :=
        compactParametrixRemainderFun_eq_zero_of_lt hz
      by_cases hz4 : ‖z‖ ≤ 1 / 4
      · simp [f₂, χ₁.one_of_mem_closedBall (by simpa [χ₁, mem_closedBall_zero_iff] using hz4), hR0]
      · have hΔ0 : (1 / 4 : ℝ) * Δ (compactParametrixKernel n) z = 0 := by
          rw [← compactParametrixRemainderFun_eq_of_gt (by linarith)]; exact hR0
        simp [show Δ (compactParametrixKernel n) z = 0 by linarith, hR0]
    · have hχ₁0 : χ₁ z = 0 := χ₁.zero_of_le_dist
        (by simpa [χ₁, dist_eq_norm] using show (3 / 8 : ℝ) ≤ ‖z‖ by linarith)
      have hReq : compactParametrixRemainder n z =
          (1 / 4 : ℝ) * Δ (compactParametrixKernel n) z :=
        compactParametrixRemainderFun_eq_of_gt (by linarith)
      simp only [f₂, hχ₁0, sub_zero, one_mul, hReq]; ring
  have hint (g : EuclideanSpace ℂ (Fin n) → ℝ) (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g) :
      Integrable (fun z ↦ Δ g z * compactParametrixKernel n z) := by
    simpa [mul_comm] using (integrable_compactParametrixKernel n).locallyIntegrable
      |>.integrable_smul_right_of_hasCompactSupport
        (hg.of_le (m := 2) (by simp)).continuous_laplacian hcg.laplacian
  have hsum_int : ∫ z, Δ f z * compactParametrixKernel n z =
      (∫ z, Δ f₁ z * compactParametrixKernel n z) +
        ∫ z, Δ f₂ z * compactParametrixKernel n z := by
    rw [← integral_add (hint f₁ hf₁ hcf₁) (hint f₂ hf₂ hcf₂)]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hΔ_split z, add_mul])
  rw [hsum_int, mul_add, hpart1, hpart2]; ring

/-- Complex-valued version of the compactly supported parametrix identity:
`(1 / 4) ∫ (Δ φ) · E = φ 0 + ∫ φ · R`. -/
private lemma quarter_integral_laplacian_mul_compactParametrixKernel_complex {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (1 / 4 : ℂ) * ∫ z, Δ φ z * (compactParametrixKernel n z : ℂ) =
      φ 0 + ∫ z, φ z * (compactParametrixRemainder n z : ℂ) := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hint_L : Integrable (fun z ↦ Δ φ z * (compactParametrixKernel n z : ℂ)) := by
    simpa [Complex.real_smul, mul_comm] using
      (integrable_compactParametrixKernel n).locallyIntegrable
        |>.integrable_smul_right_of_hasCompactSupport hφ2.continuous_laplacian hc.laplacian
  have hint_R : Integrable (fun z ↦ φ z * (compactParametrixRemainder n z : ℂ)) :=
    (hφ.continuous.mul (Complex.continuous_ofReal.comp
      (compactParametrixRemainder n).continuous)).integrable_of_hasCompactSupport hc.mul_right
  have hpart (L : ℂ →L[ℝ] ℝ) :
      L ((1 / 4 : ℂ) * ∫ z, Δ φ z * (compactParametrixKernel n z : ℂ)) =
        L (φ 0 + ∫ z, φ z * (compactParametrixRemainder n z : ℂ)) := by
    have hsmul_mul (c : ℂ) (r : ℝ) : L (c * (r : ℂ)) = L c * r := by
      rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    have hlap : ∀ z, L (Δ φ z) = Δ (L ∘ φ) z := fun z ↦
      (hφ2.contDiffAt.laplacian_CLM_comp_left (l := L)).symm
    rw [show (1 / 4 : ℂ) * ∫ z, Δ φ z * (compactParametrixKernel n z : ℂ) =
        (1 / 4 : ℝ) • ∫ z, Δ φ z * (compactParametrixKernel n z : ℂ) by
          rw [Complex.real_smul]; push_cast; rfl,
      map_smul, smul_eq_mul, (L.integral_comp_comm hint_L).symm, map_add,
      (L.integral_comp_comm hint_R).symm,
      show (fun z ↦ L (Δ φ z * (compactParametrixKernel n z : ℂ))) =
        fun z ↦ Δ (L ∘ φ) z * compactParametrixKernel n z from
        funext fun z ↦ by rw [hsmul_mul, hlap],
      show (fun z ↦ L (φ z * (compactParametrixRemainder n z : ℂ))) =
        fun z ↦ (L ∘ φ) z * compactParametrixRemainder n z from funext fun z ↦ hsmul_mul _ _]
    exact quarter_integral_laplacian_mul_compactParametrixKernel hn
      (L.contDiff.comp hφ) (hc.comp_left (map_zero L))
  exact Complex.ext (hpart Complex.reCLM) (hpart Complex.imCLM)

end ParametrixKernel

/-! ### 3. Continuous linear convolution on test functions and global distributions -/

section ConvolutionOperators

open ContinuousLinearMap (lsmul)
open LineDeriv

/-- Continuous `ℂ`-linear convolution `φ ↦ K ⋆ φ` on `𝓓(⊤, ℂ)` for any integrable, compactly
supported real kernel `K` on `EuclideanSpace ℂ (Fin n)`. -/
private def compactKernelConvTestCLM {n : ℕ} {K : EuclideanSpace ℂ (Fin n) → ℝ}
    (hKi : Integrable K) (hKc : HasCompactSupport K) :
    𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ]
      𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) :=
  TestFunction.limitCLM ℂ
    (fun φ ↦ ⟨K ⋆[lsmul ℝ ℝ, volume] (φ : EuclideanSpace ℂ (Fin n) → ℂ),
      φ.hasCompactSupport.contDiff_convolution_right _ hKi.locallyIntegrable φ.contDiff,
      hKc.convolution _ φ.hasCompactSupport, subset_univ _⟩)
    (fun C _ ↦
      let C' : Compacts (EuclideanSpace ℂ (Fin n)) :=
        ⟨tsupport K + C, hKc.isCompact.add C.isCompact⟩
      (TestFunction.ofSupportedInCLM ℂ (subset_univ (C' : Set (EuclideanSpace ℂ (Fin n))))).comp <|
        ContDiffMapSupportedIn.mkCLM ℂ
          (fun (f : 𝓓_{C}(EuclideanSpace ℂ (Fin n), ℂ)) ↦
            K ⋆[lsmul ℝ ℝ, volume] (f : EuclideanSpace ℂ (Fin n) → ℂ))
          (fun f g x ↦
            (f.hasCompactSupport.convolutionExists_right _ hKi.locallyIntegrable f.continuous x)
              |>.distrib_add
            (g.hasCompactSupport.convolutionExists_right _ hKi.locallyIntegrable g.continuous x))
          (fun c f x ↦ by
            change (K ⋆[lsmul ℝ ℝ, volume] (c • (f : EuclideanSpace ℂ (Fin n) → ℂ))) x =
              c * (K ⋆[lsmul ℝ ℝ, volume] (f : EuclideanSpace ℂ (Fin n) → ℂ)) x
            simp only [convolution_def, Pi.smul_apply, ContinuousLinearMap.lsmul_apply,
              Complex.real_smul, ← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [smul_eq_mul]; ring))
          (fun f ↦
            f.hasCompactSupport.contDiff_convolution_right _ hKi.locallyIntegrable f.contDiff)
          (fun f x hx ↦ Function.notMem_support.mp fun hmem ↦ hx <|
            (support_convolution_subset _).trans
              (add_subset_add (subset_tsupport K) f.support_subset) hmem)
          (fun i _ ↦ ⟨{i}, ∫ t, ‖K t‖, integral_nonneg fun _ ↦ norm_nonneg _, fun f x _ ↦ by
            rw [f.hasCompactSupport.iteratedFDeriv_convolution_right _ hKi.locallyIntegrable
              f.contDiff (by exact_mod_cast le_top), convolution_def, Finset.sup_singleton]
            refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
              (ae_of_all _ fun _ ↦ norm_nonneg _) (hKi.norm.mul_const _)
              (ae_of_all _ fun t ↦ ?_)).trans (by rw [integral_mul_const]))
            change ‖K t • iteratedFDeriv ℝ i (f : EuclideanSpace ℂ (Fin n) → ℂ) (x - t)‖ ≤ _
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left
              (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ)
              (norm_nonneg _)⟩))
    (fun _ _ _ ↦ rfl)

private lemma coe_compactKernelConvTestCLM {n : ℕ} {K : EuclideanSpace ℂ (Fin n) → ℝ}
    (hKi : Integrable K) (hKc : HasCompactSupport K)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) :
    (compactKernelConvTestCLM hKi hKc φ : EuclideanSpace ℂ (Fin n) → ℂ) =
      K ⋆[lsmul ℝ ℝ, volume] (φ : EuclideanSpace ℂ (Fin n) → ℂ) := rfl

private lemma compactKernelConvTestCLM_apply {n : ℕ} {K : EuclideanSpace ℂ (Fin n) → ℝ}
    (hKi : Integrable K) (hKc : HasCompactSupport K)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) (z : EuclideanSpace ℂ (Fin n)) :
    compactKernelConvTestCLM hKi hKc φ z = ∫ w, (K w : ℂ) * φ (z - w) := by
  rw [congrFun (coe_compactKernelConvTestCLM hKi hKc φ) z]
  simp [convolution_def, Complex.real_smul]

private lemma lineDerivOp_compactKernelConvTestCLM {n : ℕ} {K : EuclideanSpace ℂ (Fin n) → ℝ}
    (hKi : Integrable K) (hKc : HasCompactSupport K) (v : EuclideanSpace ℂ (Fin n))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) :
    ∂_{v} (compactKernelConvTestCLM hKi hKc φ) = compactKernelConvTestCLM hKi hKc (∂_{v} φ) := by
  ext z
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, coe_compactKernelConvTestCLM,
    φ.hasCompactSupport.fderiv_convolution_right_apply _ hKi.locallyIntegrable
      (φ.contDiff.of_le (by simp)) z v,
    ← funext (TestFunction.lineDerivOp_apply_eq_fderiv φ v), ← coe_compactKernelConvTestCLM]

/-- Continuous `ℂ`-linear convolution `φ ↦ E ⋆ φ` on `𝓓(⊤, ℂ)` with the compactly supported
Newtonian parametrix `E = compactParametrixKernel n`. -/
def parametrixConvTestCLM (n : ℕ) :
    𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ]
      𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) :=
  compactKernelConvTestCLM (integrable_compactParametrixKernel n)
    (hasCompactSupport_compactParametrixKernel n)

@[simp]
theorem parametrixConvTestCLM_apply (n : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) (z : EuclideanSpace ℂ (Fin n)) :
    parametrixConvTestCLM n φ z = ∫ w, (compactParametrixKernel n w : ℂ) * φ (z - w) :=
  compactKernelConvTestCLM_apply _ _ φ z

/-- Continuous `ℂ`-linear convolution `φ ↦ R ⋆ φ` on `𝓓(⊤, ℂ)` with the smooth compactly
supported parametrix remainder `R = compactParametrixRemainder n`. -/
def remainderConvTestCLM (n : ℕ) :
    𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ]
      𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) :=
  compactKernelConvTestCLM
    ((compactParametrixRemainder n).continuous.integrable_of_hasCompactSupport
      (compactParametrixRemainder n).hasCompactSupport)
    (compactParametrixRemainder n).hasCompactSupport

@[simp]
theorem remainderConvTestCLM_apply (n : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) (z : EuclideanSpace ℂ (Fin n)) :
    remainderConvTestCLM n φ z = ∫ w, (compactParametrixRemainder n w : ℂ) * φ (z - w) :=
  compactKernelConvTestCLM_apply _ _ φ z

private abbrev testLineDerivCLMℂ {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ]
      𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) :=
  TestFunction.lineDerivCLM ℂ v

private lemma testLineDerivCLMℂ_eq_lineDerivOp {n : ℕ} (v : EuclideanSpace ℂ (Fin n))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) : testLineDerivCLMℂ v φ = ∂_{v} φ := rfl

private abbrev testMulConstCLMℂ {n : ℕ} (c : ℂ) :
    𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ]
      𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) :=
  TestFunction.postcompCLMℂ (lsmul ℂ ℂ c)

private lemma testMulConstCLMℂ_eq_smul {n : ℕ} (c : ℂ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) : testMulConstCLMℂ c φ = c • φ := by
  ext z; simp [testMulConstCLMℂ]

/-- Continuous `ℂ`-linear Wirtinger derivative `∂/∂z_j` on `𝓓(⊤, ℂ)`. -/
def testWirtingerDerivCLM (n : ℕ) (j : Fin n) :
    𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ]
      𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) :=
  (testMulConstCLMℂ (1 / 2 : ℂ)).comp
    (testLineDerivCLMℂ (EuclideanSpace.single j (1 : ℂ)) -
      (testMulConstCLMℂ I).comp (testLineDerivCLMℂ (I • EuclideanSpace.single j (1 : ℂ))))

@[simp]
theorem testWirtingerDerivCLM_apply (n : ℕ) (j : Fin n)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) (z : EuclideanSpace ℂ (Fin n)) :
    testWirtingerDerivCLM n j φ z =
      TauCeti.wirtingerDeriv (φ : EuclideanSpace ℂ (Fin n) → ℂ) z
        (EuclideanSpace.single j (1 : ℂ)) := by
  simp only [testWirtingerDerivCLM, ContinuousLinearMap.comp_apply, sub_apply,
    TestFunction.postcompCLMℂ_apply, ContinuousLinearMap.lsmul_apply,
    testLineDerivCLMℂ_eq_lineDerivOp, TestFunction.lineDerivOp_apply_eq_fderiv,
    TauCeti.wirtingerDeriv_apply, smul_eq_mul]; ring

/-- Continuous `ℂ`-linear conjugate Wirtinger derivative `∂/∂\bar{z}_j` on `𝓓(⊤, ℂ)`. -/
def testConjWirtingerDerivCLM (n : ℕ) (j : Fin n) :
    𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ]
      𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) :=
  (testMulConstCLMℂ (1 / 2 : ℂ)).comp
    (testLineDerivCLMℂ (EuclideanSpace.single j (1 : ℂ)) +
      (testMulConstCLMℂ I).comp (testLineDerivCLMℂ (I • EuclideanSpace.single j (1 : ℂ))))

@[simp]
theorem testConjWirtingerDerivCLM_apply (n : ℕ) (j : Fin n)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) (z : EuclideanSpace ℂ (Fin n)) :
    testConjWirtingerDerivCLM n j φ z =
      TauCeti.conjWirtingerDeriv (φ : EuclideanSpace ℂ (Fin n) → ℂ) z
        (EuclideanSpace.single j (1 : ℂ)) := by
  simp only [testConjWirtingerDerivCLM, ContinuousLinearMap.comp_apply, add_apply,
    TestFunction.postcompCLMℂ_apply, ContinuousLinearMap.lsmul_apply,
    testLineDerivCLMℂ_eq_lineDerivOp, TestFunction.lineDerivOp_apply_eq_fderiv,
    TauCeti.conjWirtingerDeriv_apply, smul_eq_mul]; ring

/-- Convolution with the compactly supported parametrix commutes with `∂/∂z_j`. -/
theorem testWirtingerDerivCLM_parametrixConvTestCLM (n : ℕ) (j : Fin n)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) :
    testWirtingerDerivCLM n j (parametrixConvTestCLM n φ) =
      parametrixConvTestCLM n (testWirtingerDerivCLM n j φ) := by
  simp only [testWirtingerDerivCLM, ContinuousLinearMap.comp_apply, sub_apply,
    testMulConstCLMℂ_eq_smul, testLineDerivCLMℂ_eq_lineDerivOp, map_smul, map_sub]
  rw [parametrixConvTestCLM, lineDerivOp_compactKernelConvTestCLM,
    lineDerivOp_compactKernelConvTestCLM]

/-- Convolution with the compactly supported parametrix commutes with `∂/∂\bar{z}_j`. -/
theorem testConjWirtingerDerivCLM_parametrixConvTestCLM (n : ℕ) (j : Fin n)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) :
    testConjWirtingerDerivCLM n j (parametrixConvTestCLM n φ) =
      parametrixConvTestCLM n (testConjWirtingerDerivCLM n j φ) := by
  simp only [testConjWirtingerDerivCLM, ContinuousLinearMap.comp_apply, add_apply,
    testMulConstCLMℂ_eq_smul, testLineDerivCLMℂ_eq_lineDerivOp, map_smul, map_add]
  rw [parametrixConvTestCLM, lineDerivOp_compactKernelConvTestCLM,
    lineDerivOp_compactKernelConvTestCLM]

/-- Wirtinger and conjugate Wirtinger derivatives commute on `𝓓(⊤, ℂ)`. -/
theorem testWirtingerDerivCLM_comm_conjWirtingerDerivCLM (n : ℕ) (j k : Fin n)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) :
    testWirtingerDerivCLM n j (testConjWirtingerDerivCLM n k φ) =
      testConjWirtingerDerivCLM n k (testWirtingerDerivCLM n j φ) := by
  simp only [testWirtingerDerivCLM, testConjWirtingerDerivCLM, ContinuousLinearMap.comp_apply,
    sub_apply, add_apply, testMulConstCLMℂ_eq_smul, testLineDerivCLMℂ_eq_lineDerivOp]
  simp only [sub_eq_add_neg, lineDerivOp_smul, lineDerivOp_add, lineDerivOp_neg,
    TestFunction.lineDerivOp_comm _ (EuclideanSpace.single j (1 : ℂ)),
    TestFunction.lineDerivOp_comm _ (I • EuclideanSpace.single j (1 : ℂ))]
  ext z
  simp only [FunLike.coe_smul, FunLike.coe_add, FunLike.coe_neg, Pi.smul_apply, Pi.add_apply,
    Pi.neg_apply, smul_eq_mul]; ring

/-- **Newtonian parametrix identity on test functions**:
`∑ j, ∂_{z_j} ∂_{\bar z_j} (E ⋆ φ) = φ + R ⋆ φ`. -/
theorem sum_testWirtingerDeriv_conjWirtingerDeriv_parametrixConvTestCLM (n : ℕ) (hn : 1 ≤ n)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) :
    ∑ j : Fin n,
        testWirtingerDerivCLM n j (testConjWirtingerDerivCLM n j (parametrixConvTestCLM n φ)) =
      φ + remainderConvTestCLM n φ := by
  ext z
  have hsum_apply :
      (∑ j : Fin n, testWirtingerDerivCLM n j
        (testConjWirtingerDerivCLM n j (parametrixConvTestCLM n φ))) z =
      ∑ j : Fin n, TauCeti.wirtingerDeriv
        (fun w ↦ TauCeti.conjWirtingerDeriv
          (parametrixConvTestCLM n φ : EuclideanSpace ℂ (Fin n) → ℂ) w
          (EuclideanSpace.single j 1)) z (EuclideanSpace.single j 1) := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [testWirtingerDerivCLM_apply,
      funext (testConjWirtingerDerivCLM_apply n j (parametrixConvTestCLM n φ))]
  have hlap := laplacian_eq_four_mul_sum_wirtingerDeriv_conjWirtingerDeriv
    ((parametrixConvTestCLM n φ).contDiff.of_le (m := 2) (by simp)).contDiffAt (z := z)
  rw [show (∑ j : Fin n, testWirtingerDerivCLM n j
      (testConjWirtingerDerivCLM n j (parametrixConvTestCLM n φ))) z =
      (1 / 4 : ℂ) * Δ (parametrixConvTestCLM n φ : EuclideanSpace ℂ (Fin n) → ℂ) z by
        rw [hsum_apply, hlap]; ring,
    show Δ (parametrixConvTestCLM n φ : EuclideanSpace ℂ (Fin n) → ℂ) z =
      ∫ w, Δ (φ : EuclideanSpace ℂ (Fin n) → ℂ) (z - w) * (compactParametrixKernel n w : ℂ) by
        rw [parametrixConvTestCLM, coe_compactKernelConvTestCLM,
          φ.hasCompactSupport.laplacian_convolution_right _
            (integrable_compactParametrixKernel n).locallyIntegrable
            (φ.contDiff.of_le (by simp)), convolution_def]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Complex.real_smul, mul_comm])]
  let e : EuclideanSpace ℂ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℂ (Fin n) :=
    AffineIsometryEquiv.constVSub ℝ z
  have hident := quarter_integral_laplacian_mul_compactParametrixKernel_complex hn
    (φ.contDiff.comp (contDiff_const.sub contDiff_id))
    (φ.hasCompactSupport.comp_homeomorph e.toHomeomorph)
  rw [show (∫ w, Δ (⇑φ ∘ fun x ↦ z - id x) w * (compactParametrixKernel n w : ℂ)) =
      ∫ w, Δ (φ : EuclideanSpace ℂ (Fin n) → ℂ) (z - w) * (compactParametrixKernel n w : ℂ) from
    integral_congr_ae (ae_of_all _ fun w ↦ by
      change Δ ((φ : EuclideanSpace ℂ (Fin n) → ℂ) ∘ e) w * _ = _
      rw [congrFun (TauCeti.laplacian_comp_affineIsometryEquiv_right e _) w]; rfl)] at hident
  rw [hident, Function.comp_apply, id_eq, sub_zero, FunLike.coe_add, Pi.add_apply,
    remainderConvTestCLM_apply]
  exact congrArg (φ z + ·) (integral_congr_ae (ae_of_all _ fun _ ↦ by simp [mul_comm]))

/-- Dualized continuous `ℂ`-linear convolution `u ↦ E ⋆ u` on global scalar distributions
`𝓓(⊤, ℂ) →L[ℂ] ℂ`, defined by `(E ⋆ u) φ = u (E ⋆ φ)` since `E` is even. -/
def parametrixConvDistCLM (n : ℕ) :
    (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ) →L[ℂ]
      (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ) :=
  (parametrixConvTestCLM n).precomp ℂ

@[simp]
theorem parametrixConvDistCLM_apply (n : ℕ)
    (u : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) :
    parametrixConvDistCLM n u φ = u (parametrixConvTestCLM n φ) := by rfl

/-- Dualized continuous `ℂ`-linear convolution `u ↦ R ⋆ u` on global scalar distributions
`𝓓(⊤, ℂ) →L[ℂ] ℂ`, defined by `(R ⋆ u) φ = u (R ⋆ φ)` since `R` is even. -/
def remainderDistCLM (n : ℕ) :
    (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ) →L[ℂ]
      (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ) :=
  (remainderConvTestCLM n).precomp ℂ

@[simp]
theorem remainderDistCLM_apply (n : ℕ)
    (u : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) :
    remainderDistCLM n u φ = u (remainderConvTestCLM n φ) := by rfl

/-- Distributional Wirtinger derivative `∂/∂z_j` on global scalar distributions
`𝓓(⊤, ℂ) →L[ℂ] ℂ`, defined by `(∂_j u) φ = - u (∂_j φ)`. -/
def distWirtingerDerivCLM (n : ℕ) (j : Fin n) :
    (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ) →L[ℂ]
      (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ) :=
  -(testWirtingerDerivCLM n j).precomp ℂ

@[simp]
theorem distWirtingerDerivCLM_apply (n : ℕ) (j : Fin n)
    (u : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) :
    distWirtingerDerivCLM n j u φ = -u (testWirtingerDerivCLM n j φ) := by rfl

/-- Distributional conjugate Wirtinger derivative `∂/∂\bar{z}_j` on global scalar distributions
`𝓓(⊤, ℂ) →L[ℂ] ℂ`, defined by `(∂̄_j u) φ = - u (∂̄_j φ)`. -/
def distConjWirtingerDerivCLM (n : ℕ) (j : Fin n) :
    (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ) →L[ℂ]
      (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ) :=
  -(testConjWirtingerDerivCLM n j).precomp ℂ

@[simp]
theorem distConjWirtingerDerivCLM_apply (n : ℕ) (j : Fin n)
    (u : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) :
    distConjWirtingerDerivCLM n j u φ = -u (testConjWirtingerDerivCLM n j φ) := by rfl

/-- **Newtonian parametrix identity on global scalar distributions**:
`∑ j, ∂_{z_j} ∂_{\bar z_j} (E ⋆ u) = u + R ⋆ u`. -/
theorem sum_distWirtingerDeriv_conjWirtingerDeriv_parametrixConvDistCLM (n : ℕ) (hn : 1 ≤ n)
    (u : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ) :
    ∑ j : Fin n,
        distWirtingerDerivCLM n j (distConjWirtingerDerivCLM n j (parametrixConvDistCLM n u)) =
      u + remainderDistCLM n u := by
  ext φ
  rw [FunLike.coe_sum, Finset.sum_apply]
  have hterms : ∀ j : Fin n,
      distWirtingerDerivCLM n j (distConjWirtingerDerivCLM n j (parametrixConvDistCLM n u)) φ =
        u (testWirtingerDerivCLM n j
          (testConjWirtingerDerivCLM n j (parametrixConvTestCLM n φ))) := fun j ↦ by
    rw [distWirtingerDerivCLM_apply, distConjWirtingerDerivCLM_apply, neg_neg,
      parametrixConvDistCLM_apply, ← testWirtingerDerivCLM_comm_conjWirtingerDerivCLM,
      ← testWirtingerDerivCLM_parametrixConvTestCLM,
      ← testConjWirtingerDerivCLM_parametrixConvTestCLM]
  simp_rw [hterms]
  rw [← map_sum, sum_testWirtingerDeriv_conjWirtingerDeriv_parametrixConvTestCLM n hn, map_add,
    add_apply, remainderDistCLM_apply]

private def toRealDist {n : ℕ}
    (u : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ) :
    𝓓'((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) :=
  (u.restrictScalars ℝ).comp (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)

private lemma apply_even_conv_eq_integral_translatePairing {n : ℕ}
    (u : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ)
    (ρ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℝ)) (hρ_even : ∀ z, ρ (-z) = ρ z)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) :
    u (compactKernelConvTestCLM
        (ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport)
        ρ.hasCompactSupport φ) = ∫ z, (toRealDist u).translatePairing ρ z * φ z := by
  let T := toRealDist u
  have hmaps : ∀ y : EuclideanSpace ℂ (Fin n),
      MapsTo (· + y) (tsupport (ρ : EuclideanSpace ℂ (Fin n) → ℝ))
        (⊤ : Opens (EuclideanSpace ℂ (Fin n))) := fun _ _ _ ↦ trivial
  have hρ_int : Integrable (ρ : EuclideanSpace ℂ (Fin n) → ℝ) volume :=
    ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport
  have hreal_pure (f : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℝ)) :
      u (compactKernelConvTestCLM hρ_int ρ.hasCompactSupport
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f)) =
        ∫ y, f y • T.translatePairing ρ y := by
    let ψ_real : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℝ) :=
      ⟨f ⋆[lsmul ℝ ℝ, volume] (ρ : EuclideanSpace ℂ (Fin n) → ℝ),
        ρ.hasCompactSupport.contDiff_convolution_right _
          (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).locallyIntegrable
          ρ.contDiff,
        f.hasCompactSupport.convolution _ ρ.hasCompactSupport, subset_univ _⟩
    have hψ_eq : compactKernelConvTestCLM hρ_int ρ.hasCompactSupport
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f) =
        TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ_real := by
      ext x
      simp only [compactKernelConvTestCLM_apply, TestFunction.postcompCLM_apply,
        Function.comp_apply, Complex.ofRealCLM_apply]
      change _ = ((f ⋆[lsmul ℝ ℝ, volume] (ρ : EuclideanSpace ℂ (Fin n) → ℝ)) x : ℂ)
      rw [convolution_def, ← Complex.ofRealCLM_apply,
        ← Complex.ofRealCLM.integral_comp_comm
          (f.hasCompactSupport.convolutionExists_left _ f.continuous hρ_int.locallyIntegrable x),
        ← integral_sub_left_eq_self _ volume x]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have heven : ρ (x - y) = ρ (y - x) := by rw [← hρ_even (y - x), neg_sub]
      simp [sub_sub_cancel, heven, mul_comm]
    rw [hψ_eq]
    exact T.apply_eq_integral_smul_translatePairing ρ
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) f.hasCompactSupport
      (fun y _ ↦ hmaps y) rfl
  let f_re := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM φ
  let f_im := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM φ
  have hφ_split : φ = TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f_re +
      I • TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f_im := by
    ext z
    simp only [f_re, f_im, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, mul_comm I]
    exact (Complex.re_add_im (φ z)).symm
  conv_lhs => rw [hφ_split]
  rw [map_add, map_smul, map_add, map_smul, hreal_pure f_re, hreal_pure f_im, smul_eq_mul]
  have hcont_tp : Continuous (T.translatePairing ρ) :=
    ((contDiffOn_univ.mp <| (T.contDiffOn_translatePairing ρ).mono fun x _ ↦ hmaps x)).continuous
  have hint (f : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℝ)) :
      Integrable (fun y ↦ f y • T.translatePairing ρ y) :=
    (f.continuous.smul hcont_tp).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  rw [← integral_const_mul, ← integral_add (hint f_re) ((hint f_im).const_mul I)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [f_re, f_im, TestFunction.postcompCLM_apply, Function.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im (φ z)]
  ring

/-- The remainder distribution `remainderDistCLM n u` is globally represented on all of `ℂ^n`
by the smooth function `(toRealDist u).translatePairing (compactParametrixRemainder n)`. -/
theorem remainderDistCLM_eq_integral_smooth (n : ℕ)
    (u : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ) :
    ∃ r : EuclideanSpace ℂ (Fin n) → ℂ, ContDiff ℝ ∞ r ∧
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ),
        remainderDistCLM n u φ = ∫ z, r z * φ z :=
  ⟨(toRealDist u).translatePairing (compactParametrixRemainder n),
    contDiffOn_univ.mp
      (((toRealDist u).contDiffOn_translatePairing _).mono fun _ _ _ _ ↦ trivial),
    fun φ ↦ apply_even_conv_eq_integral_translatePairing u _
      (compactParametrixRemainder_neg n) φ⟩

end ConvolutionOperators

/-! ### 4. Off-support smoothness and locally polynomial growth on `complexUpperHalfSpace` -/

section OffSupportGrowth

open LineDeriv

private def innerExcisionBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℂ (Fin n)) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma innerExcisionBump_eq_one_of_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {w : EuclideanSpace ℂ (Fin n)} (hw : ‖w‖ ≤ δ / 4) :
    (innerExcisionBump n : EuclideanSpace ℂ (Fin n) → ℝ) (δ⁻¹ • w) = 1 :=
  (innerExcisionBump n).one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    exact (inv_mul_le_iff₀ hδ).mpr (by change ‖w‖ ≤ δ * (1 / 4 : ℝ); linarith))

private lemma innerExcisionBump_eq_zero_of_ge {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {w : EuclideanSpace ℂ (Fin n)} (hw : δ / 2 ≤ ‖w‖) :
    (innerExcisionBump n : EuclideanSpace ℂ (Fin n) → ℝ) (δ⁻¹ • w) = 0 :=
  (innerExcisionBump n).zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    exact (le_inv_mul_iff₀ hδ).mpr (by change δ * (1 / 2 : ℝ) ≤ ‖w‖; linarith))

private lemma imLast_sub_le_norm {n : ℕ} (hn : 1 ≤ n) (z w : EuclideanSpace ℂ (Fin n)) :
    (z.ofLp ⟨n - 1, by omega⟩).im - (w.ofLp ⟨n - 1, by omega⟩).im ≤ ‖z - w‖ := by
  have h1 := Complex.abs_im_le_norm ((z - w).ofLp ⟨n - 1, by omega⟩)
  rw [show ((z - w).ofLp ⟨n - 1, by omega⟩).im =
    (z.ofLp ⟨n - 1, by omega⟩).im - (w.ofLp ⟨n - 1, by omega⟩).im from Complex.sub_im _ _] at h1
  exact (le_abs_self _).trans (h1.trans (PiLp.norm_apply_le (z - w) ⟨n - 1, by omega⟩))

/-- Smooth excised Newtonian parametrix `E_δ(w) = (1 - χ₀(δ⁻¹ • w)) * E(w)` in `𝓓(⊤, ℝ)` for
`0 < δ`, vanishing on `closedBall 0 (δ / 4)`, agreeing with `E` for `δ / 2 ≤ ‖w‖`, and supported
in `closedBall 0 1`. -/
private def excisedParametrix (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℝ) where
  toFun w := (1 - (innerExcisionBump n : EuclideanSpace ℂ (Fin n) → ℝ) (δ⁻¹ • w)) *
    compactParametrixKernel n w
  contDiff' := contDiff_iff_contDiffAt.mpr fun w ↦ by
    by_cases hw : ‖w‖ < δ / 4
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw)] with y hy
      simp [innerExcisionBump_eq_one_of_le hδ (mem_ball_zero_iff.mp hy).le]
    · exact (contDiff_const.sub ((innerExcisionBump n).contDiff.comp
        (contDiff_id.const_smul δ⁻¹))).contDiffAt.mul
        ((contDiffOn_compactParametrixKernel n).contDiffAt
          (isOpen_compl_singleton.mem_nhds (norm_pos_iff.mp (by linarith [not_lt.mp hw]))))
  hasCompactSupport' := (hasCompactSupport_compactParametrixKernel n).mul_left
  tsupport_subset' := subset_univ _

private lemma excisedParametrix_apply (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (w : EuclideanSpace ℂ (Fin n)) : excisedParametrix n δ hδ w =
      (1 - (innerExcisionBump n : EuclideanSpace ℂ (Fin n) → ℝ) (δ⁻¹ • w)) *
        compactParametrixKernel n w := rfl

private lemma excisedParametrix_neg (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (w : EuclideanSpace ℂ (Fin n)) : excisedParametrix n δ hδ (-w) =
      excisedParametrix n δ hδ w := by
  simp only [excisedParametrix_apply, smul_neg, (innerExcisionBump n).neg,
    compactParametrixKernel_neg]

private lemma tsupport_excisedParametrix_subset (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (excisedParametrix n δ hδ : EuclideanSpace ℂ (Fin n) → ℝ) ⊆ closedBall 0 1 :=
  (tsupport_mul_subset_right (g := compactParametrixKernel n)).trans
    (tsupport_compactParametrixKernel_subset n)

private lemma exists_norm_iteratedFDeriv_excisedParametrix_le (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    ∃ B ≥ 0, ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 → ∀ k ≤ m, ∀ w : EuclideanSpace ℂ (Fin n),
      ‖iteratedFDeriv ℝ k (excisedParametrix n δ hδ : EuclideanSpace ℂ (Fin n) → ℝ) w‖ ≤
        B * δ⁻¹ ^ (2 * n + m) := by
  choose Ce hCe0 hCe using fun j ↦ exists_norm_iteratedFDeriv_compactParametrixKernel_le n hn j
  have hχ : ∀ i : ℕ, ∃ M ≥ 0, ∀ y : EuclideanSpace ℂ (Fin n),
      ‖iteratedFDeriv ℝ i (innerExcisionBump n : EuclideanSpace ℂ (Fin n) → ℝ) y‖ ≤ M := fun i ↦ by
    obtain ⟨M, hM⟩ := ((innerExcisionBump n).contDiff.continuous_iteratedFDeriv
      (m := i) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      ((innerExcisionBump n).hasCompactSupport.iteratedFDeriv i)
    exact ⟨max M 0, le_max_right _ _, fun y ↦ (hM y).trans (le_max_left _ _)⟩
  choose M hM0 hM using hχ
  let A : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1),
    (k.choose i : ℝ) * (1 + M i) * (Ce (k - i) * (1 + (4 : ℝ) ^ (2 * n + m)))
  let B : ℝ := ∑ k ∈ Finset.range (m + 1), A k
  have hA0 : ∀ k, 0 ≤ A k := fun k ↦ Finset.sum_nonneg fun i _ ↦ by
    have := hM0 i; have := hCe0 (k - i); positivity
  refine ⟨B, Finset.sum_nonneg fun k _ ↦ hA0 k, fun δ hδ hδ1 k hk w ↦ ?_⟩
  have hinv1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  by_cases hw_lt : ‖w‖ < δ / 4
  · have hzero : (excisedParametrix n δ hδ : EuclideanSpace ℂ (Fin n) → ℝ) =ᶠ[𝓝 w]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw_lt)] with y hy
      rw [excisedParametrix_apply, innerExcisionBump_eq_one_of_le hδ (mem_ball_zero_iff.mp hy).le]
      simp
    rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds,
      show iteratedFDeriv ℝ k (fun _ : EuclideanSpace ℂ (Fin n) ↦ (0 : ℝ)) w = 0 by
        cases k with
        | zero => ext; simp
        | succ j => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) 0) w,
      norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ hA0 j) (by positivity)
  · have hwn : δ / 4 ≤ ‖w‖ := not_lt.mp hw_lt
    have hwne : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℂ (Fin n))) := isOpen_compl_singleton
    have hwm : w ∈ ({0}ᶜ : Set (EuclideanSpace ℂ (Fin n))) := Set.mem_compl_singleton_iff.mpr hwne
    let g : EuclideanSpace ℂ (Fin n) → ℝ :=
      fun y ↦ 1 - (innerExcisionBump n : EuclideanSpace ℂ (Fin n) → ℝ) (δ⁻¹ • y)
    have hg_cd : ContDiff ℝ ∞ g :=
      contDiff_const.sub ((innerExcisionBump n).contDiff.comp (contDiff_id.const_smul δ⁻¹))
    have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) hg_cd.contDiffOn
      (contDiffOn_compactParametrixKernel n) hopen.uniqueDiffOn hwm (n := k) (by simp)
    rw [iteratedFDerivWithin_of_isOpen k hopen hwm] at hle
    refine hle.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ hA0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      (by positivity)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hopen hwm,
      iteratedFDerivWithin_of_isOpen (k - i) hopen hwm]
    have hg_bd : ‖iteratedFDeriv ℝ i g w‖ ≤ (1 + M i) * δ⁻¹ ^ i := by
      cases i with
      | zero =>
        rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
        have hm0 : ‖(innerExcisionBump n : EuclideanSpace ℂ (Fin n) → ℝ) (δ⁻¹ • w)‖ ≤ M 0 := by
          simpa [norm_iteratedFDeriv_zero] using hM 0 (δ⁻¹ • w)
        have h1 := norm_sub_le (1 : ℝ) ((innerExcisionBump n) (δ⁻¹ • w))
        rw [norm_one] at h1; exact h1.trans (by linarith)
      | succ j =>
        have hsub : iteratedFDeriv ℝ (j + 1) g w =
            -iteratedFDeriv ℝ (j + 1)
              (fun y ↦ (innerExcisionBump n : EuclideanSpace ℂ (Fin n) → ℝ) (δ⁻¹ • y)) w := by
          have h1 := fun_iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := j + 1) (x := w)
            (f := fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℝ))
            (g := fun y ↦ (innerExcisionBump n : EuclideanSpace ℂ (Fin n) → ℝ) (δ⁻¹ • y))
            contDiffAt_const
            ((innerExcisionBump n).contDiff.comp (contDiff_id.const_smul δ⁻¹)).contDiffAt
          rw [h1, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, zero_sub]
        rw [hsub, norm_neg,
          iteratedFDeriv_comp_const_smul δ⁻¹ ((innerExcisionBump n).contDiff (n := (j + 1 : ℕ))),
          norm_smul, norm_pow, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM (j + 1) _).trans (by linarith)) (by positivity)
    have hE_bd : ‖iteratedFDeriv ℝ (k - i) (compactParametrixKernel n) w‖ ≤
        Ce (k - i) * (1 + (4 : ℝ) ^ (2 * n + m)) * δ⁻¹ ^ (2 * n + (k - i)) := by
      refine (hCe (k - i) w hwne).trans ?_
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hCe0 (k - i))
      have hwinv : ‖w‖⁻¹ ≤ 4 * δ⁻¹ := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr hwne) (by positivity)]
        have : (4 * δ⁻¹)⁻¹ = δ / 4 := by field_simp
        linarith
      have hpow1 : 1 ≤ δ⁻¹ ^ (2 * n + (k - i)) := one_le_pow₀ hinv1
      have hpow4 : (4 : ℝ) ^ (2 * n + (k - i)) ≤ (4 : ℝ) ^ (2 * n + m) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc 1 + ‖w‖⁻¹ ^ (2 * n + (k - i))
          ≤ 1 + (4 * δ⁻¹) ^ (2 * n + (k - i)) := by gcongr
        _ = 1 + (4 : ℝ) ^ (2 * n + (k - i)) * δ⁻¹ ^ (2 * n + (k - i)) := by rw [mul_pow]
        _ ≤ δ⁻¹ ^ (2 * n + (k - i)) +
              (4 : ℝ) ^ (2 * n + m) * δ⁻¹ ^ (2 * n + (k - i)) := by gcongr
        _ = (1 + (4 : ℝ) ^ (2 * n + m)) * δ⁻¹ ^ (2 * n + (k - i)) := by ring
    have hpow_comb : δ⁻¹ ^ i * δ⁻¹ ^ (2 * n + (k - i)) ≤ δ⁻¹ ^ (2 * n + m) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hinv1 (by omega)
    have hMi0 : 0 ≤ 1 + M i := by linarith [hM0 i]
    have hCe_nn : 0 ≤ Ce (k - i) * (1 + (4 : ℝ) ^ (2 * n + m)) :=
      mul_nonneg (hCe0 (k - i)) (by positivity)
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g w‖ *
          ‖iteratedFDeriv ℝ (k - i) (compactParametrixKernel n) w‖
        ≤ (k.choose i : ℝ) * ((1 + M i) * δ⁻¹ ^ i) *
            (Ce (k - i) * (1 + (4 : ℝ) ^ (2 * n + m)) * δ⁻¹ ^ (2 * n + (k - i))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg_bd (Nat.cast_nonneg _)) hE_bd
            (norm_nonneg _) (by positivity)
      _ = (k.choose i : ℝ) * (1 + M i) * (Ce (k - i) * (1 + (4 : ℝ) ^ (2 * n + m))) *
            (δ⁻¹ ^ i * δ⁻¹ ^ (2 * n + (k - i))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow_comb (by positivity)

/-- **Off-support smoothness and locally polynomial growth on the complex upper half-space**:
if a global scalar distribution `U : 𝓓(⊤, ℂ) →L[ℂ] ℂ` vanishes on `Ω = complexUpperHalfSpace n hn`,
then `parametrixConvDistCLM n U` is represented on `Ω` by a `C^∞` function `g` whose values and
first holomorphic Wirtinger derivatives obey locally polynomial bounds in `(Im z_{n-1})⁻¹` on
every `closedBall 0 R ∩ Ω`. -/
theorem exists_smooth_polyGrowth_of_parametrixConvDist_vanish_on_halfSpace
    (n : ℕ) (hn : 1 ≤ n)
    (U : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ)
    (hU : ∀ φ : 𝓓(complexUpperHalfSpace n hn, ℂ), U (TestFunction.monoCLMℂ φ) = 0) :
    ∃ g : EuclideanSpace ℂ (Fin n) → ℂ,
      ContDiffOn ℝ ∞ g (complexUpperHalfSpace n hn) ∧
      (∀ φ : 𝓓(complexUpperHalfSpace n hn, ℂ),
        (parametrixConvDistCLM n U) (TestFunction.monoCLMℂ φ) = ∫ z, g z * φ z) ∧
      (∀ R : ℝ, 0 ≤ R → ∃ C ≥ 0, ∃ N : ℕ,
        ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R ∩
            (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))),
          ‖g z‖ ≤ C * (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹ ^ N) ∧
          ∀ j : Fin n,
            ‖TauCeti.wirtingerDeriv g z (EuclideanSpace.single j (1 : ℂ))‖ ≤
              C * (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹ ^ N)) := by
  let Ω := complexUpperHalfSpace n hn
  let T := toRealDist U
  let y : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ (z.ofLp ⟨n - 1, by omega⟩).im
  have hU_zero : ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ),
      tsupport (ψ : EuclideanSpace ℂ (Fin n) → ℂ) ⊆ (Ω : Set _) → U ψ = 0 := fun ψ hψ ↦ by
    let ψ_Ω : 𝓓(Ω, ℂ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩
    rw [show ψ = TestFunction.monoCLMℂ ψ_Ω from
      by ext w; exact (TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤) ψ_Ω w).symm, hU]
  have hT_zero : ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℝ),
      tsupport (ψ : EuclideanSpace ℂ (Fin n) → ℝ) ⊆ (Ω : Set _) → T ψ = 0 := fun ψ hψ ↦
    hU_zero (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ)
      ((tsupport_comp_subset Complex.ofReal_zero _).trans hψ)
  let trTop (z : EuclideanSpace ℂ (Fin n)) (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℝ)) :
      𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℝ) :=
    TauCeti.translateTestFunction (h := z) (fun _ _ ↦ trivial) ψ
  have htrTop_apply (z : EuclideanSpace ℂ (Fin n))
      (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℝ)) (w : EuclideanSpace ℂ (Fin n)) :
      trTop z ψ w = ψ (w - z) := TauCeti.translateTestFunction_apply _ _ _
  have htp_indep : ∀ (z : EuclideanSpace ℂ (Fin n)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂),
      δ₁ ≤ y z → δ₂ ≤ y z →
      T.translatePairing (excisedParametrix n δ₁ hδ₁) z =
        T.translatePairing (excisedParametrix n δ₂ hδ₂) z := fun z δ₁ δ₂ hδ₁ hδ₂ h1 h2 ↦ by
    let ψ₁ := trTop z (excisedParametrix n δ₁ hδ₁)
    let ψ₂ := trTop z (excisedParametrix n δ₂ hδ₂)
    rw [T.translatePairing_eq (φ := ψ₁) (htrTop_apply z _),
      T.translatePairing_eq (φ := ψ₂) (htrTop_apply z _)]
    refine sub_eq_zero.mp ?_
    rw [← map_sub]
    refine hT_zero (ψ₁ - ψ₂) ((closure_minimal (fun w hw ↦ ?_)
      (isClosed_closedBall (x := z) (ε := y z / 2))).trans fun w hw ↦ ?_)
    · rw [mem_closedBall, dist_eq_norm]; by_contra hgt
      have h0_1 := innerExcisionBump_eq_zero_of_ge hδ₁ (w := w - z) (by linarith [not_le.mp hgt])
      have h0_2 := innerExcisionBump_eq_zero_of_ge hδ₂ (w := w - z) (by linarith [not_le.mp hgt])
      refine hw ?_
      change ψ₁ w - ψ₂ w = 0
      rw [htrTop_apply, htrTop_apply, excisedParametrix_apply, excisedParametrix_apply,
        h0_1, h0_2, sub_self]
    · change 0 < y w
      have hnw : ‖z - w‖ ≤ y z / 2 := by
        simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
      linarith [imLast_sub_le_norm hn z w]
  let g : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦
    if hz : 0 < y z then
      T.translatePairing (excisedParametrix n (min (y z / 2) 1) (lt_min (half_pos hz) one_pos)) z
    else 0
  have hg_eq : ∀ (z : EuclideanSpace ℂ (Fin n)) (δ : ℝ) (hδ : 0 < δ), δ ≤ y z →
      g z = T.translatePairing (excisedParametrix n δ hδ) z := fun z δ hδ hδy ↦ by
    have hz : 0 < y z := hδ.trans_le hδy
    simp only [g, hz, ↓reduceDIte]
    exact htp_indep z _ δ _ hδ ((min_le_left _ _).trans (by linarith)) hδy
  have hg_ev (z₀ : EuclideanSpace ℂ (Fin n)) (hy0 : 0 < y z₀) :
      g =ᶠ[𝓝 z₀] T.translatePairing (excisedParametrix n (min (y z₀ / 2) 1)
        (lt_min (half_pos hy0) one_pos)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hy0))] with z hz
    have hdist : ‖z₀ - z‖ < y z₀ / 2 := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hz
    exact hg_eq z _ _ (by linarith [imLast_sub_le_norm hn z₀ z, min_le_left (y z₀ / 2) 1])
  have hg_smooth : ContDiffOn ℝ ∞ g (Ω : Set _) := fun z₀ hz₀ ↦
    ((((T.contDiffOn_translatePairing _).mono fun _ _ _ _ ↦ trivial).contDiffAt
      (isOpen_univ.mem_nhds (mem_univ z₀))).congr_of_eventuallyEq (hg_ev z₀ hz₀)).contDiffWithinAt
  have hg_repr : ∀ φ : 𝓓(Ω, ℂ),
      (parametrixConvDistCLM n U) (TestFunction.monoCLMℂ φ) = ∫ z, g z * φ z := fun φ ↦ by
    let Φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) := TestFunction.monoCLMℂ φ
    have hΦ_eq : ∀ w, Φ w = φ w := TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤) φ
    rcases (tsupport (φ : EuclideanSpace ℂ (Fin n) → ℂ)).eq_empty_or_nonempty with hemp | hne
    · have hφ0 : φ = 0 := by ext w; exact image_eq_zero_of_notMem_tsupport (by simp [hemp])
      simp [hφ0]
    · obtain ⟨z_min, hz_min, hmin⟩ := φ.hasCompactSupport.isCompact.exists_isMinOn hne
        (Complex.continuous_im.comp
          (EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).continuous).continuousOn
      have hm : 0 < y z_min := φ.tsupport_subset hz_min
      let δ : ℝ := min (y z_min / 2) 1
      have hδ : 0 < δ := lt_min (half_pos hm) one_pos
      let Eδ := excisedParametrix n δ hδ
      have hint_eq : (∫ z, g z * φ z) = ∫ z, T.translatePairing Eδ z * Φ z :=
        integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only; rw [hΦ_eq z]
          by_cases hz : z ∈ tsupport (φ : EuclideanSpace ℂ (Fin n) → ℂ)
          · have hmz : y z_min ≤ y z := hmin hz
            rw [hg_eq z δ hδ ((min_le_left _ _).trans (by linarith))]
          · simp [image_eq_zero_of_notMem_tsupport hz])
      rw [hint_eq, ← apply_even_conv_eq_integral_translatePairing U Eδ
        (excisedParametrix_neg n hδ) Φ, parametrixConvDistCLM_apply]
      refine sub_eq_zero.mp ?_
      rw [← map_sub]
      refine hU_zero _ ((closure_minimal (fun x hx ↦ ?_)
        ((isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) (δ / 2)).add
          φ.hasCompactSupport.isCompact).isClosed).trans ?_)
      · by_contra hnot; refine hx ?_
        rw [FunLike.coe_sub, Pi.sub_apply, parametrixConvTestCLM_apply,
          compactKernelConvTestCLM_apply]
        refine sub_eq_zero.mpr (integral_congr_ae (ae_of_all _ fun w ↦ ?_))
        dsimp only
        by_cases hw : ‖w‖ < δ / 2
        · have hxw : x - w ∉ tsupport (φ : EuclideanSpace ℂ (Fin n) → ℂ) := fun hmem ↦
            hnot ⟨w, mem_closedBall_zero_iff.mpr hw.le, x - w, hmem, add_sub_cancel w x⟩
          simp [hΦ_eq, image_eq_zero_of_notMem_tsupport hxw]
        · rw [excisedParametrix_apply, innerExcisionBump_eq_zero_of_ge hδ (not_lt.mp hw)]
          simp [hΦ_eq]
      · rintro _ ⟨u, hu, z, hz, rfl⟩
        change 0 < y (u + z)
        have h2 : ‖z - (u + z)‖ ≤ δ / 2 := by
          simpa [sub_add_cancel_left, norm_neg, mem_closedBall_zero_iff] using hu
        have hmz : y z_min ≤ y z := hmin hz
        linarith [imLast_sub_le_norm hn z (u + z), min_le_left (y z_min / 2) 1]
  refine ⟨g, hg_smooth, hg_repr, fun R hR ↦ ?_⟩
  let K : Compacts (EuclideanSpace ℂ (Fin n)) := ⟨closedBall 0 (R + 1), isCompact_closedBall 0 _⟩
  obtain ⟨N₀, C_U, hCU0, hCU⟩ := T.exists_norm_apply_le (K := K) (subset_univ _)
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDeriv_excisedParametrix_le n hn (N₀ + 1)
  let N : ℕ := 2 * n + (N₀ + 1)
  refine ⟨C_U * B * (2 : ℝ) ^ N, by positivity, N, fun z hz ↦ ?_⟩
  have hzr : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz.1
  have hyz : 0 < y z := hz.2
  let δ₀ : ℝ := min (y z / 2) 1
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hyz) one_pos
  have hδ₀1 : δ₀ ≤ 1 := min_le_right _ _
  have hδ₀_poly : δ₀⁻¹ ^ N ≤ (2 : ℝ) ^ N * (1 + (y z)⁻¹ ^ N) := by
    by_cases hcmp : y z / 2 ≤ 1
    · rw [show δ₀ = y z / 2 from min_eq_left hcmp, inv_div, div_eq_mul_inv, mul_pow]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rw [show δ₀ = 1 from min_eq_right (le_of_not_ge hcmp), inv_one, one_pow]
      have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
      nlinarith [pow_nonneg (inv_nonneg.mpr hyz.le) N]
  have hscale : C_U * (B * δ₀⁻¹ ^ N) ≤ C_U * B * (2 : ℝ) ^ N * (1 + (y z)⁻¹ ^ N) := by
    have := mul_le_mul_of_nonneg_left hδ₀_poly (mul_nonneg hCU0 hB0); linarith
  have hM0 : 0 ≤ B * δ₀⁻¹ ^ N := by positivity
  let E₀ := excisedParametrix n δ₀ hδ₀
  let ψ₀ := trTop z E₀
  have hψ₀_eq : ∀ u, ψ₀ u = E₀ (u - z) := fun u ↦ TauCeti.translateTestFunction_apply _ _ u
  have hψ₀_supp : tsupport (ψ₀ : EuclideanSpace ℂ (Fin n) → ℝ) ⊆ (K : Set _) := fun w hw ↦ by
    have hw' : w - z ∈ tsupport (E₀ : EuclideanSpace ℂ (Fin n) → ℝ) := by
      rwa [funext hψ₀_eq, TauCeti.tsupport_comp_sub_right] at hw
    have h1 := mem_closedBall_zero_iff.mp (tsupport_excisedParametrix_subset n hδ₀ hw')
    change w ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (R + 1); rw [mem_closedBall_zero_iff]
    linarith [show ‖w‖ ≤ ‖w - z‖ + ‖z‖ from by simpa [sub_add_cancel] using norm_add_le (w - z) z]
  have hgz_bd : ‖g z‖ ≤ C_U * (B * δ₀⁻¹ ^ N) := by
    rw [hg_eq z δ₀ hδ₀ ((min_le_left _ _).trans (by linarith)),
      T.translatePairing_eq (φ := ψ₀) hψ₀_eq]
    refine hCU ψ₀ hψ₀_supp (B * δ₀⁻¹ ^ N) hM0 fun i hi x ↦ ?_
    rw [funext hψ₀_eq, iteratedFDeriv_comp_sub]
    exact hB δ₀ hδ₀ hδ₀1 i (hi.trans (Nat.le_succ _)) (x - z)
  have hfderiv_bd : ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ ≤ 1 →
      ‖fderiv ℝ g z v‖ ≤ C_U * (B * δ₀⁻¹ ^ N) := fun v hv ↦ by
    have hfd_tp := T.fderiv_translatePairing_apply E₀ (x := z) (fun _ _ ↦ trivial) v
    have hdv_tp := (∂_{v} T).translatePairing_eq (φ := ψ₀) hψ₀_eq
    rw [(hg_ev z hyz).fderiv_eq, hfd_tp, hdv_tp, Distribution.lineDerivOp_apply_apply, map_neg,
      norm_neg]
    refine hCU (∂_{v} ψ₀) ((TestFunction.tsupport_lineDerivOp_subset ψ₀ v).trans hψ₀_supp)
      (B * δ₀⁻¹ ^ N) hM0 fun i hi x ↦ ?_
    have hfun : ((∂_{v} ψ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℝ)) :
        EuclideanSpace ℂ (Fin n) → ℝ) =
        fun u ↦ fderiv ℝ (E₀ : EuclideanSpace ℂ (Fin n) → ℝ) (u - z) v :=
      funext fun u ↦ by
        rw [TestFunction.lineDerivOp_apply_eq_fderiv, funext hψ₀_eq, fderiv_comp_sub]
    rw [hfun,
      iteratedFDeriv_comp_sub (f := fun u ↦ fderiv ℝ (E₀ : EuclideanSpace ℂ (Fin n) → ℝ) u v)]
    exact ((E₀.contDiff.norm_iteratedFDeriv_fderiv_apply_le (by simp) v (x - z)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv)).trans
        (hB δ₀ hδ₀ hδ₀1 (i + 1) (Nat.add_le_add_right hi 1) (x - z))
  refine ⟨hgz_bd.trans hscale, fun j ↦ (le_trans ?_ hscale)⟩
  let ej : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j (1 : ℂ)
  have hej1 : ‖ej‖ ≤ 1 := by simp [ej]
  have hterm2 : ‖I • fderiv ℝ g z (I • ej)‖ ≤ C_U * (B * δ₀⁻¹ ^ N) := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hfderiv_bd (I • ej) (by rw [norm_smul, Complex.norm_I, one_mul]; exact hej1)
  rw [TauCeti.wirtingerDeriv_apply, norm_smul, norm_inv, Complex.norm_ofNat]
  have h1 := (norm_sub_le (fderiv ℝ g z ej) (I • fderiv ℝ g z (I • ej))).trans
    (add_le_add (hfderiv_bd ej hej1) hterm2)
  linarith

end OffSupportGrowth

end Complex
