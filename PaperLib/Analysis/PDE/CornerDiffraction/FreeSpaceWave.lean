/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CornerDiffraction.FreeSpace
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Free-Space Planar Retarded Wave Fundamental Solution via Hadamard Descent

Proof (under standard Lean axioms) that the planar retarded wave kernel `euclWave2PointSourceFun O`
solves the distributional wave equation `□ G₀(·; O) = δ_{(O, 0)}` on `Spacetime2` and satisfies the
variational retarded homogeneous Neumann wave Green's function conditions on `ℝ²`.

The distributional wave identity is proved by combining the three-dimensional Newtonian-kernel
Green's identity with a regularized retarded cone pullback `y ↦ Ψ(y, √(‖y‖² + ε))` and spherical
integration by parts along rays (Kirchhoff's retarded identity in `ℝ³`), followed by direct
Hadamard descent `y₃ = √(t² - ‖x - O‖²)` onto `Spacetime2`. Testing against spatial-temporal
tensor products then identifies `Δ G_{0, η} = G_{0, η''}` pointwise on `ℝ²` and yields the
`W^{1,2}(ℝ²)` homogeneous Neumann pairing.

## Main declarations

* `PDE.CornerDiffraction.waveOp2Dist_neumannWaveDist_euclWave2PointSourceFun`: distributional wave
  identity `waveOp2Dist (neumannWaveDist ⊤ (euclWave2PointSourceFun O)) = diracSpacetime2 ⊤ O`.
* `PDE.CornerDiffraction.laplacian_temporalSmear_euclWave2PointSourceFun`: pointwise Poisson
  identity `Δ (temporalSmear η (euclWave2PointSourceFun O)) x =
  temporalSmear (∂_{1} (∂_{1} η)) (euclWave2PointSourceFun O) x` for positive-time test functions.
* `PDE.CornerDiffraction.isRetardedNeumannWaveGreen_euclWave2PointSourceFun`:
  `euclWave2PointSourceFun O` is a retarded homogeneous Neumann wave Green's function on
  `⊤ : Opens (EuclideanSpace ℝ (Fin 2))`.
-/

@[expose] public section

noncomputable section

open Distribution Filter Function InnerProductSpace Laplacian LineDeriv MeasureTheory Metric Set
  TauCeti TopologicalSpace Topology WithLp
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace

namespace PDE.CornerDiffraction

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Regularized cone calculus and three-dimensional Kirchhoff retarded identity -/

section KirchhoffThree

private def regCone (ε : ℝ) (y : E3) : ℝ :=
  Real.sqrt (‖y‖ ^ 2 + ε)

private lemma regCone_pos {ε : ℝ} (hε : 0 < ε) (y : E3) : 0 < regCone ε y :=
  Real.sqrt_pos.mpr (by positivity)

private lemma norm_le_regCone {ε : ℝ} (hε : 0 ≤ ε) (y : E3) : ‖y‖ ≤ regCone ε y := by
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg y)]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma contDiff_regCone {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (regCone ε) :=
  ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun y ↦ (by positivity : 0 < ‖y‖ ^ 2 + ε).ne'

private lemma hasFDerivAt_regCone {ε : ℝ} (hε : 0 < ε) (y : E3) :
    HasFDerivAt (regCone ε) ((regCone ε y)⁻¹ • innerSL ℝ y) y := by
  have hpos : 0 < ‖y‖ ^ 2 + ε := by positivity
  refine (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const ε).sqrt hpos.ne').congr_fderiv ?_
  ext v
  simp only [regCone, smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hne : Real.sqrt (‖y‖ ^ 2 + ε) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]

private lemma deriv_sqrt_pos {u : ℝ} (hu : 0 < u) :
    deriv Real.sqrt u = (2 * Real.sqrt u)⁻¹ := by
  simpa [one_div] using (Real.hasDerivAt_sqrt hu.ne').deriv

private lemma deriv_deriv_sqrt_pos {u : ℝ} (hu : 0 < u) :
    deriv (deriv Real.sqrt) u = -(4 * Real.sqrt u ^ 3)⁻¹ := by
  have hev : deriv Real.sqrt =ᶠ[𝓝 u] fun s ↦ (2 : ℝ)⁻¹ * s ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [lt_mem_nhds hu] with s hs
    rw [deriv_sqrt_pos hs, Real.sqrt_eq_rpow, Real.rpow_neg hs.le, mul_inv]
  rw [hev.deriv_eq, ((Real.hasDerivAt_rpow_const (x := u) (p := -(1 / 2 : ℝ))
    (Or.inl hu.ne')).const_mul (2 : ℝ)⁻¹).deriv]
  have hpow : u ^ (-(1 / 2 : ℝ) - 1) = (Real.sqrt u ^ 3)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_neg hu.le]
    congr 1; norm_num
  rw [hpow]; ring

private lemma laplacian_regCone {ε : ℝ} (hε : 0 < ε) (y : E3) :
    Δ (regCone ε) y = (2 * ‖y‖ ^ 2 + 3 * ε) / (regCone ε y) ^ 3 := by
  let q : E3 → ℝ := fun z ↦ ‖z‖ ^ 2 + ε
  have hqy : 0 < q y := by dsimp [q]; positivity
  have hq_cd : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).add contDiff_const
  have hgrad_q : ∇ q y = (2 : ℝ) • y := by
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    convert (hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const ε using 1
    ext v; simp [innerSL_apply_apply]
  have hlap_q : Δ q y = 6 := by
    have hfq : fderiv ℝ q = fderiv ℝ (fun z : E3 ↦ ‖z‖ ^ 2) := by
      ext z v
      rw [((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const ε).fderiv,
        (hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv]
    rw [laplacian_eq_traceL, hfq, ← laplacian_eq_traceL, laplacian_norm_sq,
      finrank_euclideanSpace_fin]; norm_num
  have hsqrt_cd : ContDiffAt ℝ 2 Real.sqrt (q y) := contDiffAt_id.sqrt hqy.ne'
  rw [show regCone ε = Real.sqrt ∘ q from rfl, ContDiffAt.laplacian_comp hsqrt_cd hq_cd.contDiffAt,
    deriv_sqrt_pos hqy, deriv_deriv_sqrt_pos hqy, hgrad_q, hlap_q, norm_smul, Real.norm_eq_abs]
  have hr_pos : 0 < regCone ε y := regCone_pos hε y
  have hr_sq : (regCone ε y) ^ 2 = ‖y‖ ^ 2 + ε := Real.sq_sqrt hqy.le
  dsimp only [Function.comp_apply]
  change -(4 * (regCone ε y) ^ 3)⁻¹ * (|2| * ‖y‖) ^ 2 + (2 * regCone ε y)⁻¹ * 6 =
    (2 * ‖y‖ ^ 2 + 3 * ε) / (regCone ε y) ^ 3
  rw [abs_of_pos two_pos]; field_simp [hr_pos.ne']; linear_combination 24 * hr_sq

private lemma laplacian_slice_fst {Ψ : E3 × ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ) (y : E3) (t : ℝ) :
    Δ (fun z : E3 ↦ Ψ (z, t)) y =
      ∑ i : Fin 3, fderiv ℝ (fderiv ℝ Ψ) (y, t) (EuclideanSpace.basisFun (Fin 3) ℝ i, 0)
        (EuclideanSpace.basisFun (Fin 3) ℝ i, 0) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let φ : E3 → E3 × ℝ := fun z ↦ (z, t)
  have hφ_fd : fderiv ℝ φ = fun _ ↦ ContinuousLinearMap.inl ℝ E3 ℝ :=
    funext fun z ↦ (hasFDerivAt_prodMk_left z t).fderiv
  have hφ_fd2 : fderiv ℝ (fderiv ℝ φ) y = 0 := by rw [hφ_fd]; exact (hasFDerivAt_const _ y).fderiv
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  have hc := fderiv_fderiv_comp_apply (f := Ψ) (φ := φ) (b := y) hΨ.contDiffAt
    (contDiffAt_id.prodMk contDiffAt_const) (b i) (b i)
  rw [Function.comp_def, hφ_fd2, hφ_fd] at hc
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.inl_apply,
    zero_apply, map_zero, add_zero] using hc

private lemma norm_laplacian_slice_fst_le {Ψ : E3 × ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ) (y : E3)
    (t : ℝ) :
    ‖Δ (fun z : E3 ↦ Ψ (z, t)) y‖ ≤ 3 * ‖fderiv ℝ (fderiv ℝ Ψ) (y, t)‖ := by
  set b3 := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_slice_fst hΨ y t]
  refine (norm_sum_le _ _).trans ?_
  have hcard : ∀ i : Fin 3,
      ‖fderiv ℝ (fderiv ℝ Ψ) (y, t) (b3 i, 0) (b3 i, 0)‖ ≤ ‖fderiv ℝ (fderiv ℝ Ψ) (y, t)‖ :=
    fun i ↦ by
      have hn1 : ‖(b3 i, (0 : ℝ))‖ = 1 := by simp [b3.norm_eq_one i]
      have hle := (fderiv ℝ (fderiv ℝ Ψ) (y, t)).le_opNorm₂ (b3 i, 0) (b3 i, 0)
      rwa [hn1, mul_one, mul_one] at hle
  calc ∑ i : Fin 3, ‖fderiv ℝ (fderiv ℝ Ψ) (y, t) (b3 i, 0) (b3 i, 0)‖
      ≤ ∑ _ : Fin 3, ‖fderiv ℝ (fderiv ℝ Ψ) (y, t)‖ := Finset.sum_le_sum fun i _ ↦ hcard i
    _ = 3 * ‖fderiv ℝ (fderiv ℝ Ψ) (y, t)‖ := by simp

private lemma laplacian_comp_regCone {Ψ : E3 × ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ) {ε : ℝ}
    (hε : 0 < ε) (y : E3) :
    Δ (fun z : E3 ↦ Ψ (z, regCone ε z)) y =
      Δ (fun z : E3 ↦ Ψ (z, regCone ε y)) y +
        (‖y‖ ^ 2 / (regCone ε y) ^ 2) *
          fderiv ℝ (fderiv ℝ Ψ) (y, regCone ε y) (0, 1) (0, 1) +
        2 * (regCone ε y)⁻¹ *
          fderiv ℝ (fderiv ℝ Ψ) (y, regCone ε y) (y, 0) (0, 1) +
        ((2 * ‖y‖ ^ 2 + 3 * ε) / (regCone ε y) ^ 3) *
          fderiv ℝ Ψ (y, regCone ε y) (0, 1) := by
  set r := regCone ε y
  let γ : E3 → E3 × ℝ := fun z ↦ (z, regCone ε z)
  have hrc_cd : ContDiff ℝ 2 (regCone ε) := (contDiff_regCone hε).of_le (by simp)
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_id.prodMk hrc_cd
  let inlL := ContinuousLinearMap.inl ℝ E3 ℝ
  let inrComp : (E3 →L[ℝ] ℝ) →L[ℝ] (E3 →L[ℝ] E3 × ℝ) :=
    ContinuousLinearMap.compL ℝ E3 ℝ (E3 × ℝ) (ContinuousLinearMap.inr ℝ E3 ℝ)
  have hγ_fd : fderiv ℝ γ = fun z ↦ inlL + inrComp (fderiv ℝ (regCone ε) z) := by
    ext z v <;>
    · have hd : HasFDerivAt γ
          ((ContinuousLinearMap.id ℝ E3).prod ((regCone ε z)⁻¹ • innerSL ℝ z)) z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_regCone hε z)
      simp [hd.fderiv, (hasFDerivAt_regCone hε z).fderiv, inlL, inrComp, innerSL_apply_apply]
  have hγ_fd2 : ∀ v : E3,
      fderiv ℝ (fderiv ℝ γ) y v v = (0, fderiv ℝ (fderiv ℝ (regCone ε)) y v v) := fun v ↦ by
    have hd_rc : DifferentiableAt ℝ (fderiv ℝ (regCone ε)) y :=
      (hrc_cd.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt
    have hd2 : HasFDerivAt (fun z ↦ inrComp (fderiv ℝ (regCone ε) z))
        (inrComp.comp (fderiv ℝ (fderiv ℝ (regCone ε)) y)) y :=
      inrComp.hasFDerivAt.comp y hd_rc.hasFDerivAt
    rw [hγ_fd, fderiv_const_add, hd2.fderiv]; simp [inrComp]
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  set H := fderiv ℝ (fderiv ℝ Ψ) (y, r)
  set L := fderiv ℝ Ψ (y, r)
  have hsymm : ∀ u w : E3 × ℝ, H u w = H w u :=
    fun u w ↦ (hΨ.contDiffAt.isSymmSndFDerivAt (by simp)).eq u w
  have hterm : ∀ i : Fin 3, iteratedFDeriv ℝ 2 (Ψ ∘ γ) y ![b i, b i] =
      H (b i, 0) (b i, 0) + 2 * r⁻¹ * ⟪y, b i⟫ * H (b i, 0) (0, 1) +
        (r⁻¹ ^ 2 * ⟪y, b i⟫ ^ 2) * H (0, 1) (0, 1) +
        fderiv ℝ (fderiv ℝ (regCone ε)) y (b i) (b i) * L (0, 1) := fun i ↦ by
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [fderiv_fderiv_comp_apply hΨ.contDiffAt hγ_cd.contDiffAt (b i) (b i), hγ_fd2 (b i)]
    have hγ1 : fderiv ℝ γ y (b i) = (b i, 0) + (r⁻¹ * ⟪y, b i⟫) • ((0 : E3), (1 : ℝ)) := by
      have h1 := congrArg (fun T : E3 →L[ℝ] E3 × ℝ ↦ T (b i)) (congrFun hγ_fd y)
      rw [(hasFDerivAt_regCone hε y).fderiv] at h1
      simpa [inlL, inrComp, r, innerSL_apply_apply] using h1
    have hL0 : L (0, fderiv ℝ (fderiv ℝ (regCone ε)) y (b i) (b i)) =
        fderiv ℝ (fderiv ℝ (regCone ε)) y (b i) (b i) * L (0, 1) := by
      simpa using L.map_smul (fderiv ℝ (fderiv ℝ (regCone ε)) y (b i) (b i)) ((0 : E3), (1 : ℝ))
    change H (fderiv ℝ γ y (b i)) (fderiv ℝ γ y (b i)) +
      L (0, fderiv ℝ (fderiv ℝ (regCone ε)) y (b i) (b i)) = _
    rw [hγ1, hL0]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hsymm ((0 : E3), (1 : ℝ)) (b i, 0)]
    ring
  have hsum_cross : ∑ i : Fin 3, 2 * r⁻¹ * ⟪y, b i⟫ * H (b i, 0) (0, 1) =
      2 * r⁻¹ * H (y, 0) (0, 1) := by
    let M : E3 →L[ℝ] ℝ := ((ContinuousLinearMap.apply ℝ ℝ ((0 : E3), (1 : ℝ))).comp H).comp
      (ContinuousLinearMap.inl ℝ E3 ℝ)
    have hlin : H (y, 0) (0, 1) = ∑ i : Fin 3, ⟪y, b i⟫ * H (b i, 0) (0, 1) := by
      change M y = _; conv_lhs => rw [← b.sum_repr' y]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [M, real_inner_comm]
    rw [hlin, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_sq : ∑ i : Fin 3, (r⁻¹ ^ 2 * ⟪y, b i⟫ ^ 2) * H (0, 1) (0, 1) =
      (‖y‖ ^ 2 / r ^ 2) * H (0, 1) (0, 1) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, b.sum_sq_inner_left y]; ring
  have hsum_rc : ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (regCone ε)) y (b i) (b i) * L (0, 1) =
      ((2 * ‖y‖ ^ 2 + 3 * ε) / r ^ 3) * L (0, 1) := by
    have hlap_b : ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (regCone ε)) y (b i) (b i) = Δ (regCone ε) y := by
      rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) y]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [iteratedFDeriv_two_apply]
    rw [← Finset.sum_mul, hlap_b, laplacian_regCone hε y]
  change Δ (Ψ ∘ γ) y = _
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (Ψ ∘ γ) b) y]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [laplacian_slice_fst hΨ y r, hsum_cross, hsum_sq, hsum_rc]; ring

private def kirchhoffDomBound (R C₁ C₂ : ℝ) (y : E3) : ℝ :=
  (ball (0 : E3) (R + 1)).indicator (fun z ↦ C₁ * ‖z‖⁻¹ + C₂ * (‖z‖ ^ 2)⁻¹) y

private lemma integrable_kirchhoffDomBound (R C₁ C₂ : ℝ) :
    Integrable (kirchhoffDomBound R C₁ C₂) volume := by
  unfold kirchhoffDomBound
  rw [integrable_indicator_iff measurableSet_ball]
  have hrad : IntegrableOn (fun y : E3 ↦ C₁ * ‖y - 0‖⁻¹ + C₂ * (‖y - 0‖ ^ 2)⁻¹)
      (ball 0 (R + 1)) volume := by
    refine (integrableOn_fun_norm_sub_addHaar (μ := (volume : Measure E3))
      (f := fun s : ℝ ↦ C₁ * s⁻¹ + C₂ * (s ^ 2)⁻¹) (c := 0) (r := R + 1)).mpr ?_
    rw [finrank_euclideanSpace_fin]
    have hcongr : EqOn (fun s : ℝ ↦ s ^ (3 - 1) • (C₁ * s⁻¹ + C₂ * (s ^ 2)⁻¹))
        (fun s ↦ C₁ * s + C₂) (Ioo 0 (R + 1)) := fun s hs ↦ by
      simp only [Nat.reduceSub, smul_eq_mul]; field_simp [hs.1.ne']
    exact ((continuous_const.mul continuous_id).add
      continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      |>.congr_fun (fun s hs ↦ (hcongr hs).symm) measurableSet_Ioo
  simpa only [sub_zero] using hrad

private def kirchhoffConeLim (Ψ : E3 × ℝ → ℝ) (y : E3) : ℝ :=
  (Δ (fun z : E3 ↦ Ψ (z, ‖y‖)) y +
    fderiv ℝ (fderiv ℝ Ψ) (y, ‖y‖) (0, 1) (0, 1) +
    2 * ‖y‖⁻¹ * fderiv ℝ (fderiv ℝ Ψ) (y, ‖y‖) (y, 0) (0, 1) +
    2 * ‖y‖⁻¹ * fderiv ℝ Ψ (y, ‖y‖) (0, 1)) * (4 * Real.pi * ‖y‖)⁻¹

private lemma deriv_zero_of_norm_gt {Ψ : E3 × ℝ → ℝ} {R : ℝ}
    (hsupp : ∀ y : E3, ∀ t : ℝ, Ψ (y, t) ≠ 0 → ‖y‖ ≤ R) {y : E3} (hy : R < ‖y‖) (t : ℝ) :
    fderiv ℝ Ψ (y, t) = 0 ∧ fderiv ℝ (fderiv ℝ Ψ) (y, t) = 0 ∧
      Δ (fun z : E3 ↦ Ψ (z, t)) y = 0 := by
  have hev : Ψ =ᶠ[𝓝 (y, t)] 0 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hy]
      with p hp
    by_contra hne; linarith [hsupp p.1 p.2 hne, show R < ‖p.1‖ from hp]
  have hev_z : (fun z : E3 ↦ Ψ (z, t)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    by_contra hne; linarith [hsupp z t hne, show R < ‖z‖ from hz]
  exact ⟨by rw [hev.fderiv_eq]; simp, by rw [hev.fderiv.fderiv_eq]; simp,
    by rw [(laplacian_congr_nhds hev_z).eq_of_nhds]; simp [laplacian_eq_traceL]⟩

private lemma norm_sndFDeriv_01_le (H : E3 × ℝ →L[ℝ] E3 × ℝ →L[ℝ] ℝ) (u : E3 × ℝ) :
    ‖H u (0, 1)‖ ≤ ‖H‖ * ‖u‖ := by
  have hle := H.le_opNorm₂ u ((0 : E3), (1 : ℝ))
  have hn1 : ‖((0 : E3), (1 : ℝ))‖ = 1 := by simp
  rwa [hn1, mul_one] at hle

private lemma norm_reg_integrand_le_domBound {Ψ : E3 × ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    {R M₁ M₂ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsupp : ∀ y : E3, ∀ t : ℝ, Ψ (y, t) ≠ 0 → ‖y‖ ≤ R)
    (hM₁ : ∀ p ∈ closedBall (0 : E3) R ×ˢ Icc 0 (Real.sqrt (R ^ 2 + 1)), ‖fderiv ℝ Ψ p‖ ≤ M₁)
    (hM₂ : ∀ p ∈ closedBall (0 : E3) R ×ˢ Icc 0 (Real.sqrt (R ^ 2 + 1)),
      ‖fderiv ℝ (fderiv ℝ Ψ) p‖ ≤ M₂) {y : E3} (hy0 : y ≠ 0) :
    ‖Δ (fun z : E3 ↦ Ψ (z, regCone ε z)) y * newtonianKernel 3 y‖ ≤
      kirchhoffDomBound R (max 0 (6 * M₂) * (4 * Real.pi)⁻¹)
        (max 0 (3 * M₁) * (4 * Real.pi)⁻¹) y := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  rw [newtonianKernel_three, laplacian_comp_regCone hΨ hε0 y]
  by_cases hyR : R < ‖y‖
  · obtain ⟨hd1, hd2, hdl⟩ := deriv_zero_of_norm_gt hsupp hyR (regCone ε y)
    rw [hd1, hd2, hdl]; simp only [zero_apply, mul_zero, add_zero, zero_mul, norm_zero,
      kirchhoffDomBound]
    by_cases hball : y ∈ ball (0 : E3) (R + 1)
    · rw [indicator_of_mem hball]; positivity
    · rw [indicator_of_notMem hball]
  · push Not at hyR
    rw [kirchhoffDomBound, indicator_of_mem (by rw [mem_ball_zero_iff]; linarith)]
    set r := regCone ε y
    have hr_pos : 0 < r := regCone_pos hε0 y
    have hy_le_r : ‖y‖ ≤ r := norm_le_regCone hε0.le y
    have hr_mem : (y, r) ∈ closedBall (0 : E3) R ×ˢ Icc 0 (Real.sqrt (R ^ 2 + 1)) :=
      ⟨mem_closedBall_zero_iff.mpr hyR, hr_pos.le, Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y])⟩
    have hb1 : ‖fderiv ℝ Ψ (y, r)‖ ≤ M₁ := hM₁ (y, r) hr_mem
    have hb2 : ‖fderiv ℝ (fderiv ℝ Ψ) (y, r)‖ ≤ M₂ := hM₂ (y, r) hr_mem
    have h_lap : ‖Δ (fun z : E3 ↦ Ψ (z, r)) y‖ ≤ 3 * M₂ :=
      (norm_laplacian_slice_fst_le hΨ y r).trans (by linarith)
    have h_t2 : ‖(‖y‖ ^ 2 / r ^ 2) * fderiv ℝ (fderiv ℝ Ψ) (y, r) (0, 1) (0, 1)‖ ≤ M₂ := by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      have hq_le : ‖y‖ ^ 2 / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr_pos)).mpr (by nlinarith)
      have hle := norm_sndFDeriv_01_le (fderiv ℝ (fderiv ℝ Ψ) (y, r)) ((0 : E3), 1)
      have hn1 : ‖((0 : E3), (1 : ℝ))‖ = 1 := by simp
      rw [hn1, mul_one] at hle
      nlinarith [hle.trans hb2, norm_nonneg (fderiv ℝ (fderiv ℝ Ψ) (y, r) (0, 1) (0, 1))]
    have h_mix : ‖2 * r⁻¹ * fderiv ℝ (fderiv ℝ Ψ) (y, r) (y, 0) (0, 1)‖ ≤ 2 * M₂ := by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      have hle := norm_sndFDeriv_01_le (fderiv ℝ (fderiv ℝ Ψ) (y, r)) (y, 0)
      have hny : ‖(y, (0 : ℝ))‖ = ‖y‖ := by simp
      rw [hny] at hle
      have hy01 := hle.trans (mul_le_mul_of_nonneg_right hb2 (norm_nonneg y))
      nlinarith [(inv_mul_le_one₀ hr_pos).mpr hy_le_r,
        norm_nonneg (fderiv ℝ (fderiv ℝ Ψ) (y, r) (y, 0) (0, 1))]
    have h_t1 : ‖((2 * ‖y‖ ^ 2 + 3 * ε) / r ^ 3) * fderiv ℝ Ψ (y, r) (0, 1)‖ ≤
        3 * M₁ * ‖y‖⁻¹ := by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      have hr_sq : r ^ 2 = ‖y‖ ^ 2 + ε := Real.sq_sqrt (by positivity)
      have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans hb1
      have hfrac : (2 * ‖y‖ ^ 2 + 3 * ε) / r ^ 3 ≤ 3 * ‖y‖⁻¹ :=
        calc (2 * ‖y‖ ^ 2 + 3 * ε) / r ^ 3 ≤ (3 * r ^ 2) / r ^ 3 := by gcongr; nlinarith
          _ = 3 * r⁻¹ := by field_simp [hr_pos.ne']
          _ ≤ 3 * ‖y‖⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hy_pos hy_le_r) (by norm_num)
      have hle := (fderiv ℝ Ψ (y, r)).le_opNorm ((0 : E3), (1 : ℝ))
      rw [show ‖((0 : E3), (1 : ℝ))‖ = 1 by simp, mul_one] at hle
      calc ((2 * ‖y‖ ^ 2 + 3 * ε) / r ^ 3) * ‖fderiv ℝ Ψ (y, r) (0, 1)‖
          ≤ (3 * ‖y‖⁻¹) * M₁ := mul_le_mul hfrac (hle.trans hb1) (norm_nonneg _) (by positivity)
        _ = 3 * M₁ * ‖y‖⁻¹ := by ring
    have hker_nn : 0 ≤ (4 * Real.pi * ‖y‖)⁻¹ := by positivity
    rw [norm_mul, Real.norm_of_nonneg hker_nn]
    have hsum_le : ‖Δ (fun z : E3 ↦ Ψ (z, r)) y +
        (‖y‖ ^ 2 / r ^ 2) * fderiv ℝ (fderiv ℝ Ψ) (y, r) (0, 1) (0, 1) +
        2 * r⁻¹ * fderiv ℝ (fderiv ℝ Ψ) (y, r) (y, 0) (0, 1) +
        ((2 * ‖y‖ ^ 2 + 3 * ε) / r ^ 3) * fderiv ℝ Ψ (y, r) (0, 1)‖ ≤
        6 * M₂ + 3 * M₁ * ‖y‖⁻¹ := by
      linarith [norm_add_le (Δ (fun z : E3 ↦ Ψ (z, r)) y +
          (‖y‖ ^ 2 / r ^ 2) * fderiv ℝ (fderiv ℝ Ψ) (y, r) (0, 1) (0, 1) +
          2 * r⁻¹ * fderiv ℝ (fderiv ℝ Ψ) (y, r) (y, 0) (0, 1))
          (((2 * ‖y‖ ^ 2 + 3 * ε) / r ^ 3) * fderiv ℝ Ψ (y, r) (0, 1)),
        norm_add_le (Δ (fun z : E3 ↦ Ψ (z, r)) y +
          (‖y‖ ^ 2 / r ^ 2) * fderiv ℝ (fderiv ℝ Ψ) (y, r) (0, 1) (0, 1))
          (2 * r⁻¹ * fderiv ℝ (fderiv ℝ Ψ) (y, r) (y, 0) (0, 1)),
        norm_add_le (Δ (fun z : E3 ↦ Ψ (z, r)) y)
          ((‖y‖ ^ 2 / r ^ 2) * fderiv ℝ (fderiv ℝ Ψ) (y, r) (0, 1) (0, 1))]
    calc _ * (4 * Real.pi * ‖y‖)⁻¹
        ≤ (max 0 (6 * M₂) + max 0 (3 * M₁) * ‖y‖⁻¹) * (4 * Real.pi * ‖y‖)⁻¹ :=
          mul_le_mul_of_nonneg_right (hsum_le.trans (add_le_add (le_max_right _ _)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))) hker_nn
      _ = max 0 (6 * M₂) * (4 * Real.pi)⁻¹ * ‖y‖⁻¹ +
            max 0 (3 * M₁) * (4 * Real.pi)⁻¹ * (‖y‖ ^ 2)⁻¹ := by
          field_simp [Real.pi_ne_zero, hy_pos.ne']

private lemma continuous_sndFDeriv_apply {Ψ : E3 × ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    {X : Type*} [TopologicalSpace X] {c : X → E3 × ℝ} (hc : Continuous c)
    {u : X → E3 × ℝ} (hu : Continuous u) (v : E3 × ℝ) :
    Continuous (fun x : X ↦ fderiv ℝ (fderiv ℝ Ψ) (c x) (u x) v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
    ((((hΨ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).comp hc).clm_apply hu)

private lemma continuous_laplacian_slice_apply {Ψ : E3 × ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    {X : Type*} [TopologicalSpace X] {y : X → E3} (hy : Continuous y)
    {t : X → ℝ} (ht : Continuous t) :
    Continuous (fun x : X ↦ Δ (fun z : E3 ↦ Ψ (z, t x)) (y x)) := by
  simp_rw [laplacian_slice_fst hΨ, Fin.sum_univ_three]
  have hd : ∀ i : Fin 3, Continuous (fun x : X ↦
      fderiv ℝ (fderiv ℝ Ψ) (y x, t x) (EuclideanSpace.basisFun (Fin 3) ℝ i, 0)
        (EuclideanSpace.basisFun (Fin 3) ℝ i, 0)) := fun i ↦
    continuous_sndFDeriv_apply hΨ (hy.prodMk ht) continuous_const _
  exact ((hd 0).add (hd 1)).add (hd 2)

private lemma kirchhoffConeLim_integrable_and_integral {Ψ : E3 × ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    {R : ℝ} (hsupp : ∀ y : E3, ∀ t : ℝ, Ψ (y, t) ≠ 0 → ‖y‖ ≤ R) :
    Integrable (kirchhoffConeLim Ψ) volume ∧ ∫ y : E3, kirchhoffConeLim Ψ y = -Ψ (0, 0) := by
  let Kbox : Set (E3 × ℝ) := closedBall (0 : E3) R ×ˢ Icc 0 (Real.sqrt (R ^ 2 + 1))
  have hKbox : IsCompact Kbox := (isCompact_closedBall 0 R).prod isCompact_Icc
  have hD1_cont : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv (by norm_num)
  have hD2_cont : Continuous (fderiv ℝ (fderiv ℝ Ψ)) :=
    (hΨ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  obtain ⟨M₁, hM₁⟩ := hKbox.exists_bound_of_continuousOn hD1_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := hKbox.exists_bound_of_continuousOn hD2_cont.continuousOn
  set C₁ := max 0 (6 * M₂) * (4 * Real.pi)⁻¹
  set C₂ := max 0 (3 * M₁) * (4 * Real.pi)⁻¹
  have hbound_int : Integrable (kirchhoffDomBound R C₁ C₂) volume :=
    integrable_kirchhoffDomBound R C₁ C₂
  let εSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have hε_pos : ∀ n, 0 < εSeq n := fun n ↦ by dsimp [εSeq]; positivity
  have hε_lt_one : ∀ n, εSeq n < 1 :=
    fun n ↦ inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tendsto : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F : ℕ → E3 → ℝ := fun n y ↦
    Δ (fun z : E3 ↦ Ψ (z, regCone (εSeq n) z)) y * newtonianKernel 3 y
  have hF_int_eq : ∀ n, ∫ y : E3, F n y = -Ψ (0, Real.sqrt (εSeq n)) := fun n ↦ by
    let fn : E3 → ℝ := fun z ↦ Ψ (z, regCone (εSeq n) z)
    have hfn_cd : ContDiff ℝ 2 fn :=
      hΨ.comp (contDiff_id.prodMk ((contDiff_regCone (hε_pos n)).of_le (by simp)))
    have hfn_cs : HasCompactSupport fn :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun z hz ↦
        mem_closedBall_zero_iff.mpr (hsupp z _ (Function.mem_support.mp hz))
    simpa [F, fn, regCone] using
      integral_laplacian_mul_newtonianKernel (by decide : 3 ≠ 2) (by decide : 3 ≠ 0) hfn_cd hfn_cs
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n ↦ by
    have hΔ_cont : Continuous (fun y : E3 ↦ Δ (fun z : E3 ↦ Ψ (z, regCone (εSeq n) z)) y) :=
      (hΨ.comp (contDiff_id.prodMk
        ((contDiff_regCone (hε_pos n)).of_le (by simp)))).continuous_laplacian
    have hN_meas : Measurable (newtonianKernel 3) := by
      rw [funext newtonianKernel_three]; exact (continuous_const.mul continuous_norm).measurable.inv
    exact (hΔ_cont.measurable.mul hN_meas).aestronglyMeasurable
  have hae_ne_zero : ∀ᵐ y : E3 ∂volume, y ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : E3))
  have hF_bound : ∀ n, ∀ᵐ y : E3 ∂volume, ‖F n y‖ ≤ kirchhoffDomBound R C₁ C₂ y := fun n ↦
    hae_ne_zero.mono fun y hy0 ↦
      norm_reg_integrand_le_domBound hΨ (hε_pos n) (hε_lt_one n) hsupp hM₁ hM₂ hy0
  have hF_lim : ∀ᵐ y : E3 ∂volume, Tendsto (fun n ↦ F n y) atTop (𝓝 (kirchhoffConeLim Ψ y)) := by
    filter_upwards [hae_ne_zero] with y hy0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hr_lim : Tendsto (fun n ↦ regCone (εSeq n) y) atTop (𝓝 ‖y‖) := by
      have h1 : Tendsto (fun n ↦ ‖y‖ ^ 2 + εSeq n) atTop (𝓝 (‖y‖ ^ 2 + 0)) :=
        tendsto_const_nhds.add hε_tendsto
      rw [add_zero] at h1
      simpa [Function.comp_def, regCone, Real.sqrt_sq hy_pos.le] using
        Real.continuous_sqrt.continuousAt.tendsto.comp h1
    have hD1_lim : Tendsto (fun n ↦ fderiv ℝ Ψ (y, regCone (εSeq n) y) (0, 1)) atTop
        (𝓝 (fderiv ℝ Ψ (y, ‖y‖) (0, 1))) :=
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : E3), (1 : ℝ))).continuous.comp hD1_cont).comp
        (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hr_lim
    have hD2_01 : Tendsto (fun n ↦ fderiv ℝ (fderiv ℝ Ψ) (y, regCone (εSeq n) y) (0, 1) (0, 1))
        atTop (𝓝 (fderiv ℝ (fderiv ℝ Ψ) (y, ‖y‖) (0, 1) (0, 1))) :=
      (continuous_sndFDeriv_apply hΨ (continuous_const.prodMk continuous_id)
        continuous_const ((0 : E3), 1)).continuousAt.tendsto.comp hr_lim
    have hD2_y0 : Tendsto (fun n ↦ fderiv ℝ (fderiv ℝ Ψ) (y, regCone (εSeq n) y) (y, 0) (0, 1))
        atTop (𝓝 (fderiv ℝ (fderiv ℝ Ψ) (y, ‖y‖) (y, 0) (0, 1))) :=
      (continuous_sndFDeriv_apply hΨ (continuous_const.prodMk continuous_id)
        continuous_const ((0 : E3), 1)).continuousAt.tendsto.comp hr_lim
    have hΔ_lim : Tendsto (fun n ↦ Δ (fun z : E3 ↦ Ψ (z, regCone (εSeq n) y)) y) atTop
        (𝓝 (Δ (fun z : E3 ↦ Ψ (z, ‖y‖)) y)) :=
      (continuous_laplacian_slice_apply hΨ (y := fun _ : ℝ ↦ y) continuous_const
        continuous_id).continuousAt.tendsto.comp hr_lim
    have hq1 : Tendsto (fun n ↦ ‖y‖ ^ 2 / (regCone (εSeq n) y) ^ 2) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := ‖y‖ ^ 2)).div (hr_lim.pow 2) (pow_ne_zero 2 hy_pos.ne')
      rwa [div_self (pow_ne_zero 2 hy_pos.ne')] at this
    have hq2 : Tendsto (fun n ↦ 2 * (regCone (εSeq n) y)⁻¹) atTop (𝓝 (2 * ‖y‖⁻¹)) :=
      tendsto_const_nhds.mul (hr_lim.inv₀ hy_pos.ne')
    have hq3 : Tendsto (fun n ↦ (2 * ‖y‖ ^ 2 + 3 * εSeq n) / (regCone (εSeq n) y) ^ 3) atTop
        (𝓝 (2 * ‖y‖⁻¹)) := by
      have hnum : Tendsto (fun n ↦ 2 * ‖y‖ ^ 2 + 3 * εSeq n) atTop (𝓝 (2 * ‖y‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_tendsto.const_mul 3)
      have hdiv := hnum.div (hr_lim.pow 3) (pow_ne_zero 3 hy_pos.ne')
      have heq : 2 * ‖y‖ ^ 2 / ‖y‖ ^ 3 = 2 * ‖y‖⁻¹ := by field_simp [hy_pos.ne']
      rwa [heq] at hdiv
    have hsum := (((hΔ_lim.add (by simpa using hq1.mul hD2_01)).add (hq2.mul hD2_y0)).add
      (hq3.mul hD1_lim)).mul_const (4 * Real.pi * ‖y‖)⁻¹
    refine hsum.congr fun n ↦ ?_
    dsimp only [F]; rw [newtonianKernel_three, laplacian_comp_regCone hΨ (hε_pos n) y]
  have hint_lim := tendsto_integral_filter_of_dominated_convergence (kirchhoffDomBound R C₁ C₂)
    (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound) hbound_int hF_lim
  have hrhs_lim : Tendsto (fun n ↦ -Ψ (0, Real.sqrt (εSeq n))) atTop (𝓝 (-Ψ (0, 0))) := by
    have hs : Tendsto (fun n ↦ Real.sqrt (εSeq n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hε_tendsto
    exact (hΨ.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hs)).neg
  have hK₀_meas : AEStronglyMeasurable (kirchhoffConeLim Ψ) volume := by
    have hc0 : Continuous (fun y : E3 ↦ (y, ‖y‖)) := continuous_id.prodMk continuous_norm
    have hc1 := (continuous_laplacian_slice_apply hΨ continuous_id continuous_norm).add
      (continuous_sndFDeriv_apply hΨ hc0
        (continuous_const (y := ((0 : E3), (1 : ℝ)))) ((0 : E3), 1))
    have hc2 := continuous_sndFDeriv_apply hΨ hc0
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))) ((0 : E3), 1)
    have hc3 : Continuous (fun y : E3 ↦ fderiv ℝ Ψ (y, ‖y‖) (0, 1)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : E3), (1 : ℝ))).continuous.comp hD1_cont).comp hc0
    exact (((hc1.measurable.add
      ((measurable_const.mul continuous_norm.measurable.inv).mul hc2.measurable)).add
      ((measurable_const.mul continuous_norm.measurable.inv).mul hc3.measurable)).mul
      (continuous_const.mul continuous_norm).measurable.inv).aestronglyMeasurable
  refine ⟨hbound_int.mono' hK₀_meas ?_,
    tendsto_nhds_unique (hint_lim.congr fun n ↦ hF_int_eq n) hrhs_lim⟩
  filter_upwards [hF_lim, ae_all_iff.mpr hF_bound] with y hlim hb
  exact le_of_tendsto' hlim.norm hb

/-- Three-dimensional Kirchhoff retarded cone identity: for any `C²` function `Ψ : ℝ³ × ℝ → ℝ`
with bounded spatial support, integrating `((∂_t² Ψ)(y, ‖y‖) - (Δ_y Ψ)(y, ‖y‖)) / (4π ‖y‖)` over
`ℝ³` recovers `Ψ(0, 0)` and the integrand is Lebesgue integrable on `ℝ³`. -/
private theorem kirchhoff_retarded_three {Ψ : E3 × ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ y : E3, ∀ t : ℝ, Ψ (y, t) ≠ 0 → ‖y‖ ≤ R) :
    Integrable (fun y : E3 ↦
      (fderiv ℝ (fderiv ℝ Ψ) (y, ‖y‖) (0, 1) (0, 1) - Δ (fun z : E3 ↦ Ψ (z, ‖y‖)) y) *
        (4 * Real.pi * ‖y‖)⁻¹) volume ∧
      (∫ y : E3,
        (fderiv ℝ (fderiv ℝ Ψ) (y, ‖y‖) (0, 1) (0, 1) - Δ (fun z : E3 ↦ Ψ (z, ‖y‖)) y) *
          (4 * Real.pi * ‖y‖)⁻¹) = Ψ (0, 0) := by
  obtain ⟨hK₀_int, hK₀_eq⟩ := kirchhoffConeLim_integrable_and_integral hΨ hsupp
  have hD1_cont : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv (by norm_num)
  have hD2_cont : Continuous (fderiv ℝ (fderiv ℝ Ψ)) :=
    (hΨ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  obtain ⟨M₂, hM₂⟩ :=
    ((isCompact_closedBall (0 : E3) R).prod (isCompact_Icc (a := (0 : ℝ)) (b := R)))
      |>.exists_bound_of_continuousOn hD2_cont.continuousOn
  let W : E3 → ℝ := fun y ↦
    (fderiv ℝ (fderiv ℝ Ψ) (y, ‖y‖) (0, 1) (0, 1) - Δ (fun z : E3 ↦ Ψ (z, ‖y‖)) y) *
      (4 * Real.pi * ‖y‖)⁻¹
  have hW_meas : AEStronglyMeasurable W volume := by
    have hc_sub := (continuous_sndFDeriv_apply hΨ (continuous_id.prodMk continuous_norm)
      (continuous_const (y := ((0 : E3), (1 : ℝ)))) ((0 : E3), 1)).sub
      (continuous_laplacian_slice_apply hΨ continuous_id continuous_norm)
    exact (hc_sub.measurable.mul
      (continuous_const.mul continuous_norm).measurable.inv).aestronglyMeasurable
  set C₁ := max 0 (4 * M₂) * (4 * Real.pi)⁻¹
  have hW_int : Integrable W volume := by
    refine (integrable_kirchhoffDomBound R C₁ 0).mono' hW_meas ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E3))] with y hy0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    by_cases hyR : R < ‖y‖
    · obtain ⟨_, hd2, hdl⟩ := deriv_zero_of_norm_gt hsupp hyR ‖y‖
      dsimp only [W]; rw [hd2, hdl]
      simp only [zero_apply, sub_zero, zero_mul, norm_zero, kirchhoffDomBound]
      by_cases hball : y ∈ ball (0 : E3) (R + 1)
      · rw [indicator_of_mem hball]; positivity
      · rw [indicator_of_notMem hball]
    · push Not at hyR
      have hy_ball : y ∈ ball (0 : E3) (R + 1) := by rw [mem_ball_zero_iff]; linarith
      rw [kirchhoffDomBound, indicator_of_mem hy_ball, zero_mul, add_zero]
      have hb2 : ‖fderiv ℝ (fderiv ℝ Ψ) (y, ‖y‖)‖ ≤ M₂ :=
        hM₂ (y, ‖y‖) ⟨mem_closedBall_zero_iff.mpr hyR, hy_pos.le, hyR⟩
      have hle :=
        (fderiv ℝ (fderiv ℝ Ψ) (y, ‖y‖)).le_opNorm₂ ((0 : E3), (1 : ℝ)) ((0 : E3), (1 : ℝ))
      have hn1 : ‖((0 : E3), (1 : ℝ))‖ = 1 := by simp
      rw [hn1, mul_one, mul_one] at hle
      have h01 := hle.trans hb2
      have hlap : ‖Δ (fun z : E3 ↦ Ψ (z, ‖y‖)) y‖ ≤ 3 * M₂ :=
        (norm_laplacian_slice_fst_le hΨ y ‖y‖).trans (by linarith)
      have hsub : ‖fderiv ℝ (fderiv ℝ Ψ) (y, ‖y‖) (0, 1) (0, 1) -
          Δ (fun z : E3 ↦ Ψ (z, ‖y‖)) y‖ ≤ max 0 (4 * M₂) :=
        (norm_sub_le _ _).trans ((by linarith : _ ≤ 4 * M₂).trans (le_max_right _ _))
      have hker_nn : 0 ≤ (4 * Real.pi * ‖y‖)⁻¹ := by positivity
      dsimp only [W]; rw [norm_mul, Real.norm_of_nonneg hker_nn]
      calc _ * (4 * Real.pi * ‖y‖)⁻¹
          ≤ max 0 (4 * M₂) * (4 * Real.pi * ‖y‖)⁻¹ := mul_le_mul_of_nonneg_right hsub hker_nn
        _ = C₁ * ‖y‖⁻¹ := by dsimp [C₁]; field_simp [Real.pi_ne_zero]
  have hsum_zero : ∫ y : E3, (kirchhoffConeLim Ψ y + W y) = 0 := by
    rw [integral_eq_integral_toSphere_integral_Ioi (fun y ↦ kirchhoffConeLim Ψ y + W y)
      (hK₀_int.add hW_int), finrank_euclideanSpace_fin]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ ?_)
    change ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) •
      (kirchhoffConeLim Ψ (r • (u : E3)) + W (r • (u : E3))) = 0
    have hu_norm : ‖(u : E3)‖ = 1 := norm_eq_of_mem_sphere u
    let g : ℝ → ℝ := fun s ↦ s * fderiv ℝ Ψ (s • (u : E3), s) (0, 1)
    let g' : ℝ → ℝ := fun s ↦
      fderiv ℝ Ψ (s • (u : E3), s) (0, 1) +
        s * fderiv ℝ (fderiv ℝ Ψ) (s • (u : E3), s) ((u : E3), 1) (0, 1)
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
      have hcurve : HasDerivAt (fun τ : ℝ ↦ (τ • (u : E3), τ)) ((u : E3), (1 : ℝ)) s := by
        have hc0 := (hasDerivAt_id s).smul_const ((u : E3), (1 : ℝ))
        rw [one_smul] at hc0
        exact hc0.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp)
      have hdt :=
        (hΨ.contDiffAt.hasFDerivAt_fderiv_apply le_rfl ((0 : E3), (1 : ℝ))).comp_hasDerivAt s hcurve
      have hmul : HasDerivAt g
          (1 * fderiv ℝ Ψ (s • (u : E3), s) (0, 1) +
            s * fderiv ℝ (fderiv ℝ Ψ) (s • (u : E3), s) ((u : E3), 1) (0, 1)) s :=
        (hasDerivAt_id s).mul hdt
      exact hmul.congr_deriv (by dsimp [g']; ring)
    have hg_cont : Continuous g' := by
      have hc : Continuous (fun s : ℝ ↦ (s • (u : E3), s)) :=
        (continuous_id.smul continuous_const).prodMk continuous_id
      exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : E3), (1 : ℝ))).continuous.comp hD1_cont).comp
        hc).add (continuous_id.mul
          (continuous_sndFDeriv_apply hΨ hc continuous_const ((0 : E3), 1)))
    have hg'_zero : ∀ s : ℝ, R < s → g s = 0 ∧ g' s = 0 := fun s hs ↦ by
      have hns : R < ‖s • (u : E3)‖ := by
        rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (hR.trans hs).le]; exact hs
      obtain ⟨hd1, hd2, _⟩ := deriv_zero_of_norm_gt hsupp hns s
      exact ⟨by simp [g, hd1], by simp [g', hd1, hd2]⟩
    have hray_congr : EqOn
        (fun r : ℝ ↦ r ^ (3 - 1) • (kirchhoffConeLim Ψ (r • (u : E3)) + W (r • (u : E3))))
        (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * g' r) (Ioi 0) := fun r (hr : 0 < r) ↦ by
      have hnr : ‖r • (u : E3)‖ = r := by
        rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr.le]
      dsimp only [kirchhoffConeLim, W, g']; rw [hnr]
      have hsplit : fderiv ℝ (fderiv ℝ Ψ) (r • (u : E3), r) ((u : E3), 1) (0, 1) =
          fderiv ℝ (fderiv ℝ Ψ) (r • (u : E3), r) ((u : E3), 0) (0, 1) +
            fderiv ℝ (fderiv ℝ Ψ) (r • (u : E3), r) (0, 1) (0, 1) := by
        rw [show ((u : E3), (1 : ℝ)) = ((u : E3), 0) + (0, 1) by simp, map_add, add_apply]
      have hsmul_r : fderiv ℝ (fderiv ℝ Ψ) (r • (u : E3), r) (r • (u : E3), 0) (0, 1) =
          r * fderiv ℝ (fderiv ℝ Ψ) (r • (u : E3), r) ((u : E3), 0) (0, 1) := by
        rw [show (r • (u : E3), (0 : ℝ)) = r • ((u : E3), (0 : ℝ)) by simp, map_smul, smul_apply,
          smul_eq_mul]
      rw [hsplit, hsmul_r]; simp only [Nat.reduceSub, smul_eq_mul]
      field_simp [Real.pi_ne_zero, hr.ne']; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hray_congr, integral_const_mul]
    have htrunc : ∫ r in Ioi (0 : ℝ), g' r = ∫ r in Ioc (0 : ℝ) (R + 1), g' r := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1; ext r
      by_cases hr0 : 0 < r
      · by_cases hrR : r ≤ R + 1
        · rw [indicator_of_mem hr0, indicator_of_mem (mem_Ioc.mpr ⟨hr0, hrR⟩)]
        · rw [indicator_of_mem hr0, indicator_of_notMem (fun h ↦ hrR (mem_Ioc.mp h).2)]
          exact (hg'_zero r (by linarith)).2
      · rw [indicator_of_notMem hr0, indicator_of_notMem (fun h ↦ hr0 (mem_Ioc.mp h).1)]
    rw [htrunc, ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ R + 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hg_deriv r)
        (hg_cont.intervalIntegrable 0 (R + 1))]
    simp [(hg'_zero (R + 1) (by linarith)).1, g]
  rw [integral_add hK₀_int hW_int, hK₀_eq] at hsum_zero
  exact ⟨hW_int, by linarith⟩

end KirchhoffThree

/-! ### 2. Direct Hadamard descent to the planar distributional wave equation -/

section HadamardDescent

private def e3SplitLin : E3 ≃ₗ[ℝ] Spacetime2 where
  toFun y := toLp 2 (toLp 2 ![y 0, y 1], y 2)
  invFun z := toLp 2 ![z.fst 0, z.fst 1, z.snd]
  map_add' _ _ := by
    apply (WithLp.ext_iff 2).mpr; refine Prod.ext ?_ rfl; ext i; fin_cases i <;> rfl
  map_smul' _ _ := by
    apply (WithLp.ext_iff 2).mpr; refine Prod.ext ?_ rfl; ext i; fin_cases i <;> rfl
  left_inv _ := by ext i; fin_cases i <;> rfl
  right_inv _ := by
    apply (WithLp.ext_iff 2).mpr; refine Prod.ext ?_ rfl; ext i; fin_cases i <;> rfl

private def e3Split : E3 ≃ₗᵢ[ℝ] Spacetime2 :=
  { e3SplitLin with
    norm_map' y := by
      have hsq : ‖e3SplitLin y‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_three]
        simp [e3SplitLin, Real.norm_eq_abs]
      nlinarith [norm_nonneg (e3SplitLin y), norm_nonneg y] }

private lemma integral_e3_eq_integral_e2_real {F₃ : E3 → ℝ} (hF₃ : Integrable F₃ volume) :
    (∀ᵐ x : E2, Integrable (fun s : ℝ ↦ F₃ (toLp 2 ![x 0, x 1, s])) volume) ∧
      (∫ y : E3, F₃ y) = ∫ x : E2, ∫ s : ℝ, F₃ (toLp 2 ![x 0, x 1, s]) := by
  let e : E3 ≃ᵐ E2 × ℝ :=
    e3Split.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (E2 × ℝ)).symm
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E2 ℝ).comp e3Split.measurePreserving
  have hint_prod : Integrable (fun p : E2 × ℝ ↦ F₃ (e.symm p)) (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF₃
  refine ⟨hint_prod.prod_right_ae, ?_⟩
  rw [← hmp.symm.integral_comp e.symm.measurableEmbedding F₃, integral_prod _ hint_prod]
  rfl

private lemma integral_spacetime2_eq_iterated {F₂ : Spacetime2 → ℝ}
    (hF₂ : Integrable F₂ volume) :
    (∫ z : Spacetime2, F₂ z) = ∫ x : E2, ∫ t : ℝ, F₂ (toLp 2 (x, t)) := by
  let e : Spacetime2 ≃ᵐ E2 × ℝ := (MeasurableEquiv.toLp 2 (E2 × ℝ)).symm
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E2 ℝ
  have hint_prod : Integrable (fun p : E2 × ℝ ↦ F₂ (e.symm p)) (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF₂
  rw [← hmp.symm.integral_comp e.symm.measurableEmbedding F₂, integral_prod _ hint_prod]
  rfl

private lemma integral_real_of_even {h : ℝ → ℝ} (hh : Integrable h volume)
    (heven : ∀ s : ℝ, h (-s) = h s) :
    (∫ s : ℝ, h s) = 2 * ∫ s in Ioi (0 : ℝ), h s := by
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hh
  have hcompl : ∫ s in (Ioi (0 : ℝ))ᶜ, h s = ∫ s in Iio (0 : ℝ), h s := by
    rw [compl_Ioi, integral_Iic_eq_integral_Iio]
  let negFn : ℝ → ℝ := fun s ↦ -s
  have hneg_img : negFn '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext s; simp only [negFn, mem_image, mem_Ioi, mem_Iio]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ by linarith, fun hs ↦ ⟨-s, by linarith, neg_neg s⟩⟩
  have hneg_int : ∫ s in Iio (0 : ℝ), h s = ∫ s in Ioi (0 : ℝ), h s := by
    rw [← hneg_img, integral_image_eq_integral_abs_deriv_smul (f := negFn)
      (f' := fun _ ↦ (-1 : ℝ)) measurableSet_Ioi
      (fun s _ ↦ (hasDerivAt_id s).neg.hasDerivWithinAt) neg_injective.injOn h]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp [negFn, heven s]
  linarith [hsplit, hcompl, hneg_int]

private lemma slice_descent_integral_eq (g : Spacetime2 → ℝ) (O x : E2)
    (hg_even_int : Integrable (fun s : ℝ ↦
      g (toLp 2 (O + x, Real.sqrt (‖x‖ ^ 2 + s ^ 2))) *
        (4 * Real.pi * Real.sqrt (‖x‖ ^ 2 + s ^ 2))⁻¹) volume) :
    (∫ s : ℝ, g (toLp 2 (O + x, Real.sqrt (‖x‖ ^ 2 + s ^ 2))) *
        (4 * Real.pi * Real.sqrt (‖x‖ ^ 2 + s ^ 2))⁻¹) =
      ∫ t : ℝ, g (toLp 2 (O + x, t)) * euclWave2PointSourceFun O (toLp 2 (O + x, t)) := by
  set r := ‖x‖
  have hr_nn : 0 ≤ r := norm_nonneg x
  rw [integral_real_of_even hg_even_int (fun s ↦ by simp)]
  let g_rad : ℝ → ℝ := fun t ↦ g (toLp 2 (O + x, t)) * (2 * Real.pi * Real.sqrt (t ^ 2 - r ^ 2))⁻¹
  have hind : (fun t : ℝ ↦ g (toLp 2 (O + x, t)) *
        euclWave2PointSourceFun O (toLp 2 (O + x, t))) =
      (Ioi r).indicator g_rad := by
    ext t
    have hxO : ‖(toLp 2 (O + x, t)).fst - O‖ = r := by simp [r]
    by_cases ht : r < t
    · rw [indicator_of_mem ht, euclWave2PointSourceFun_of_lt (z := toLp 2 (O + x, t))
        (by rw [hxO]; exact ht)]; simp [g_rad, r]
    · rw [indicator_of_notMem ht, euclWave2PointSourceFun_of_le (z := toLp 2 (O + x, t))
        (by rw [hxO]; exact not_lt.mp ht), mul_zero]
  let f : ℝ → ℝ := fun u ↦ Real.sqrt (r ^ 2 + u ^ 2)
  let f' : ℝ → ℝ := fun u ↦ u / Real.sqrt (r ^ 2 + u ^ 2)
  have hf_img : f '' Ioi 0 = Ioi r := by
    ext t; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← Real.sqrt_sq hr_nn]; exact Real.sqrt_lt_sqrt (sq_nonneg r) (by nlinarith)
    · intro ht
      have ht_pos : 0 < t := hr_nn.trans_lt ht
      have hsub : 0 < t ^ 2 - r ^ 2 := by nlinarith
      exact ⟨Real.sqrt (t ^ 2 - r ^ 2), Real.sqrt_pos.mpr hsub, by
        dsimp [f]; rw [Real.sq_sqrt hsub.le, add_sub_cancel, Real.sqrt_sq ht_pos.le]⟩
  have hf_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Ioi 0) u := fun u (hu : 0 < u) ↦ by
    have hpos : 0 < r ^ 2 + u ^ 2 := by positivity
    have hd : HasDerivAt (fun s : ℝ ↦ r ^ 2 + s ^ 2) (2 * u) u :=
      ((hasDerivAt_pow 2 u).const_add (r ^ 2)).congr_deriv (by ring)
    refine (hd.sqrt hpos.ne').congr_deriv ?_ |>.hasDerivWithinAt
    have hne : Real.sqrt (r ^ 2 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    dsimp [f']; field_simp [hne]
  have hf_inj : InjOn f (Ioi 0) := fun u₁ (hu₁ : 0 < u₁) u₂ (hu₂ : 0 < u₂) heq ↦ by
    have hsq := congrArg (· ^ 2) heq
    dsimp [f] at hsq; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    nlinarith
  rw [hind, integral_indicator measurableSet_Ioi, ← hf_img,
    integral_image_eq_integral_abs_deriv_smul (f' := f') measurableSet_Ioi hf_deriv hf_inj g_rad,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hpos : 0 < r ^ 2 + u ^ 2 := by positivity
  have hfu_pos : 0 < f u := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt ((f u) ^ 2 - r ^ 2) = u := by
    dsimp [f]; rw [Real.sq_sqrt hpos.le, add_sub_cancel_left, Real.sqrt_sq hu.le]
  dsimp only [g_rad]
  rw [abs_of_nonneg (div_nonneg hu.le hfu_pos.le), smul_eq_mul, hsq]
  dsimp only [f, f', r]; field_simp [Real.pi_ne_zero, hu.ne', hfu_pos.ne']; ring

private lemma iterated_lineDerivOp_eq_fderiv_fderiv {𝒲 : Opens Spacetime2}
    (φ : 𝓓(𝒲, ℝ)) (v : Spacetime2) (z : Spacetime2) :
    ∂_{v} (∂_{v} φ) z = fderiv ℝ (fderiv ℝ (φ : Spacetime2 → ℝ)) z v v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (φ : Spacetime2 → ℝ)) z :=
    (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  rw [TestFunction.lineDerivOp_apply_eq_fderiv,
    funext (TestFunction.lineDerivOp_apply_eq_fderiv φ v),
    fderiv_clm_apply hd (differentiableAt_const v)]
  simp

private def liftSpacetimeCLM : E3 × ℝ →L[ℝ] Spacetime2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E2 ℝ).symm.toContinuousLinearMap.comp
    (((WithLp.fstL 2 ℝ E2 ℝ).comp e3Split.toLinearIsometry.toContinuousLinearMap).prodMap
      (ContinuousLinearMap.id ℝ ℝ))

private def liftSpacetimeAff (O : E2) (p : E3 × ℝ) : Spacetime2 :=
  toLp 2 (O, 0) + liftSpacetimeCLM p

private lemma liftSpacetimeAff_apply (O : E2) (y : E3) (t : ℝ) :
    liftSpacetimeAff O (y, t) = toLp 2 (O + toLp 2 ![y 0, y 1], t) := by
  apply (WithLp.ext_iff 2).mpr; simp [liftSpacetimeAff, liftSpacetimeCLM, e3Split, e3SplitLin]

private lemma cone_wave_eq_box (O : E2) (φ : 𝓓(spacetimeCylinder2 ⊤, ℝ)) {R : ℝ}
    (hφ_supp : ∀ z : Spacetime2, z ∈ tsupport (φ : Spacetime2 → ℝ) →
      ‖z.fst - O‖ ≤ R ∧ |z.snd| ≤ R)
    (χ : ContDiffBump (0 : ℝ)) (hχ_in : χ.rIn = R + 1) (y : E3) :
    let Ψ : E3 × ℝ → ℝ := fun p ↦ φ (liftSpacetimeAff O p) * χ (p.1 2)
    fderiv ℝ (fderiv ℝ Ψ) (y, ‖y‖) (0, 1) (0, 1) - Δ (fun z : E3 ↦ Ψ (z, ‖y‖)) y =
      (∂_{spacetime2BasisTime} (∂_{spacetime2BasisTime} φ) -
        ∑ i : Fin 2, ∂_{spacetime2BasisSpatial i} (∂_{spacetime2BasisSpatial i} φ))
        (liftSpacetimeAff O (y, ‖y‖)) := by
  intro Ψ
  let boxφ : 𝓓(spacetimeCylinder2 ⊤, ℝ) :=
    ∂_{spacetime2BasisTime} (∂_{spacetime2BasisTime} φ) -
      ∑ i : Fin 2, ∂_{spacetime2BasisSpatial i} (∂_{spacetime2BasisSpatial i} φ)
  have hbox_supp : tsupport (boxφ : Spacetime2 → ℝ) ⊆ tsupport (φ : Spacetime2 → ℝ) := by
    have hld : ∀ v : Spacetime2,
        tsupport ((∂_{v} (∂_{v} φ) : 𝓓(spacetimeCylinder2 ⊤, ℝ)) : Spacetime2 → ℝ) ⊆
          tsupport (φ : Spacetime2 → ℝ) := fun v ↦
      (TestFunction.tsupport_lineDerivOp_subset _ _).trans
        (TestFunction.tsupport_lineDerivOp_subset _ _)
    dsimp only [boxφ]; rw [Fin.sum_univ_two]
    exact (tsupport_sub _ _).trans
      (union_subset (hld _) ((tsupport_add _ _).trans (union_subset (hld _) (hld _))))
  have haff_cd : ContDiff ℝ ∞ (liftSpacetimeAff O) := contDiff_const.add liftSpacetimeCLM.contDiff
  by_cases hy : ‖y‖ < R + 1
  · have hy2_lt : |y 2| < R + 1 := by
      have hsq : |y 2| ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs]; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      nlinarith [abs_nonneg (y 2), norm_nonneg y]
    have hev_Ψ : Ψ =ᶠ[𝓝 (y, ‖y‖)] (φ : Spacetime2 → ℝ) ∘ liftSpacetimeAff O := by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun p : E3 × ℝ ↦ |p.1 2|)
        continuous_const).mem_nhds hy2_lt] with p hp
      simp [Ψ, χ.one_of_mem_closedBall (by rw [hχ_in]; simpa [Real.norm_eq_abs] using le_of_lt hp)]
    have hev_z : (fun z : E3 ↦ Ψ (z, ‖y‖)) =ᶠ[𝓝 y] fun z ↦ φ (liftSpacetimeAff O (z, ‖y‖)) := by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun z : E3 ↦ |z 2|)
        continuous_const).mem_nhds hy2_lt] with z hz
      simp [Ψ, χ.one_of_mem_closedBall (by rw [hχ_in]; simpa [Real.norm_eq_abs] using le_of_lt hz)]
    have haff_fd : fderiv ℝ (liftSpacetimeAff O) = fun _ ↦ liftSpacetimeCLM :=
      funext fun p ↦ ((hasFDerivAt_const _ p).add liftSpacetimeCLM.hasFDerivAt).congr_fderiv
        (zero_add _) |>.fderiv
    have haff_fd2 : ∀ p, fderiv ℝ (fderiv ℝ (liftSpacetimeAff O)) p = 0 := fun p ↦ by
      rw [haff_fd]; exact (hasFDerivAt_const _ p).fderiv
    have hcomp_fd2 : ∀ u w : E3 × ℝ,
        fderiv ℝ (fderiv ℝ ((φ : Spacetime2 → ℝ) ∘ liftSpacetimeAff O)) (y, ‖y‖) u w =
          fderiv ℝ (fderiv ℝ (φ : Spacetime2 → ℝ)) (liftSpacetimeAff O (y, ‖y‖))
            (liftSpacetimeCLM u) (liftSpacetimeCLM w) := fun u w ↦ by
      rw [fderiv_fderiv_comp_apply (φ.contDiff.contDiffAt.of_le (by simp))
        (haff_cd.contDiffAt.of_le (by simp)) u w, haff_fd2, haff_fd]; simp
    have ht2 : fderiv ℝ (fderiv ℝ Ψ) (y, ‖y‖) (0, 1) (0, 1) =
        ∂_{spacetime2BasisTime} (∂_{spacetime2BasisTime} φ) (liftSpacetimeAff O (y, ‖y‖)) := by
      rw [hev_Ψ.fderiv.fderiv_eq, hcomp_fd2, iterated_lineDerivOp_eq_fderiv_fderiv,
        show liftSpacetimeCLM (0, 1) = spacetime2BasisTime by
          apply (WithLp.ext_iff 2).mpr; simp [liftSpacetimeCLM, spacetime2BasisTime_def]]
    have hlap_y : Δ (fun z : E3 ↦ Ψ (z, ‖y‖)) y =
        ∑ i : Fin 2, ∂_{spacetime2BasisSpatial i} (∂_{spacetime2BasisSpatial i} φ)
          (liftSpacetimeAff O (y, ‖y‖)) := by
      rw [(laplacian_congr_nhds hev_z).eq_of_nhds]
      set b3 := EuclideanSpace.basisFun (Fin 3) ℝ
      rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b3) y, Fin.sum_univ_three]
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hdir : ∀ j : Fin 3,
          fderiv ℝ (fderiv ℝ (fun z : E3 ↦ φ (liftSpacetimeAff O (z, ‖y‖)))) y (b3 j) (b3 j) =
            fderiv ℝ (fderiv ℝ (φ : Spacetime2 → ℝ)) (liftSpacetimeAff O (y, ‖y‖))
              (liftSpacetimeCLM (b3 j, 0)) (liftSpacetimeCLM (b3 j, 0)) := fun j ↦ by
        have hslice := fderiv_fderiv_comp_apply (f := (φ : Spacetime2 → ℝ) ∘ liftSpacetimeAff O)
          (φ := fun z : E3 ↦ (z, ‖y‖)) (b := y)
          ((φ.contDiff.comp haff_cd).contDiffAt.of_le (by simp))
          (contDiffAt_id.prodMk contDiffAt_const) (b3 j) (b3 j)
        have h1 : fderiv ℝ (fun z : E3 ↦ (z, ‖y‖)) = fun _ ↦ ContinuousLinearMap.inl ℝ E3 ℝ :=
          funext fun z ↦ (hasFDerivAt_prodMk_left z ‖y‖).fderiv
        have h2 : fderiv ℝ (fderiv ℝ (fun z : E3 ↦ (z, ‖y‖))) y = 0 := by
          rw [h1]; exact (hasFDerivAt_const _ y).fderiv
        rw [Function.comp_def, h2, h1] at hslice
        simp only [ContinuousLinearMap.inl_apply, zero_apply, map_zero, add_zero] at hslice
        exact hslice.trans (hcomp_fd2 (b3 j, 0) (b3 j, 0))
      have hL0 : liftSpacetimeCLM (b3 0, 0) = spacetime2BasisSpatial 0 := by
        apply (WithLp.ext_iff 2).mpr; refine Prod.ext ?_ rfl
        ext k; fin_cases k <;> simp [liftSpacetimeCLM, b3, e3Split, e3SplitLin,
          spacetime2BasisSpatial_def]
      have hL1 : liftSpacetimeCLM (b3 1, 0) = spacetime2BasisSpatial 1 := by
        apply (WithLp.ext_iff 2).mpr; refine Prod.ext ?_ rfl
        ext k; fin_cases k <;> simp [liftSpacetimeCLM, b3, e3Split, e3SplitLin,
          spacetime2BasisSpatial_def]
      have hL2 : liftSpacetimeCLM (b3 2, 0) = 0 := by
        apply (WithLp.ext_iff 2).mpr; refine Prod.ext ?_ rfl
        ext k; fin_cases k <;> simp [liftSpacetimeCLM, b3, e3Split, e3SplitLin]
      rw [hdir 0, hdir 1, hdir 2, hL0, hL1, hL2, ContinuousLinearMap.map_zero, add_zero,
        Fin.sum_univ_two, ← iterated_lineDerivOp_eq_fderiv_fderiv,
        ← iterated_lineDerivOp_eq_fderiv_fderiv]
    rw [ht2, hlap_y]; simp
  · have hy_gt : R < ‖y‖ := by linarith [not_lt.mp hy]
    have hnot : ∀ z : E3, ∀ t : ℝ, R < t →
        liftSpacetimeAff O (z, t) ∉ tsupport (φ : Spacetime2 → ℝ) := fun z t ht hmem ↦ by
      have hle := (hφ_supp _ hmem).2; rw [liftSpacetimeAff_apply O z t] at hle
      simp only [WithLp.toLp_snd] at hle; linarith [le_abs_self t]
    have hev0 : Ψ =ᶠ[𝓝 (y, ‖y‖)] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy_gt] with p hp
      simp [Ψ, image_eq_zero_of_notMem_tsupport (hnot p.1 p.2 hp)]
    have hevz0 : (fun z : E3 ↦ Ψ (z, ‖y‖)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Eventually.of_forall fun z ↦ by simp [Ψ, image_eq_zero_of_notMem_tsupport (hnot z ‖y‖ hy_gt)]
    have hbox0 : boxφ (liftSpacetimeAff O (y, ‖y‖)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot y ‖y‖ hy_gt (hbox_supp hmem)
    change _ = boxφ (liftSpacetimeAff O (y, ‖y‖))
    rw [hev0.fderiv.fderiv_eq, (laplacian_congr_nhds hevz0).eq_of_nhds, hbox0]
    simp [laplacian_eq_traceL]

private lemma real_wave_pairing_euclWave2PointSourceFun (O : E2)
    (φ : 𝓓(spacetimeCylinder2 ⊤, ℝ)) :
    (∫ z : Spacetime2,
      (∂_{spacetime2BasisTime} (∂_{spacetime2BasisTime} φ) -
        ∑ i : Fin 2, ∂_{spacetime2BasisSpatial i} (∂_{spacetime2BasisSpatial i} φ)) z *
        euclWave2PointSourceFun O z) = φ (toLp 2 (O, 0)) := by
  let boxφ : 𝓓(spacetimeCylinder2 ⊤, ℝ) :=
    ∂_{spacetime2BasisTime} (∂_{spacetime2BasisTime} φ) -
      ∑ i : Fin 2, ∂_{spacetime2BasisSpatial i} (∂_{spacetime2BasisSpatial i} φ)
  obtain ⟨B, hB⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (toLp 2 (O, (0 : ℝ)))
  set R := max 1 B
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left 1 B)
  have hφ_supp : ∀ z : Spacetime2, z ∈ tsupport (φ : Spacetime2 → ℝ) →
      ‖z.fst - O‖ ≤ R ∧ |z.snd| ≤ R := fun z hz ↦ by
    have hdist : ‖z - toLp 2 (O, 0)‖ ≤ R := by
      have hb : dist z (toLp 2 (O, 0)) ≤ B := mem_closedBall.mp (hB hz)
      rw [dist_eq_norm] at hb; exact hb.trans (le_max_right 1 B)
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (z - toLp 2 (O, 0))
    simp only [WithLp.sub_fst, WithLp.toLp_fst, WithLp.sub_snd, WithLp.toLp_snd, sub_zero,
      Real.norm_eq_abs, sq_abs] at hsq
    exact ⟨by nlinarith [norm_nonneg (z.fst - O), norm_nonneg (z - toLp 2 (O, 0)), sq_nonneg z.snd],
      by nlinarith [sq_abs z.snd, abs_nonneg z.snd, norm_nonneg (z - toLp 2 (O, 0)),
        sq_nonneg ‖z.fst - O‖]⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let Ψ : E3 × ℝ → ℝ := fun p ↦ φ (liftSpacetimeAff O p) * χ (p.1 2)
  have hΨ_cd : ContDiff ℝ 2 Ψ :=
    ((φ.contDiff.comp (contDiff_const.add liftSpacetimeCLM.contDiff)).mul
      (χ.contDiff.comp ((EuclideanSpace.proj (2 : Fin 3)).contDiff.comp contDiff_fst))).of_le
      (by simp)
  have hΨ_supp : ∀ y : E3, ∀ t : ℝ, Ψ (y, t) ≠ 0 → ‖y‖ ≤ 2 * R + 2 := fun y t hne ↦ by
    have hxy_le : ‖toLp 2 ![y 0, y 1]‖ ≤ R := by
      have h1 := (hφ_supp _ (subset_tsupport _ (left_ne_zero_of_mul hne))).1
      rw [liftSpacetimeAff_apply] at h1; simpa using h1
    have hy2_le : |y 2| ≤ R + 2 := by
      by_contra hgt; push Not at hgt
      exact right_ne_zero_of_mul hne (χ.zero_of_le_dist (by simpa [Real.norm_eq_abs] using hgt.le))
    have hy_sq : ‖y‖ ^ 2 = ‖(toLp 2 ![y 0, y 1] : E2)‖ ^ 2 + |y 2| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg y, norm_nonneg (toLp 2 ![y 0, y 1] : E2), abs_nonneg (y 2)]
  obtain ⟨hF₃_int, hF₃_eq⟩ := kirchhoff_retarded_three hΨ_cd (by positivity) hΨ_supp
  have hcw : ∀ y : E3,
      fderiv ℝ (fderiv ℝ Ψ) (y, ‖y‖) (0, 1) (0, 1) - Δ (fun z : E3 ↦ Ψ (z, ‖y‖)) y =
        boxφ (liftSpacetimeAff O (y, ‖y‖)) :=
    fun y ↦ cone_wave_eq_box O φ hφ_supp χ rfl y
  simp_rw [hcw] at hF₃_int hF₃_eq
  have hΨ0 : Ψ (0, 0) = φ (toLp 2 (O, 0)) := by
    have hχ0 : χ 0 = 1 := by
      refine χ.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_zero]; linarith
    have haff0 : liftSpacetimeAff O (0, 0) = toLp 2 (O, 0) := by
      rw [liftSpacetimeAff_apply]; apply (WithLp.ext_iff 2).mpr; refine Prod.ext ?_ rfl
      ext i; fin_cases i <;> simp
    simp [Ψ, hχ0, haff0]
  obtain ⟨hslice_ae, he3_eq⟩ := integral_e3_eq_integral_e2_real hF₃_int
  rw [hΨ0, he3_eq] at hF₃_eq
  have hnorm_e3_pair : ∀ x : E2, ∀ s : ℝ,
      ‖(toLp 2 ![x 0, x 1, s] : E3)‖ = Real.sqrt (‖x‖ ^ 2 + s ^ 2) := fun x s ↦ by
    have hsq : ‖(toLp 2 ![x 0, x 1, s] : E3)‖ ^ 2 = ‖x‖ ^ 2 + s ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have haff_e3_pair : ∀ x : E2, ∀ s : ℝ,
      liftSpacetimeAff O (toLp 2 ![x 0, x 1, s], ‖(toLp 2 ![x 0, x 1, s] : E3)‖) =
        toLp 2 (O + x, Real.sqrt (‖x‖ ^ 2 + s ^ 2)) := fun x s ↦ by
    rw [liftSpacetimeAff_apply, hnorm_e3_pair]
    have hx : (toLp 2 ![(toLp 2 ![x 0, x 1, s] : E3) 0,
        (toLp 2 ![x 0, x 1, s] : E3) 1] : E2) = x := by ext i; fin_cases i <;> rfl
    rw [hx]
  have hdescent_x : (∫ x : E2, ∫ s : ℝ,
      boxφ (liftSpacetimeAff O (toLp 2 ![x 0, x 1, s], ‖(toLp 2 ![x 0, x 1, s] : E3)‖)) *
        (4 * Real.pi * ‖(toLp 2 ![x 0, x 1, s] : E3)‖)⁻¹) =
      ∫ x : E2, ∫ t : ℝ, boxφ (toLp 2 (O + x, t)) *
        euclWave2PointSourceFun O (toLp 2 (O + x, t)) := by
    refine integral_congr_ae (hslice_ae.mono fun x hx_int ↦ ?_)
    simp_rw [haff_e3_pair x, hnorm_e3_pair x] at hx_int ⊢
    exact slice_descent_integral_eq boxφ O x hx_int
  rw [hdescent_x, integral_add_left_eq_self (μ := (volume : Measure E2))
    (fun x : E2 ↦ ∫ t : ℝ, boxφ (toLp 2 (x, t)) * euclWave2PointSourceFun O (toLp 2 (x, t))) O]
    at hF₃_eq
  have hst_int : Integrable (fun z : Spacetime2 ↦ boxφ z * euclWave2PointSourceFun O z) volume := by
    simpa [smul_eq_mul] using boxφ.integrable_smul
      ((locallyIntegrable_euclWave2PointSourceFun O).locallyIntegrableOn _)
  exact (integral_spacetime2_eq_iterated hst_int).trans hF₃_eq

/-- For every source point `O ∈ ℝ²`, the complex spacetime distribution induced by
`euclWave2PointSourceFun O` solves the distributional planar wave equation
`waveOp2Dist (neumannWaveDist ⊤ (euclWave2PointSourceFun O)) = diracSpacetime2 ⊤ O`. -/
theorem waveOp2Dist_neumannWaveDist_euclWave2PointSourceFun (O : EuclideanSpace ℝ (Fin 2)) :
    waveOp2Dist (neumannWaveDist ⊤ (euclWave2PointSourceFun O)) = diracSpacetime2 ⊤ O := by
  ext φ
  let boxφ : 𝓓(spacetimeCylinder2 ⊤, ℝ) :=
    ∂_{spacetime2BasisTime} (∂_{spacetime2BasisTime} φ) -
      ∑ i : Fin 2, ∂_{spacetime2BasisSpatial i} (∂_{spacetime2BasisSpatial i} φ)
  have hlin : waveOp2Dist (neumannWaveDist ⊤ (euclWave2PointSourceFun O)) φ =
      neumannWaveDist ⊤ (euclWave2PointSourceFun O) boxφ := by
    rw [waveOp2Dist_apply]; simp [boxφ, map_sub]
  rw [hlin, neumannWaveDist_apply
    ((locallyIntegrable_euclWave2PointSourceFun O).locallyIntegrableOn _), diracSpacetime2_apply]
  have hsmul : (fun z : Spacetime2 ↦ (boxφ z : ℂ) * (euclWave2PointSourceFun O z : ℂ)) =
      fun z ↦ (boxφ z * euclWave2PointSourceFun O z) • (1 : ℂ) := by
    ext z; simp only [Complex.real_smul, mul_one]; push_cast; rfl
  rw [hsmul, integral_smul_const, real_wave_pairing_euclWave2PointSourceFun O φ]; simp

end HadamardDescent

/-! ### 3. Pointwise Laplacian of temporal smearings and global Neumann Green's function -/

section GlobalNeumannGreen

private def spacetimeTensor {Ωt : Opens ℝ} (θ : 𝓓((⊤ : Opens E2), ℝ)) (η : 𝓓(Ωt, ℝ)) :
    𝓓(spacetimeCylinder2 ⊤, ℝ) :=
  ⟨fun z ↦ θ z.fst * η z.snd,
    (θ.contDiff.comp (WithLp.fstL 2 ℝ E2 ℝ).contDiff).mul
      (η.contDiff.comp (WithLp.sndL 2 ℝ E2 ℝ).contDiff),
    by
      let K : Set Spacetime2 :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ E2 ℝ) ⁻¹'
          (tsupport (θ : E2 → ℝ) ×ˢ tsupport (η : ℝ → ℝ))
      have hK : IsCompact K :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ E2 ℝ).toHomeomorph.isCompact_preimage.mpr
          (θ.hasCompactSupport.isCompact.prod η.hasCompactSupport.isCompact)
      refine HasCompactSupport.of_support_subset_isCompact hK fun z hz ↦ ?_
      rw [Function.mem_support] at hz
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),
        subset_tsupport _ (right_ne_zero_of_mul hz)⟩,
    by rw [spacetimeCylinder2_top]; exact subset_univ _⟩

private lemma spacetimeTensor_apply {Ωt : Opens ℝ} (θ : 𝓓((⊤ : Opens E2), ℝ)) (η : 𝓓(Ωt, ℝ))
    (z : Spacetime2) :
    spacetimeTensor θ η z = θ z.fst * η z.snd := rfl

private lemma hasFDerivAt_spacetimeTensor {Ωt : Opens ℝ} (θ : 𝓓((⊤ : Opens E2), ℝ))
    (η : 𝓓(Ωt, ℝ)) (z : Spacetime2) :
    HasFDerivAt (spacetimeTensor θ η : Spacetime2 → ℝ)
      (θ z.fst • ((fderiv ℝ (η : ℝ → ℝ) z.snd).comp (WithLp.sndL 2 ℝ E2 ℝ)) +
        η z.snd • ((fderiv ℝ (θ : E2 → ℝ) z.fst).comp (WithLp.fstL 2 ℝ E2 ℝ))) z :=
  ((θ.contDiff.differentiable (by simp) z.fst).hasFDerivAt.comp z
    (WithLp.fstL 2 ℝ E2 ℝ).hasFDerivAt).mul
    ((η.contDiff.differentiable (by simp) z.snd).hasFDerivAt.comp z
      (WithLp.sndL 2 ℝ E2 ℝ).hasFDerivAt)

private lemma lineDerivOp_time_spacetimeTensor {Ωt : Opens ℝ} (θ : 𝓓((⊤ : Opens E2), ℝ))
    (η : 𝓓(Ωt, ℝ)) :
    ∂_{spacetime2BasisTime} (spacetimeTensor θ η) = spacetimeTensor θ (∂_{(1 : ℝ)} η) := by
  ext z
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, spacetimeTensor_apply,
    TestFunction.lineDerivOp_one_apply_eq_deriv, (hasFDerivAt_spacetimeTensor θ η z).fderiv]
  simp [spacetime2BasisTime_def]

private lemma lineDerivOp_spatial_spacetimeTensor {Ωt : Opens ℝ} (θ : 𝓓((⊤ : Opens E2), ℝ))
    (η : 𝓓(Ωt, ℝ)) (i : Fin 2) :
    ∂_{spacetime2BasisSpatial i} (spacetimeTensor θ η) =
      spacetimeTensor (∂_{EuclideanSpace.single i (1 : ℝ)} θ) η := by
  ext z
  rw [TestFunction.lineDerivOp_apply_eq_fderiv (spacetimeTensor θ η), spacetimeTensor_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv θ, (hasFDerivAt_spacetimeTensor θ η z).fderiv]
  simp [spacetime2BasisSpatial_def]; ring

private lemma integral_spacetimeTensor_mul_euclWave2PointSourceFun (O : E2)
    (θ : 𝓓((⊤ : Opens E2), ℝ)) (η : 𝓓(posTimeOpens, ℝ)) :
    (∫ z : Spacetime2, spacetimeTensor θ η z * euclWave2PointSourceFun O z) =
      ∫ x : E2, (θ : E2 → ℝ) x • temporalSmear η (euclWave2PointSourceFun O) x := by
  have hst_int : Integrable
      (fun z : Spacetime2 ↦ spacetimeTensor θ η z * euclWave2PointSourceFun O z) volume := by
    simpa [smul_eq_mul] using (spacetimeTensor θ η).integrable_smul
      ((locallyIntegrable_euclWave2PointSourceFun O).locallyIntegrableOn _)
  rw [integral_spacetime2_eq_iterated hst_int]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hmul : (fun t : ℝ ↦ spacetimeTensor θ η (toLp 2 (x, t)) *
        euclWave2PointSourceFun O (toLp 2 (x, t))) =
      fun t ↦ θ x * (η t * euclWave2PointSourceFun O (toLp 2 (x, t))) := by
    ext t; simp [spacetimeTensor_apply, mul_assoc]
  rw [hmul, integral_const_mul, ← temporalSmear_apply, smul_eq_mul]

/-- For every source point `O ∈ ℝ²` and positive-time test function `η ∈ 𝓓(posTimeOpens, ℝ)`, the
spatial Laplacian of the temporal smearing `temporalSmear η (euclWave2PointSourceFun O)` equals
`temporalSmear (∂_{1} (∂_{1} η)) (euclWave2PointSourceFun O)` pointwise on `ℝ²`. -/
theorem laplacian_temporalSmear_euclWave2PointSourceFun (O : EuclideanSpace ℝ (Fin 2))
    (η : 𝓓(posTimeOpens, ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (temporalSmear η (euclWave2PointSourceFun O)) x =
      temporalSmear (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)) (euclWave2PointSourceFun O) x := by
  let u := temporalSmear η (euclWave2PointSourceFun O)
  let f := temporalSmear (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)) (euclWave2PointSourceFun O)
  have hu : ContDiffOn ℝ 2 u (⊤ : Opens E2) :=
    ((contDiff_temporalSmear_euclWave2PointSourceFun O η).of_le (by simp)).contDiffOn
  have hf : ContinuousOn f (⊤ : Opens E2) :=
    (contDiff_temporalSmear_euclWave2PointSourceFun O _).continuous.continuousOn
  have heqOn := hu.eqOn_laplacian_of_forall_integral_laplacian_smul_eq (μ := volume) hf fun θ ↦ ?_
  · exact heqOn trivial
  · let φ := spacetimeTensor θ η
    have hwave := real_wave_pairing_euclWave2PointSourceFun O φ
    have hη0 : η 0 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ (not_lt.mpr le_rfl) (η.tsupport_subset hmem)
    rw [show φ (toLp 2 (O, 0)) = 0 by simp [φ, spacetimeTensor_apply, hη0]] at hwave
    have ht2 : ∂_{spacetime2BasisTime} (∂_{spacetime2BasisTime} φ) =
        spacetimeTensor θ (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)) := by
      simp [φ, lineDerivOp_time_spacetimeTensor]
    have hsp2 : ∀ i : Fin 2, ∂_{spacetime2BasisSpatial i} (∂_{spacetime2BasisSpatial i} φ) =
        spacetimeTensor
          (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single i (1 : ℝ)} θ)) η :=
      fun i ↦ by simp [φ, lineDerivOp_spatial_spacetimeTensor]
    let lapθ : 𝓓((⊤ : Opens E2), ℝ) := LineDeriv.laplacianCLM ℝ E2 𝓓((⊤ : Opens E2), ℝ) θ
    have hsum_sp : ∀ z : Spacetime2,
        (∑ i : Fin 2, ∂_{spacetime2BasisSpatial i} (∂_{spacetime2BasisSpatial i} φ) z) =
          spacetimeTensor lapθ η z := fun z ↦ by
      simp_rw [hsp2, spacetimeTensor_apply, ← Finset.sum_mul]
      congr 1
      have hb : ∀ i : Fin 2,
          (EuclideanSpace.basisFun (Fin 2) ℝ) i = EuclideanSpace.single i (1 : ℝ) :=
        fun i ↦ EuclideanSpace.basisFun_apply (Fin 2) ℝ i
      have hlap : lapθ = ∑ i : Fin 2,
          ∂_{(EuclideanSpace.basisFun (Fin 2) ℝ) i}
            (∂_{(EuclideanSpace.basisFun (Fin 2) ℝ) i} θ) :=
        LineDeriv.laplacianCLM_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ) θ
      rw [Fin.sum_univ_two] at hlap ⊢
      have hval := congrArg (fun ψ : 𝓓((⊤ : Opens E2), ℝ) ↦ ψ z.fst) hlap
      simpa [add_apply, hb] using hval.symm
    simp_rw [sub_apply, FunLike.coe_sum, Finset.sum_apply, ht2, hsum_sp] at hwave
    have hint1 : Integrable (fun z : Spacetime2 ↦
        spacetimeTensor θ (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)) z * euclWave2PointSourceFun O z)
        volume := by
      simpa [smul_eq_mul] using
        (spacetimeTensor θ (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η))).integrable_smul
          ((locallyIntegrable_euclWave2PointSourceFun O).locallyIntegrableOn _)
    have hint2 : Integrable (fun z : Spacetime2 ↦
        spacetimeTensor lapθ η z * euclWave2PointSourceFun O z) volume := by
      simpa [smul_eq_mul] using (spacetimeTensor lapθ η).integrable_smul
        ((locallyIntegrable_euclWave2PointSourceFun O).locallyIntegrableOn _)
    have hsub_fn : (fun z : Spacetime2 ↦
        (spacetimeTensor θ (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)) z - spacetimeTensor lapθ η z) *
          euclWave2PointSourceFun O z) =
        fun z ↦ spacetimeTensor θ (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)) z * euclWave2PointSourceFun O z -
          spacetimeTensor lapθ η z * euclWave2PointSourceFun O z := by
      ext z; ring
    rw [hsub_fn, integral_sub hint1 hint2,
      integral_spacetimeTensor_mul_euclWave2PointSourceFun,
      integral_spacetimeTensor_mul_euclWave2PointSourceFun] at hwave
    have hlap_coe : ∀ y : E2, (lapθ : E2 → ℝ) y = Δ (θ : E2 → ℝ) y :=
      TestFunction.laplacianCLM_apply θ
    simp_rw [hlap_coe] at hwave
    exact (sub_eq_zero.mp hwave).symm

/-- For every source point `O ∈ ℝ²`, the free-space kernel `euclWave2PointSourceFun O` is a
variational retarded homogeneous Neumann wave Green's function on the whole plane
`⊤ : Opens (EuclideanSpace ℝ (Fin 2))`. -/
theorem isRetardedNeumannWaveGreen_euclWave2PointSourceFun (O : EuclideanSpace ℝ (Fin 2)) :
    IsRetardedNeumannWaveGreen ⊤ O (euclWave2PointSourceFun O) := by
  rw [isRetardedNeumannWaveGreen_iff]
  refine ⟨(locallyIntegrable_euclWave2PointSourceFun O).locallyIntegrableOn _,
    isPointwiseConsistentOn_euclWave2PointSourceFun O,
    fun x _ t ht ↦ euclWave2PointSourceFun_of_le ht.le,
    waveOp2Dist_neumannWaveDist_euclWave2PointSourceFun O, fun η ↦ ?_⟩
  let uη := temporalSmear η (euclWave2PointSourceFun O)
  let vη := temporalSmear (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)) (euclWave2PointSourceFun O)
  have hu_cd : ContDiff ℝ ∞ uη := contDiff_temporalSmear_euclWave2PointSourceFun O η
  have hu_cs : HasCompactSupport uη := hasCompactSupport_temporalSmear_euclWave2PointSourceFun O η
  have hv_cd : ContDiff ℝ ∞ vη := contDiff_temporalSmear_euclWave2PointSourceFun O _
  have hv_cs : HasCompactSupport vη := hasCompactSupport_temporalSmear_euclWave2PointSourceFun O _
  refine ⟨(hv_cd.continuous.memLp_of_hasCompactSupport hv_cs).restrict _, ?_⟩
  obtain ⟨w, hw_val, hw_grad, _, _⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := (volume : Measure E2)) (p := 2)
      (hu_cd.of_le (by simp)) hu_cs
  refine ⟨w, ae_restrict_of_ae hw_val, fun ψ ↦ ?_⟩
  have hinner_ae : (fun x : E2 ↦ ⟪W1p.gradient w x, W1p.gradient ψ x⟫) =ᵐ[
      volume.restrict ((⊤ : Opens E2) : Set E2)]
      fun x ↦ ⟪∇ uη x, W1p.gradient ψ x⟫ :=
    (ae_restrict_of_ae hw_grad).mono fun x hx ↦ by dsimp only; rw [hx]
  rw [MeasureTheory.L2.inner_def, integral_congr_ae hinner_ae]
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  let g : Fin 2 → E2 → ℝ := fun i x ↦ fderiv ℝ uη x (b i)
  have hg_cd : ∀ i, ContDiff ℝ ∞ (g i) := fun i ↦
    (hu_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hg_cs : ∀ i, HasCompactSupport (g i) := fun i ↦
    (hu_cs.fderiv ℝ).comp_left (g := fun L : E2 →L[ℝ] ℝ ↦ L (b i)) rfl
  have hg_lip : ∀ i, ∃ L, LipschitzWith L (g i) := fun i ↦
    ((hg_cd i).of_le (by simp)).lipschitzWith_of_hasCompactSupport (hg_cs i) one_ne_zero
  have hsum_inner : ∀ x : E2,
      ⟪∇ uη x, W1p.gradient ψ x⟫ = ∑ i : Fin 2, g i x * ⟪W1p.gradient ψ x, b i⟫ := fun x ↦ by
    rw [← b.sum_inner_mul_inner (∇ uη x) (W1p.gradient ψ x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_left, real_inner_comm (b i)]
  simp_rw [hsum_inner]
  rw [integral_finsetSum _ fun i _ ↦
    W1p.integrable_mul_inner_gradient ψ (hg_cd i).continuous (hg_cs i) (b i)]
  have hibp : ∀ i : Fin 2,
      (∫ x in ((⊤ : Opens E2) : Set E2), g i x * ⟪W1p.gradient ψ x, b i⟫) =
        -∫ x in ((⊤ : Opens E2) : Set E2), lineDeriv ℝ (g i) x (b i) * W1p.value ψ x := fun i ↦ by
    obtain ⟨L, hL⟩ := hg_lip i
    have h := W1p.setIntegral_lineDeriv_mul_value_eq_neg (by simp : (2 : ℝ≥0∞) ≠ ⊤) ψ hL (hg_cs i)
      (subset_univ _) (b i)
    linarith
  simp_rw [hibp, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ ↦
    W1p.integrable_lineDeriv_mul_value ψ (hg_lip i).choose_spec (hg_cs i) (b i)]
  have hsum_lap : ∀ x : E2,
      (∑ i : Fin 2, lineDeriv ℝ (g i) x (b i) * W1p.value ψ x) = vη x * W1p.value ψ x := fun x ↦ by
    rw [← Finset.sum_mul]; congr 1
    have hld : ∀ i : Fin 2, lineDeriv ℝ (g i) x (b i) =
        fderiv ℝ (fun y ↦ fderiv ℝ uη y (b i)) x (b i) := fun i ↦
      ((hg_cd i).differentiable (by simp) x).lineDeriv_eq_fderiv
    simp_rw [hld]
    rw [← laplacian_eq_sum_fderiv_fderiv_apply b
      ((hu_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)]
    exact laplacian_temporalSmear_euclWave2PointSourceFun O η x
  simp_rw [hsum_lap]
  exact neg_add_cancel _

end GlobalNeumannGreen

end PDE.CornerDiffraction

end
