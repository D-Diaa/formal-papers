/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticAtlas
public import TauCeti.Analysis.Sobolev.BesselPotential.Duality
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Plancherel Recursion and Integer-Order Diffeomorphism Pullbacks on `H^k`

This module establishes:
1. The Plancherel recursion `norm_toBesselPotentialSpaceCLM_add_one_sq` on Schwartz functions.
2. Compactly supported smooth diffeomorphism pullbacks (`LocalDiffeo`, `pullbackSchwartz`,
   `pullbackSobolevNat`, `pullbackSobolevNeg`, `pullbackSobolevInt`) on integer-order
   Bessel-potential spaces `H^k(ℝⁿ, ℂ^r)` for every `k : ℤ`, compatible with Sobolev inclusions.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Metric Module Real Set Topology FourierTransform
open scoped ContDiff ENNReal InnerProductSpace LineDeriv SchwartzMap BesselPotentialSpace
  RealInnerProductSpace

namespace TauCeti

open PaperLib.Geometry.IndexTheory

section PlancherelAndPullback

variable {n : ℕ}

/-- **Plancherel identity for `H^s` norms of Schwartz functions**:
`‖u‖_{H^s}² = ∫ (1 + ‖ξ‖²) ^ s * ‖𝓕 u ξ‖² dξ`. -/
theorem norm_toBesselPotentialSpaceCLM_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (s : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 =
      ∫ ξ : CoordinateSpace n, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2 := by
  have hmem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM]
  have h1 : (eLpNorm (fun ξ : CoordinateSpace n ↦
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume).toReal ^ 2 =
      ‖hmem.toLp‖ ^ 2 := by
    rw [Lp.norm_toLp]
  rw [h1, hmem.norm_toLp_sq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hs : s / 2 * (2 : ℕ) = s := by push_cast; ring
  rw [hs]

/-- **Plancherel recursion on Schwartz functions**:
`‖u‖_{H^{s+1}}² = ‖u‖_{H^s}² + (2π)⁻² ∑_j ‖∂_{e_j} u‖_{H^s}²`. -/
theorem norm_toBesselPotentialSpaceCLM_add_one_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (s : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 u‖ ^ 2 =
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 +
        (2 * π)⁻¹ ^ 2 * ∑ j : Fin n,
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
            (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2 := by
  have hint : ∀ (t : ℝ) (w : 𝓢(CoordinateSpace n, V)),
      Integrable (fun ξ : CoordinateSpace n ↦ (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 w ξ‖ ^ 2) := fun t w ↦ by
    have hmem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier t w 2
    refine (hmem.integrable_norm_pow two_ne_zero).congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have ht : t / 2 * (2 : ℕ) = t := by push_cast; ring
    rw [ht]
  have hint_fin : ∀ (S : Finset (Fin n)),
      Integrable (fun ξ : CoordinateSpace n ↦ ∑ j ∈ S,
        (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} u) ξ‖ ^ 2) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (hint s _).add ih
  have hint_sum : ∀ (S : Finset (Fin n)),
      ∫ ξ : CoordinateSpace n, ∑ j ∈ S,
        (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} u) ξ‖ ^ 2 =
      ∑ j ∈ S, ∫ ξ : CoordinateSpace n,
        (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} u) ξ‖ ^ 2 := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      simp_rw [Finset.sum_insert hj]
      rw [integral_add (hint s _) (hint_fin S), ih]
  rw [norm_toBesselPotentialSpaceCLM_sq (s + 1), norm_toBesselPotentialSpaceCLM_sq s]
  simp_rw [norm_toBesselPotentialSpaceCLM_sq s]
  rw [← hint_sum Finset.univ, ← integral_const_mul,
    ← integral_add (hint s u) ((hint_fin Finset.univ).const_mul _)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hder : ∀ j : Fin n,
      ‖𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} u) ξ‖ ^ 2 =
        (2 * π) ^ 2 * (ξ.ofLp j) ^ 2 * ‖𝓕 u ξ‖ ^ 2 := fun j ↦ by
    rw [SchwartzMap.fourier_lineDerivOp_apply, EuclideanSpace.inner_single_right, one_mul,
      starRingEnd_apply, star_trivial, norm_smul, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Complex.norm_I,
      Real.norm_of_nonneg pi_pos.le, mul_one, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  simp_rw [hder]
  have hsum_j :
      (2 * π)⁻¹ ^ 2 * ∑ j : Fin n,
        (1 + ‖ξ‖ ^ 2) ^ s * ((2 * π) ^ 2 * (ξ.ofLp j) ^ 2 * ‖𝓕 u ξ‖ ^ 2) =
      (1 + ‖ξ‖ ^ 2) ^ s * ‖ξ‖ ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by field_simp [hpi]
  rw [hsum_j, Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2), Real.rpow_one]
  ring

theorem norm_toBesselPotentialSpaceCLM_add_one_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (s : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 u‖ ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ +
        (2 * π)⁻¹ * ∑ j : Fin n,
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
            (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ := by
  set a := ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖
  set b := (2 * π)⁻¹ * ∑ j : Fin n,
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine le_of_sq_le_sq ?_ (add_nonneg ha hb)
  rw [norm_toBesselPotentialSpaceCLM_add_one_sq s u]
  have hsum_sq : ∑ j : Fin n,
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2 ≤
      (∑ j : Fin n,
        ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  have hmul : (2 * π)⁻¹ ^ 2 * ∑ j : Fin n,
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2 ≤
      b ^ 2 := by
    dsimp only [b]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
  have hcross : 0 ≤ 2 * a * b := by positivity
  linarith [add_sq a b]

private theorem le_mul_of_sq_eq_add_inv_sq_mul_sum {c x y : ℝ} {f : Fin n → ℝ}
    (hc : 0 < c) (hy : 0 ≤ y) (hsq : y ^ 2 = x ^ 2 + c⁻¹ ^ 2 * ∑ l : Fin n, (f l) ^ 2)
    (j : Fin n) : f j ≤ c * y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc.le hy)
  have hsingle : (f j) ^ 2 ≤ ∑ l : Fin n, (f l) ^ 2 :=
    Finset.single_le_sum (f := fun l ↦ (f l) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hmul : c ^ 2 * (c⁻¹ ^ 2 * ∑ l : Fin n, (f l) ^ 2) = ∑ l : Fin n, (f l) ^ 2 := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_mul]
  rw [mul_pow, hsq, mul_add, hmul]
  exact hsingle.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg c) (sq_nonneg x)))

theorem norm_toBesselPotentialSpaceCLM_lineDerivOp_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (s : ℝ) (j : Fin n)
    (u : 𝓢(CoordinateSpace n, V)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ≤
      (2 * π) * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 u‖ :=
  le_mul_of_sq_eq_add_inv_sq_mul_sum (by positivity) (norm_nonneg _)
    (norm_toBesselPotentialSpaceCLM_add_one_sq s u) j

private theorem norm_toBesselPotentialSpaceCLM_zero_sq {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℂ F'] [CompleteSpace F'] (w : 𝓢(CoordinateSpace n, F')) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2 w‖ ^ 2 = ∫ y, ‖w y‖ ^ 2 := by
  rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
    ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ((w.coeFn_toLp 2 volume).mono fun y hy ↦ ?_)
  dsimp only
  rw [hy]

/-- A smooth diffeomorphism between open subsets of `CoordinateSpace n`. -/
structure LocalDiffeo (n : ℕ) where
  /-- Open domain of the local diffeomorphism. -/
  source : Set (CoordinateSpace n)
  /-- Open codomain of the local diffeomorphism. -/
  target : Set (CoordinateSpace n)
  /-- Forward smooth map from `source` to `target`. -/
  toFun : CoordinateSpace n → CoordinateSpace n
  /-- Inverse smooth map from `target` to `source`. -/
  invFun : CoordinateSpace n → CoordinateSpace n
  isOpen_source : IsOpen source
  isOpen_target : IsOpen target
  mapsTo_toFun : Set.MapsTo toFun source target
  mapsTo_invFun : Set.MapsTo invFun target source
  leftInvOn : Set.LeftInvOn invFun toFun source
  rightInvOn : Set.RightInvOn invFun toFun target
  contDiffOn_toFun : ContDiffOn ℝ ∞ toFun source
  contDiffOn_invFun : ContDiffOn ℝ ∞ invFun target

/-- Inverse of a `LocalDiffeo`. -/
def LocalDiffeo.symm (φ : LocalDiffeo n) : LocalDiffeo n where
  source := φ.target
  target := φ.source
  toFun := φ.invFun
  invFun := φ.toFun
  isOpen_source := φ.isOpen_target
  isOpen_target := φ.isOpen_source
  mapsTo_toFun := φ.mapsTo_invFun
  mapsTo_invFun := φ.mapsTo_toFun
  leftInvOn := φ.rightInvOn
  rightInvOn := φ.leftInvOn
  contDiffOn_toFun := φ.contDiffOn_invFun
  contDiffOn_invFun := φ.contDiffOn_toFun

theorem LocalDiffeo.image_source (φ : LocalDiffeo n) :
    φ.toFun '' φ.source = φ.target := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩; exact φ.mapsTo_toFun hy
  · intro hz; exact ⟨φ.invFun z, φ.mapsTo_invFun hz, φ.rightInvOn hz⟩

theorem LocalDiffeo.det_fderiv_ne_zero (φ : LocalDiffeo n) {y : CoordinateSpace n}
    (hy : y ∈ φ.source) :
    (fderiv ℝ φ.toFun y).det ≠ 0 := by
  have hd1 : DifferentiableAt ℝ φ.toFun y :=
    (φ.contDiffOn_toFun.contDiffAt (φ.isOpen_source.mem_nhds hy)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ φ.invFun (φ.toFun y) :=
    (φ.contDiffOn_invFun.contDiffAt
      (φ.isOpen_target.mem_nhds (φ.mapsTo_toFun hy))).differentiableAt (by simp)
  have hev : (φ.invFun ∘ φ.toFun) =ᶠ[𝓝 y] id := by
    filter_upwards [φ.isOpen_source.mem_nhds hy] with z hz
    exact φ.leftInvOn hz
  have hcomp : (fderiv ℝ φ.invFun (φ.toFun y)).comp (fderiv ℝ φ.toFun y) =
      ContinuousLinearMap.id ℝ (CoordinateSpace n) := by
    rw [← fderiv_comp y hd2 hd1, hev.fderiv_eq, fderiv_id]
  intro h0
  have hdet := congrArg ContinuousLinearMap.det hcomp
  have hdet_id : (ContinuousLinearMap.id ℝ (CoordinateSpace n)).det = 1 := LinearMap.det_id
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    hdet_id] at hdet
  change (fderiv ℝ φ.invFun (φ.toFun y)).det * (fderiv ℝ φ.toFun y).det = 1 at hdet
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

theorem LocalDiffeo.contDiffAt_abs_det_fderiv (φ : LocalDiffeo n) {y : CoordinateSpace n}
    (hy : y ∈ φ.source) :
    ContDiffAt ℝ ∞ (fun z ↦ |(fderiv ℝ φ.toFun z).det|) y := by
  have hfd : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ φ.toFun z) y :=
    ((φ.contDiffOn_toFun.contDiffAt (φ.isOpen_source.mem_nhds hy)).fderiv_right (by simp))
  have hdet : ContDiffAt ℝ ∞ (fun z ↦ (fderiv ℝ φ.toFun z).det) y :=
    (contDiff_clm_det (n := n)).contDiffAt.comp y hfd
  have hne : (fderiv ℝ φ.toFun y).det ≠ 0 := φ.det_fderiv_ne_zero hy
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hev : (fun z ↦ |(fderiv ℝ φ.toFun z).det|) =ᶠ[𝓝 y]
        fun z ↦ -((fderiv ℝ φ.toFun z).det) := by
      filter_upwards [hdet.continuousAt.eventually (Iio_mem_nhds hneg)] with z hz
      exact abs_of_neg hz
    exact hdet.neg.congr_of_eventuallyEq hev
  · have hev : (fun z ↦ |(fderiv ℝ φ.toFun z).det|) =ᶠ[𝓝 y]
        fun z ↦ (fderiv ℝ φ.toFun z).det := by
      filter_upwards [hdet.continuousAt.eventually (Ioi_mem_nhds hpos)] with z hz
      exact abs_of_pos hz
    exact hdet.congr_of_eventuallyEq hev

/-- Compactly supported pullback of a Schwartz function `u` by `φ : LocalDiffeo n` with smooth
compactly supported operator weight `M` (`tsupport M ⊆ φ.source`). -/
def pullbackSchwartz {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (φ : LocalDiffeo n) (M : CoordinateSpace n → F₁ →L[ℂ] F₂)
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) (hMs : tsupport M ⊆ φ.source) :
    𝓢(CoordinateSpace n, F₁) →ₗ[ℂ] 𝓢(CoordinateSpace n, F₂) where
  toFun u :=
    have hsupp : HasCompactSupport (fun y ↦ M y (u (φ.toFun y))) :=
      HasCompactSupport.of_support_subset_isCompact hMc.isCompact fun y hy ↦ by
        refine subset_tsupport M fun h0 ↦ hy ?_
        simp [h0]
    have hsm : ContDiff ℝ ∞ (fun y ↦ M y (u (φ.toFun y))) := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ φ.source
      · have hM_y : ContDiffAt ℝ ∞ (fun z ↦ (M z).restrictScalars ℝ) y :=
          (ContinuousLinearMap.restrictScalarsL ℂ F₁ F₂ ℝ ℝ).contDiff.contDiffAt.comp y
            hM.contDiffAt
        have hu_y : ContDiffAt ℝ ∞ (fun z ↦ u (φ.toFun z)) y :=
          (u.smooth ⊤).contDiffAt.comp y
            (φ.contDiffOn_toFun.contDiffAt (φ.isOpen_source.mem_nhds hy))
        exact hM_y.clm_apply hu_y
      · have hnot : y ∉ tsupport M := fun h ↦ hy (hMs h)
        have hev : (fun z ↦ M z (u (φ.toFun z))) =ᶠ[𝓝 y] fun _ ↦ (0 : F₂) := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
          simp [hz]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    hsupp.toSchwartzMap hsm
  map_add' u₁ u₂ := by
    ext y
    simp [HasCompactSupport.toSchwartzMap_toFun]
  map_smul' c u := by
    ext y
    simp [HasCompactSupport.toSchwartzMap_toFun]

@[simp]
theorem pullbackSchwartz_apply {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (φ : LocalDiffeo n) (M : CoordinateSpace n → F₁ →L[ℂ] F₂)
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) (hMs : tsupport M ⊆ φ.source)
    (u : 𝓢(CoordinateSpace n, F₁)) (y : CoordinateSpace n) :
    pullbackSchwartz φ M hM hMc hMs u y = M y (u (φ.toFun y)) := by
  dsimp only [pullbackSchwartz, LinearMap.coe_mk, AddHom.coe_mk]
  exact HasCompactSupport.toSchwartzMap_toFun _ _ y

/-- Quantitative `H^k` (`k : ℕ`) bound for `pullbackSchwartz φ M`, proved by elementary induction
on `k` using change of variables at `k = 0` and Plancherel recursion + chain rule for
`k → k + 1`. -/
theorem exists_norm_pullbackSchwartz_le {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [InnerProductSpace ℂ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    [CompleteSpace F₂] (φ : LocalDiffeo n) (k : ℕ) :
    ∀ (M : CoordinateSpace n → F₁ →L[ℂ] F₂) (hM : ContDiff ℝ ∞ M)
      (hMc : HasCompactSupport M) (hMs : tsupport M ⊆ φ.source),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, F₁),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (pullbackSchwartz φ M hM hMc hMs u)‖ ≤
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ := by
  induction k with
  | zero =>
    intro M hM hMc hMs
    have hK_comp : IsCompact (tsupport M) := hMc.isCompact
    obtain ⟨CM, hCM⟩ := hK_comp.exists_bound_of_continuousOn hM.continuous.continuousOn
    have hinv_cont : ContinuousOn (fun y ↦ |(fderiv ℝ φ.toFun y).det|⁻¹) (tsupport M) := by
      refine ContinuousOn.inv₀ ?_ (fun y hy ↦ abs_ne_zero.mpr (φ.det_fderiv_ne_zero (hMs hy)))
      intro y hy
      exact (φ.contDiffAt_abs_det_fderiv (hMs hy)).continuousAt.continuousWithinAt
    obtain ⟨CJ, hCJ⟩ := hK_comp.exists_bound_of_continuousOn hinv_cont
    let C := max 0 CM * Real.sqrt (max 0 CJ)
    refine ⟨C, by positivity, fun u ↦ ?_⟩
    refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (norm_nonneg _))
    rw [Nat.cast_zero, mul_pow, norm_toBesselPotentialSpaceCLM_zero_sq,
      norm_toBesselPotentialSpaceCLM_zero_sq]
    have hC_sq : C ^ 2 = (max 0 CM) ^ 2 * max 0 CJ := by
      dsimp only [C]
      rw [mul_pow, Real.sq_sqrt (le_max_left 0 CJ)]
    rw [hC_sq]
    have hLHS_set : ∫ y, ‖pullbackSchwartz φ M hM hMc hMs u y‖ ^ 2 =
        ∫ y in φ.source, ‖M y (u (φ.toFun y))‖ ^ 2 := by
      rw [← integral_indicator φ.isOpen_source.measurableSet]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [pullbackSchwartz_apply]
      by_cases hy : y ∈ φ.source
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        have h0 : M y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hMs h)
        simp [h0]
    have hpt : ∀ y ∈ φ.source,
        ‖M y (u (φ.toFun y))‖ ^ 2 ≤
          ((max 0 CM) ^ 2 * max 0 CJ) * (|(fderiv ℝ φ.toFun y).det| * ‖u (φ.toFun y)‖ ^ 2) := by
      intro y hy
      by_cases hym : y ∈ tsupport M
      · have h1 : ‖M y‖ ≤ max 0 CM := (hCM y hym).trans (le_max_right 0 CM)
        have h2 : |(fderiv ℝ φ.toFun y).det|⁻¹ ≤ max 0 CJ := by
          have hb := hCJ y hym
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _))] at hb
          exact hb.trans (le_max_right 0 CJ)
        have hdet_pos : 0 < |(fderiv ℝ φ.toFun y).det| := abs_pos.mpr (φ.det_fderiv_ne_zero hy)
        have h3 : (1 : ℝ) ≤ max 0 CJ * |(fderiv ℝ φ.toFun y).det| := by
          have hmul := mul_le_mul_of_nonneg_right h2 hdet_pos.le
          rwa [inv_mul_cancel₀ hdet_pos.ne'] at hmul
        calc ‖M y (u (φ.toFun y))‖ ^ 2
            ≤ (‖M y‖ * ‖u (φ.toFun y)‖) ^ 2 := by gcongr; exact (M y).le_opNorm _
          _ = ‖M y‖ ^ 2 * ‖u (φ.toFun y)‖ ^ 2 := mul_pow _ _ _
          _ ≤ (max 0 CM) ^ 2 * ‖u (φ.toFun y)‖ ^ 2 := by gcongr
          _ ≤ (max 0 CM) ^ 2 * ((max 0 CJ * |(fderiv ℝ φ.toFun y).det|) * ‖u (φ.toFun y)‖ ^ 2) := by
              gcongr
              exact le_mul_of_one_le_left (sq_nonneg _) h3
          _ = _ := by ring
      · have h0 : M y = 0 := image_eq_zero_of_notMem_tsupport hym
        simp only [h0, zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
        positivity
    have hint_lhs : IntegrableOn (fun y ↦ ‖M y (u (φ.toFun y))‖ ^ 2) φ.source := by
      have h1 := ((pullbackSchwartz φ M hM hMc hMs u).memLp 2 volume).integrable_norm_pow
        two_ne_zero
      exact (h1.congr (.of_forall fun y ↦ by dsimp only; rw [pullbackSchwartz_apply])).integrableOn
    have hint_u : Integrable (fun z ↦ ‖u z‖ ^ 2) :=
      (u.memLp 2 volume).integrable_norm_pow two_ne_zero
    have hf' : ∀ y ∈ φ.source, HasFDerivWithinAt φ.toFun (fderiv ℝ φ.toFun y) φ.source y :=
      fun y hy ↦ ((φ.contDiffOn_toFun.contDiffAt
        (φ.isOpen_source.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
      φ.isOpen_source.measurableSet hf' φ.leftInvOn.injOn (fun z ↦ ‖u z‖ ^ 2)
    have hint_rhs : IntegrableOn (fun y ↦ |(fderiv ℝ φ.toFun y).det| * ‖u (φ.toFun y)‖ ^ 2)
        φ.source := by
      have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
        φ.isOpen_source.measurableSet hf' φ.leftInvOn.injOn (fun z ↦ ‖u z‖ ^ 2)).mp
        hint_u.integrableOn
      simpa [smul_eq_mul] using h1
    rw [hLHS_set]
    calc ∫ y in φ.source, ‖M y (u (φ.toFun y))‖ ^ 2
        ≤ ∫ y in φ.source, ((max 0 CM) ^ 2 * max 0 CJ) *
            (|(fderiv ℝ φ.toFun y).det| * ‖u (φ.toFun y)‖ ^ 2) :=
          setIntegral_mono_on hint_lhs (hint_rhs.const_mul _) φ.isOpen_source.measurableSet hpt
      _ = ((max 0 CM) ^ 2 * max 0 CJ) *
            ∫ y in φ.source, |(fderiv ℝ φ.toFun y).det| * ‖u (φ.toFun y)‖ ^ 2 :=
          integral_const_mul _ _
      _ = ((max 0 CM) ^ 2 * max 0 CJ) * ∫ z in φ.toFun '' φ.source, ‖u z‖ ^ 2 := by
          simp_rw [← smul_eq_mul]
          rw [← hcov]
      _ ≤ ((max 0 CM) ^ 2 * max 0 CJ) * ∫ z, ‖u z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint_u (.of_forall fun _ ↦ sq_nonneg _)) (by positivity)
  | succ k ih =>
    intro M hM hMc hMs
    obtain ⟨C0, hC0_nonneg, hC0⟩ := ih M hM hMc hMs
    let M0 (j : Fin n) : CoordinateSpace n → F₁ →L[ℂ] F₂ :=
      fun y ↦ fderiv ℝ M y (EuclideanSpace.single j (1 : ℝ))
    have hM0_sm : ∀ j, ContDiff ℝ ∞ (M0 j) := fun j ↦
      (ContinuousLinearMap.apply ℝ (F₁ →L[ℂ] F₂) (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
        (hM.fderiv_right (by simp))
    have hM0_ts : ∀ j, tsupport (M0 j) ⊆ tsupport M := fun j y hy ↦ by
      by_contra hnot
      have hev : M =ᶠ[𝓝 y] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hev0 : M0 j =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [hev.eventuallyEq_nhds] with z hz
        simp [M0, hz.fderiv_eq]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hev0) hy
    have hM0_c : ∀ j, HasCompactSupport (M0 j) := fun j ↦
      HasCompactSupport.of_support_subset_isCompact hMc.isCompact
        ((subset_tsupport _).trans (hM0_ts j))
    let Ml (j l : Fin n) : CoordinateSpace n → F₁ →L[ℂ] F₂ :=
      fun y ↦ φ.source.indicator
        (fun z ↦ (((fderiv ℝ φ.toFun z (EuclideanSpace.single j (1 : ℝ))).ofLp l : ℝ) : ℂ) • M z) y
    have hMl_sm : ∀ j l, ContDiff ℝ ∞ (Ml j l) := fun j l ↦ by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ φ.source
      · have hev : Ml j l =ᶠ[𝓝 y] fun z ↦
            (((fderiv ℝ φ.toFun z (EuclideanSpace.single j (1 : ℝ))).ofLp l : ℝ) : ℂ) • M z := by
          filter_upwards [φ.isOpen_source.mem_nhds hy] with z hz
          exact Set.indicator_of_mem hz _
        have hfd : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ φ.toFun z) y :=
          (φ.contDiffOn_toFun.contDiffAt (φ.isOpen_source.mem_nhds hy)).fderiv_right (by simp)
        have hvec : ContDiffAt ℝ ∞
            (fun z ↦ fderiv ℝ φ.toFun z (EuclideanSpace.single j (1 : ℝ))) y :=
          (ContinuousLinearMap.apply ℝ (CoordinateSpace n)
            (EuclideanSpace.single j (1 : ℝ))).contDiff.contDiffAt.comp y hfd
        have hsc : ContDiffAt ℝ ∞
            (fun z ↦ (((fderiv ℝ φ.toFun z (EuclideanSpace.single j (1 : ℝ))).ofLp l : ℝ) : ℂ)) y :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp y
            ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) l).contDiff.contDiffAt.comp y hvec)
        exact (hsc.smul hM.contDiffAt).congr_of_eventuallyEq hev
      · have hnot : y ∉ tsupport M := fun h ↦ hy (hMs h)
        have hev : Ml j l =ᶠ[𝓝 y] fun _ ↦ 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
          dsimp only [Ml]
          by_cases hzs : z ∈ φ.source
          · rw [Set.indicator_of_mem hzs, show M z = 0 from hz, smul_zero]
          · rw [Set.indicator_of_notMem hzs]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hMl_ts : ∀ j l, tsupport (Ml j l) ⊆ tsupport M := fun j l ↦
      closure_minimal (fun y hy ↦ subset_tsupport M fun h0 ↦ hy (by
        dsimp only [Ml]
        by_cases hys : y ∈ φ.source
        · rw [Set.indicator_of_mem hys, h0, smul_zero]
        · rw [Set.indicator_of_notMem hys])) (isClosed_tsupport M)
    have hMl_c : ∀ j l, HasCompactSupport (Ml j l) := fun j l ↦
      HasCompactSupport.of_support_subset_isCompact hMc.isCompact
        ((subset_tsupport _).trans (hMl_ts j l))
    have hchain : ∀ (j : Fin n) (u : 𝓢(CoordinateSpace n, F₁)),
        ∂_{EuclideanSpace.single j (1 : ℝ)} (pullbackSchwartz φ M hM hMc hMs u) =
          pullbackSchwartz φ (M0 j) (hM0_sm j) (hM0_c j) ((hM0_ts j).trans hMs) u +
            ∑ l : Fin n,
              pullbackSchwartz φ (Ml j l) (hMl_sm j l) (hMl_c j l) ((hMl_ts j l).trans hMs)
                (∂_{EuclideanSpace.single l (1 : ℝ)} u) := by
      intro j u
      ext y
      simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, add_apply, sum_apply,
        pullbackSchwartz_apply]
      by_cases hy : y ∈ φ.source
      · have hev : (pullbackSchwartz φ M hM hMc hMs u : CoordinateSpace n → F₂) =ᶠ[𝓝 y]
            fun z ↦ (M z).restrictScalars ℝ (u (φ.toFun z)) :=
          Filter.Eventually.of_forall fun z ↦ pullbackSchwartz_apply φ M hM hMc hMs u z
        have hM_fd : HasFDerivAt (fun z ↦ (M z).restrictScalars ℝ)
            ((ContinuousLinearMap.restrictScalarsL ℂ F₁ F₂ ℝ ℝ).comp (fderiv ℝ M y)) y :=
          (ContinuousLinearMap.restrictScalarsL ℂ F₁ F₂ ℝ ℝ).hasFDerivAt.comp y
            (hM.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        have hφ_fd : HasFDerivAt φ.toFun (fderiv ℝ φ.toFun y) y :=
          ((φ.contDiffOn_toFun.contDiffAt (φ.isOpen_source.mem_nhds hy)).differentiableAt
            (by simp)).hasFDerivAt
        have hu_fd : HasFDerivAt (fun z ↦ u (φ.toFun z))
            ((fderiv ℝ u (φ.toFun y)).comp (fderiv ℝ φ.toFun y)) y :=
          ((u.smooth ⊤).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp y hφ_fd
        have hprod := hM_fd.clm_apply hu_fd
        rw [hev.fderiv_eq, hprod.fderiv]
        simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.coe_restrictScalars']
        rw [add_comm]
        congr 1
        let w : CoordinateSpace n := fderiv ℝ φ.toFun y (EuclideanSpace.single j (1 : ℝ))
        have hw_sum : w = ∑ l : Fin n, w.ofLp l • EuclideanSpace.single l (1 : ℝ) := by
          ext l
          simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
        conv_lhs => rw [show fderiv ℝ φ.toFun y (EuclideanSpace.single j (1 : ℝ)) = w from rfl,
          hw_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Ml, Set.indicator_of_mem hy, smul_apply, map_smul, Complex.coe_smul]
        rw [← Complex.coe_smul (w.ofLp l), map_smul, Complex.coe_smul]
      · have hnot : y ∉ tsupport M := fun h ↦ hy (hMs h)
        have hev : (pullbackSchwartz φ M hM hMc hMs u : CoordinateSpace n → F₂) =ᶠ[𝓝 y]
            fun _ ↦ 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
          rw [pullbackSchwartz_apply, show M z = 0 from hz, zero_apply]
        rw [hev.fderiv_eq, fderiv_const_apply]
        have h00 : M0 j y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hM0_ts j h)
        have h0l : ∀ l, Ml j l y = 0 := fun l ↦
          image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hMl_ts j l h)
        simp [h00, h0l]
    have hC0j : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, F₁),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (pullbackSchwartz φ (M0 j) (hM0_sm j) (hM0_c j) ((hM0_ts j).trans hMs) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ := fun j ↦
      ih (M0 j) (hM0_sm j) (hM0_c j) ((hM0_ts j).trans hMs)
    choose D0 hD0_nonneg hD0 using hC0j
    have hClj : ∀ j l, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, F₁),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (pullbackSchwartz φ (Ml j l) (hMl_sm j l) (hMl_c j l) ((hMl_ts j l).trans hMs) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ := fun j l ↦
      ih (Ml j l) (hMl_sm j l) (hMl_c j l) ((hMl_ts j l).trans hMs)
    choose Dl hDl_nonneg hDl using hClj
    let C := C0 + (2 * π)⁻¹ * ∑ j : Fin n, (D0 j + (2 * π) * ∑ l : Fin n, Dl j l)
    have hC_nonneg : 0 ≤ C := add_nonneg hC0_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
        add_nonneg (hD0_nonneg j) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun l _ ↦ hDl_nonneg j l))))
    refine ⟨C, hC_nonneg, fun u ↦ ?_⟩
    have hinc_le : ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ≤
        ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ := by
      have h1 := BesselPotentialSpace.norm_inclusion_apply_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
        (SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u)
      rwa [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM] at h1
    have hder_bound : ∀ j : Fin n,
        ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (∂_{EuclideanSpace.single j (1 : ℝ)} (pullbackSchwartz φ M hM hMc hMs u))‖ ≤
        (D0 j + (2 * π) * ∑ l : Fin n, Dl j l) *
          ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ := fun j ↦ by
      rw [hchain j u, map_add, map_sum]
      calc ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 _ +
              ∑ l : Fin n, SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 _‖
          ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
              (pullbackSchwartz φ (M0 j) (hM0_sm j) (hM0_c j) ((hM0_ts j).trans hMs) u)‖ +
            ∑ l : Fin n, ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
              (pullbackSchwartz φ (Ml j l) (hMl_sm j l) (hMl_c j l) ((hMl_ts j l).trans hMs)
                (∂_{EuclideanSpace.single l (1 : ℝ)} u))‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ D0 j * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ +
            ∑ l : Fin n, Dl j l * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
              (∂_{EuclideanSpace.single l (1 : ℝ)} u)‖ :=
            add_le_add (hD0 j u) (Finset.sum_le_sum fun l _ ↦ hDl j l _)
        _ ≤ D0 j * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ +
            ∑ l : Fin n, Dl j l *
              ((2 * π) * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hinc_le (hD0_nonneg j))
              (Finset.sum_le_sum fun l _ ↦
                mul_le_mul_of_nonneg_left
                  (norm_toBesselPotentialSpaceCLM_lineDerivOp_le (k : ℝ) l u) (hDl_nonneg j l))
        _ = (D0 j + (2 * π) * ∑ l : Fin n, Dl j l) *
              ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ := by
            rw [add_mul, Finset.mul_sum, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Nat.cast_succ]
    calc ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 (pullbackSchwartz φ M hM hMc hMs u)‖
        ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (pullbackSchwartz φ M hM hMc hMs u)‖ +
          (2 * π)⁻¹ * ∑ j : Fin n,
            ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
              (∂_{EuclideanSpace.single j (1 : ℝ)} (pullbackSchwartz φ M hM hMc hMs u))‖ :=
          norm_toBesselPotentialSpaceCLM_add_one_le (k : ℝ) _
      _ ≤ C0 * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ +
          (2 * π)⁻¹ * ∑ j : Fin n,
            (D0 j + (2 * π) * ∑ l : Fin n, Dl j l) *
              ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ :=
          add_le_add ((hC0 u).trans (mul_le_mul_of_nonneg_left hinc_le hC0_nonneg))
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hder_bound j) (by positivity))
      _ = C * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ := by
          rw [← Finset.sum_mul]
          dsimp only [C]
          ring

/-- Bounded `H^k` (`k : ℕ`) extension of `pullbackSchwartz φ M`. -/
def pullbackSobolevNat {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [CompleteSpace F₁] [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    (φ : LocalDiffeo n) (M : CoordinateSpace n → F₁ →L[ℂ] F₂)
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) (hMs : tsupport M ⊆ φ.source) (k : ℕ) :
    H^{(k : ℝ)}(CoordinateSpace n, F₁) →L[ℂ] H^{(k : ℝ)}(CoordinateSpace n, F₂) :=
  ((SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2).toLinearMap.comp
    (pullbackSchwartz φ M hM hMc hMs)).extendOfNorm
    (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2).toLinearMap

@[simp]
theorem pullbackSobolevNat_toBesselPotentialSpaceCLM {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [InnerProductSpace ℂ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    [CompleteSpace F₂] (φ : LocalDiffeo n) (M : CoordinateSpace n → F₁ →L[ℂ] F₂)
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) (hMs : tsupport M ⊆ φ.source) (k : ℕ)
    (u : 𝓢(CoordinateSpace n, F₁)) :
    pullbackSobolevNat φ M hM hMc hMs k (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (pullbackSchwartz φ M hM hMc hMs u) := by
  obtain ⟨C, -, hC⟩ := exists_norm_pullbackSchwartz_le φ k M hM hMc hMs
  exact LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (s := (k : ℝ)) (p := 2) ENNReal.ofNat_ne_top)
    ⟨C, hC⟩ u

/-- Continuous dual transpose `Λ ↦ Λ ∘L T` on `StrongDual ℂ`. -/
def strongDualMap {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (T : E₁ →L[ℂ] E₂) :
    StrongDual ℂ E₂ →L[ℂ] StrongDual ℂ E₁ :=
  LinearMap.mkContinuous
    { toFun Λ := Λ.comp T
      map_add' Λ₁ Λ₂ := by ext x; simp
      map_smul' c Λ := by ext x; simp }
    ‖T‖ fun Λ ↦ by
      rw [mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le Λ T

@[simp]
theorem strongDualMap_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (T : E₁ →L[ℂ] E₂)
    (Λ : StrongDual ℂ E₂) (x : E₁) :
    strongDualMap T Λ x = Λ (T x) := rfl

/-- Complex-linear isometric identification `EuclideanSpace ℂ (Fin r) ≃ₗᵢ[ℂ] StrongDual ℂ _`
induced by the bilinear pairing `(v, w) ↦ ∑_a v_a w_a`. -/
def complexDualEquiv (r : ℕ) :
    EuclideanSpace ℂ (Fin r) ≃ₗᵢ[ℂ] StrongDual ℂ (EuclideanSpace ℂ (Fin r)) where
  toFun v := InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin r))
    (WithLp.toLp 2 fun a ↦ star (v.ofLp a))
  invFun Λ := WithLp.toLp 2 fun a ↦
    star (((InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin r))).symm Λ).ofLp a)
  map_add' v₁ v₂ := by
    have hadd : (WithLp.toLp 2 fun a ↦ star ((v₁ + v₂).ofLp a) : EuclideanSpace ℂ (Fin r)) =
        (WithLp.toLp 2 fun a ↦ star (v₁.ofLp a)) + (WithLp.toLp 2 fun a ↦ star (v₂.ofLp a)) := by
      ext a; simp
    rw [hadd, map_add]
  map_smul' c v := by
    have hsm : (WithLp.toLp 2 fun a ↦ star ((c • v).ofLp a) : EuclideanSpace ℂ (Fin r)) =
        star c • (WithLp.toLp 2 fun a ↦ star (v.ofLp a)) := by
      ext a; simp
    rw [hsm, map_smulₛₗ, starRingEnd_apply, star_star, RingHom.id_apply]
  left_inv v := by
    ext a
    simp
  right_inv Λ := by
    have h : (WithLp.toLp 2 fun a ↦
        star (star (((InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin r))).symm Λ).ofLp a)) :
          EuclideanSpace ℂ (Fin r)) =
      (InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin r))).symm Λ := by
      ext a; simp
    simp only [h, LinearIsometryEquiv.apply_symm_apply]
  norm_map' v := by
    change ‖InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin r))
      (WithLp.toLp 2 fun a ↦ star (v.ofLp a))‖ = ‖v‖
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ by simp

@[simp]
theorem complexDualEquiv_apply {r : ℕ} (v w : EuclideanSpace ℂ (Fin r)) :
    complexDualEquiv r v w = ∑ a : Fin r, v.ofLp a * w.ofLp a := by
  change InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin r))
    (WithLp.toLp 2 fun a ↦ star (v.ofLp a)) w = _
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- Bilinear transpose of `L : ℂ^{r₁} →L[ℂ] ℂ^{r₂}` with respect to `complexDualEquiv`. -/
def complexTranspose {r₁ r₂ : ℕ}
    (L : EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂)) :
    EuclideanSpace ℂ (Fin r₂) →L[ℂ] EuclideanSpace ℂ (Fin r₁) :=
  (complexDualEquiv r₁).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    strongDualMap L ∘L (complexDualEquiv r₂).toContinuousLinearEquiv.toContinuousLinearMap

theorem complexDualEquiv_complexTranspose {r₁ r₂ : ℕ}
    (L : EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂))
    (w : EuclideanSpace ℂ (Fin r₂)) (v : EuclideanSpace ℂ (Fin r₁)) :
    complexDualEquiv r₁ (complexTranspose L w) v = complexDualEquiv r₂ w (L v) := by
  dsimp only [complexTranspose]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.apply_symm_apply, strongDualMap_apply]

/-- Continuous linear map sending `L` to `complexTranspose L`. -/
def complexTransposeCLM (r₁ r₂ : ℕ) :
    (EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂)) →L[ℂ]
      (EuclideanSpace ℂ (Fin r₂) →L[ℂ] EuclideanSpace ℂ (Fin r₁)) :=
  LinearMap.mkContinuous
    { toFun := complexTranspose
      map_add' L₁ L₂ := by
        refine ContinuousLinearMap.ext fun w ↦ (complexDualEquiv r₁).injective ?_
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [add_apply, map_add, complexDualEquiv_complexTranspose]
      map_smul' c L := by
        refine ContinuousLinearMap.ext fun w ↦ (complexDualEquiv r₁).injective ?_
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [smul_apply, map_smul, complexDualEquiv_complexTranspose, RingHom.id_apply] }
    1 fun L ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun w ↦ ?_
      change ‖complexTranspose L w‖ ≤ ‖L‖ * ‖w‖
      rw [← (complexDualEquiv r₁).norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg L) (norm_nonneg w))
        fun v ↦ ?_
      rw [complexDualEquiv_complexTranspose]
      calc ‖complexDualEquiv r₂ w (L v)‖
          ≤ ‖complexDualEquiv r₂ w‖ * ‖L v‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖w‖ * ‖L v‖ := by rw [(complexDualEquiv r₂).norm_map]
        _ ≤ ‖w‖ * (‖L‖ * ‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg w)
        _ = ‖L‖ * ‖w‖ * ‖v‖ := by ring

@[simp]
theorem complexTransposeCLM_apply {r₁ r₂ : ℕ}
    (L : EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂)) :
    complexTransposeCLM r₁ r₂ L = complexTranspose L := rfl

/-- Bounded negative-order `H^{-m}` (`m : ℕ`) extension of `pullbackSchwartz φ M` via duality. -/
def pullbackSobolevNeg {r₁ r₂ : ℕ}
    (φ : LocalDiffeo n)
    (M : CoordinateSpace n → EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂))
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) (hMs : tsupport M ⊆ φ.source) (m : ℕ) :
    H^{-(m : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r₁)) →L[ℂ]
      H^{-(m : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r₂)) :=
  let Mtrans : CoordinateSpace n → EuclideanSpace ℂ (Fin r₂) →L[ℂ] EuclideanSpace ℂ (Fin r₁) :=
    fun z ↦ φ.target.indicator
      (fun w ↦ ((|(fderiv ℝ φ.invFun w).det| : ℝ) : ℂ) • complexTranspose (M (φ.invFun w))) z
  have hMt_ts : tsupport Mtrans ⊆ φ.toFun '' tsupport M := by
    refine closure_minimal (fun z hz ↦ ?_)
      (hMc.isCompact.image_of_continuousOn
        ((φ.contDiffOn_toFun.continuousOn).mono hMs)).isClosed
    by_cases hzt : z ∈ φ.target
    · rw [Function.mem_support] at hz
      dsimp only [Mtrans] at hz
      rw [Set.indicator_of_mem hzt] at hz
      have hne : M (φ.invFun z) ≠ 0 := by
        intro h0
        apply hz
        rw [← complexTransposeCLM_apply, h0, map_zero, smul_zero]
      exact ⟨φ.invFun z, subset_tsupport M hne, φ.rightInvOn hzt⟩
    · exfalso
      apply hz
      dsimp only [Mtrans]
      exact Set.indicator_of_notMem hzt _
  have hMt_sub : tsupport Mtrans ⊆ φ.symm.source :=
    hMt_ts.trans (by
      rintro z ⟨y, hy, rfl⟩
      exact φ.mapsTo_toFun (hMs hy))
  have hMt_c : HasCompactSupport Mtrans :=
    HasCompactSupport.of_support_subset_isCompact
      (hMc.isCompact.image_of_continuousOn ((φ.contDiffOn_toFun.continuousOn).mono hMs))
      ((subset_tsupport _).trans hMt_ts)
  have hMt_sm : ContDiff ℝ ∞ Mtrans := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzt : z ∈ φ.target
    · have hev : Mtrans =ᶠ[𝓝 z] fun w ↦
          ((|(fderiv ℝ φ.invFun w).det| : ℝ) : ℂ) •
            (complexTransposeCLM r₁ r₂).restrictScalars ℝ (M (φ.invFun w)) := by
        filter_upwards [φ.isOpen_target.mem_nhds hzt] with w hw
        dsimp only [Mtrans]
        rw [Set.indicator_of_mem hw]
        rfl
      have hdet : ContDiffAt ℝ ∞ (fun w ↦ ((|(fderiv ℝ φ.invFun w).det| : ℝ) : ℂ)) z :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp z (φ.symm.contDiffAt_abs_det_fderiv hzt)
      have hinv : ContDiffAt ℝ ∞ φ.invFun z :=
        φ.contDiffOn_invFun.contDiffAt (φ.isOpen_target.mem_nhds hzt)
      have hMT : ContDiffAt ℝ ∞
          (fun w ↦ (complexTransposeCLM r₁ r₂).restrictScalars ℝ (M (φ.invFun w))) z :=
        ((complexTransposeCLM r₁ r₂).restrictScalars ℝ).contDiff.contDiffAt.comp z
          (hM.contDiffAt.comp z hinv)
      exact (hdet.smul hMT).congr_of_eventuallyEq hev
    · have hnot : z ∉ tsupport Mtrans := fun h ↦ hzt (hMt_sub h)
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hnot)
  let Tadj := pullbackSobolevNat φ.symm Mtrans hMt_sm hMt_c hMt_sub m
  (BesselPotentialSpace.postcomp (CoordinateSpace n) (-(m : ℝ)) 2
      (complexDualEquiv r₂).symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
    (BesselPotentialSpace.dualEquiv (E := CoordinateSpace n)
      (F := EuclideanSpace ℂ (Fin r₂)) (m : ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
      ∘L
    strongDualMap Tadj ∘L
    (BesselPotentialSpace.dualEquiv (E := CoordinateSpace n)
      (F := EuclideanSpace ℂ (Fin r₁)) (m : ℝ)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (BesselPotentialSpace.postcomp (CoordinateSpace n) (-(m : ℝ)) 2
      (complexDualEquiv r₁).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem pullbackSobolevNeg_toBesselPotentialSpaceCLM {r₁ r₂ : ℕ}
    (φ : LocalDiffeo n)
    (M : CoordinateSpace n → EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂))
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) (hMs : tsupport M ⊆ φ.source) (m : ℕ)
    (u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r₁))) :
    pullbackSobolevNeg φ M hM hMc hMs m (SchwartzMap.toBesselPotentialSpaceCLM (-(m : ℝ)) 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (-(m : ℝ)) 2 (pullbackSchwartz φ M hM hMc hMs u) := by
  have hpost_inj : Function.Injective
      (BesselPotentialSpace.postcomp (CoordinateSpace n) (-(m : ℝ)) 2
        (complexDualEquiv r₂).toContinuousLinearEquiv.toContinuousLinearMap) := by
    intro a b hab
    have h1 := congrArg (BesselPotentialSpace.postcomp (CoordinateSpace n) (-(m : ℝ)) 2
      (complexDualEquiv r₂).symm.toContinuousLinearEquiv.toContinuousLinearMap) hab
    refine BesselPotentialSpace.ext (ContinuousLinearMap.ext fun ψ ↦ ?_)
    change a.toDistr ψ = b.toDistr ψ
    have h2 := congrArg (fun x ↦ x.toDistr ψ) h1
    rw [BesselPotentialSpace.toDistr_postcomp_apply,
      BesselPotentialSpace.toDistr_postcomp_apply] at h2
    simpa using h2
  apply hpost_inj
  apply (BesselPotentialSpace.dualEquiv (E := CoordinateSpace n)
    (F := EuclideanSpace ℂ (Fin r₂)) (m : ℝ)).injective
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun ψ ↦ ?_
  have hcancel : ∀ x : H^{-(m : ℝ)}(CoordinateSpace n, StrongDual ℂ (EuclideanSpace ℂ (Fin r₂))),
      BesselPotentialSpace.postcomp (CoordinateSpace n) (-(m : ℝ)) 2
        (complexDualEquiv r₂).toContinuousLinearEquiv.toContinuousLinearMap
        (BesselPotentialSpace.postcomp (CoordinateSpace n) (-(m : ℝ)) 2
          (complexDualEquiv r₂).symm.toContinuousLinearEquiv.toContinuousLinearMap x) = x :=
    fun x ↦ by
      refine BesselPotentialSpace.ext (ContinuousLinearMap.ext fun φ' ↦ ?_)
      change (BesselPotentialSpace.postcomp (CoordinateSpace n) (-(m : ℝ)) 2
        (complexDualEquiv r₂).toContinuousLinearEquiv.toContinuousLinearMap
        (BesselPotentialSpace.postcomp (CoordinateSpace n) (-(m : ℝ)) 2
          (complexDualEquiv r₂).symm.toContinuousLinearEquiv.toContinuousLinearMap x)).toDistr φ' =
        x.toDistr φ'
      rw [BesselPotentialSpace.toDistr_postcomp_apply,
        BesselPotentialSpace.toDistr_postcomp_apply]
      simp
  rw [pullbackSobolevNeg]
  simp only [ContinuousLinearMap.comp_apply, hcancel,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply, strongDualMap_apply,
    pullbackSobolevNat_toBesselPotentialSpaceCLM,
    ← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM,
    BesselPotentialSpace.dualEquiv_toBesselPotentialSpaceCLM]
  simp only [SchwartzMap.postcompCLM_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, pullbackSchwartz_apply]
  have hLHS : ∫ z, complexDualEquiv r₁ (u z)
      (φ.target.indicator (fun w ↦ ((|(fderiv ℝ φ.invFun w).det| : ℝ) : ℂ) •
        complexTranspose (M (φ.invFun w))) z (ψ (φ.invFun z))) =
      ∫ z in φ.target, |(fderiv ℝ φ.invFun z).det| •
        complexDualEquiv r₂ (ψ (φ.invFun z)) (M (φ.invFun z) (u z)) := by
    rw [← integral_indicator φ.isOpen_target.measurableSet]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hzt : z ∈ φ.target
    · rw [Set.indicator_of_mem hzt, Set.indicator_of_mem hzt, smul_apply,
        map_smul, Complex.coe_smul]
      congr 1
      have hsym : ∀ (a b : EuclideanSpace ℂ (Fin r₁)),
          complexDualEquiv r₁ a b = complexDualEquiv r₁ b a := fun a b ↦ by
        simp only [complexDualEquiv_apply]
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hsym, complexDualEquiv_complexTranspose]
    · rw [Set.indicator_of_notMem hzt, Set.indicator_of_notMem hzt, zero_apply, map_zero]
  have hRHS : ∫ y, complexDualEquiv r₂ (M y (u (φ.toFun y))) (ψ y) =
      ∫ y in φ.source, complexDualEquiv r₂ (ψ y) (M y (u (φ.toFun y))) := by
    rw [← integral_indicator φ.isOpen_source.measurableSet]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hys : y ∈ φ.source
    · rw [Set.indicator_of_mem hys]
      simp only [complexDualEquiv_apply]
      refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    · rw [Set.indicator_of_notMem hys]
      have h0 : M y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hys (hMs h)
      simp [h0]
  dsimp only [LocalDiffeo.symm]
  rw [hLHS, hRHS]
  have hf' : ∀ z ∈ φ.target, HasFDerivWithinAt φ.invFun (fderiv ℝ φ.invFun z) φ.target z :=
    fun z hz ↦ ((φ.contDiffOn_invFun.contDiffAt
      (φ.isOpen_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
    φ.isOpen_target.measurableSet hf' φ.rightInvOn.injOn
    (fun y ↦ complexDualEquiv r₂ (ψ y) (M y (u (φ.toFun y))))
  have himg : φ.invFun '' φ.target = φ.source := φ.symm.image_source
  rw [himg] at hcov
  rw [hcov]
  refine setIntegral_congr_fun φ.isOpen_target.measurableSet fun z hz ↦ ?_
  rw [φ.rightInvOn hz]

/-- Bounded integer-order `H^k` (`k : ℤ`) extension of `pullbackSchwartz φ M` for all `k : ℤ`. -/
def pullbackSobolevInt {r₁ r₂ : ℕ}
    (φ : LocalDiffeo n)
    (M : CoordinateSpace n → EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂))
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) (hMs : tsupport M ⊆ φ.source) :
    (k : ℤ) →
      H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r₁)) →L[ℂ]
        H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r₂))
  | Int.ofNat m =>
    BesselPotentialSpace.inclusion (by simp) ∘L
      pullbackSobolevNat φ M hM hMc hMs m ∘L
      BesselPotentialSpace.inclusion (by simp)
  | Int.negSucc m =>
    BesselPotentialSpace.inclusion (by push_cast; linarith) ∘L
      pullbackSobolevNeg φ M hM hMc hMs (m + 1) ∘L
      BesselPotentialSpace.inclusion (by push_cast; linarith)

@[simp]
theorem pullbackSobolevInt_toBesselPotentialSpaceCLM {r₁ r₂ : ℕ}
    (φ : LocalDiffeo n)
    (M : CoordinateSpace n → EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂))
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) (hMs : tsupport M ⊆ φ.source)
    (k : ℤ) (u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r₁))) :
    pullbackSobolevInt φ M hM hMc hMs k (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (pullbackSchwartz φ M hM hMc hMs u) := by
  cases k with
  | ofNat m =>
    dsimp only [pullbackSobolevInt]
    simp only [ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      pullbackSobolevNat_toBesselPotentialSpaceCLM]
  | negSucc m =>
    dsimp only [pullbackSobolevInt]
    simp only [ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      pullbackSobolevNeg_toBesselPotentialSpaceCLM]

/-- Naturality of `pullbackSobolevInt` with respect to Sobolev inclusions `H^{k₂} ↪ H^{k₁}`. -/
theorem inclusion_comp_pullbackSobolevInt {r₁ r₂ : ℕ}
    (φ : LocalDiffeo n)
    (M : CoordinateSpace n → EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂))
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) (hMs : tsupport M ⊆ φ.source)
    {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    BesselPotentialSpace.inclusion (Int.cast_le.mpr hk) ∘L
        pullbackSobolevInt φ M hM hMc hMs k₂ =
      pullbackSobolevInt φ M hM hMc hMs k₁ ∘L
        BesselPotentialSpace.inclusion (Int.cast_le.mpr hk) := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  simp

end PlancherelAndPullback

end TauCeti
