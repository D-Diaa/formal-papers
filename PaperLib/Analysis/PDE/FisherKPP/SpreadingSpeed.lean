/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FisherKPP.CauchySymmetry
public import PaperLib.Analysis.PDE.FisherKPP.TravelingWave
public import PaperLib.Geometry.Euclidean.HausdorffOpening

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

/-!
# Aronson--Weinberger Spreading Speeds for the Fisher--KPP Cauchy Problem

This module establishes the Aronson--Weinberger (1978) asymptotic spreading-speed bounds for the
canonical Fisher--KPP Cauchy solution operator `TauCeti.PDE.kppSol` on `EuclideanSpace ℝ (Fin N)`
for every positive dimension `N > 0` and every `C¹([0, 1])` Fisher--KPP nonlinearity `f`.

* `kppSol_ball_invasion_lower`: for a ball indicator `h • 1_{B(0, δ)}` with `h ∈ (0, 1]` and
  `δ > 0`, and any speed `0 ≤ c < kppMinimalSpeed f`, the solution converges uniformly to `1`
  on `{‖x‖ ≤ c t}` as `t → ∞`.
* `kppSol_uniform_invasion_lower` and `kppSol_uniform_invasion_lower_infDist`: uniform lower
  invasion on `{x | d(x, posDistInterior U δ) ≤ c t}` whenever `u₀ ≥ h` a.e. on `U`.
* `kppSol_uniform_spreading_upper` and `kppSol_uniform_spreading_upper_infDist`: uniform upper
  spreading bound `kppSol f u₀ t x ≤ ε` on `{x | c t ≤ d(x, U)}` for any `c > kppMinimalSpeed f`
  whenever `u₀ = 0` a.e. outside `U`.
* `logistic_planar_ball_spreading_witness`: concrete non-vacuity witness on `ℝ²` with logistic
  nonlinearity `s ↦ s * (1 - s)` and `U = Metric.ball 0 2`.

## Main declarations

* `TauCeti.PDE.kppSol_ball_invasion_lower`
* `TauCeti.PDE.kppSol_uniform_invasion_lower`
* `TauCeti.PDE.kppSol_uniform_invasion_lower_infDist`
* `TauCeti.PDE.kppSol_uniform_spreading_upper`
* `TauCeti.PDE.kppSol_uniform_spreading_upper_infDist`
* `TauCeti.PDE.logistic_planar_ball_spreading_witness`

## Source correspondence

* Aronson--Weinberger ball invasion lower bound: `TauCeti.PDE.kppSol_ball_invasion_lower`.
* Uniform spreading speeds (`\label{pro:uniformspreading}`):
  `TauCeti.PDE.kppSol_uniform_invasion_lower`,
  `TauCeti.PDE.kppSol_uniform_invasion_lower_infDist`,
  `TauCeti.PDE.kppSol_uniform_spreading_upper`,
  `TauCeti.PDE.kppSol_uniform_spreading_upper_infDist`.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution NNReal RealInnerProductSpace

/-! ### Common Cauchy-problem and isometry helpers -/

section Helpers

variable {N : ℕ}

private def transIso (a : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) ≃ᵢ EuclideanSpace ℝ (Fin N) where
  toEquiv := Equiv.addRight a
  isometry_toFun := isometry_add_right a

private lemma transIso_apply (a x : EuclideanSpace ℝ (Fin N)) : transIso a x = x + a := rfl

private lemma kppSol_translate {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hu₀_m : AEStronglyMeasurable u₀ volume)
    (hu₀_I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (a : EuclideanSpace ℝ (Fin N))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin N)) :
    kppSol f (fun z ↦ u₀ (z + a)) t x = kppSol f u₀ t (x + a) :=
  kppSol_comp_isometry hf hu₀_m hu₀_I (transIso a) ht x

private lemma kppSol_ae_Icc_eq {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hu₀_m : AEStronglyMeasurable u₀ volume)
    (hu₀_I : ∀ᵐ x, u₀ x ∈ Icc (0 : ℝ) 1) :
    let u₀' : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (projIcc (0 : ℝ) 1 zero_le_one (u₀ x) : ℝ)
    AEStronglyMeasurable u₀' volume ∧
      (∀ x, u₀' x ∈ Icc (0 : ℝ) 1) ∧
      (u₀ =ᵐ[volume] u₀') ∧
      (∀ t > 0, ∀ x, kppSol f u₀ t x = kppSol f u₀' t x) := by
  let u₀' : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (projIcc (0 : ℝ) 1 zero_le_one (u₀ x) : ℝ)
  have hu₀'_m : AEStronglyMeasurable u₀' volume :=
    (continuous_subtype_val.comp continuous_projIcc).comp_aestronglyMeasurable hu₀_m
  have hu₀'_I : ∀ x, u₀' x ∈ Icc (0 : ℝ) 1 := fun x ↦ (projIcc 0 1 zero_le_one (u₀ x)).2
  have hae : u₀ =ᵐ[volume] u₀' := hu₀_I.mono fun x hx ↦ by
    change u₀ x = (projIcc (0 : ℝ) 1 zero_le_one (u₀ x) : ℝ)
    rw [projIcc_of_mem zero_le_one hx]
  have hsol : IsFisherKPPSolution f u₀ (kppSol f u₀') :=
    (isFisherKPPSolution_kppSol hf hu₀'_m hu₀'_I).congr_ae hae.symm
  refine ⟨hu₀'_m, hu₀'_I, hae, fun t ht x ↦ ?_⟩
  exact (eq_kppSol_of_isFisherKPPSolution hf hsol ht x).symm

private lemma continuous_eval_time {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t) :
    Continuous (u t) := by
  simpa [Function.comp_def] using
    hu.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨ht, mem_univ y⟩

private lemma exists_linearIsometryEquiv_single_eq (hN : 0 < N)
    {e : EuclideanSpace ℝ (Fin N)} (he : ‖e‖ = 1) :
    ∃ R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
      R (EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)) = e := by
  let b0 : Fin N := ⟨0, hN⟩
  have hE_orth :
      Orthonormal ℝ (({b0} : Set (Fin N)).domRestrict fun i ↦ if i = b0 then e else 0) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_singleton_iff] at hi hj
    subst hi hj
    simp [he]
  obtain ⟨b, hb0⟩ := hE_orth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hb0_eq : b b0 = e := by simpa using hb0 b0 (mem_singleton b0)
  let R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.basisFun (Fin N) ℝ).equiv b (Equiv.refl (Fin N))
  refine ⟨R, ?_⟩
  have h0 : EuclideanSpace.single b0 (1 : ℝ) = (EuclideanSpace.basisFun (Fin N) ℝ) b0 :=
    (EuclideanSpace.basisFun_apply (Fin N) ℝ b0).symm
  dsimp only [R]
  rw [h0, OrthonormalBasis.equiv_apply_basis]
  exact hb0_eq

private lemma deriv_nonpos_of_isMinOn_Icc {g : ℝ → ℝ} {a t g' : ℝ}
    (hat : a < t) (hmin : ∀ s ∈ Icc a t, g t ≤ g s) (hg : HasDerivAt g g' t) :
    g' ≤ 0 := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hg
  have hlt : Tendsto (fun s ↦ (g s - g t) / (s - t)) (𝓝[<] t) (𝓝 g') := by
    refine (hslope.mono_left (nhdsWithin_mono t fun x hx ↦ ne_of_lt hx)).congr fun x ↦ ?_
    simp [slope_def_field]
  refine le_of_tendsto hlt ?_
  filter_upwards [Ioo_mem_nhdsLT hat] with s hs
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin s ⟨hs.1.le, hs.2.le⟩))
    (sub_neg.mpr hs.2).le

end Helpers

/-! ### Step A: Principal-eigenfunction moving barrier and positive floor -/

section BallInvasionStepA

private def kppSubBarrier {N : ℕ} (hN : 0 < N) (c' L : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.exp (-(c' / 2) * y ⟨0, hN⟩) * ∏ i : Fin N, Real.cos ((Real.pi / (2 * L)) * y i)

private lemma kppSubBarrier_zero {N : ℕ} (hN : 0 < N) (c' L : ℝ) :
    kppSubBarrier hN c' L 0 = 1 := by
  simp [kppSubBarrier]

private lemma contDiff_kppSubBarrier {N : ℕ} (hN : 0 < N) (c' L : ℝ) :
    ContDiff ℝ 2 (kppSubBarrier hN c' L) := by
  have hcoord : ∀ i : Fin N, ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ y i) := fun i ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff).of_le le_top
  have hexp : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-(c' / 2) * y ⟨0, hN⟩)) :=
    (contDiff_const.mul (hcoord ⟨0, hN⟩)).exp
  have hprod : ∀ s : Finset (Fin N), ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ∏ i ∈ s, Real.cos ((Real.pi / (2 * L)) * y i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [contDiff_const]
    | insert i s hi ih =>
        simpa [Finset.prod_insert hi] using ((contDiff_const.mul (hcoord i)).cos).mul ih
  exact hexp.mul (hprod Finset.univ)

private lemma kppSubBarrier_pos {N : ℕ} (hN : 0 < N) {c' L : ℝ} (hL : 0 < L)
    {y : EuclideanSpace ℝ (Fin N)} (hy : ∀ i, |y i| < L) :
    0 < kppSubBarrier hN c' L y := by
  refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ ↦ Real.cos_pos_of_mem_Ioo ?_)
  have hpi : 0 < Real.pi / (2 * L) := by positivity
  have h1 := abs_lt.mp (hy i)
  have hdiv : Real.pi / (2 * L) * L = Real.pi / 2 := by field_simp [hL.ne']
  constructor <;> nlinarith

private lemma kppSubBarrier_le {N : ℕ} (hN : 0 < N) {c' c₁ L : ℝ} (hL : 0 < L)
    (hc'0 : 0 ≤ c') (hc'1 : c' ≤ c₁) {y : EuclideanSpace ℝ (Fin N)} (hy : ∀ i, |y i| ≤ L) :
    kppSubBarrier hN c' L y ≤ Real.exp ((c₁ / 2) * L) := by
  have hcos_nn : ∀ i : Fin N, 0 ≤ Real.cos ((Real.pi / (2 * L)) * y i) := fun i ↦ by
    refine Real.cos_nonneg_of_mem_Icc ?_
    have hpi : 0 < Real.pi / (2 * L) := by positivity
    have h1 := abs_le.mp (hy i)
    have hdiv : Real.pi / (2 * L) * L = Real.pi / 2 := by field_simp [hL.ne']
    constructor <;> nlinarith
  have hprod_le : ∀ s : Finset (Fin N),
      0 ≤ ∏ i ∈ s, Real.cos ((Real.pi / (2 * L)) * y i) ∧
        ∏ i ∈ s, Real.cos ((Real.pi / (2 * L)) * y i) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        rw [Finset.prod_insert hi]
        exact ⟨mul_nonneg (hcos_nn i) ih.1,
          (mul_le_mul (Real.cos_le_one _) ih.2 ih.1 zero_le_one).trans_eq (one_mul 1)⟩
  have h0 : -(c' / 2) * y ⟨0, hN⟩ ≤ (c₁ / 2) * L := by
    have h1 := (abs_le.mp (hy ⟨0, hN⟩)).1
    nlinarith
  calc kppSubBarrier hN c' L y
      ≤ Real.exp (-(c' / 2) * y ⟨0, hN⟩) * 1 :=
        mul_le_mul_of_nonneg_left (hprod_le Finset.univ).2 (Real.exp_pos _).le
    _ = Real.exp (-(c' / 2) * y ⟨0, hN⟩) := mul_one _
    _ ≤ Real.exp ((c₁ / 2) * L) := Real.exp_le_exp.mpr h0

private lemma kppSubBarrier_eq_zero_of_abs_eq {N : ℕ} (hN : 0 < N) {c' L : ℝ} (hL : 0 < L)
    {y : EuclideanSpace ℝ (Fin N)} {i : Fin N} (hi : |y i| = L) :
    kppSubBarrier hN c' L y = 0 := by
  have hcos : Real.cos ((Real.pi / (2 * L)) * y i) = 0 := by
    rcases abs_eq hL.le |>.mp hi with h | h <;> rw [h]
    · rw [show Real.pi / (2 * L) * L = Real.pi / 2 by field_simp [hL.ne'], Real.cos_pi_div_two]
    · rw [show Real.pi / (2 * L) * (-L) = -(Real.pi / 2) by field_simp [hL.ne'],
        Real.cos_neg, Real.cos_pi_div_two]
  have hprod : ∏ j : Fin N, Real.cos ((Real.pi / (2 * L)) * y j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hcos
  simp [kppSubBarrier, hprod]

private lemma hasDerivAt_exp_mul_cos (a κ r : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (a * s) * Real.cos (κ * s))
      (a * (Real.exp (a * r) * Real.cos (κ * r)) -
        κ * (Real.exp (a * r) * Real.sin (κ * r))) r := by
  have h1 : HasDerivAt (fun s ↦ Real.exp (a * s)) (Real.exp (a * r) * a) r := by
    simpa [mul_comm] using ((hasDerivAt_id r).const_mul a).exp
  have h2 : HasDerivAt (fun s ↦ Real.cos (κ * s)) (-Real.sin (κ * r) * κ) r := by
    simpa [mul_comm] using ((hasDerivAt_id r).const_mul κ).cos
  convert h1.mul h2 using 1
  ring

private lemma hasDerivAt_exp_mul_sin (a κ r : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (a * s) * Real.sin (κ * s))
      (a * (Real.exp (a * r) * Real.sin (κ * r)) +
        κ * (Real.exp (a * r) * Real.cos (κ * r))) r := by
  have h1 : HasDerivAt (fun s ↦ Real.exp (a * s)) (Real.exp (a * r) * a) r := by
    simpa [mul_comm] using ((hasDerivAt_id r).const_mul a).exp
  have h2 : HasDerivAt (fun s ↦ Real.sin (κ * s)) (Real.cos (κ * r) * κ) r := by
    simpa [mul_comm] using ((hasDerivAt_id r).const_mul κ).sin
  convert h1.mul h2 using 1
  ring

private lemma laplacian_add_fderiv_kppSubBarrier {N : ℕ} (hN : 0 < N) (c' L : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    Δ (kppSubBarrier hN c' L) y +
        c' * fderiv ℝ (kppSubBarrier hN c' L) y (EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)) =
      -(c' ^ 2 / 4 + (N : ℝ) * (Real.pi / (2 * L)) ^ 2) * kppSubBarrier hN c' L y := by
  let b0 : Fin N := ⟨0, hN⟩
  let κ : ℝ := Real.pi / (2 * L)
  let a : ℝ := -(c' / 2)
  let φ : Fin N → ℝ → ℝ := fun i r ↦
    if i = b0 then Real.exp (a * r) * Real.cos (κ * r) else Real.cos (κ * r)
  have hw_eq : ∀ z : EuclideanSpace ℝ (Fin N),
      kppSubBarrier hN c' L z = ∏ i : Fin N, φ i (z i) := by
    intro z
    rw [kppSubBarrier, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b0)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i ↦ φ i (z i)) (Finset.mem_univ b0)]
    have hrest : ∏ i ∈ Finset.univ.erase b0, Real.cos (κ * z i) =
        ∏ i ∈ Finset.univ.erase b0, φ i (z i) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [φ, (Finset.mem_erase.mp hi).1]
    simp only [φ, ↓reduceIte, a, κ, b0]
    rw [hrest, mul_assoc]
  have hw_cd : ContDiff ℝ 2 (kppSubBarrier hN c' L) := contDiff_kppSubBarrier hN c' L
  have hw_diff : Differentiable ℝ (kppSubBarrier hN c' L) := hw_cd.differentiable (by norm_num)
  have hw'_diff : Differentiable ℝ (fderiv ℝ (kppSubBarrier hN c' L)) :=
    (hw_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hslice_eq : ∀ (k : Fin N) (t : ℝ),
      kppSubBarrier hN c' L (y + t • EuclideanSpace.single k (1 : ℝ)) =
        (∏ i ∈ Finset.univ.erase k, φ i (y i)) * φ k (y k + t) := by
    intro k t
    rw [hw_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hcoord_k : (y + t • EuclideanSpace.single k (1 : ℝ)) k = y k + t := by simp
    have hrest : ∏ i ∈ Finset.univ.erase k, φ i ((y + t • EuclideanSpace.single k (1 : ℝ)) i) =
        ∏ i ∈ Finset.univ.erase k, φ i (y i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [hik]
    rw [hcoord_k, hrest, mul_comm]
  have hderiv1 : ∀ (k : Fin N) (t : ℝ),
      fderiv ℝ (kppSubBarrier hN c' L) (y + t • EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single k (1 : ℝ)) =
        (∏ i ∈ Finset.univ.erase k, φ i (y i)) * deriv (φ k) (y k + t) := by
    intro k t
    have hpath : HasDerivAt (fun s : ℝ ↦ y + s • EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ)) t := by
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add y
    have hlhs : HasDerivAt
        (fun s : ℝ ↦ kppSubBarrier hN c' L (y + s • EuclideanSpace.single k (1 : ℝ)))
        (fderiv ℝ (kppSubBarrier hN c' L) (y + t • EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single k (1 : ℝ))) t :=
      (hw_diff _).hasFDerivAt.comp_hasDerivAt t hpath
    have hφ_diff : Differentiable ℝ (φ k) := by
      intro r
      dsimp only [φ]
      split_ifs
      · exact (hasDerivAt_exp_mul_cos a κ r).differentiableAt
      · exact (((hasDerivAt_id r).const_mul κ).cos).differentiableAt
    have hrhs : HasDerivAt
        (fun s : ℝ ↦ (∏ i ∈ Finset.univ.erase k, φ i (y i)) * φ k (y k + s))
        ((∏ i ∈ Finset.univ.erase k, φ i (y i)) * deriv (φ k) (y k + t)) t := by
      have harg : HasDerivAt (fun s : ℝ ↦ φ k (y k + s)) (deriv (φ k) (y k + t)) t := by
        simpa [Function.comp_def] using
          (hφ_diff (y k + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add (y k))
      exact harg.const_mul _
    exact hlhs.unique (hrhs.congr_of_eventuallyEq (Eventually.of_forall (hslice_eq k)))
  have hfderiv_b0 :
      fderiv ℝ (kppSubBarrier hN c' L) y (EuclideanSpace.single b0 (1 : ℝ)) =
        (∏ i ∈ Finset.univ.erase b0, φ i (y i)) * deriv (φ b0) (y b0) := by
    simpa using hderiv1 b0 0
  have hderiv2 : ∀ k : Fin N,
      fderiv ℝ (fun z ↦ fderiv ℝ (kppSubBarrier hN c' L) z (EuclideanSpace.single k (1 : ℝ))) y
          (EuclideanSpace.single k (1 : ℝ)) =
        (∏ i ∈ Finset.univ.erase k, φ i (y i)) * deriv (deriv (φ k)) (y k) := by
    intro k
    have hpath : HasDerivAt (fun s : ℝ ↦ y + s • EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ)) (0 : ℝ) := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add y
    have hfw' : HasFDerivAt
        (fun z ↦ fderiv ℝ (kppSubBarrier hN c' L) z (EuclideanSpace.single k (1 : ℝ)))
        (fderiv ℝ (fun z ↦ fderiv ℝ (kppSubBarrier hN c' L) z (EuclideanSpace.single k (1 : ℝ))) y)
        (y + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
      rw [zero_smul, add_zero]
      exact (hw'_diff.clm_apply (differentiable_const _) y).hasFDerivAt
    have hlhs : HasDerivAt
        (fun s : ℝ ↦ fderiv ℝ (kppSubBarrier hN c' L) (y + s • EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single k (1 : ℝ)))
        (fderiv ℝ (fun z ↦ fderiv ℝ (kppSubBarrier hN c' L) z (EuclideanSpace.single k (1 : ℝ))) y
          (EuclideanSpace.single k (1 : ℝ))) (0 : ℝ) := by
      simpa [Function.comp_def] using hfw'.comp_hasDerivAt (0 : ℝ) hpath
    have hφ'_diff : Differentiable ℝ (deriv (φ k)) := by
      intro r
      dsimp only [φ]
      split_ifs
      · have hfn : deriv (fun s ↦ Real.exp (a * s) * Real.cos (κ * s)) =
            fun s ↦ a * (Real.exp (a * s) * Real.cos (κ * s)) -
              κ * (Real.exp (a * s) * Real.sin (κ * s)) :=
          funext fun s ↦ (hasDerivAt_exp_mul_cos a κ s).deriv
        rw [hfn]
        exact (((hasDerivAt_exp_mul_cos a κ r).const_mul a).sub
          ((hasDerivAt_exp_mul_sin a κ r).const_mul κ)).differentiableAt
      · have hfn : deriv (fun s ↦ Real.cos (κ * s)) = fun s ↦ -κ * Real.sin (κ * s) :=
          funext fun s ↦ by
            simp [mul_comm, neg_mul]
        rw [hfn]
        exact (((hasDerivAt_id r).const_mul κ).sin.const_mul (-κ)).differentiableAt
    have hrhs : HasDerivAt
        (fun s : ℝ ↦ (∏ i ∈ Finset.univ.erase k, φ i (y i)) * deriv (φ k) (y k + s))
        ((∏ i ∈ Finset.univ.erase k, φ i (y i)) * deriv (deriv (φ k)) (y k)) (0 : ℝ) := by
      have harg : HasDerivAt (fun s : ℝ ↦ deriv (φ k) (y k + s))
          (deriv (deriv (φ k)) (y k)) (0 : ℝ) := by
        simpa [Function.comp_def] using
          (hφ'_diff (y k + 0)).hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (y k))
      exact harg.const_mul _
    exact hlhs.unique (hrhs.congr_of_eventuallyEq (Eventually.of_forall (hderiv1 k)))
  have hlap : Δ (kppSubBarrier hN c' L) y =
      ∑ k : Fin N, (∏ i ∈ Finset.univ.erase k, φ i (y i)) * deriv (deriv (φ k)) (y k) := by
    rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin N) ℝ) (hw'_diff y)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [EuclideanSpace.basisFun_apply]
    exact hderiv2 k
  have hode_b0 : ∀ r, deriv (deriv (φ b0)) r + c' * deriv (φ b0) r =
      -(c' ^ 2 / 4 + κ ^ 2) * φ b0 r := fun r ↦ by
    have hd1 : deriv (φ b0) = fun s ↦ a * (Real.exp (a * s) * Real.cos (κ * s)) -
        κ * (Real.exp (a * s) * Real.sin (κ * s)) :=
      funext fun s ↦ by simp only [φ, ↓reduceIte]; exact (hasDerivAt_exp_mul_cos a κ s).deriv
    have hd2 : deriv (deriv (φ b0)) r =
        a * (a * (Real.exp (a * r) * Real.cos (κ * r)) -
          κ * (Real.exp (a * r) * Real.sin (κ * r))) -
        κ * (a * (Real.exp (a * r) * Real.sin (κ * r)) +
          κ * (Real.exp (a * r) * Real.cos (κ * r))) := by
      rw [hd1]
      exact (((hasDerivAt_exp_mul_cos a κ r).const_mul a).sub
        ((hasDerivAt_exp_mul_sin a κ r).const_mul κ)).deriv
    rw [hd2, congrFun hd1 r]
    simp only [φ, ↓reduceIte, a]
    ring
  have hode_ne : ∀ k ≠ b0, ∀ r, deriv (deriv (φ k)) r = -κ ^ 2 * φ k r := fun k hk r ↦ by
    have hd1 : deriv (φ k) = fun s ↦ -κ * Real.sin (κ * s) := funext fun s ↦ by
      simp [φ, hk, mul_comm, neg_mul]
    have hd2 : deriv (deriv (φ k)) r = -κ * (Real.cos (κ * r) * κ) := by
      rw [hd1]
      simp [mul_comm]
    rw [hd2]
    simp only [φ, hk, ↓reduceIte]
    ring
  have hterm_b0 : (∏ i ∈ Finset.univ.erase b0, φ i (y i)) *
      (deriv (deriv (φ b0)) (y b0) + c' * deriv (φ b0) (y b0)) =
      -(c' ^ 2 / 4 + κ ^ 2) * kppSubBarrier hN c' L y := by
    rw [hode_b0 (y b0), hw_eq,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ φ i (y i)) (Finset.mem_univ b0)]
    ring
  have hterm_ne : ∀ k ∈ Finset.univ.erase b0,
      (∏ i ∈ Finset.univ.erase k, φ i (y i)) * deriv (deriv (φ k)) (y k) =
        -κ ^ 2 * kppSubBarrier hN c' L y := fun k hk ↦ by
    rw [hode_ne k (Finset.mem_erase.mp hk).1 (y k), hw_eq,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ φ i (y i)) (Finset.mem_univ k)]
    ring
  rw [hlap, hfderiv_b0, ← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
  calc (∏ i ∈ Finset.univ.erase b0, φ i (y i)) * deriv (deriv (φ b0)) (y b0) +
        (∑ k ∈ Finset.univ.erase b0,
          (∏ i ∈ Finset.univ.erase k, φ i (y i)) * deriv (deriv (φ k)) (y k)) +
        c' * ((∏ i ∈ Finset.univ.erase b0, φ i (y i)) * deriv (φ b0) (y b0))
      = (∏ i ∈ Finset.univ.erase b0, φ i (y i)) *
          (deriv (deriv (φ b0)) (y b0) + c' * deriv (φ b0) (y b0)) +
        ∑ k ∈ Finset.univ.erase b0,
          (∏ i ∈ Finset.univ.erase k, φ i (y i)) * deriv (deriv (φ k)) (y k) := by ring
    _ = -(c' ^ 2 / 4 + κ ^ 2) * kppSubBarrier hN c' L y +
          ∑ _ ∈ Finset.univ.erase b0, (-κ ^ 2 * kppSubBarrier hN c' L y) := by
        rw [hterm_b0, Finset.sum_congr rfl hterm_ne]
    _ = -(c' ^ 2 / 4 + (N : ℝ) * κ ^ 2) * kppSubBarrier hN c' L y := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hNcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hN
        linear_combination -(κ ^ 2 * kppSubBarrier hN c' L y) * hNcast

private lemma kppSol_ball_floor_stepA {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hu₀_m : AEStronglyMeasurable u₀ volume)
    (hu₀_I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) {h δ c₁ : ℝ} (hh0 : 0 < h) (hδ : 0 < δ)
    (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < kppMinimalSpeed f)
    (hu₀_ball : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) δ, h ≤ u₀ y) :
    ∃ α > 0, α < 1 ∧ ∀ t > 1, ∀ x : EuclideanSpace ℝ (Fin N),
      ‖x‖ ≤ c₁ * (t - 1) → α ≤ kppSol f u₀ t x := by
  have hu := isFisherKPPSolution_kppSol hf hu₀_m hu₀_I
  have hsq_lt : c₁ ^ 2 / 4 < kppDerivZero f := by
    have h4 : kppMinimalSpeed f ^ 2 = 4 * kppDerivZero f :=
      kppMinimalSpeed_sq hf.derivWithin_pos.le
    have hsq : c₁ ^ 2 < kppMinimalSpeed f ^ 2 := by nlinarith [hc₁_pos, hc₁_lt]
    linarith
  set γ : ℝ := (c₁ ^ 2 / 4 + kppDerivZero f) / 2
  have hγ_gt : c₁ ^ 2 / 4 < γ := by dsimp only [γ]; linarith
  have hγ_pos : 0 < γ := (by positivity : 0 ≤ c₁ ^ 2 / 4).trans_lt hγ_gt
  have hγ_lt : γ < kppDerivZero f := by dsimp only [γ]; linarith
  obtain ⟨η, hη_pos, hη_div⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hf.tendsto_div_nhdsGT_zero)
    (kppDerivZero f - γ) (sub_pos.mpr hγ_lt)
  set η₀ : ℝ := min (η / 2) (1 / 2)
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hη_pos) (by norm_num)
  have hη₀_lt1 : η₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hf_ge : ∀ s ∈ Icc (0 : ℝ) η₀, γ * s ≤ kppExt f s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [mul_zero, kppExt_of_mem_Icc (left_mem_Icc.mpr zero_le_one), hf.map_zero]
    · have hs1 : s ≤ 1 := hs.2.trans hη₀_lt1.le
      rw [kppExt_of_mem_Icc ⟨hs.1, hs1⟩]
      have hdist : dist s 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
        exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη_pos))
      have hdiff := hη_div hs_pos hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      have hdiv : γ < f s / s := by linarith
      exact (le_div_iff₀ hs_pos).mp hdiv.le
  set L : ℝ := Real.pi * Real.sqrt ((N : ℝ) / (γ - c₁ ^ 2 / 4)) + 1
  have hL_pos : 0 < L := by positivity
  have hL_eig : (N : ℝ) * (Real.pi / (2 * L)) ^ 2 + c₁ ^ 2 / 4 < γ := by
    have hgap : 0 < γ - c₁ ^ 2 / 4 := sub_pos.mpr hγ_gt
    have hsq_r : Real.pi * Real.sqrt ((N : ℝ) / (γ - c₁ ^ 2 / 4)) < L := by
      dsimp only [L]; linarith
    have hnonneg_r : 0 ≤ Real.pi * Real.sqrt ((N : ℝ) / (γ - c₁ ^ 2 / 4)) := by positivity
    have hsq1 : Real.pi ^ 2 * ((N : ℝ) / (γ - c₁ ^ 2 / 4)) < L ^ 2 := by
      have h2 := mul_self_lt_mul_self hnonneg_r hsq_r
      rw [show (Real.pi * Real.sqrt ((N : ℝ) / (γ - c₁ ^ 2 / 4))) *
            (Real.pi * Real.sqrt ((N : ℝ) / (γ - c₁ ^ 2 / 4))) =
            Real.pi ^ 2 * (Real.sqrt ((N : ℝ) / (γ - c₁ ^ 2 / 4)) ^ 2) by ring,
        Real.sq_sqrt (by positivity)] at h2
      nlinarith
    have hsq2 : (N : ℝ) * Real.pi ^ 2 < (γ - c₁ ^ 2 / 4) * (4 * L ^ 2) := by
      have h3 := mul_lt_mul_of_pos_left hsq1 hgap
      have h4 : (γ - c₁ ^ 2 / 4) * (Real.pi ^ 2 * ((N : ℝ) / (γ - c₁ ^ 2 / 4))) =
          (N : ℝ) * Real.pi ^ 2 := by
        rw [← mul_assoc, mul_comm (γ - c₁ ^ 2 / 4) (Real.pi ^ 2), mul_assoc,
          mul_div_cancel₀ _ hgap.ne', mul_comm]
      nlinarith [sq_pos_of_pos hL_pos]
    have hdiv : (N : ℝ) * (Real.pi / (2 * L)) ^ 2 < γ - c₁ ^ 2 / 4 := by
      rw [show (N : ℝ) * (Real.pi / (2 * L)) ^ 2 = (N : ℝ) * Real.pi ^ 2 / (4 * L ^ 2) by
          field_simp; ring,
        div_lt_iff₀ (by positivity)]
      exact hsq2
    linarith
  have hu1_pos : ∀ y : EuclideanSpace ℝ (Fin N), 0 < kppSol f u₀ 1 y := fun y ↦
    kppSol_strict_pos_of_pos_on_ball hf hu₀_m hu₀_I hδ hh0
      (ae_restrict_of_forall_mem measurableSet_ball hu₀_ball) one_pos y
  have hu1_cont : Continuous (kppSol f u₀ 1) := continuous_eval_time hu.continuousOn one_pos
  set Rball : ℝ := L * Real.sqrt N
  have hRball_nn : 0 ≤ Rball := by positivity
  obtain ⟨y_min, -, hy_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) Rball).exists_isMinOn
      ⟨0, mem_closedBall_self hRball_nn⟩ hu1_cont.continuousOn
  set m₁ : ℝ := kppSol f u₀ 1 y_min
  have hm₁_pos : 0 < m₁ := hu1_pos y_min
  set α : ℝ := min η₀ m₁ * Real.exp (-((c₁ / 2) * L))
  have hα_pos : 0 < α := mul_pos (lt_min hη₀_pos hm₁_pos) (Real.exp_pos _)
  have hα_exp : α * Real.exp ((c₁ / 2) * L) = min η₀ m₁ := by
    dsimp only [α]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hα_lt1 : α < 1 := by
    have h1 : Real.exp (-((c₁ / 2) * L)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : min η₀ m₁ ≤ η₀ := min_le_left _ _
    nlinarith [lt_min hη₀_pos hm₁_pos, hη₀_lt1]
  refine ⟨α, hα_pos, hα_lt1, fun T hT x hx ↦ ?_⟩
  let b0 : Fin N := ⟨0, hN⟩
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single b0 (1 : ℝ)
  let e : EuclideanSpace ℝ (Fin N) := if x = 0 then e₀ else ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    by_cases hx0 : x = 0
    · simp [e, e₀, hx0]
    · simp only [e, hx0, ↓reduceIte]
      exact norm_smul_inv_norm hx0
  let c' : ℝ := if x = 0 then 0 else ‖x‖ / (T - 1)
  have hc'0 : 0 ≤ c' := by
    by_cases hx0 : x = 0
    · simp [c', hx0]
    · simp only [c', hx0, ↓reduceIte]
      exact div_nonneg (norm_nonneg _) (sub_pos.mpr hT).le
  have hc'1 : c' ≤ c₁ := by
    by_cases hx0 : x = 0
    · simp [c', hx0, hc₁_pos.le]
    · simp only [c', hx0, ↓reduceIte]
      exact (div_le_iff₀ (sub_pos.mpr hT)).mpr hx
  have hcx : (c' * (T - 1)) • e = x := by
    by_cases hx0 : x = 0
    · simp [c', hx0]
    · have hT1 : T - 1 ≠ 0 := (sub_pos.mpr hT).ne'
      simp only [c', e, hx0, ↓reduceIte]
      rw [div_mul_cancel₀ _ hT1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_single_eq hN he
  have hR_e0 : R e₀ = e := hR
  let w : EuclideanSpace ℝ (Fin N) → ℝ := kppSubBarrier hN c' L
  let K_L : Set (EuclideanSpace ℝ (Fin N)) := {y | ∀ i : Fin N, |y i| ≤ L}
  let Q_L : Set (EuclideanSpace ℝ (Fin N)) := {y | ∀ i : Fin N, |y i| < L}
  have hQ_open : IsOpen Q_L := by
    have h_eq : Q_L = ⋂ i : Fin N, (fun y : EuclideanSpace ℝ (Fin N) ↦ |y i|) ⁻¹' Iio L := by
      ext y; simp [Q_L]
    rw [h_eq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Iio.preimage ((EuclideanSpace.proj i).continuous.abs)
  have hQ_sub : Q_L ⊆ K_L := fun _ hy i ↦ (hy i).le
  have hK_ball : K_L ⊆ closedBall 0 Rball := fun y hy ↦ by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖y‖ ^ 2 ≤ Rball ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin N, ‖y i‖ ^ 2
          ≤ ∑ _ : Fin N, L ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs]
            exact sq_le_sq' (abs_le.mp (hy i)).1 (abs_le.mp (hy i)).2
        _ = (N : ℝ) * L ^ 2 := by simp
        _ = (L * Real.sqrt N) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
    nlinarith [norm_nonneg y, hRball_nn]
  have hK_closed : IsClosed K_L := by
    have h_eq : K_L = ⋂ i : Fin N, (fun y : EuclideanSpace ℝ (Fin N) ↦ |y i|) ⁻¹' Iic L := by
      ext y; simp [K_L]
    rw [h_eq]
    exact isClosed_iInter fun i ↦ isClosed_Iic.preimage ((EuclideanSpace.proj i).continuous.abs)
  have hK_compact : IsCompact K_L :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) Rball).of_isClosed_subset hK_closed hK_ball
  let z : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s y ↦
    Real.exp (-γ * s) * (kppSol f u₀ s (R (y + (c' * (s - 1)) • e₀)) - α * w y)
  have hz_cont : ContinuousOn (Function.uncurry z) (Icc 1 T ×ˢ K_L) := by
    have hmap : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (p.1, R (p.2 + (c' * (p.1 - 1)) • e₀))) :=
      continuous_fst.prodMk
        (R.continuous.comp (continuous_snd.add
          ((continuous_const.mul (continuous_fst.sub continuous_const)).smul continuous_const)))
    have hu_comp : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        kppSol f u₀ p.1 (R (p.2 + (c' * (p.1 - 1)) • e₀))) (Icc 1 T ×ˢ K_L) :=
      hu.continuousOn.comp hmap.continuousOn fun ⟨s, y⟩ ⟨hs, _⟩ ↦
        ⟨lt_of_lt_of_le zero_lt_one hs.1, mem_univ _⟩
    have hexp_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ Real.exp (-γ * p.1) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    have hw_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ α * w p.2 :=
      continuous_const.mul ((contDiff_kppSubBarrier hN c' L).continuous.comp continuous_snd)
    exact (hexp_cont.continuousOn).mul (hu_comp.sub hw_cont.continuousOn)
  have hcyl_compact : IsCompact (Icc 1 T ×ˢ K_L) := isCompact_Icc.prod hK_compact
  have h0_mem : (0 : EuclideanSpace ℝ (Fin N)) ∈ K_L := fun i ↦ by simp [hL_pos.le]
  have h10_mem : (1, (0 : EuclideanSpace ℝ (Fin N))) ∈ Icc 1 T ×ˢ K_L :=
    ⟨⟨le_rfl, hT.le⟩, h0_mem⟩
  obtain ⟨⟨t, y⟩, hty_mem, hty_min⟩ := hcyl_compact.exists_isMinOn ⟨(1, 0), h10_mem⟩ hz_cont
  have hmin_nonneg : 0 ≤ z t y := by
    by_contra hneg
    push Not at hneg
    have ht_gt : 1 < t := by
      refine lt_of_le_of_ne hty_mem.1.1 fun ht1 ↦ ?_
      have hz1 : 0 ≤ z 1 y := by
        have hRy : R (y + (c' * (1 - 1)) • e₀) ∈
            closedBall (0 : EuclideanSpace ℝ (Fin N)) Rball := by
          simp only [sub_self, mul_zero, zero_smul, add_zero, mem_closedBall_zero_iff, R.norm_map]
          exact mem_closedBall_zero_iff.mp (hK_ball hty_mem.2)
        have h1 : m₁ ≤ kppSol f u₀ 1 (R (y + (c' * (1 - 1)) • e₀)) := hy_min hRy
        have h2 : α * w y ≤ m₁ :=
          ((mul_le_mul_of_nonneg_left (kppSubBarrier_le hN hL_pos hc'0 hc'1 hty_mem.2)
            hα_pos.le).trans_eq hα_exp).trans (min_le_right _ _)
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (h2.trans h1))
      linarith [ht1 ▸ hneg]
    have hy_in : y ∈ Q_L := by
      intro i
      refine lt_of_le_of_ne (hty_mem.2 i) fun hi ↦ ?_
      have hw0 : w y = 0 := kppSubBarrier_eq_zero_of_abs_eq hN hL_pos hi
      have hu_nn : 0 ≤ kppSol f u₀ t (R (y + (c' * (t - 1)) • e₀)) :=
        (hu.mem_Icc (zero_lt_one.trans ht_gt) _).1
      have hzy : 0 ≤ z t y := by
        dsimp only [z]
        rw [hw0, mul_zero, sub_zero]
        exact mul_nonneg (Real.exp_pos _).le hu_nn
      linarith
    let x₀ : EuclideanSpace ℝ (Fin N) := R (y + (c' * (t - 1)) • e₀)
    have hspatial_min : IsLocalMin
        (fun y' ↦ kppSol f u₀ t (R (y' + (c' * (t - 1)) • e₀)) - α * w y') y := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [hQ_open.mem_nhds hy_in] with y' hy'
      have hle : z t y ≤ z t y' := hty_min (a := (t, y')) ⟨hty_mem.1, hQ_sub hy'⟩
      dsimp only [z] at hle
      exact (mul_le_mul_iff_right₀ (Real.exp_pos (-γ * t))).mp hle
    have hspatial_cd : ContDiffAt ℝ 2
        (fun y' ↦ kppSol f u₀ t (R (y' + (c' * (t - 1)) • e₀)) - α * w y') y := by
      have hu_t_cd : ContDiffAt ℝ 2 (kppSol f u₀ t) x₀ :=
        hu.contDiffAt_space (zero_lt_one.trans ht_gt) x₀
      have haff : ContDiffAt ℝ 2 (fun y' ↦ R (y' + (c' * (t - 1)) • e₀)) y :=
        (R.contDiff.comp (contDiff_id.add contDiff_const)).contDiffAt
      exact (hu_t_cd.comp y haff).sub
        (contDiffAt_const.mul (contDiff_kppSubBarrier hN c' L).contDiffAt)
    have hlap_ge : α * Δ w y ≤ Δ (kppSol f u₀ t) x₀ := by
      have h0 : 0 ≤ Δ (fun y' ↦ kppSol f u₀ t (R (y' + (c' * (t - 1)) • e₀)) - α * w y') y :=
        laplacian_nonneg_of_isLocalMin hspatial_cd hspatial_min
      have hcd1 : ContDiffAt ℝ 2 (fun y' ↦ kppSol f u₀ t (R (y' + (c' * (t - 1)) • e₀))) y :=
        (hu.contDiffAt_space (zero_lt_one.trans ht_gt) x₀).comp y
          (R.contDiff.comp (contDiff_id.add contDiff_const)).contDiffAt
      have hcd2 : ContDiffAt ℝ 2 (fun y' ↦ α * w y') y :=
        contDiffAt_const.mul (contDiff_kppSubBarrier hN c' L).contDiffAt
      have hsub := hcd1.laplacian_sub hcd2
      have hlap_u : Δ (fun y' ↦ kppSol f u₀ t (R (y' + (c' * (t - 1)) • e₀))) y =
          Δ (kppSol f u₀ t) x₀ := by
        have hcomp : (fun y' ↦ kppSol f u₀ t (R (y' + (c' * (t - 1)) • e₀))) =
            (fun z ↦ (kppSol f u₀ t ∘ R) (z + (c' * (t - 1)) • e₀)) := rfl
        rw [hcomp, congrFun (laplacian_comp_add_right (kppSol f u₀ t ∘ R) ((c' * (t - 1)) • e₀)) y,
          congrFun (laplacian_comp_linearIsometryEquiv_right R (kppSol f u₀ t)) _]
        rfl
      have hlap_w : Δ (fun y' ↦ α * w y') y = α * Δ w y := by
        change Δ (α • w) y = α * Δ w y
        rw [laplacian_smul α (contDiff_kppSubBarrier hN c' L).contDiffAt, smul_eq_mul]
      change 0 ≤ Δ ((fun y' ↦ kppSol f u₀ t (R (y' + (c' * (t - 1)) • e₀))) -
        fun y' ↦ α * w y') y at h0
      rw [hsub, hlap_u, hlap_w] at h0
      linarith
    let ypath : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ y + (c' * (t - s)) • e₀
    have hypath_cont : Continuous ypath :=
      continuous_const.add
        ((continuous_const.mul (continuous_const.sub continuous_id)).smul continuous_const)
    have hypath_t : ypath t = y := by simp [ypath]
    have hnhds : ∀ᶠ s in 𝓝 t, ypath s ∈ Q_L :=
      hypath_cont.continuousAt.eventually (by rw [hypath_t]; exact hQ_open.mem_nhds hy_in)
    obtain ⟨δt, hδt_pos, hball_t⟩ := Metric.eventually_nhds_iff.mp hnhds
    let a : ℝ := max 1 (t - δt / 2)
    have hat : a < t := max_lt ht_gt (by linarith)
    let g : ℝ → ℝ := fun s ↦ Real.exp (-γ * s) * (kppSol f u₀ s x₀ - α * w (ypath s))
    have hg_min : ∀ s ∈ Icc a t, g t ≤ g s := fun s hs ↦ by
      have hs_cyl : (s, ypath s) ∈ Icc 1 T ×ˢ K_L := by
        refine ⟨⟨(le_max_left 1 (t - δt / 2)).trans hs.1, hs.2.trans hty_mem.1.2⟩,
          hQ_sub (hball_t ?_)⟩
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
        have hs_ge : t - δt / 2 ≤ s := (le_max_right 1 (t - δt / 2)).trans hs.1
        linarith
      have hRx : R (ypath s + (c' * (s - 1)) • e₀) = x₀ := by
        have hsum : ypath s + (c' * (s - 1)) • e₀ = y + (c' * (t - 1)) • e₀ := by
          dsimp only [ypath]
          rw [add_assoc, ← add_smul]
          congr 2
          ring
        rw [hsum]
      have hle : z t y ≤ z s (ypath s) := hty_min (a := (s, ypath s)) hs_cyl
      dsimp only [z] at hle
      simpa [g, x₀, hypath_t, hRx] using hle
    have hg_deriv : HasDerivAt g
        (-γ * Real.exp (-γ * t) * (kppSol f u₀ t x₀ - α * w y) +
          Real.exp (-γ * t) * (deriv (fun s ↦ kppSol f u₀ s x₀) t +
            α * c' * fderiv ℝ w y e₀)) t := by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-γ * s)) (-γ * Real.exp (-γ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-γ)).exp
      have hu_d : HasDerivAt (fun s ↦ kppSol f u₀ s x₀) (deriv (fun s ↦ kppSol f u₀ s x₀) t) t :=
        (hu.differentiableAt_time (zero_lt_one.trans ht_gt) x₀).hasDerivAt
      have hypath_d : HasDerivAt ypath (-c' • e₀) t := by
        have h1 : HasDerivAt (fun s ↦ c' * (t - s)) (-c') t := by
          simpa using ((hasDerivAt_const t t).sub (hasDerivAt_id t)).const_mul c'
        exact ((h1.smul_const e₀).const_add y).congr_deriv (by simp)
      have hw_d : HasDerivAt (fun s ↦ α * w (ypath s)) (-(α * c' * fderiv ℝ w y e₀)) t := by
        have hfw : HasFDerivAt w (fderiv ℝ w y) (ypath t) := by
          rw [hypath_t]
          exact ((contDiff_kppSubBarrier hN c' L).differentiable (by norm_num) y).hasFDerivAt
        have hcw := (hfw.comp_hasDerivAt t hypath_d).const_mul α
        refine hcw.congr_deriv ?_
        simp only [map_smul, smul_eq_mul]
        ring
      have hdiff_d := hu_d.sub hw_d
      convert hexp.mul hdiff_d using 1
      dsimp only [Pi.sub_apply]
      rw [hypath_t]
      ring
    have hdg_nonpos := deriv_nonpos_of_isMinOn_Icc hat hg_min hg_deriv
    have hu_lt_η₀ : kppSol f u₀ t x₀ < η₀ := by
      have h1 : kppSol f u₀ t x₀ < α * w y := by
        dsimp only [z] at hneg
        linarith [mul_neg_iff.mp hneg |>.resolve_right fun h ↦ not_lt_of_ge (Real.exp_pos _).le h.1]
      have h2 : α * w y ≤ η₀ :=
        ((mul_le_mul_of_nonneg_left (kppSubBarrier_le hN hL_pos hc'0 hc'1 hty_mem.2)
          hα_pos.le).trans_eq hα_exp).trans (min_le_left _ _)
      linarith
    have hkpp_ge : γ * kppSol f u₀ t x₀ ≤ kppExt f (kppSol f u₀ t x₀) :=
      hf_ge _ ⟨(hu.mem_Icc (zero_lt_one.trans ht_gt) x₀).1, hu_lt_η₀.le⟩
    have hpde := hu.deriv_eq (zero_lt_one.trans ht_gt) x₀
    have hw_eig := laplacian_add_fderiv_kppSubBarrier hN c' L y
    have hw_pos : 0 < w y := kppSubBarrier_pos hN hL_pos hy_in
    have hc'_eig : c' ^ 2 / 4 + (N : ℝ) * (Real.pi / (2 * L)) ^ 2 < γ := by
      have hc'sq : c' ^ 2 ≤ c₁ ^ 2 := by nlinarith [hc'0, hc'1]
      linarith
    have hdg_pos : 0 < Real.exp (γ * t) *
        (-γ * Real.exp (-γ * t) * (kppSol f u₀ t x₀ - α * w y) +
          Real.exp (-γ * t) * (deriv (fun s ↦ kppSol f u₀ s x₀) t +
            α * c' * fderiv ℝ w y e₀)) := by
      have hexp1 : Real.exp (γ * t) * Real.exp (-γ * t) = 1 := by
        rw [← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero]
      have hcomb : Real.exp (γ * t) *
          (-γ * Real.exp (-γ * t) * (kppSol f u₀ t x₀ - α * w y) +
            Real.exp (-γ * t) * (deriv (fun s ↦ kppSol f u₀ s x₀) t +
              α * c' * fderiv ℝ w y e₀)) =
          -γ * (kppSol f u₀ t x₀ - α * w y) +
            (deriv (fun s ↦ kppSol f u₀ s x₀) t + α * c' * fderiv ℝ w y e₀) := by
        calc _ = (Real.exp (γ * t) * Real.exp (-γ * t)) *
              (-γ * (kppSol f u₀ t x₀ - α * w y) +
                (deriv (fun s ↦ kppSol f u₀ s x₀) t + α * c' * fderiv ℝ w y e₀)) := by ring
          _ = _ := by rw [hexp1, one_mul]
      rw [hcomb, hpde]
      have hge1 : α * (Δ w y + c' * fderiv ℝ w y e₀ + γ * w y) ≤
          -γ * (kppSol f u₀ t x₀ - α * w y) +
            (Δ (kppSol f u₀ t) x₀ + kppExt f (kppSol f u₀ t x₀) + α * c' * fderiv ℝ w y e₀) := by
        linarith
      have hpos1 : 0 < α * (Δ w y + c' * fderiv ℝ w y e₀ + γ * w y) := by
        have hlin : Δ w y + c' * fderiv ℝ w y e₀ + γ * w y =
            (γ - (c' ^ 2 / 4 + (N : ℝ) * (Real.pi / (2 * L)) ^ 2)) * w y := by
          dsimp only [w, e₀, b0]; rw [hw_eig]; ring
        rw [hlin]
        exact mul_pos hα_pos (mul_pos (sub_pos.mpr hc'_eig) hw_pos)
      exact hpos1.trans_le hge1
    have hcontr : 0 < -γ * Real.exp (-γ * t) * (kppSol f u₀ t x₀ - α * w y) +
        Real.exp (-γ * t) * (deriv (fun s ↦ kppSol f u₀ s x₀) t + α * c' * fderiv ℝ w y e₀) :=
      pos_of_mul_pos_right hdg_pos (Real.exp_pos _).le
    linarith
  have hleT0 : z t y ≤ z T 0 := hty_min (a := (T, 0)) ⟨⟨hT.le, le_rfl⟩, h0_mem⟩
  have hz_T0 : 0 ≤ z T 0 := hmin_nonneg.trans hleT0
  dsimp only [z] at hz_T0
  have hz_sub : 0 ≤ kppSol f u₀ T (R ((0 : EuclideanSpace ℝ (Fin N)) + (c' * (T - 1)) • e₀)) -
      α * w 0 :=
    nonneg_of_mul_nonneg_right hz_T0 (Real.exp_pos _)
  have harg_eq : R ((0 : EuclideanSpace ℝ (Fin N)) + (c' * (T - 1)) • e₀) = x := by
    rw [zero_add, map_smul, hR_e0, hcx]
  rw [harg_eq] at hz_sub
  have hw0 : w 0 = 1 := kppSubBarrier_zero hN c' L
  rw [hw0, mul_one] at hz_sub
  linarith

end BallInvasionStepA

/-! ### Step B: Flat-datum ODE lifting and ball invasion lower bound -/

section BallInvasionStepB

private lemma kppSol_const_ode {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun s ↦ kppSol f (fun _ : EuclideanSpace ℝ (Fin N) ↦ α) s 0) 0 = α ∧
      ContinuousOn (fun s ↦ kppSol f (fun _ : EuclideanSpace ℝ (Fin N) ↦ α) s 0) (Ici 0) ∧
      (∀ s ≥ 0, α ≤ kppSol f (fun _ : EuclideanSpace ℝ (Fin N) ↦ α) s 0 ∧
        kppSol f (fun _ : EuclideanSpace ℝ (Fin N) ↦ α) s 0 ≤ 1) ∧
      (∀ s > 0, HasDerivAt (fun r ↦ kppSol f (fun _ : EuclideanSpace ℝ (Fin N) ↦ α) r 0)
        (kppExt f (kppSol f (fun _ : EuclideanSpace ℝ (Fin N) ↦ α) s 0)) s) ∧
      Tendsto (fun s ↦ kppSol f (fun _ : EuclideanSpace ℝ (Fin N) ↦ α) s 0) atTop (𝓝 1) := by
  let u₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun _ ↦ α
  have hu₀_m : AEStronglyMeasurable u₀ volume := aestronglyMeasurable_const
  have hu₀_I : ∀ z, u₀ z ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨hα0.le, hα1.le⟩
  have hu := isFisherKPPSolution_kppSol hf hu₀_m hu₀_I
  let y : ℝ → ℝ := fun s ↦ kppSol f u₀ s 0
  have hy0 : y 0 = α := kppSol_zero f u₀ 0
  have hu_const : ∀ s > 0, ∀ z : EuclideanSpace ℝ (Fin N), kppSol f u₀ s z = y s := fun s hs z ↦ by
    have htr := kppSol_translate hf hu₀_m hu₀_I z hs 0
    simpa [u₀, y] using htr.symm
  have hy_deriv : ∀ s > 0, HasDerivAt y (kppExt f (y s)) s := fun s hs ↦ by
    have hlap : Δ (kppSol f u₀ s) 0 = 0 := by
      rw [show kppSol f u₀ s = fun _ ↦ y s from funext (hu_const s hs)]
      simp
    have hdeq := hu.deriv_eq hs 0
    rw [hlap, zero_add] at hdeq
    have hd := (hu.differentiableAt_time hs 0).hasDerivAt
    rwa [hdeq] at hd
  have hy_cont0 : Tendsto y (𝓝[>] 0) (𝓝 α) := by
    let B : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 1
    have hB_cp : IsCompact B := isCompact_closedBall 0 1
    have hB_pos : 0 < volume.real B := by
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N))
        zero_lt_one |>.trans_le (measure_mono ball_subset_closedBall)).ne'
        hB_cp.measure_lt_top.ne
    have hlim := hu.tendsto_setIntegral_abs_sub hB_cp
    have hlim_eq : Tendsto (fun s ↦ volume.real B * |y s - α|) (𝓝[>] 0) (𝓝 0) := by
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hcon : ∫ z in B, |kppSol f u₀ s z - u₀ z| = ∫ _ in B, |y s - α| :=
        setIntegral_congr_fun hB_cp.measurableSet fun z _ ↦ by
          dsimp only [u₀]; rw [hu_const s hs z]
      rw [hcon, setIntegral_const, smul_eq_mul]
    have hdiv := (hlim_eq.const_mul (volume.real B)⁻¹).congr (fun s ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hB_pos.ne', one_mul])
    rw [mul_zero] at hdiv
    exact Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hdiv ε hε).mono fun s hs ↦ by
      simpa [Real.dist_eq] using hs
  have hy_cont : ContinuousOn y (Ici 0) := by
    intro s hs
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
    · rw [← insert_Ioi]
      exact continuousWithinAt_insert_self.mpr (by simpa [ContinuousWithinAt, hy0] using hy_cont0)
    · exact (hy_deriv s hs_pos).continuousAt.continuousWithinAt
  have hy_mono : MonotoneOn y (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hy_cont
      (fun s hs ↦ (hy_deriv s (by simpa [interior_Ici] using hs)).differentiableAt
        |>.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hy_deriv s hs).deriv]
    exact kppExt_nonneg hf _
  refine ⟨hy0, hy_cont, fun s hs ↦ ?_, hy_deriv, ?_⟩
  · refine ⟨?_, ?_⟩
    · calc α = y 0 := hy0.symm
        _ ≤ y s := hy_mono self_mem_Ici hs hs
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · exact hy0.le.trans hα1.le
      · exact (hu.mem_Icc hs_pos 0).2
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set ε' : ℝ := min (ε / 2) ((1 - α) / 2)
    have hε'0 : 0 < ε' := lt_min (half_pos hε) (half_pos (sub_pos.mpr hα1))
    have hα_le : α ≤ 1 - ε' := by dsimp only [ε']; linarith [min_le_right (ε / 2) ((1 - α) / 2)]
    have h1_lt : 1 - ε' < 1 := by linarith
    have hm_exists : ∃ m > 0, ∀ r ∈ Icc α (1 - ε'), m ≤ kppExt f r := by
      have hsub : Icc α (1 - ε') ⊆ Ioo 0 1 := fun r hr ↦ ⟨hα0.trans_le hr.1, hr.2.trans_lt h1_lt⟩
      obtain ⟨r₀, hr₀, hrmin⟩ := isCompact_Icc.exists_isMinOn ⟨α, left_mem_Icc.mpr hα_le⟩
        (hf.continuousOn.mono fun r hr ↦ Ioo_subset_Icc_self (hsub hr))
      exact ⟨f r₀, hf.pos_of_mem_Ioo (hsub hr₀), fun r hr ↦ by
        rw [kppExt_of_mem_Icc (Ioo_subset_Icc_self (hsub hr))]; exact hrmin hr⟩
    obtain ⟨m, hm_pos, hm⟩ := hm_exists
    refine ⟨(1 - α) / m + 1, fun s hs ↦ ?_⟩
    have hs_pos : 0 < s := by
      have hnonneg : 0 ≤ (1 - α) / m := div_nonneg (sub_nonneg.mpr hα1.le) hm_pos.le
      linarith
    have hy_gt : 1 - ε' < y s := by
      by_contra hle
      push Not at hle
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope y (fun r ↦ kppExt f (y r)) hs_pos
        (hy_cont.mono Icc_subset_Ici_self) fun r hr ↦ hy_deriv r hr.1
      have hyξ_mem : y ξ ∈ Icc α (1 - ε') :=
        ⟨hy0 ▸ hy_mono self_mem_Ici hξ.1.le hξ.1.le,
          (hy_mono hξ.1.le hs_pos.le hξ.2.le).trans hle⟩
      have hslope : m ≤ (y s - y 0) / (s - 0) := hξeq ▸ hm (y ξ) hyξ_mem
      rw [sub_zero, le_div_iff₀ hs_pos, hy0] at hslope
      have hm_gt : 1 - α < m * s := by
        have h1 : (1 - α) / m < s := by linarith
        exact (div_lt_iff₀' hm_pos).mp h1
      have hys_le1 : y s ≤ 1 := (hu.mem_Icc hs_pos 0).2
      linarith
    have hy_le1 : y s ≤ 1 := (hu.mem_Icc hs_pos 0).2
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy_le1)]
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    linarith

private lemma tendsto_heatKernel_compl_closedBall {N : ℕ} {t : ℝ} (ht : 0 < t) :
    Tendsto (fun R : ℝ ↦ ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ, heatKernel t z)
      atTop (𝓝 0) := by
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (F := fun R : ℝ ↦ (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ.indicator (heatKernel t))
    (heatKernel t) (Eventually.of_forall fun _ : ℝ ↦
      ((contDiff_heatKernel (k := 0) t).continuous.aestronglyMeasurable).indicator
        measurableSet_closedBall.compl)
    (Eventually.of_forall fun R ↦ ae_of_all _ fun z ↦ by
      by_cases hz : z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ
      · rw [indicator_of_mem hz, Real.norm_of_nonneg (heatKernel_pos ht z).le]
      · rw [indicator_of_notMem hz, norm_zero]; exact (heatKernel_pos ht z).le)
    (integrable_heatKernel ht) (ae_of_all _ fun z ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop ‖z‖] with R hR
      rw [indicator_of_notMem (by simp [Metric.mem_closedBall, dist_zero_right, hR.le])])
  rw [integral_zero] at hdom
  exact hdom.congr fun R ↦ integral_indicator measurableSet_closedBall.compl

private lemma hasDerivAt_exp_mul_heatCauchyPotential_sub {N : ℕ} (L : ℝ)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {M : ℝ}
    (hφ_bd : ∀ z, ‖φ z‖ ≤ M) {s : ℝ} (hs : 0 < s) (z : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun r ↦ Real.exp (L * r) * heatCauchyPotential φ r z)
      (Δ (fun w ↦ Real.exp (L * s) * heatCauchyPotential φ s w) z +
        L * (Real.exp (L * s) * heatCauchyPotential φ s z)) s := by
  have hexp : HasDerivAt (fun r ↦ Real.exp (L * r)) (L * Real.exp (L * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul L).exp
  have hheat := hasDerivAt_heatCauchyPotential_of_ae_norm_le (ae_of_all _ hφ_bd) hs z
  have hcd : ContDiffAt ℝ 2 (heatCauchyPotential φ s) z := by
    rw [heatCauchyPotential_eq_convolution_fun φ hs]
    exact ((contDiff_heatKernel_convolution hs (ae_of_all _ hφ_bd)).of_le (by simp)).contDiffAt
  have hlap : Δ (fun w ↦ Real.exp (L * s) * heatCauchyPotential φ s w) z =
      Real.exp (L * s) * Δ (heatCauchyPotential φ s) z := by
    change Δ (Real.exp (L * s) • heatCauchyPotential φ s) z = _
    rw [laplacian_smul (Real.exp (L * s)) hcd]
    rfl
  refine (hexp.mul hheat).congr_deriv ?_
  rw [hlap]
  ring

/-- **Aronson--Weinberger (1978) lower spreading speed for a ball initial datum:** for any
dimension `N > 0`, Fisher--KPP nonlinearity `f`, height `h ∈ (0, 1]`, radius `δ > 0`, and speed
`0 ≤ c < kppMinimalSpeed f`, the solution `kppSol f (h • 1_{B(0, δ)})` converges uniformly to `1`
on `{‖x‖ ≤ c * t}` as `t → ∞`. -/
theorem kppSol_ball_invasion_lower {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {h δ c : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hδ : 0 < δ)
    (hc0 : 0 ≤ c) (hc : c < kppMinimalSpeed f) :
    ∀ ε > 0, ∃ T > 0, ∀ t ≥ T, ∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ ≤ c * t →
      1 - ε ≤ kppSol f (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ)
        (fun _ ↦ h)) t x := by
  intro ε hε
  let u₀ : EuclideanSpace ℝ (Fin N) → ℝ :=
    Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ) (fun _ ↦ h)
  have hu₀_m : AEStronglyMeasurable u₀ volume :=
    aestronglyMeasurable_const.indicator measurableSet_ball
  have hu₀_I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) δ <;> simp [u₀, hx, hh0.le, hh1]
  have hu₀_ball : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) δ, h ≤ u₀ y := fun y hy ↦ by
    simp [u₀, hy]
  set c₁ : ℝ := (c + kppMinimalSpeed f) / 2
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; linarith [hc0, hf.minimalSpeed_pos]
  have hc₁_gt : c < c₁ := by dsimp only [c₁]; linarith
  have hc₁_lt : c₁ < kppMinimalSpeed f := by dsimp only [c₁]; linarith
  obtain ⟨α, hα0, hα1, hstepA⟩ :=
    kppSol_ball_floor_stepA hN hf hu₀_m hu₀_I hh0 hδ hc₁_pos hc₁_lt hu₀_ball
  obtain ⟨hy0, hy_cont, hy_Icc, hy_deriv, hy_tend⟩ := kppSol_const_ode hN hf hα0 hα1
  let y : ℝ → ℝ := fun s ↦ kppSol f (fun _ : EuclideanSpace ℝ (Fin N) ↦ α) s 0
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hy_tend (ε / 2) (half_pos hε)
  set T₁' : ℝ := max T₁ 1
  have hT₁'_pos : 0 < T₁' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hyT₁' : 1 - ε / 2 < y T₁' := by
    have hd := hT₁ T₁' (le_max_left _ _)
    rw [Real.dist_eq, abs_sub_lt_iff] at hd
    linarith [hd.2]
  obtain ⟨L_f, hL_f⟩ := hf.exists_lipschitzWith_kppExt
  have htail_lim : Tendsto (fun R : ℝ ↦
      Real.exp ((L_f : ℝ) * T₁') * α *
        ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2))ᶜ, heatKernel T₁' z)
      atTop (𝓝 0) := by
    have hcomp := (tendsto_heatKernel_compl_closedBall (N := N) hT₁'_pos).comp
      (tendsto_id.atTop_div_const two_pos)
    simpa using hcomp.const_mul (Real.exp ((L_f : ℝ) * T₁') * α)
  obtain ⟨R, hR_pos, hR_tail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail_lim.eventually (gt_mem_nhds (half_pos hε)))).exists
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦
    α * min 1 (max 0 ((‖z‖ - R / 2) / (R / 2)))
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_const.min (continuous_const.max
      (((continuous_norm.sub continuous_const).div_const _))))
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ mul_nonneg hα0.le (le_min zero_le_one (le_max_left _ _))
  have hg_le_α : ∀ z, g z ≤ α := fun z ↦ by
    have h1 : min 1 (max 0 ((‖z‖ - R / 2) / (R / 2))) ≤ 1 := min_le_left _ _
    dsimp only [g]
    nlinarith [hα0]
  have hg_bd : ∀ z, ‖g z‖ ≤ α := fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn z)]; exact hg_le_α z
  have hg_zero_in :
      ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2), g z = 0 := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz
    have hnonpos : (‖z‖ - R / 2) / (R / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    simp [g, max_eq_left hnonpos]
  have hg_eq_α_out : ∀ z, R ≤ ‖z‖ → g z = α := fun z hz ↦ by
    have hge1 : 1 ≤ (‖z‖ - R / 2) / (R / 2) := (one_le_div (by positivity)).mpr (by linarith)
    simp [g, le_trans zero_le_one hge1, min_eq_left hge1]
  have hw_T₁'_lt : Real.exp ((L_f : ℝ) * T₁') * heatCauchyPotential g T₁' 0 < ε / 2 := by
    rw [heatCauchyPotential_eq_convolution g hT₁'_pos 0, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, zero_sub]
    have hint_lhs : Integrable (fun z ↦ heatKernel T₁' z * g (-z)) := by
      refine ((integrable_heatKernel hT₁'_pos).const_mul α).mono
        ((integrable_heatKernel hT₁'_pos).aestronglyMeasurable.mul
          (hg_cont.comp continuous_neg).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hT₁'_pos z).le,
        Real.norm_of_nonneg (mul_nonneg hα0.le (heatKernel_pos hT₁'_pos z).le), mul_comm]
      exact mul_le_mul_of_nonneg_right (hg_bd (-z)) (heatKernel_pos hT₁'_pos z).le
    have hint_rhs : Integrable (fun z ↦
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2))ᶜ.indicator
          (fun w ↦ α * heatKernel T₁' w) z) :=
      ((integrable_heatKernel hT₁'_pos).const_mul α).indicator measurableSet_closedBall.compl
    have hint_mono : ∫ z, heatKernel T₁' z * g (-z) ≤
        α * ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2))ᶜ, heatKernel T₁' z := by
      calc ∫ z, heatKernel T₁' z * g (-z)
          ≤ ∫ z, (closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2))ᶜ.indicator
              (fun w ↦ α * heatKernel T₁' w) z := by
            refine integral_mono hint_lhs hint_rhs fun z ↦ ?_
            by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2)
            · have hnz : -z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2) := by
                simpa [mem_closedBall_zero_iff] using hz
              rw [hg_zero_in (-z) hnz, mul_zero, indicator_of_notMem (notMem_compl_iff.mpr hz)]
            · rw [indicator_of_mem (mem_compl hz)]
              have h1 := mul_le_mul_of_nonneg_left (hg_le_α (-z)) (heatKernel_pos hT₁'_pos z).le
              linarith
        _ = α * ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2))ᶜ, heatKernel T₁' z := by
            rw [integral_indicator measurableSet_closedBall.compl, integral_const_mul]
    have hmul : Real.exp ((L_f : ℝ) * T₁') * ∫ z, heatKernel T₁' z * g (-z) ≤
        Real.exp ((L_f : ℝ) * T₁') * α *
          ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2))ᶜ, heatKernel T₁' z := by
      have := mul_le_mul_of_nonneg_left hint_mono (Real.exp_pos ((L_f : ℝ) * T₁')).le
      linarith
    exact hmul.trans_lt hR_tail
  set T : ℝ := max (T₁' + 2) ((c₁ * (T₁' + 1) + R) / (c₁ - c) + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨T, hT_pos, fun t ht x hx ↦ ?_⟩
  have ht_T₁' : 1 < t - T₁' := by
    have : T₁' + 2 ≤ t := (le_max_left _ _).trans ht
    linarith
  have hxR : ‖x‖ + R ≤ c₁ * (t - T₁' - 1) := by
    have ht_ge : (c₁ * (T₁' + 1) + R) / (c₁ - c) ≤ t := by
      have := (le_max_right (T₁' + 2) ((c₁ * (T₁' + 1) + R) / (c₁ - c) + 1)).trans ht
      linarith
    have hdiff : c₁ * (T₁' + 1) + R ≤ (c₁ - c) * t :=
      (div_le_iff₀' (sub_pos.mpr hc₁_gt)).mp ht_ge
    nlinarith
  have hu := isFisherKPPSolution_kppSol hf hu₀_m hu₀_I
  let v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s z ↦
    y s - Real.exp ((L_f : ℝ) * s) * heatCauchyPotential g s z
  let u_sh : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s z ↦
    kppSol f u₀ (t - T₁' + s) (x + z)
  have hw_nonneg : ∀ s z, 0 ≤ Real.exp ((L_f : ℝ) * s) * heatCauchyPotential g s z := by
    intro s z
    refine mul_nonneg (Real.exp_pos _).le ?_
    by_cases hs : 0 < s
    · rw [heatCauchyPotential_eq_convolution g hs z, convolution_def]
      exact integral_nonneg fun w ↦ mul_nonneg (heatKernel_pos hs w).le (hg_nn _)
    · rw [heatCauchyPotential_of_nonpos g (le_of_not_gt hs) z]
      exact hg_nn z
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₁' ×ˢ univ) := by
    have hy_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ y p.1) (Icc 0 T₁' ×ˢ univ) :=
      (hy_cont.mono Icc_subset_Ici_self).comp continuous_fst.continuousOn fun p hp ↦ hp.1
    have hw_c : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        Real.exp ((L_f : ℝ) * p.1) * heatCauchyPotential g p.1 p.2 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (continuous_heatCauchyPotential hg_cont hg_bd)
    exact hy_c.sub hw_c.continuousOn
  have hu_sh_cont : ContinuousOn (Function.uncurry u_sh) (Icc 0 T₁' ×ˢ univ) :=
    hu.continuousOn.comp
      ((continuous_const.add continuous_fst).prodMk
        (continuous_const.add continuous_snd)).continuousOn
      fun ⟨s, z⟩ ⟨hs, _⟩ ↦
        ⟨by dsimp only at hs; change 0 < t - T₁' + s; linarith [hs.1, ht_T₁'], mem_univ _⟩
  have hbdd : BddAbove (Function.uncurry (v - u_sh) '' (Icc 0 T₁' ×ˢ univ)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨s, z⟩, ⟨hs, -⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, Pi.sub_apply]
    have hy_le : y s ≤ 1 := (hy_Icc s hs.1).2
    have hw_nn := hw_nonneg s z
    have hu_nn : 0 ≤ u_sh s z := (hu.mem_Icc (by linarith [hs.1]) _).1
    dsimp only [v]
    linarith
  have hv_cd : ∀ ⦃s⦄, s ∈ Ioo 0 T₁' → ∀ z, ContDiffAt ℝ 2 (v s) z := fun s hs z ↦ by
    have hcd_w : ContDiffAt ℝ 2 (heatCauchyPotential g s) z := by
      rw [heatCauchyPotential_eq_convolution_fun g hs.1]
      exact ((contDiff_heatKernel_convolution hs.1 (ae_of_all _ hg_bd)).of_le (by simp)).contDiffAt
    exact contDiffAt_const.sub (contDiffAt_const.mul hcd_w)
  have hu_sh_cd : ∀ ⦃s⦄, s ∈ Ioo 0 T₁' → ∀ z, ContDiffAt ℝ 2 (u_sh s) z := fun s hs z ↦
    (hu.contDiffAt_space (by linarith [hs.1]) (x + z)).comp z
      (contDiff_const.add contDiff_id).contDiffAt
  have hv_diff : ∀ ⦃s⦄, s ∈ Ioo 0 T₁' → ∀ z, DifferentiableAt ℝ (fun r ↦ v r z) s := fun s hs z ↦
    (hy_deriv s hs.1).differentiableAt.sub
      (hasDerivAt_exp_mul_heatCauchyPotential_sub (L_f : ℝ) hg_bd hs.1 z).differentiableAt
  have hu_sh_diff : ∀ ⦃s⦄, s ∈ Ioo 0 T₁' → ∀ z, DifferentiableAt ℝ (fun r ↦ u_sh r z) s :=
    fun s hs z ↦ by
      have hd := (hu.differentiableAt_time (by change 0 < t - T₁' + s; linarith [hs.1, ht_T₁'])
        (x + z)).hasDerivAt.comp s ((hasDerivAt_id s).const_add (t - T₁'))
      exact hd.differentiableAt
  have hv_sub : ∀ ⦃s⦄, s ∈ Ioo 0 T₁' → ∀ z,
      deriv (fun r ↦ v r z) s ≤ Δ (v s) z + kppExt f (v s z) := fun s hs z ↦ by
    let w_sz := Real.exp ((L_f : ℝ) * s) * heatCauchyPotential g s z
    have hd_w := hasDerivAt_exp_mul_heatCauchyPotential_sub (L_f : ℝ) hg_bd hs.1 z
    have hd_v : deriv (fun r ↦ v r z) s = kppExt f (y s) -
        (Δ (fun w ↦ Real.exp ((L_f : ℝ) * s) * heatCauchyPotential g s w) z +
          (L_f : ℝ) * w_sz) :=
      ((hy_deriv s hs.1).sub hd_w).deriv
    have hcd_w : ContDiffAt ℝ 2
        (fun w ↦ Real.exp ((L_f : ℝ) * s) * heatCauchyPotential g s w) z := by
      rw [show (fun w ↦ Real.exp ((L_f : ℝ) * s) * heatCauchyPotential g s w) =
          Real.exp ((L_f : ℝ) * s) • heatCauchyPotential g s from rfl]
      rw [heatCauchyPotential_eq_convolution_fun g hs.1]
      exact contDiffAt_const.mul ((contDiff_heatKernel_convolution hs.1
        (ae_of_all _ hg_bd)).of_le (by simp)).contDiffAt
    have hlap_v : Δ (v s) z =
        -Δ (fun w ↦ Real.exp ((L_f : ℝ) * s) * heatCauchyPotential g s w) z := by
      have hsub := (contDiffAt_const (c := y s)).laplacian_sub hcd_w
      rw [show v s = (fun _ ↦ y s) - fun w ↦ Real.exp ((L_f : ℝ) * s) *
          heatCauchyPotential g s w from rfl, hsub, laplacian_const, Pi.zero_apply, zero_sub]
    have hlip : kppExt f (y s) - kppExt f (v s z) ≤ (L_f : ℝ) * w_sz := by
      have h1 : |kppExt f (y s) - kppExt f (v s z)| ≤ (L_f : ℝ) * |y s - v s z| := by
        simpa [Real.dist_eq] using hL_f.dist_le_mul (y s) (v s z)
      have hdiff_eq : y s - v s z = w_sz := by dsimp only [v, w_sz]; ring
      rw [hdiff_eq, abs_of_nonneg (hw_nonneg s z)] at h1
      exact (le_abs_self _).trans h1
    rw [hd_v, hlap_v]
    linarith
  have hu_sh_sup : ∀ ⦃s⦄, s ∈ Ioo 0 T₁' → ∀ z,
      Δ (u_sh s) z + kppExt f (u_sh s z) ≤ deriv (fun r ↦ u_sh r z) s := fun s hs z ↦ by
    have hs_pos : 0 < t - T₁' + s := by linarith [hs.1]
    have hd : deriv (fun r ↦ u_sh r z) s = deriv (fun r ↦ kppSol f u₀ r (x + z)) (t - T₁' + s) := by
      have h := (hu.differentiableAt_time hs_pos (x + z)).hasDerivAt.comp s
        ((hasDerivAt_id s).const_add (t - T₁'))
      simpa [u_sh, Function.comp_def] using h.deriv
    have hlap : Δ (u_sh s) z = Δ (kppSol f u₀ (t - T₁' + s)) (x + z) := by
      have hcomp : u_sh s = fun w ↦ kppSol f u₀ (t - T₁' + s) (w + x) := funext fun w ↦ by
        dsimp only [u_sh]; rw [add_comm x w]
      rw [hcomp, congrFun (laplacian_comp_add_right (kppSol f u₀ (t - T₁' + s)) x) z,
        add_comm z x]
    rw [hd, hlap, hu.deriv_eq hs_pos (x + z)]
  have hinit : ∀ z, v 0 z ≤ u_sh 0 z := fun z ↦ by
    simp only [v, u_sh, mul_zero, Real.exp_zero, one_mul, heatCauchyPotential_zero, add_zero]
    rw [show y 0 = α from hy0]
    by_cases hz : ‖z‖ < R
    · have hnorm : ‖x + z‖ ≤ c₁ * (t - T₁' - 1) := (norm_add_le x z).trans (by linarith)
      have hfloor := hstepA (t - T₁') ht_T₁' (x + z) hnorm
      linarith [hg_nn z]
    · push Not at hz
      rw [hg_eq_α_out z hz, sub_self]
      exact (hu.mem_Icc (zero_lt_one.trans ht_T₁') (x + z)).1
  have hcmp := le_of_classical_subsol_le_supersol_Icc hf hv_cont hu_sh_cont hbdd
    hv_cd hu_sh_cd hv_diff hu_sh_diff hv_sub hu_sh_sup hinit
    (t := T₁') ⟨hT₁'_pos.le, le_rfl⟩ 0
  have hv_lb : 1 - ε ≤ v T₁' 0 := by
    dsimp only [v]
    linarith
  have hu_eq : u_sh T₁' 0 = kppSol f u₀ t x := by
    simp [u_sh]
  linarith

end BallInvasionStepB

/-! ### Uniform spreading lower and upper bounds (`pro:uniformspreading`) -/

section UniformSpreading

variable {N : ℕ}

/-- **Uniform lower spreading speed (`\label{pro:uniformspreading}`, part 1):** if `u₀` takes
values in `[0, 1]` a.e. and `u₀ ≥ h > 0` a.e. on `U`, then for any `δ > 0` and any speed
`0 ≤ c < kppMinimalSpeed f`, the solution `kppSol f u₀ t x` converges uniformly to `1` on
`{x | Metric.infEDist x (EuclideanGeometry.posDistInterior U δ) ≤ ENNReal.ofReal (c * t)}` as
`t → ∞`. -/
theorem kppSol_uniform_invasion_lower (hN : 0 < N) {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {U : Set (EuclideanSpace ℝ (Fin N))} {u₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_Icc : ∀ᵐ x, u₀ x ∈ Icc (0 : ℝ) 1)
    {h δ c : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hδ : 0 < δ)
    (hc0 : 0 ≤ c) (hc : c < kppMinimalSpeed f)
    (hu₀_ge : ∀ᵐ x, x ∈ U → h ≤ u₀ x) :
    ∀ ε > 0, ∃ T > 0, ∀ t ≥ T, ∀ x : EuclideanSpace ℝ (Fin N),
      Metric.infEDist x (EuclideanGeometry.posDistInterior U δ) ≤ ENNReal.ofReal (c * t) →
      1 - ε ≤ kppSol f u₀ t x := by
  intro ε hε
  obtain ⟨hu₀'_m, hu₀'_I, hae, hsol_eq⟩ := kppSol_ae_Icc_eq hf hu₀_meas hu₀_Icc
  set c' : ℝ := (c + kppMinimalSpeed f) / 2
  have hc'_nn : 0 ≤ c' := by dsimp only [c']; linarith [hc0, hf.minimalSpeed_pos]
  have hc'_gt : c < c' := by dsimp only [c']; linarith
  have hc'_lt : c' < kppMinimalSpeed f := by dsimp only [c']; linarith
  obtain ⟨T₀, hT₀, hball_inv⟩ := kppSol_ball_invasion_lower hN hf hh0 hh1 hδ hc'_nn hc'_lt ε hε
  set T : ℝ := max T₀ ((δ / 2) / (c' - c))
  have hT_pos : 0 < T := lt_of_lt_of_le hT₀ (le_max_left _ _)
  refine ⟨T, hT_pos, fun t ht x hx ↦ ?_⟩
  have ht_pos : 0 < t := hT_pos.trans_le ht
  have hlt_edist : Metric.infEDist x (EuclideanGeometry.posDistInterior U δ) <
      ENNReal.ofReal (c * t + δ / 2) := by
    refine hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_)
    linarith
  obtain ⟨y, hyUδ, hydist⟩ := Metric.infEDist_lt_iff.mp hlt_edist
  have hydist_real : ‖x - y‖ < c * t + δ / 2 := by
    rw [edist_dist, dist_eq_norm] at hydist
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hydist
  have hball_sub : Metric.ball y δ ⊆ U :=
    EuclideanGeometry.ball_subset_of_mem_posDistInterior hδ hyUδ
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := (Metric.ball y δ).indicator (fun _ ↦ h)
  have hφ_m : AEStronglyMeasurable φ volume :=
    aestronglyMeasurable_const.indicator measurableSet_ball
  have hφ_I : ∀ z, φ z ∈ Icc (0 : ℝ) 1 := fun z ↦ by
    by_cases hz : z ∈ ball y δ <;> simp [φ, hz, hh0.le, hh1]
  have hφ_le : φ ≤ᵐ[volume] fun z ↦ (projIcc (0 : ℝ) 1 zero_le_one (u₀ z) : ℝ) := by
    filter_upwards [hu₀_ge, hae] with z hz_ge hz_eq
    by_cases hz : z ∈ ball y δ
    · simp only [φ, indicator_of_mem hz]
      rw [← hz_eq]
      exact hz_ge (hball_sub hz)
    · simp only [φ, indicator_of_notMem hz]
      exact (hu₀'_I z).1
  have hcmp := kppSol_le_of_le_ae hf hφ_m hφ_I hu₀'_m hu₀'_I hφ_le ht_pos x
  rw [← hsol_eq t ht_pos x] at hcmp
  let φ₀ : EuclideanSpace ℝ (Fin N) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ).indicator (fun _ ↦ h)
  have hφ₀_m : AEStronglyMeasurable φ₀ volume :=
    aestronglyMeasurable_const.indicator measurableSet_ball
  have hφ₀_I : ∀ z, φ₀ z ∈ Icc (0 : ℝ) 1 := fun z ↦ by
    by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) δ <;> simp [φ₀, hz, hh0.le, hh1]
  have hφ_comp : φ₀ = fun z ↦ φ (z + y) := funext fun z ↦ by
    have hmem : z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) δ ↔ z + y ∈ ball y δ := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) δ
    · simp [φ₀, φ, hz, hmem.mp hz]
    · simp [φ₀, φ, hz, mt hmem.mpr hz]
  have htr : kppSol f φ₀ t (x - y) = kppSol f φ t x := by
    have h := kppSol_translate hf hφ_m hφ_I y ht_pos (x - y)
    rw [← hφ_comp, sub_add_cancel] at h
    exact h
  have hnorm_le : ‖x - y‖ ≤ c' * t := by
    have ht_ge : (δ / 2) / (c' - c) ≤ t := (le_max_right T₀ _).trans ht
    have h1 : δ / 2 ≤ (c' - c) * t := (div_le_iff₀' (sub_pos.mpr hc'_gt)).mp ht_ge
    linarith
  have hlow := hball_inv t ((le_max_left T₀ _).trans ht) (x - y) hnorm_le
  rw [htr] at hlow
  exact hlow.trans hcmp

/-- Metric-distance (`Metric.infDist`) version of `TauCeti.PDE.kppSol_uniform_invasion_lower`
assuming `posDistInterior U δ` is nonempty. -/
theorem kppSol_uniform_invasion_lower_infDist (hN : 0 < N) {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {U : Set (EuclideanSpace ℝ (Fin N))} {u₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_Icc : ∀ᵐ x, u₀ x ∈ Icc (0 : ℝ) 1)
    {h δ c : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hδ : 0 < δ)
    (hUδ : (EuclideanGeometry.posDistInterior U δ).Nonempty)
    (hc0 : 0 ≤ c) (hc : c < kppMinimalSpeed f)
    (hu₀_ge : ∀ᵐ x, x ∈ U → h ≤ u₀ x) :
    ∀ ε > 0, ∃ T > 0, ∀ t ≥ T, ∀ x : EuclideanSpace ℝ (Fin N),
      Metric.infDist x (EuclideanGeometry.posDistInterior U δ) ≤ c * t →
      1 - ε ≤ kppSol f u₀ t x := by
  intro ε hε
  obtain ⟨T, hT, hmain⟩ := kppSol_uniform_invasion_lower hN hf hu₀_meas hu₀_Icc hh0 hh1 hδ hc0 hc
    hu₀_ge ε hε
  refine ⟨T, hT, fun t ht x hx ↦ hmain t ht x ?_⟩
  rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hUδ)]
  exact ENNReal.ofReal_le_ofReal hx

/-- **Uniform upper spreading speed (`\label{pro:uniformspreading}`, part 2):** if `u₀` takes
values in `[0, 1]` a.e. and vanishes a.e. outside `U`, then for any speed `c > kppMinimalSpeed f`,
`kppSol f u₀ t x` converges uniformly to `0` on
`{x | ENNReal.ofReal (c * t) ≤ Metric.infEDist x U}` as `t → ∞`. -/
theorem kppSol_uniform_spreading_upper (hN : 0 < N) {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {U : Set (EuclideanSpace ℝ (Fin N))} {u₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_Icc : ∀ᵐ x, u₀ x ∈ Icc (0 : ℝ) 1)
    {c : ℝ} (hc : kppMinimalSpeed f < c)
    (hu₀_zero : ∀ᵐ x, x ∉ U → u₀ x = 0) :
    ∀ ε > 0, ∃ T > 0, ∀ t ≥ T, ∀ x : EuclideanSpace ℝ (Fin N),
      ENNReal.ofReal (c * t) ≤ Metric.infEDist x U →
      kppSol f u₀ t x ≤ ε := by
  intro ε hε
  obtain ⟨hu₀'_m, hu₀'_I, hae, hsol_eq⟩ := kppSol_ae_Icc_eq hf hu₀_meas hu₀_Icc
  let u₀' : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (projIcc (0 : ℝ) 1 zero_le_one (u₀ x) : ℝ)
  set c₁ : ℝ := (kppMinimalSpeed f + c) / 2
  have hc₁_gt : kppMinimalSpeed f < c₁ := by dsimp only [c₁]; linarith
  have hc₁_lt : c₁ < c := by dsimp only [c₁]; linarith
  obtain ⟨R, hR_pos, v, hv⟩ := exists_retracting_finite_front_sum hN hf hc₁_gt hε
  set T : ℝ := max 1 (R / (c - c₁))
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨T, hT_pos, fun t ht x hx ↦ ?_⟩
  have ht_pos : 0 < t := hT_pos.trans_le ht
  obtain ⟨hv_cd, hv_pos, hv_pde, hv_bdry, hv_top⟩ := hv t ht_pos
  let V : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s y ↦ v t s (y - x)
  have hV_cont : ContinuousOn (Function.uncurry V) (Ioi (0 : ℝ) ×ˢ univ) := by
    have hcont : Continuous (Function.uncurry V) :=
      hv_cd.continuous.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    exact hcont.continuousOn
  have hV_cd : ∀ s > 0, ∀ y, ContDiffAt ℝ 2 (V s) y := fun s _ y ↦ by
    have hcomp : V s = fun w ↦ v t s (w + (-x)) := funext fun w ↦ by simp [V, sub_eq_add_neg]
    rw [hcomp]
    exact (hv_cd.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.comp y
      (contDiff_id.add contDiff_const).contDiffAt
  have hV_diff : ∀ s > 0, ∀ y, DifferentiableAt ℝ (fun r ↦ V r y) s := fun s _ y ↦
    ((hv_cd.differentiable (by norm_num)).comp
      (differentiable_id.prodMk (differentiable_const _))) s
  have hV_sup : ∀ s > 0, ∀ y, Δ (V s) y + kppExt f (V s y) ≤ deriv (fun r ↦ V r y) s :=
    fun s _ y ↦ by
      have hlap : Δ (V s) y = Δ (v t s) (y - x) := by
        have hcomp : V s = fun w ↦ v t s (w + (-x)) := funext fun w ↦ by simp [V, sub_eq_add_neg]
        rw [hcomp, congrFun (laplacian_comp_add_right (v t s) (-x)) y, ← sub_eq_add_neg]
      rw [hlap]
      linarith [hv_pde s (y - x)]
  have hu := isFisherKPPSolution_kppSol hf hu₀'_m hu₀'_I
  have hinit_le : u₀' ≤ᵐ[volume] fun y ↦ V 0 y := by
    filter_upwards [hu₀_zero, hae] with y hy_zero hy_eq
    by_cases hyU : y ∈ U
    · have hed : ENNReal.ofReal (c * t) ≤ ENNReal.ofReal ‖y - x‖ := by
        calc ENNReal.ofReal (c * t) ≤ Metric.infEDist x U := hx
          _ ≤ edist x y := Metric.infEDist_le_edist_of_mem hyU
          _ = ENNReal.ofReal ‖y - x‖ := by rw [edist_dist, dist_comm, dist_eq_norm]
      have hdist_ge : c * t ≤ ‖y - x‖ :=
        (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hed
      have hRc : R + c₁ * t ≤ c * t := by
        have ht_ge : R / (c - c₁) ≤ t := (le_max_right 1 _).trans ht
        have h1 : R ≤ (c - c₁) * t := (div_le_iff₀' (sub_pos.mpr hc₁_lt)).mp ht_ge
        linarith
      exact (hu₀'_I y).2.trans (hv_bdry (y - x) (hRc.trans hdist_ge))
    · dsimp only [u₀']
      rw [← hy_eq, hy_zero hyU]
      exact (hv_pos 0 (y - x)).le
  have hV_init : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      Tendsto (fun s ↦ ∫ y in K, |V s y - V 0 y|) (𝓝[>] 0) (𝓝 0) := fun K hK ↦ by
    have hV_cont_all : Continuous (Function.uncurry V) :=
      hv_cd.continuous.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
      hV_cont_all.continuousOn
    have hdom := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict K)
      (F := fun s y ↦ |V s y - V 0 y|) (fun _ ↦ 2 * M)
      (Eventually.of_forall fun s ↦ ((hV_cont_all.comp (continuous_const.prodMk continuous_id)).sub
        (hV_cont_all.comp (continuous_const.prodMk continuous_id))).abs.aestronglyMeasurable)
      (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
        filter_upwards [ae_restrict_mem hK.measurableSet] with y hyK
        have h1 : ‖V s y‖ ≤ M := hM (s, y) ⟨⟨hs.1.le, hs.2.le⟩, hyK⟩
        have h2 : ‖V 0 y‖ ≤ M := hM (0, y) ⟨⟨le_rfl, zero_le_one⟩, hyK⟩
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by
          rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]; linarith))
      (integrableOn_const hK.measure_lt_top.ne)
      (ae_of_all _ fun y ↦ by
        have hlim : Tendsto (fun s ↦ |V s y - V 0 y|) (𝓝[>] 0) (𝓝 |V 0 y - V 0 y|) :=
          ((hV_cont_all.comp (continuous_id.prodMk continuous_const)).sub
            continuous_const).abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using hlim)
    simpa using hdom
  have hcmp := le_of_classical_subsol_le_supersol hf hu.continuousOn hV_cont
    (fun T' _ ↦ ⟨1, fun s hs y ↦ by linarith [(hu.mem_Icc hs.1 y).2, hv_pos s (y - x)]⟩)
    (fun s hs y ↦ hu.contDiffAt_space hs y) hV_cd
    (fun s hs y ↦ hu.differentiableAt_time hs y) hV_diff
    (fun s hs y ↦ (hu.deriv_eq hs y).le) hV_sup
    (fun K hK ↦ by
      refine squeeze_zero' (Filter.Eventually.of_forall fun s ↦ setIntegral_nonneg hK.measurableSet
        fun _ _ ↦ le_max_right _ _) ?_
        (by simpa using (hu.tendsto_setIntegral_abs_sub hK).add (hV_init K hK))
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hint_m : IntegrableOn (fun y ↦ max (kppSol f u₀' s y - V s y) 0) K :=
        (((continuous_eval_time hu.continuousOn hs).sub
          (continuous_eval_time hV_cont hs)).max continuous_const).continuousOn.integrableOn_compact
          hK
      have hint_u : IntegrableOn (fun y ↦ |kppSol f u₀' s y - u₀' y|) K :=
        (((continuous_eval_time hu.continuousOn hs).continuousOn.integrableOn_compact hK).sub
          (hu.locallyIntegrable.integrableOn_isCompact hK)).abs
      have hint_V : IntegrableOn (fun y ↦ |V s y - V 0 y|) K :=
        (((continuous_eval_time hV_cont hs).continuousOn.integrableOn_compact hK).sub
          ((hv_cd.continuous.comp (continuous_const.prodMk
            (continuous_id.sub continuous_const))).continuousOn.integrableOn_compact hK)).abs
      calc ∫ y in K, max (kppSol f u₀' s y - V s y) 0
          ≤ ∫ y in K, (|kppSol f u₀' s y - u₀' y| + |V s y - V 0 y|) := by
            refine setIntegral_mono_ae_restrict hint_m (hint_u.add hint_V) ?_
            filter_upwards [ae_restrict_of_ae hinit_le] with y hy
            have h1 : kppSol f u₀' s y - u₀' y ≤ |kppSol f u₀' s y - u₀' y| := le_abs_self _
            have h2 : V 0 y - V s y ≤ |V s y - V 0 y| := by
              rw [abs_sub_comm]; exact le_abs_self _
            exact max_le (by linarith) (add_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (∫ y in K, |kppSol f u₀' s y - u₀' y|) + ∫ y in K, |V s y - V 0 y| :=
            integral_add hint_u hint_V)
    t ht_pos x
  rw [← hsol_eq t ht_pos x] at hcmp
  have htop : V t x < ε := by
    simpa [V] using hv_top t ⟨ht_pos.le, le_rfl⟩
  exact hcmp.trans htop.le

/-- Metric-distance (`Metric.infDist`) version of `TauCeti.PDE.kppSol_uniform_spreading_upper`
assuming `U` is nonempty. -/
theorem kppSol_uniform_spreading_upper_infDist (hN : 0 < N) {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {U : Set (EuclideanSpace ℝ (Fin N))} {u₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_Icc : ∀ᵐ x, u₀ x ∈ Icc (0 : ℝ) 1)
    (hU : U.Nonempty) {c : ℝ} (hc : kppMinimalSpeed f < c)
    (hu₀_zero : ∀ᵐ x, x ∉ U → u₀ x = 0) :
    ∀ ε > 0, ∃ T > 0, ∀ t ≥ T, ∀ x : EuclideanSpace ℝ (Fin N),
      c * t ≤ Metric.infDist x U →
      kppSol f u₀ t x ≤ ε := by
  intro ε hε
  obtain ⟨T, hT, hmain⟩ := kppSol_uniform_spreading_upper hN hf hu₀_meas hu₀_Icc hc hu₀_zero ε hε
  refine ⟨T, hT, fun t ht x hx ↦ hmain t ht x ?_⟩
  rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hU)]
  exact ENNReal.ofReal_le_ofReal hx

end UniformSpreading

/-! ### Concrete non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness on `ℝ²` for the logistic reaction `f(s) = s * (1 - s)` and
initial ball `U = Metric.ball 0 2`: `posDistInterior U 1` is nonempty (containing `0`),
`kppSol_uniform_invasion_lower` holds at speed `c = 1 < 2`, and `kppSol_uniform_spreading_upper`
holds at speed `c = 3 > 2`. -/
theorem logistic_planar_ball_spreading_witness :
    let f : ℝ → ℝ := fun s ↦ s * (1 - s)
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := U.indicator (fun _ ↦ 1)
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ EuclideanGeometry.posDistInterior U 1 ∧
      (∀ ε > 0, ∃ T > 0, ∀ t ≥ T, ∀ x : EuclideanSpace ℝ (Fin 2),
        Metric.infDist x (EuclideanGeometry.posDistInterior U 1) ≤ 1 * t →
        1 - ε ≤ kppSol f u₀ t x) ∧
      (∀ ε > 0, ∃ T > 0, ∀ t ≥ T, ∀ x : EuclideanSpace ℝ (Fin 2),
        3 * t ≤ Metric.infDist x U → kppSol f u₀ t x ≤ ε) := by
  let f : ℝ → ℝ := fun s ↦ s * (1 - s)
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := U.indicator (fun _ ↦ 1)
  have hf := isFisherKPP_logistic
  have hspeed : kppMinimalSpeed f = 2 := kppMinimalSpeed_logistic
  have hu₀_m : AEStronglyMeasurable u₀ volume :=
    aestronglyMeasurable_const.indicator measurableSet_ball
  have hu₀_I : ∀ᵐ x, u₀ x ∈ Icc (0 : ℝ) 1 := ae_of_all _ fun x ↦ by
    by_cases hx : x ∈ U <;> simp [u₀, hx]
  have h0_in : (0 : EuclideanSpace ℝ (Fin 2)) ∈ EuclideanGeometry.posDistInterior U 1 :=
    EuclideanGeometry.mem_posDistInterior_of_ball_subset zero_lt_one
      (Metric.ball_subset_ball (by norm_num))
  have hU_ne : U.Nonempty := ⟨0, Metric.mem_ball_self (by norm_num)⟩
  refine ⟨h0_in,
    kppSol_uniform_invasion_lower_infDist (N := 2) (by norm_num) hf hu₀_m hu₀_I zero_lt_one le_rfl
      zero_lt_one ⟨0, h0_in⟩ zero_le_one (by rw [hspeed]; norm_num)
      (ae_of_all _ fun x hx ↦ by simp [u₀, show x ∈ U from hx]),
    kppSol_uniform_spreading_upper_infDist (N := 2) (by norm_num) hf hu₀_m hu₀_I hU_ne
      (by rw [hspeed]; norm_num) (ae_of_all _ fun x hx ↦ by simp [u₀, hx])⟩

end Witness

end PDE

end TauCeti
