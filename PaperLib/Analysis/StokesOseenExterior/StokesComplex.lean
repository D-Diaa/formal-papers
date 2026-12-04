/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.SobolevBridge
public import PaperLib.Analysis.StokesOseenExterior.StokesWeak

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex ↔ Real Stokes $H^2 \times H^1$ Bridge

Provides the bidirectional bridge between complex distributional steady Stokes equations and
real/imaginary `IsWeakStokesOn`, together with the construction of complex `HasWeakSpatialHessVec`
and `HasWeakGradScalarOn` pairs from real and imaginary `Wkp 2` and `W1p` regularity witnesses.

## Main declarations

* `TauCeti.PDE.exists_complex_hess_and_grad_of_real_wkp2`
* `TauCeti.PDE.isWeakStokesOn_re_im_of_distributional_stokes`
* `TauCeti.PDE.isDistributionalOseenResolventOn_zero_of_isWeakStokesOn`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Metric PaperLib.Analysis.StokesOseenExterior Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

private lemma lp_coeFn_sum_fin3 {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    (u : Fin 3 → Lp E 2 μ) :
    ((∑ i : Fin 3, u i : Lp E 2 μ) : Euclid3 → E) =ᵐ[μ]
      fun x ↦ ∑ i : Fin 3, (u i : Euclid3 → E) x := by
  rw [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_add (u 0 + u 1) (u 2), Lp.coeFn_add (u 0) (u 1)] with x h1 h2
  rw [Fin.sum_univ_three, h1, Pi.add_apply, h2, Pi.add_apply]

private lemma memLp_two_of_smooth_compact {D : Opens Euclid3} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn (D : Set Euclid3) φ) :
    MemLp φ 2 (volume.restrict (D : Set Euclid3)) :=
  (hφ.2.1.continuous.memLp_of_hasCompactSupport (p := 2) hφ.1).restrict _

private lemma memLp_two_ofReal_of_smooth_compact {D : Opens Euclid3} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn (D : Set Euclid3) φ) :
    MemLp (fun x ↦ (φ x : ℂ)) 2 (volume.restrict (D : Set Euclid3)) :=
  Complex.ofRealCLM.comp_memLp' (memLp_two_of_smooth_compact hφ)

private lemma memLp_two_complex_of_re_im {μ : Measure Euclid3} {g : Euclid3 → ℂ}
    (gRe gIm : Lp ℝ 2 μ)
    (hr : (gRe : Euclid3 → ℝ) =ᵐ[μ] fun x ↦ (g x).re)
    (hi : (gIm : Euclid3 → ℝ) =ᵐ[μ] fun x ↦ (g x).im) :
    MemLp g 2 μ := by
  have heq : g = fun x ↦ ((g x).re : ℂ) + Complex.I * ((g x).im : ℂ) := by
    ext x; apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.ofRealCLM.comp_memLp' ((Lp.memLp gRe).ae_eq hr)).add
    ((Complex.ofRealCLM.comp_memLp' ((Lp.memLp gIm).ae_eq hi)).const_mul Complex.I)

private lemma gradient_ofTestFunction_ae_eq {D : Opens Euclid3} (φ : 𝓓(D, ℝ)) :
    (W1p.gradient (W1p.ofTestFunctionₗ volume D 2 φ) : Euclid3 → Euclid3)
      =ᵐ[volume.restrict (D : Set Euclid3)]
    fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ partialDerivReal k (φ : Euclid3 → ℝ) x := by
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := D) 2 φ] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx]
  ext k
  have h1 : ⟪gradient (φ : Euclid3 → ℝ) x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
      gradient (φ : Euclid3 → ℝ) x k := by
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have h2 : ⟪gradient (φ : Euclid3 → ℝ) x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
      partialDerivReal k (φ : Euclid3 → ℝ) x := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
    rfl
  exact h1.symm.trans h2

private lemma w1pPartialDerivL_ae_eq_coord {D : Opens Euclid3} (u : W1p volume D 2) (k : Fin 3) :
    (w1pPartialDerivL (Ω := D) k u : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ W1p.gradient u x k :=
  (w1pPartialDerivL_apply_ae (Ω := D) k u).mono fun x hx ↦ by
    rw [hx]; simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]

private lemma w1p_grad_coord_memLp {D : Opens Euclid3} (u : W1p volume D 2) (k : Fin 3) :
    MemLp (fun x ↦ W1p.gradient u x k) 2 (volume.restrict (D : Set Euclid3)) :=
  (Lp.memLp (w1pPartialDerivL (Ω := D) k u)).ae_eq (w1pPartialDerivL_ae_eq_coord u k)

private lemma inner_grad_testFunction_eq_neg_lap {D : Opens Euclid3}
    (u : W1p volume D 2) (φ : 𝓓(D, ℝ)) :
    ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ =
      ∫ x in (D : Set Euclid3), W1p.value u x *
        (-(∑ k : Fin 3, multiIndexPartialDeriv
          (unitMultiIndex k + unitMultiIndex k) (φ : Euclid3 → ℝ) x)) := by
  let μD := volume.restrict (D : Set Euclid3)
  have hφ : IsSmoothCompactSupportedOn (D : Set Euclid3) (φ : Euclid3 → ℝ) :=
    ⟨φ.hasCompactSupport, φ.contDiff, φ.tsupport_subset⟩
  have hφ_grad := gradient_ofTestFunction_ae_eq φ
  have hint_g : ∀ k : Fin 3, Integrable (fun x ↦
      W1p.gradient u x k * partialDerivReal k (φ : Euclid3 → ℝ) x) μD := fun k ↦
    (w1p_grad_coord_memLp u k).integrable_mul
      (memLp_two_of_smooth_compact (hφ.partialDerivReal k))
  have hint_u2 : ∀ k : Fin 3, Integrable (fun x ↦
      W1p.value u x * multiIndexPartialDeriv
        (unitMultiIndex k + unitMultiIndex k) (φ : Euclid3 → ℝ) x) μD := fun k ↦
    (Lp.memLp (W1p.value u)).integrable_mul
      (memLp_two_of_smooth_compact
        (hφ.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)))
  rw [L2.inner_def]
  have h1 : ∫ x in (D : Set Euclid3),
      ⟪W1p.gradient u x, W1p.gradient (W1p.ofTestFunctionₗ volume D 2 φ) x⟫_ℝ =
      ∑ k : Fin 3, ∫ x in (D : Set Euclid3),
        W1p.gradient u x k * partialDerivReal k (φ : Euclid3 → ℝ) x := by
    have hae : (fun x ↦ ⟪W1p.gradient u x,
          W1p.gradient (W1p.ofTestFunctionₗ volume D 2 φ) x⟫_ℝ) =ᵐ[μD]
        fun x ↦ ∑ k : Fin 3, W1p.gradient u x k * partialDerivReal k (φ : Euclid3 → ℝ) x := by
      filter_upwards [hφ_grad] with x hx
      rw [hx, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun k _ ↦ hint_g k]
  have h2 : ∀ k : Fin 3,
      ∫ x in (D : Set Euclid3), W1p.gradient u x k * partialDerivReal k (φ : Euclid3 → ℝ) x =
        -∫ x in (D : Set Euclid3), W1p.value u x *
          multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
            (φ : Euclid3 → ℝ) x := fun k ↦ by
    have hw := (hasMultiIndexWeakDeriv_of_w1p u k).2.2
      (partialDerivReal k (φ : Euclid3 → ℝ)) (hφ.partialDerivReal k)
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
      neg_one_mul] at hw
    have hadd : partialDerivReal k (partialDerivReal k (φ : Euclid3 → ℝ)) =
        multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (φ : Euclid3 → ℝ) := by
      rw [multiIndexPartialDeriv_add _ _ hφ.2.1, multiIndexPartialDeriv_unitMultiIndex,
        multiIndexPartialDeriv_unitMultiIndex]
    rw [hadd] at hw; linarith
  rw [h1]
  simp_rw [h2]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun k _ ↦ hint_u2 k, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_neg, Finset.mul_sum])

private lemma inner_press_testFunction_eq {D : Opens Euclid3}
    (p : Lp ℝ 2 (volume.restrict (D : Set Euclid3))) (j : Fin 3) (φ : 𝓓(D, ℝ)) :
    ⟪p, w1pPartialDerivL (Ω := D) j (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ =
      ∫ x in (D : Set Euclid3),
        (p : Euclid3 → ℝ) x * partialDerivReal j (φ : Euclid3 → ℝ) x := by
  rw [inner_lp_eq_setIntegral_real]
  refine integral_congr_ae ?_
  filter_upwards [w1pPartialDerivL_ae_eq_coord (W1p.ofTestFunctionₗ volume D 2 φ) j,
    gradient_ofTestFunction_ae_eq φ] with x h1 h2
  rw [h1, h2]

private lemma inner_rhs_testFunction_eq {D : Opens Euclid3}
    (fj : Lp ℝ 2 (volume.restrict (D : Set Euclid3))) (φ : 𝓓(D, ℝ)) :
    ⟪fj, W1p.value (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ =
      ∫ x in (D : Set Euclid3), (fj : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x := by
  rw [inner_lp_eq_setIntegral_real]
  exact integral_congr_ae
    ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := D) (p := 2) φ).mono
      fun x hx ↦ by dsimp only; rw [hx])

/-! ## Section 4: Complex ↔ Real Stokes `H² × H¹` Bridge -/

section ComplexRealBridge

private lemma hasMultiIndexWeakDeriv_hess_of_wkp2 {D : Opens Euclid3}
    (W : Wkp volume D 2 2) (k l : Fin 3) :
    let e := fun i : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ)
    let h_kl : Euclid3 → ℝ := fun x ↦ ⟪Wkp.iteratedGradient 1 W x (e l), e k⟫_ℝ
    HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k + unitMultiIndex l)
      (Wkp.value 2 W) h_kl ∧
    HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex l)
      (fun x ↦ W1p.gradient (Wkp.lowerOrder 1 W) x k) h_kl := by
  intro e h_kl
  have hfirst : HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k)
      (Wkp.value 2 W) (fun x ↦ W1p.gradient (Wkp.lowerOrder 1 W) x k) := by
    have h1 := hasMultiIndexWeakDeriv_of_w1p (Wkp.lowerOrder 1 W) k
    have hval : W1p.value (Wkp.lowerOrder 1 W) = Wkp.value 2 W := by
      rw [Wkp.value_succ, Wkp.value_one]
    rwa [hval] at h1
  have hsec : HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex l)
      (fun x ↦ W1p.gradient (Wkp.lowerOrder 1 W) x k) h_kl := by
    rw [hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn]
    have h0 := ((Wkp.hasWeakFDerivOn_iteratedGradient 0 W).clm_comp
      (innerSL ℝ (e k))).hasWeakLineDerivOn (e l)
    rw [Wkp.iteratedGradient_zero] at h0
    have hfun1 : (fun x ↦ innerSL ℝ (e k) (W1p.gradient (Wkp.lowerOrder 1 W) x)) =
        fun x ↦ W1p.gradient (Wkp.lowerOrder 1 W) x k := by
      ext x; simp [e, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    have hfun2 : (fun x ↦ (innerSL ℝ (e k) ∘L Wkp.iteratedGradient 1 W x) (e l)) = h_kl := by
      ext x; simp [h_kl, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
    rwa [hfun1, hfun2] at h0
  refine ⟨⟨hfirst.1, hsec.2.1, fun φ hφ ↦ ?_⟩, hsec⟩
  have hadd : multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) φ =
      partialDerivReal k (partialDerivReal l φ) := by
    rw [multiIndexPartialDeriv_add _ _ hφ.2.1, multiIndexPartialDeriv_unitMultiIndex,
      multiIndexPartialDeriv_unitMultiIndex]
  have habs : multiIndexAbs (unitMultiIndex k + unitMultiIndex l) = 2 := by
    rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex, multiIndexAbs_unitMultiIndex]
  have h1 := hfirst.2.2 (partialDerivReal l φ) (hφ.partialDerivReal l)
  have h2 := hsec.2.2 φ hφ
  rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
    neg_one_mul] at h1 h2
  rw [hadd, habs, h1, h2]; ring

/-- **Complex `HasWeakSpatialHessVec` and `HasWeakGradScalarOn` from Real/Imaginary `Wkp 2` and
`W1p` Witnesses**: constructs complex Hessian `D2v` and pressure gradient `Dp` with explicit
$L^2$ bounds controlled by the real/imaginary Sobolev seminorms. -/
theorem exists_complex_hess_and_grad_of_real_wkp2 {D : Opens Euclid3}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {p : Euclid3 → ℂ}
    (WRe WIm : Fin 3 → Wkp volume D 2 2) (PRe PIm : W1p volume D 2)
    (hv : ∀ j : Fin 3,
      (Wkp.value 2 (WRe j) : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ (v x j).re) ∧
      (Wkp.value 2 (WIm j) : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ (v x j).im))
    (hDv : ∀ j : Fin 3,
      (W1p.gradient (Wkp.lowerOrder 1 (WRe j)) : Euclid3 → Euclid3)
          =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).re) ∧
      (W1p.gradient (Wkp.lowerOrder 1 (WIm j)) : Euclid3 → Euclid3)
          =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).im))
    (hp : (W1p.value PRe : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ (p x).re) ∧
      (W1p.value PIm : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ (p x).im)) :
    ∃ (D2v : Euclid3 → Hess3C) (Dp : Euclid3 → Vec3C),
      HasWeakSpatialHessVec (D : Set Euclid3) v Dv D2v ∧
      MemLp D2v 2 (volume.restrict (D : Set Euclid3)) ∧
      lpNorm D2v 2 (volume.restrict (D : Set Euclid3)) ≤
        Real.sqrt 3 * (∑ j : Fin 3, (‖Wkp.iteratedGradient 1 (WRe j)‖ +
          ‖Wkp.iteratedGradient 1 (WIm j)‖)) ∧
      HasWeakGradScalarOn (D : Set Euclid3) p Dp ∧
      MemLp Dp 2 (volume.restrict (D : Set Euclid3)) ∧
      lpNorm Dp 2 (volume.restrict (D : Set Euclid3)) ≤
        ‖W1p.gradient PRe‖ + ‖W1p.gradient PIm‖ := by
  let μD := volume.restrict (D : Set Euclid3)
  let e : Fin 3 → Euclid3 := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let D2v : Euclid3 → Hess3C := fun x ↦ WithLp.toLp 2 fun q : Fin 3 × Fin 3 × Fin 3 ↦
    ((⟪Wkp.iteratedGradient 1 (WRe q.1) x (e q.2.2), e q.2.1⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((⟪Wkp.iteratedGradient 1 (WIm q.1) x (e q.2.2), e q.2.1⟫_ℝ : ℝ) : ℂ)
  let Dp : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
    ((W1p.gradient PRe x k : ℝ) : ℂ) + Complex.I * ((W1p.gradient PIm x k : ℝ) : ℂ)
  have hhess : HasWeakSpatialHessVec (D : Set Euclid3) v Dv D2v := by
    refine ⟨fun j k ↦ ?_, fun j k l ↦ ?_⟩
    · have hvalRe : W1p.value (Wkp.lowerOrder 1 (WRe j)) = Wkp.value 2 (WRe j) := by
        rw [Wkp.value_succ, Wkp.value_one]
      have hvalIm : W1p.value (Wkp.lowerOrder 1 (WIm j)) = Wkp.value 2 (WIm j) := by
        rw [Wkp.value_succ, Wkp.value_one]
      have hRe := (hasMultiIndexWeakDeriv_of_w1p (Wkp.lowerOrder 1 (WRe j)) k).congr_ae
        (hvalRe.symm ▸ (hv j).1)
        ((hDv j).1.mono fun x hx ↦ congrArg (fun w : Euclid3 ↦ w k) hx)
      have hIm := (hasMultiIndexWeakDeriv_of_w1p (Wkp.lowerOrder 1 (WIm j)) k).congr_ae
        (hvalIm.symm ▸ (hv j).2)
        ((hDv j).2.mono fun x hx ↦ congrArg (fun w : Euclid3 ↦ w k) hx)
      exact ⟨hRe, hIm⟩
    · obtain ⟨hRe1, hRe2⟩ := hasMultiIndexWeakDeriv_hess_of_wkp2 (WRe j) k l
      obtain ⟨hIm1, hIm2⟩ := hasMultiIndexWeakDeriv_hess_of_wkp2 (WIm j) k l
      have hD2re : (fun x ↦ (D2v x (j, k, l)).re) =
          fun x ↦ ⟪Wkp.iteratedGradient 1 (WRe j) x (e l), e k⟫_ℝ := by ext x; simp [D2v]
      have hD2im : (fun x ↦ (D2v x (j, k, l)).im) =
          fun x ↦ ⟪Wkp.iteratedGradient 1 (WIm j) x (e l), e k⟫_ℝ := by ext x; simp [D2v]
      exact ⟨⟨hRe1.congr_ae (hv j).1 (EventuallyEq.of_eq hD2re.symm),
          hIm1.congr_ae (hv j).2 (EventuallyEq.of_eq hD2im.symm)⟩,
        ⟨hRe2.congr_ae ((hDv j).1.mono fun x hx ↦ congrArg (fun w : Euclid3 ↦ w k) hx)
            (EventuallyEq.of_eq hD2re.symm),
          hIm2.congr_ae ((hDv j).2.mono fun x hx ↦ congrArg (fun w : Euclid3 ↦ w k) hx)
            (EventuallyEq.of_eq hD2im.symm)⟩⟩
  have hD2v_pt : ∀ x : Euclid3, ‖D2v x‖ ≤
      Real.sqrt 3 * ∑ j : Fin 3, (‖Wkp.iteratedGradient 1 (WRe j) x‖ +
        ‖Wkp.iteratedGradient 1 (WIm j) x‖) := fun x ↦ by
    have hsq_term : ∀ j : Fin 3,
        ∑ k : Fin 3, ∑ l : Fin 3, ‖D2v x (j, k, l)‖ ^ 2 ≤
          3 * (‖Wkp.iteratedGradient 1 (WRe j) x‖ ^ 2 +
            ‖Wkp.iteratedGradient 1 (WIm j) x‖ ^ 2) := fun j ↦ by
      have hpt : ∀ k l : Fin 3, ‖D2v x (j, k, l)‖ ^ 2 =
          ⟪Wkp.iteratedGradient 1 (WRe j) x (e l), e k⟫_ℝ ^ 2 +
            ⟪Wkp.iteratedGradient 1 (WIm j) x (e l), e k⟫_ℝ ^ 2 := fun k l ↦ by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [D2v, sq]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hpart : ∀ (A : Euclid3 →L[ℝ] Euclid3),
          ∑ k : Fin 3, ∑ l : Fin 3, ⟪A (e l), e k⟫_ℝ ^ 2 ≤ 3 * ‖A‖ ^ 2 := fun A ↦ by
        rw [Finset.sum_comm]
        calc ∑ l : Fin 3, ∑ k : Fin 3, ⟪A (e l), e k⟫_ℝ ^ 2
            = ∑ l : Fin 3, ‖A (e l)‖ ^ 2 := Finset.sum_congr rfl fun l _ ↦ by
                rw [EuclideanSpace.norm_sq_eq]
                exact Finset.sum_congr rfl fun k _ ↦ by
                  simp [e, EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ _l : Fin 3, ‖A‖ ^ 2 := Finset.sum_le_sum fun l _ ↦ by
                have hle := A.le_opNorm (e l)
                have he1 : ‖e l‖ = 1 := by simp [e]
                rw [he1, mul_one] at hle
                exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle
          _ = 3 * ‖A‖ ^ 2 := by simp
      linarith [hpart (Wkp.iteratedGradient 1 (WRe j) x),
        hpart (Wkp.iteratedGradient 1 (WIm j) x)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hsum1 : ∑ j : Fin 3, ∑ p : Fin 3 × Fin 3, ‖D2v x (j, p)‖ ^ 2 ≤
        3 * ∑ j : Fin 3, (‖Wkp.iteratedGradient 1 (WRe j) x‖ +
          ‖Wkp.iteratedGradient 1 (WIm j) x‖) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine (hsq_term j).trans ?_
      nlinarith [norm_nonneg (Wkp.iteratedGradient 1 (WRe j) x),
        norm_nonneg (Wkp.iteratedGradient 1 (WIm j) x)]
    refine hsum1.trans ?_
    have hsq_sum : ∀ (a : Fin 3 → ℝ), (∀ j, 0 ≤ a j) →
        ∑ j : Fin 3, a j ^ 2 ≤ (∑ j : Fin 3, a j) ^ 2 := fun a ha ↦ by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      nlinarith [ha 0, ha 1, ha 2]
    exact mul_le_mul_of_nonneg_left
      (hsq_sum _ fun j ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
  have hD2v_meas : AEStronglyMeasurable D2v μD := by
    have h1 : ∀ q : Fin 3 × Fin 3 × Fin 3, AEStronglyMeasurable (fun x ↦ D2v x q) μD := fun q ↦ by
      let ev : (Euclid3 →L[ℝ] Euclid3) →L[ℝ] ℝ :=
        (innerSL ℝ (e q.2.1)).comp (ContinuousLinearMap.apply ℝ Euclid3 (e q.2.2))
      have hre : AEStronglyMeasurable
          (fun x ↦ ⟪Wkp.iteratedGradient 1 (WRe q.1) x (e q.2.2), e q.2.1⟫_ℝ) μD :=
        (ev.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 (WRe q.1)))).congr
          (ae_of_all _ fun _ ↦ by simp [ev, real_inner_comm])
      have him : AEStronglyMeasurable
          (fun x ↦ ⟪Wkp.iteratedGradient 1 (WIm q.1) x (e q.2.2), e q.2.1⟫_ℝ) μD :=
        (ev.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 (WIm q.1)))).congr
          (ae_of_all _ fun _ ↦ by simp [ev, real_inner_comm])
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hre).add
        (aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable him))
    exact ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun q ↦ (h1 q).aemeasurable)).aestronglyMeasurable
  have hdom_mem : MemLp (fun x ↦ Real.sqrt 3 * ∑ j : Fin 3,
      (‖Wkp.iteratedGradient 1 (WRe j) x‖ + ‖Wkp.iteratedGradient 1 (WIm j) x‖)) 2 μD :=
    (memLp_finsetSum' Finset.univ fun j _ ↦
      (Lp.memLp (Wkp.iteratedGradient 1 (WRe j))).norm.add
        (Lp.memLp (Wkp.iteratedGradient 1 (WIm j))).norm).const_mul (Real.sqrt 3)
  have hD2v_mem : MemLp D2v 2 μD :=
    hdom_mem.mono' hD2v_meas (ae_of_all _ fun x ↦ hD2v_pt x)
  have hD2v_lp : lpNorm D2v 2 μD ≤
      Real.sqrt 3 * ∑ j : Fin 3, (‖Wkp.iteratedGradient 1 (WRe j)‖ +
        ‖Wkp.iteratedGradient 1 (WIm j)‖) := by
    have h1 : lpNorm D2v 2 μD ≤ lpNorm (fun x ↦ Real.sqrt 3 * ∑ j : Fin 3,
        (‖Wkp.iteratedGradient 1 (WRe j) x‖ + ‖Wkp.iteratedGradient 1 (WIm j) x‖)) 2 μD :=
      ENNReal.toReal_mono hdom_mem.eLpNorm_ne_top
        (eLpNorm_mono_ae_real hD2v_meas (ae_of_all _ hD2v_pt))
    refine h1.trans ?_
    change lpNorm (Real.sqrt 3 • fun x ↦ ∑ j : Fin 3,
        (‖Wkp.iteratedGradient 1 (WRe j) x‖ + ‖Wkp.iteratedGradient 1 (WIm j) x‖)) 2 μD ≤ _
    rw [lpNorm_const_smul, Real.nnNorm_of_nonneg (Real.sqrt_nonneg 3), NNReal.coe_mk]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 3)
    have hsum_le : lpNorm (fun x ↦ ∑ j : Fin 3,
        (‖Wkp.iteratedGradient 1 (WRe j) x‖ + ‖Wkp.iteratedGradient 1 (WIm j) x‖)) 2 μD ≤
        ∑ j : Fin 3, lpNorm (fun x ↦ ‖Wkp.iteratedGradient 1 (WRe j) x‖ +
          ‖Wkp.iteratedGradient 1 (WIm j) x‖) 2 μD := by
      have hfn : (fun x ↦ ∑ j : Fin 3, (‖Wkp.iteratedGradient 1 (WRe j) x‖ +
          ‖Wkp.iteratedGradient 1 (WIm j) x‖)) =
          ∑ j : Fin 3, fun x ↦ ‖Wkp.iteratedGradient 1 (WRe j) x‖ +
            ‖Wkp.iteratedGradient 1 (WIm j) x‖ := by ext x; simp
      rw [hfn]
      exact lpNorm_sum_le (fun j _ ↦ (Lp.memLp _).norm.add (Lp.memLp _).norm) one_le_two
    refine hsum_le.trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hadd := lpNorm_add_le (Lp.memLp (Wkp.iteratedGradient 1 (WRe j))).norm
      (g := fun x ↦ ‖Wkp.iteratedGradient 1 (WIm j) x‖) one_le_two
    have hnRe : lpNorm (fun x ↦ ‖Wkp.iteratedGradient 1 (WRe j) x‖) 2 μD =
        ‖Wkp.iteratedGradient 1 (WRe j)‖ := by
      rw [lpNorm_norm (Lp.aestronglyMeasurable _), lpNorm, ← Lp.norm_def]
    have hnIm : lpNorm (fun x ↦ ‖Wkp.iteratedGradient 1 (WIm j) x‖) 2 μD =
        ‖Wkp.iteratedGradient 1 (WIm j)‖ := by
      rw [lpNorm_norm (Lp.aestronglyMeasurable _), lpNorm, ← Lp.norm_def]
    rwa [hnRe, hnIm] at hadd
  have hDp_grad : HasWeakGradScalarOn (D : Set Euclid3) p Dp := fun k ↦
    ⟨(hasMultiIndexWeakDeriv_of_w1p PRe k).congr_ae hp.1 (EventuallyEq.of_eq (by ext x; simp [Dp])),
      (hasMultiIndexWeakDeriv_of_w1p PIm k).congr_ae hp.2
        (EventuallyEq.of_eq (by ext x; simp [Dp]))⟩
  have hDp_pt : ∀ x : Euclid3, ‖Dp x‖ ≤ ‖W1p.gradient PRe x‖ + ‖W1p.gradient PIm x‖ := fun x ↦ by
    refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [EuclideanSpace.norm_sq_eq]
    have hsq : ∑ k : Fin 3, ‖Dp x k‖ ^ 2 =
        ‖W1p.gradient PRe x‖ ^ 2 + ‖W1p.gradient PIm x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [Dp, sq]
    rw [hsq]; nlinarith [norm_nonneg (W1p.gradient PRe x), norm_nonneg (W1p.gradient PIm x)]
  have hDp_meas : AEStronglyMeasurable Dp μD :=
    ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (aemeasurable_pi_iff.2 fun k ↦
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((PiLp.continuous_apply 2 _ k).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))).add
      (aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((PiLp.continuous_apply 2 _ k).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _))))).aemeasurable)).aestronglyMeasurable
  have hDp_dom : MemLp (fun x ↦ ‖W1p.gradient PRe x‖ + ‖W1p.gradient PIm x‖) 2 μD :=
    (Lp.memLp (W1p.gradient PRe)).norm.add (Lp.memLp (W1p.gradient PIm)).norm
  have hDp_mem : MemLp Dp 2 μD :=
    hDp_dom.mono' hDp_meas (ae_of_all _ fun x ↦ hDp_pt x)
  have hDp_lp : lpNorm Dp 2 μD ≤ ‖W1p.gradient PRe‖ + ‖W1p.gradient PIm‖ := by
    have h1 : lpNorm Dp 2 μD ≤
        lpNorm (fun x ↦ ‖W1p.gradient PRe x‖ + ‖W1p.gradient PIm x‖) 2 μD :=
      ENNReal.toReal_mono hDp_dom.eLpNorm_ne_top
        (eLpNorm_mono_ae_real hDp_meas (ae_of_all _ hDp_pt))
    have h2 := lpNorm_add_le (Lp.memLp (W1p.gradient PRe)).norm
      (g := fun x ↦ ‖W1p.gradient PIm x‖) one_le_two
    have hnRe : lpNorm (fun x ↦ ‖W1p.gradient PRe x‖) 2 μD = ‖W1p.gradient PRe‖ := by
      rw [lpNorm_norm (Lp.aestronglyMeasurable _), lpNorm, ← Lp.norm_def]
    have hnIm : lpNorm (fun x ↦ ‖W1p.gradient PIm x‖) 2 μD = ‖W1p.gradient PIm‖ := by
      rw [lpNorm_norm (Lp.aestronglyMeasurable _), lpNorm, ← Lp.norm_def]
    rw [hnRe, hnIm] at h2
    exact h1.trans h2
  exact ⟨D2v, Dp, hhess, hD2v_mem, hD2v_lp, hDp_grad, hDp_mem, hDp_lp⟩

private lemma real_test_div_zero_eq {D : Opens Euclid3} {u : Fin 3 → W1p volume D 2}
    (hpair : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn (D : Set Euclid3) φ →
      ∫ x in (D : Set Euclid3), ∑ k : Fin 3, W1p.value (u k) x * partialDerivReal k φ x = 0) :
    ∑ j : Fin 3, w1pPartialDerivL (Ω := D) j (u j) = 0 := by
  let g : Lp ℝ 2 (volume.restrict (D : Set Euclid3)) :=
    ∑ j : Fin 3, w1pPartialDerivL (Ω := D) j (u j)
  apply Lp.ext
  have h0 : (g : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] 0 := by
    have hloc : LocallyIntegrableOn (g : Euclid3 → ℝ) (D : Set Euclid3) volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp g).locallyIntegrable one_le_two)
    have hae := D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun φ hφ_cd hφ_cs hφ_sub ↦ by
        have hφ : IsSmoothCompactSupportedOn (D : Set Euclid3) φ := ⟨hφ_cs, hφ_cd, hφ_sub⟩
        have hset : ∫ x, φ x • (g : Euclid3 → ℝ) x =
            ∫ x in (D : Set Euclid3), φ x • (g : Euclid3 → ℝ) x := by
          symm
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
          have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφ_sub h)
          rw [hφ0, zero_smul]
        rw [hset]
        have hint_g : ∀ j : Fin 3, Integrable (fun x ↦
            (w1pPartialDerivL (Ω := D) j (u j) : Euclid3 → ℝ) x * φ x)
            (volume.restrict (D : Set Euclid3)) := fun j ↦
          (Lp.memLp (w1pPartialDerivL (Ω := D) j (u j))).integrable_mul
            (memLp_two_of_smooth_compact hφ)
        have hint_u : ∀ j : Fin 3, Integrable (fun x ↦ W1p.value (u j) x * partialDerivReal j φ x)
            (volume.restrict (D : Set Euclid3)) := fun j ↦
          (Lp.memLp (W1p.value (u j))).integrable_mul
            (memLp_two_of_smooth_compact (hφ.partialDerivReal j))
        have h1 : ∫ x in (D : Set Euclid3), φ x • (g : Euclid3 → ℝ) x =
            ∑ j : Fin 3, ∫ x in (D : Set Euclid3),
              (w1pPartialDerivL (Ω := D) j (u j) : Euclid3 → ℝ) x * φ x := by
          have hae1 : (fun x ↦ φ x • (g : Euclid3 → ℝ) x) =ᵐ[volume.restrict (D : Set Euclid3)]
              fun x ↦ ∑ j : Fin 3, (w1pPartialDerivL (Ω := D) j (u j) : Euclid3 → ℝ) x * φ x := by
            filter_upwards [lp_coeFn_sum_fin3 (fun j ↦ w1pPartialDerivL (Ω := D) j (u j))]
              with x hx
            rw [smul_eq_mul, hx, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          rw [integral_congr_ae hae1, integral_finsetSum Finset.univ fun j _ ↦ hint_g j]
        have h2 : ∀ j : Fin 3,
            ∫ x in (D : Set Euclid3), (w1pPartialDerivL (Ω := D) j (u j) : Euclid3 → ℝ) x * φ x =
              -∫ x in (D : Set Euclid3), W1p.value (u j) x * partialDerivReal j φ x := fun j ↦ by
          have hw := (hasMultiIndexWeakDeriv_of_w1p (u j) j).2.2 φ hφ
          rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
            neg_one_mul] at hw
          rw [integral_congr_ae ((w1pPartialDerivL_ae_eq_coord (u j) j).mono
            fun x hx ↦ congrArg (· * φ x) hx)]; linarith
        rw [h1]
        simp_rw [h2, Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun j _ ↦ hint_u j]
        rw [hpair φ hφ, neg_zero]
    exact (ae_restrict_iff' D.isOpen.measurableSet).mpr hae
  exact h0.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (D : Set Euclid3))).symm

private lemma real_test_stokes_of_smooth {D : Opens Euclid3}
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
    {u : Fin 3 → W1p volume D 2} {p : Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
    (hdiv : ∑ j : Fin 3, w1pPartialDerivL (Ω := D) j (u j) = 0)
    (hpair : ∀ (j : Fin 3) (φ : 𝓓(D, ℝ)),
      ∫ x in (D : Set Euclid3),
        (W1p.value (u j) x * (-(∑ k : Fin 3, multiIndexPartialDeriv
            (unitMultiIndex k + unitMultiIndex k) (φ : Euclid3 → ℝ) x)) -
          (p : Euclid3 → ℝ) x * partialDerivReal j (φ : Euclid3 → ℝ) x) =
        ∫ x in (D : Set Euclid3), (f j : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x) :
    IsWeakStokesOn D f 0 u p := by
  rw [isWeakStokesOn_iff]
  refine ⟨hdiv, fun j φ ↦ ?_⟩
  have hφ : IsSmoothCompactSupportedOn (D : Set Euclid3) (φ : Euclid3 → ℝ) :=
    ⟨φ.hasCompactSupport, φ.contDiff, φ.tsupport_subset⟩
  have hint_u2 : ∀ k : Fin 3, Integrable (fun x ↦
      W1p.value (u j) x * multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
        (φ : Euclid3 → ℝ) x) (volume.restrict (D : Set Euclid3)) := fun k ↦
    (Lp.memLp (W1p.value (u j))).integrable_mul
      (memLp_two_of_smooth_compact
        (hφ.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)))
  have hint_l1 : Integrable (fun x ↦ W1p.value (u j) x *
      (-(∑ k : Fin 3, multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
        (φ : Euclid3 → ℝ) x))) (volume.restrict (D : Set Euclid3)) := by
    have heq : (fun x ↦ W1p.value (u j) x * (-(∑ k : Fin 3, multiIndexPartialDeriv
        (unitMultiIndex k + unitMultiIndex k) (φ : Euclid3 → ℝ) x))) =
        fun x ↦ -(∑ k : Fin 3, W1p.value (u j) x *
          multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (φ : Euclid3 → ℝ) x) := by
      ext x; simp [Finset.mul_sum]
    rw [heq]; exact (integrable_finsetSum Finset.univ fun k _ ↦ hint_u2 k).neg
  have hint_l2 : Integrable (fun x ↦ (p : Euclid3 → ℝ) x * partialDerivReal j (φ : Euclid3 → ℝ) x)
      (volume.restrict (D : Set Euclid3)) :=
    (Lp.memLp p).integrable_mul (memLp_two_of_smooth_compact (hφ.partialDerivReal j))
  rw [inner_grad_testFunction_eq_neg_lap (u j) φ, inner_press_testFunction_eq p j φ,
    inner_rhs_testFunction_eq (f j) φ, ← integral_sub hint_l1 hint_l2]
  exact hpair j φ

/-- **Distributional Complex Steady Stokes → Real/Imaginary `IsWeakStokesOn`**: given a
distributional steady Stokes solution `IsDistributionalOseenResolventOn D 0 0 0 F v p` whose
real and imaginary velocity, pressure, and forcing components are represented in `W^{1,2}(D)` and
`L^2(D)`, both the real and imaginary parts satisfy `IsWeakStokesOn D _ 0 _ _`. -/
theorem isWeakStokesOn_re_im_of_distributional_stokes {D : Opens Euclid3}
    {F v : Euclid3 → Vec3C} {p : Euclid3 → ℂ}
    (hs : IsDistributionalOseenResolventOn (D : Set Euclid3) 0 0 0 F v p)
    (fRe fIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (uRe uIm : Fin 3 → W1p volume D 2)
    (pRe pIm : Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (hf : ∀ j : Fin 3,
      (fRe j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (F x j).re) ∧
      (fIm j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (F x j).im))
    (hu : ∀ j : Fin 3,
      (W1p.value (uRe j) : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ (v x j).re) ∧
      (W1p.value (uIm j) : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ (v x j).im))
    (hp : (pRe : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (p x).re) ∧
      (pIm : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (p x).im)) :
    IsWeakStokesOn D fRe 0 uRe pRe ∧ IsWeakStokesOn D fIm 0 uIm pIm := by
  let μD := volume.restrict (D : Set Euclid3)
  have hdiv_c : ∀ (φ : Euclid3 → ℝ), IsSmoothCompactSupportedOn (D : Set Euclid3) φ →
      (∫ x in (D : Set Euclid3), ∑ k : Fin 3, W1p.value (uRe k) x * partialDerivReal k φ x = 0) ∧
      (∫ x in (D : Set Euclid3), ∑ k : Fin 3, W1p.value (uIm k) x * partialDerivReal k φ x = 0) :=
    fun φ hφ ↦ by
      have h0 := hs.2.2.2.1 φ hφ
      have hint : Integrable (fun x ↦ ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ)) μD :=
        integrable_finsetSum Finset.univ fun k _ ↦
          (memLp_two_complex_of_re_im (W1p.value (uRe k)) (W1p.value (uIm k)) (hu k).1 (hu k).2
            ).integrable_mul (memLp_two_ofReal_of_smooth_compact (hφ.partialDerivReal k))
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint] at hre
      rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint] at him
      constructor
      · refine (integral_congr_ae ?_).trans hre
        filter_upwards [ae_all_iff.2 fun k ↦ (hu k).1] with x hx
        simp only [Complex.reCLM_apply, Complex.re_sum, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k]
      · refine (integral_congr_ae ?_).trans him
        filter_upwards [ae_all_iff.2 fun k ↦ (hu k).2] with x hx
        simp only [Complex.imCLM_apply, Complex.im_sum, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k]
  have hdivRe := real_test_div_zero_eq fun φ hφ ↦ (hdiv_c φ hφ).1
  have hdivIm := real_test_div_zero_eq fun φ hφ ↦ (hdiv_c φ hφ).2
  have hpair_c : ∀ (j : Fin 3) (φ : 𝓓(D, ℝ)),
      (∫ x in (D : Set Euclid3),
        (W1p.value (uRe j) x * (-(∑ k : Fin 3, multiIndexPartialDeriv
            (unitMultiIndex k + unitMultiIndex k) (φ : Euclid3 → ℝ) x)) -
          (pRe : Euclid3 → ℝ) x * partialDerivReal j (φ : Euclid3 → ℝ) x) =
        ∫ x in (D : Set Euclid3), (fRe j : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x) ∧
      (∫ x in (D : Set Euclid3),
        (W1p.value (uIm j) x * (-(∑ k : Fin 3, multiIndexPartialDeriv
            (unitMultiIndex k + unitMultiIndex k) (φ : Euclid3 → ℝ) x)) -
          (pIm : Euclid3 → ℝ) x * partialDerivReal j (φ : Euclid3 → ℝ) x) =
        ∫ x in (D : Set Euclid3), (fIm j : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x) := fun j φ ↦ by
    let Φ : Euclid3 → Fin 3 → ℝ := fun x i ↦ if i = j then (φ : Euclid3 → ℝ) x else 0
    have hφ : IsSmoothCompactSupportedOn (D : Set Euclid3) (φ : Euclid3 → ℝ) :=
      ⟨φ.hasCompactSupport, φ.contDiff, φ.tsupport_subset⟩
    have hΦ : ∀ i : Fin 3, IsSmoothCompactSupportedOn (D : Set Euclid3) (fun x ↦ Φ x i) :=
      fun i ↦ by
        by_cases hij : i = j
        · have heq : (fun x ↦ Φ x i) = (φ : Euclid3 → ℝ) := by ext x; simp [Φ, hij]
          rw [heq]; exact hφ
        · have heq : (fun x ↦ Φ x i) = fun _ ↦ (0 : ℝ) := by ext x; simp [Φ, hij]
          rw [heq]; exact ⟨HasCompactSupport.zero, contDiff_const, by simp⟩
    have h0 := hs.2.2.2.2 Φ hΦ
    have hlhs_eq : (fun x ↦ ((∑ i : Fin 3, v x i * (0 - 0 + 0 -
        (∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
          (fun y ↦ Φ y i) x : ℂ)) + 0)) -
        p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ))) =
        fun x ↦ v x j * (-(∑ k : Fin 3, (multiIndexPartialDeriv
          (unitMultiIndex k + unitMultiIndex k) (φ : Euclid3 → ℝ) x : ℂ))) -
          p x * (partialDerivReal j (φ : Euclid3 → ℝ) x : ℂ) := by
      ext x
      have hterm : ∀ i : Fin 3, i ≠ j →
          v x i * (0 - 0 + 0 - (∑ k : Fin 3, (multiIndexPartialDeriv
            (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y i) x : ℂ)) + 0) = 0 := fun i hi ↦ by
        have hzero : (fun y ↦ Φ y i) = fun _ ↦ (0 : ℝ) := by ext y; simp [Φ, hi]
        rw [hzero]
        have hd0 : ∀ k : Fin 3, multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
            (fun _ : Euclid3 ↦ (0 : ℝ)) x = 0 := fun k ↦ by
          rw [multiIndexPartialDeriv_add _ _ contDiff_const, multiIndexPartialDeriv_unitMultiIndex,
            multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_const]
          exact congrFun (partialDerivReal_const k 0) x
        simp [hd0]
      have hpterm : ∀ k : Fin 3, k ≠ j → partialDerivReal k (fun y ↦ Φ y k) x = 0 := fun k hk ↦ by
        have hzero : (fun y ↦ Φ y k) = fun _ ↦ (0 : ℝ) := by ext y; simp [Φ, hk]
        rw [hzero]; exact congrFun (partialDerivReal_const k 0) x
      have hdivΦ : (∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
          (partialDerivReal j (fun y ↦ Φ y j) x : ℂ) :=
        Finset.sum_eq_single j (fun k _ hk ↦ by rw [hpterm k hk, Complex.ofReal_zero]) (by simp)
      have hlapΦ : (∑ i : Fin 3, v x i * (0 - 0 + 0 - (∑ k : Fin 3, (multiIndexPartialDeriv
            (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y i) x : ℂ)) + 0)) =
          v x j * (0 - 0 + 0 - (∑ k : Fin 3, (multiIndexPartialDeriv
            (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) + 0) :=
        Finset.sum_eq_single j (fun i _ hi ↦ hterm i hi) (by simp)
      have hΦj : (fun y ↦ Φ y j) = (φ : Euclid3 → ℝ) := by ext y; simp [Φ]
      rw [hlapΦ, hdivΦ, hΦj]; ring
    have hrhs_eq : (fun x ↦ ∑ i : Fin 3, F x i * (Φ x i : ℂ)) =
        fun x ↦ F x j * ((φ : Euclid3 → ℝ) x : ℂ) := by
      ext x
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Φ, hi]) (by simp)]
      simp [Φ]
    have h0' : ∫ x in (D : Set Euclid3), (v x j * (-(∑ k : Fin 3,
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (φ : Euclid3 → ℝ) x : ℂ))) -
        p x * (partialDerivReal j (φ : Euclid3 → ℝ) x : ℂ)) =
        ∫ x in (D : Set Euclid3), F x j * ((φ : Euclid3 → ℝ) x : ℂ) := by
      convert h0 using 2
      · rw [← hlhs_eq]; ext x; simp
      · rw [← hrhs_eq]
    have hvj_mem := memLp_two_complex_of_re_im (W1p.value (uRe j)) (W1p.value (uIm j))
      (hu j).1 (hu j).2
    have hp_mem := memLp_two_complex_of_re_im pRe pIm hp.1 hp.2
    have hFj_mem := memLp_two_complex_of_re_im (fRe j) (fIm j) (hf j).1 (hf j).2
    have hint_l : Integrable (fun x ↦ v x j * (-(∑ k : Fin 3,
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (φ : Euclid3 → ℝ) x : ℂ))) -
        p x * (partialDerivReal j (φ : Euclid3 → ℝ) x : ℂ)) μD := by
      have hlap_mem : MemLp (fun x ↦ -(∑ k : Fin 3, (multiIndexPartialDeriv
          (unitMultiIndex k + unitMultiIndex k) (φ : Euclid3 → ℝ) x : ℂ))) 2 μD :=
        (memLp_finsetSum' Finset.univ fun k _ ↦ memLp_two_ofReal_of_smooth_compact
          (hφ.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k))).neg
      exact (hvj_mem.integrable_mul hlap_mem).sub
        (hp_mem.integrable_mul (memLp_two_ofReal_of_smooth_compact (hφ.partialDerivReal j)))
    have hint_r : Integrable (fun x ↦ F x j * ((φ : Euclid3 → ℝ) x : ℂ)) μD :=
      hFj_mem.integrable_mul (memLp_two_ofReal_of_smooth_compact hφ)
    have hre := congrArg Complex.re h0'
    have him := congrArg Complex.im h0'
    rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_l,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_r] at hre
    rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_l,
      ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_r] at him
    constructor
    · refine ((integral_congr_ae ?_).trans hre).trans (integral_congr_ae ?_)
      · filter_upwards [(hu j).1, hp.1] with x hux hpx
        simp only [Complex.reCLM_apply, Complex.sub_re, Complex.mul_re,
          Complex.neg_re, Complex.neg_im, Complex.re_sum, Complex.im_sum, Complex.ofReal_re,
          Complex.ofReal_im, Finset.sum_const_zero, neg_zero, mul_zero, sub_zero]
        rw [hux, hpx]
      · filter_upwards [(hf j).1] with x hfx
        simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, hfx]
    · refine ((integral_congr_ae ?_).trans him).trans (integral_congr_ae ?_)
      · filter_upwards [(hu j).2, hp.2] with x hux hpx
        simp only [Complex.imCLM_apply, Complex.sub_im, Complex.mul_im,
          Complex.neg_re, Complex.neg_im, Complex.re_sum, Complex.im_sum, Complex.ofReal_re,
          Complex.ofReal_im, Finset.sum_const_zero, neg_zero, mul_zero, zero_add]
        rw [hux, hpx]
      · filter_upwards [(hf j).2] with x hfx
        simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_add, hfx]
  exact ⟨real_test_stokes_of_smooth hdivRe fun j φ ↦ (hpair_c j φ).1,
    real_test_stokes_of_smooth hdivIm fun j φ ↦ (hpair_c j φ).2⟩

/-- **Real/Imaginary `IsWeakStokesOn` → Distributional Complex Steady Stokes**: conversely, if
real and imaginary components satisfy `IsWeakStokesOn D _ 0 _ _`, then the assembled complex
fields satisfy `IsDistributionalOseenResolventOn D 0 0 0 F v p`. -/
theorem isDistributionalOseenResolventOn_zero_of_isWeakStokesOn {D : Opens Euclid3}
    {F v : Euclid3 → Vec3C} {p : Euclid3 → ℂ}
    {fRe fIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
    {uRe uIm : Fin 3 → W1p volume D 2}
    {pRe pIm : Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
    (hsRe : IsWeakStokesOn D fRe 0 uRe pRe) (hsIm : IsWeakStokesOn D fIm 0 uIm pIm)
    (hF_mem : MemLp F 2 (volume.restrict (D : Set Euclid3)))
    (hv_mem : MemLp v 2 (volume.restrict (D : Set Euclid3)))
    (hp_mem : MemLp p 2 (volume.restrict (D : Set Euclid3)))
    (hf : ∀ j : Fin 3,
      (fRe j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (F x j).re) ∧
      (fIm j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (F x j).im))
    (hu : ∀ j : Fin 3,
      (W1p.value (uRe j) : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ (v x j).re) ∧
      (W1p.value (uIm j) : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ (v x j).im))
    (hp : (pRe : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (p x).re) ∧
      (pIm : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (p x).im)) :
    IsDistributionalOseenResolventOn (D : Set Euclid3) 0 0 0 F v p := by
  let μD := volume.restrict (D : Set Euclid3)
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hv_mem.locallyIntegrable one_le_two),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hp_mem.locallyIntegrable one_le_two),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hF_mem.locallyIntegrable one_le_two),
    fun φ hφ ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · have hpart : ∀ (u : Fin 3 → W1p volume D 2),
        ∑ j : Fin 3, w1pPartialDerivL (Ω := D) j (u j) = 0 →
        ∫ x in (D : Set Euclid3), ∑ k : Fin 3, W1p.value (u k) x * partialDerivReal k φ x = 0 :=
      fun u hdiv ↦ by
        have hint_u : ∀ k : Fin 3, Integrable (fun x ↦ W1p.value (u k) x * partialDerivReal k φ x)
            μD := fun k ↦ (Lp.memLp (W1p.value (u k))).integrable_mul
          (memLp_two_of_smooth_compact (hφ.partialDerivReal k))
        have hint_g : ∀ k : Fin 3, Integrable (fun x ↦
            (w1pPartialDerivL (Ω := D) k (u k) : Euclid3 → ℝ) x * φ x) μD := fun k ↦
          (Lp.memLp _).integrable_mul (memLp_two_of_smooth_compact hφ)
        rw [integral_finsetSum Finset.univ fun k _ ↦ hint_u k]
        have hstep : ∀ k : Fin 3,
            ∫ x, W1p.value (u k) x * partialDerivReal k φ x ∂μD =
              -∫ x, (w1pPartialDerivL (Ω := D) k (u k) : Euclid3 → ℝ) x * φ x ∂μD := fun k ↦ by
          have hw := (hasMultiIndexWeakDeriv_of_w1p (u k) k).2.2 φ hφ
          rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
            neg_one_mul] at hw
          change ∫ x in (D : Set Euclid3), W1p.value (u k) x * partialDerivReal k φ x =
            -∫ x in (D : Set Euclid3), (w1pPartialDerivL (Ω := D) k (u k) : Euclid3 → ℝ) x * φ x
          rw [hw]; congr 1
          exact integral_congr_ae ((w1pPartialDerivL_ae_eq_coord (u k) k).symm.mono
            fun x hx ↦ congrArg (· * φ x) hx)
        simp_rw [hstep]
        rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun k _ ↦ hint_g k]
        have hae : (fun x ↦ ∑ k : Fin 3, (w1pPartialDerivL (Ω := D) k (u k) : Euclid3 → ℝ) x * φ x)
            =ᵐ[μD] 0 := by
          filter_upwards [lp_coeFn_sum_fin3 (fun k ↦ w1pPartialDerivL (Ω := D) k (u k)),
            Lp.coeFn_zero ℝ 2 μD] with x h1 h0
          rw [← Finset.sum_mul, ← h1, hdiv, h0, Pi.zero_apply, zero_mul]
        rw [integral_congr_ae hae]
        simp only [Pi.zero_apply, integral_zero, neg_zero]
    have hRe0 := hpart uRe (isWeakStokesOn_iff.1 hsRe).1
    have hIm0 := hpart uIm (isWeakStokesOn_iff.1 hsIm).1
    have hint : Integrable (fun x ↦ ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ)) μD :=
      integrable_finsetSum Finset.univ fun k _ ↦
        ((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).comp_memLp' hv_mem).integrable_mul
          (memLp_two_ofReal_of_smooth_compact (hφ.partialDerivReal k))
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint,
        Complex.zero_re, ← hRe0]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 fun k ↦ (hu k).1] with x hx
      simp only [Complex.reCLM_apply, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k]
    · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint,
        Complex.zero_im, ← hIm0]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 fun k ↦ (hu k).2] with x hx
      simp only [Complex.imCLM_apply, Complex.im_sum, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k]
  · have hcomp : ∀ (f : Fin 3 → Lp ℝ 2 μD) (u : Fin 3 → W1p volume D 2) (q : Lp ℝ 2 μD),
        IsWeakStokesOn D f 0 u q → ∀ j : Fin 3,
        ∫ x in (D : Set Euclid3), (W1p.value (u j) x * (-(∑ k : Fin 3, multiIndexPartialDeriv
            (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x)) -
          (q : Euclid3 → ℝ) x * partialDerivReal j (fun y ↦ Φ y j) x) =
        ∫ x in (D : Set Euclid3), (f j : Euclid3 → ℝ) x * Φ x j := fun f u q hs j ↦ by
      let ψ : 𝓓(D, ℝ) := ⟨fun y ↦ Φ y j, (hΦ j).2.1, (hΦ j).1, (hΦ j).2.2⟩
      have htest := hs.test_w1p0 j
        (W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume) (p := 2) ψ)
      have hint_u2 : ∀ k : Fin 3, Integrable (fun x ↦
          W1p.value (u j) x * multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
            (fun y ↦ Φ y j) x) μD := fun k ↦
        (Lp.memLp (W1p.value (u j))).integrable_mul
          (memLp_two_of_smooth_compact
            ((hΦ j).multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)))
      have hint_l1 : Integrable (fun x ↦ W1p.value (u j) x * (-(∑ k : Fin 3,
          multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x))) μD := by
        have heq : (fun x ↦ W1p.value (u j) x * (-(∑ k : Fin 3, multiIndexPartialDeriv
            (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x))) =
            fun x ↦ -(∑ k : Fin 3, W1p.value (u j) x *
              multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x) := by
          ext x; simp [Finset.mul_sum]
        rw [heq]; exact (integrable_finsetSum Finset.univ fun k _ ↦ hint_u2 k).neg
      have hint_l2 : Integrable (fun x ↦ (q : Euclid3 → ℝ) x * partialDerivReal j (fun y ↦ Φ y j) x)
          μD :=
        (Lp.memLp q).integrable_mul (memLp_two_of_smooth_compact ((hΦ j).partialDerivReal j))
      rw [inner_grad_testFunction_eq_neg_lap (u j) ψ, inner_press_testFunction_eq q j ψ,
        inner_rhs_testFunction_eq (f j) ψ] at htest
      change (∫ x in (D : Set Euclid3), W1p.value (u j) x * (-(∑ k : Fin 3,
          multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x))) -
          (∫ x in (D : Set Euclid3),
            (q : Euclid3 → ℝ) x * partialDerivReal j (fun y ↦ Φ y j) x) =
          ∫ x in (D : Set Euclid3), (f j : Euclid3 → ℝ) x * Φ x j at htest
      rwa [← integral_sub hint_l1 hint_l2] at htest
    have hint_l : Integrable (fun x ↦ ((∑ j : Fin 3, v x j * (-(∑ k : Fin 3,
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
          (fun y ↦ Φ y j) x : ℂ)))) -
        p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ))) μD := by
      have hdiv_mem : MemLp (fun x ↦ ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ))
          2 μD :=
        memLp_finsetSum' Finset.univ fun k _ ↦
          memLp_two_ofReal_of_smooth_compact ((hΦ k).partialDerivReal k)
      refine (integrable_finsetSum Finset.univ fun j _ ↦ ?_).sub (hp_mem.integrable_mul hdiv_mem)
      have hlap_mem : MemLp (fun x ↦ -(∑ k : Fin 3, (multiIndexPartialDeriv
          (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ))) 2 μD :=
        (memLp_finsetSum' Finset.univ fun k _ ↦ memLp_two_ofReal_of_smooth_compact
          ((hΦ j).multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k))).neg
      exact ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hv_mem).integrable_mul hlap_mem
    have hint_r : Integrable (fun x ↦ ∑ j : Fin 3, F x j * (Φ x j : ℂ)) μD :=
      integrable_finsetSum Finset.univ fun j _ ↦
        ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hF_mem).integrable_mul
          (memLp_two_ofReal_of_smooth_compact (hΦ j))
    have hsum_real : ∀ (f : Fin 3 → Lp ℝ 2 μD) (u : Fin 3 → W1p volume D 2) (q : Lp ℝ 2 μD),
        IsWeakStokesOn D f 0 u q →
        ∫ x in (D : Set Euclid3), ((∑ j : Fin 3, W1p.value (u j) x * (-(∑ k : Fin 3,
            multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x))) -
          (q : Euclid3 → ℝ) x * ∑ k : Fin 3, partialDerivReal k (fun y ↦ Φ y k) x) =
        ∫ x in (D : Set Euclid3), ∑ j : Fin 3, (f j : Euclid3 → ℝ) x * Φ x j := fun f u q hs ↦ by
      have hi1 : ∀ j : Fin 3, Integrable (fun x ↦ W1p.value (u j) x * (-(∑ k : Fin 3,
          multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x)) -
          (q : Euclid3 → ℝ) x * partialDerivReal j (fun y ↦ Φ y j) x) μD := fun j ↦ by
        have hlap_mem : MemLp (fun x ↦ -(∑ k : Fin 3, multiIndexPartialDeriv
            (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x)) 2 μD :=
          (memLp_finsetSum' Finset.univ fun k _ ↦ memLp_two_of_smooth_compact
            ((hΦ j).multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k))).neg
        exact ((Lp.memLp (W1p.value (u j))).integrable_mul hlap_mem).sub
          ((Lp.memLp q).integrable_mul (memLp_two_of_smooth_compact ((hΦ j).partialDerivReal j)))
      have hi2 : ∀ j : Fin 3, Integrable (fun x ↦ (f j : Euclid3 → ℝ) x * Φ x j) μD := fun j ↦
        (Lp.memLp (f j)).integrable_mul (memLp_two_of_smooth_compact (hΦ j))
      have heq : (fun x ↦ (∑ j : Fin 3, W1p.value (u j) x * (-(∑ k : Fin 3,
            multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x))) -
          (q : Euclid3 → ℝ) x * ∑ k : Fin 3, partialDerivReal k (fun y ↦ Φ y k) x) =
          fun x ↦ ∑ j : Fin 3, (W1p.value (u j) x * (-(∑ k : Fin 3,
            multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x)) -
          (q : Euclid3 → ℝ) x * partialDerivReal j (fun y ↦ Φ y j) x) := by
        ext x; rw [Finset.sum_sub_distrib, Finset.mul_sum]
      rw [heq, integral_finsetSum Finset.univ fun j _ ↦ hi1 j,
        integral_finsetSum Finset.univ fun j _ ↦ hi2 j]
      exact Finset.sum_congr rfl fun j _ ↦ hcomp f u q hs j
    have hRe_eq := hsum_real fRe uRe pRe hsRe
    have hIm_eq := hsum_real fIm uIm pIm hsIm
    have hgoal_eq :
        ∫ x in (D : Set Euclid3), ((∑ j : Fin 3, v x j * (-(∑ k : Fin 3,
          (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
            (fun y ↦ Φ y j) x : ℂ)))) -
          p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        ∫ x in (D : Set Euclid3), ∑ j : Fin 3, F x j * (Φ x j : ℂ) := by
      apply Complex.ext
      · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_l,
          ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_r]
        refine ((integral_congr_ae ?_).trans hRe_eq).trans (integral_congr_ae ?_)
        · filter_upwards [ae_all_iff.2 fun j ↦ (hu j).1, hp.1] with x hux hpx
          simp only [Complex.reCLM_apply, Complex.sub_re, Complex.re_sum,
            Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.im_sum,
            Complex.ofReal_re, Complex.ofReal_im, Finset.sum_const_zero, neg_zero, mul_zero,
            sub_zero]
          rw [hpx]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hux j]
        · filter_upwards [ae_all_iff.2 fun j ↦ (hf j).1] with x hfx
          simp only [Complex.reCLM_apply, Complex.re_sum, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hfx j]
      · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_l,
          ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_r]
        refine ((integral_congr_ae ?_).trans hIm_eq).trans (integral_congr_ae ?_)
        · filter_upwards [ae_all_iff.2 fun j ↦ (hu j).2, hp.2] with x hux hpx
          simp only [Complex.imCLM_apply, Complex.sub_im, Complex.im_sum,
            Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.re_sum,
            Complex.ofReal_re, Complex.ofReal_im, Finset.sum_const_zero, neg_zero, mul_zero,
            zero_add]
          rw [hpx]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hux j]
        · filter_upwards [ae_all_iff.2 fun j ↦ (hf j).2] with x hfx
          simp only [Complex.imCLM_apply, Complex.im_sum, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hfx j]
    convert hgoal_eq using 2
    ext x; simp

end ComplexRealBridge

end TauCeti.PDE
