/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces
public import PaperLib.Analysis.StokesOseenExterior.TruncatedDomain
public import PaperLib.Analysis.StokesOseenExterior.WholeSpaceStokes
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.CompactSupport
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.Chain

/-!
# Strong Oseen PDE, Pressure Harmonicity, and Interior $L^{6/5}$ Stokes Bootstrap

This module derives three core local consequences for a distributional solution
$(v, p)$ of the $\lambda = 0$ rotating Stokes/Oseen resolvent system
`IsDistributionalOseenResolventOn Ω 0 om s 0 v p`:

1. **`strong_oseen_pde_ae`**: when `HasWeakSpatialHessVec Ω v Dv D2v` and
   `HasWeakGradScalarOn Ω p Dp` hold on an open set `Ω`, the divergence-free condition
   `divOfGrad (Dv x) = 0` and the strong momentum equation
   `(i s) v + ω T^{rot}(v, Dv) - Δ v + ∇ p = 0` hold almost everywhere on `Ω`,
   together with `∑ j, D2v x (j, j, a) = 0` almost everywhere (`sum_hess_div_ae_eq_zero`).
2. **`weaklyHarmonicOn_pressure_of_oseen`**: testing the distributional Oseen equation against
   gradient fields `Φ = ∇φ` cancels all velocity terms (including the rotational drift
   via a pointwise commutator identity), proving that `p.re` and `p.im` are `WeaklyHarmonicOn` `Ω`.
3. **`interior_stokes_bootstrap_six_fifths`**: for `1 < q < 6 / 5` on any interior ball
   `closedBall x₀ (2 * r) ⊆ Ω`, cutting off `(v, p - c)` and applying `stokesWhole_rep_complex`
   with `stokesWhole_consistent` upgrades `D2v` and `Dp` from `L^q` to `L^{6/5}` on `ball x₀ r`.
-/

public section
noncomputable section

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open PaperLib.Analysis.Sobolev PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian NNReal Real Topology

namespace TauCeti.PDE

/-! ### Section 1: Strong Oseen PDE Almost Everywhere -/

private lemma locInt_finsetSum {ι F : Type*} [NormedAddCommGroup F] {U : Set Euclid3}
    (s : Finset ι) {f : ι → Euclid3 → F}
    (hf : ∀ i ∈ s, LocallyIntegrableOn (f i) U volume) :
    LocallyIntegrableOn (fun x ↦ ∑ i ∈ s, f i x) U volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (locallyIntegrableOn_const (0 : F))
  | @insert a t ha ih =>
      have h1 := hf a (Finset.mem_insert_self a t)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      convert h1.add h2 using 1
      ext x; exact Finset.sum_insert ha

private lemma isSmoothCompactSupportedOn_finsetSum {ι : Type*} {Ω : Set Euclid3}
    (s : Finset ι) {f : ι → Euclid3 → ℝ}
    (hf : ∀ i ∈ s, IsSmoothCompactSupportedOn Ω (f i)) :
    IsSmoothCompactSupportedOn Ω (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨?_, ?_, by simp⟩
      · convert (HasCompactSupport.zero : HasCompactSupport (0 : Euclid3 → ℝ)) using 1
        ext x; simp
      · convert (contDiff_const : ContDiff ℝ ∞ (fun _ : Euclid3 ↦ (0 : ℝ))) using 1
        ext x; simp
  | @insert a t ha ih =>
      have h1 := hf a (Finset.mem_insert_self a t)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine ⟨?_, ?_, ?_⟩
      · convert h1.1.add h2.1 using 1; ext x; exact Finset.sum_insert ha
      · convert h1.2.1.add h2.2.1 using 1; ext x; exact Finset.sum_insert ha
      · have hfn : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
          ext x; exact Finset.sum_insert ha
        rw [hfn]
        exact (tsupport_add (f := f a) (g := fun x ↦ ∑ i ∈ t, f i x)).trans
          (Set.union_subset h1.2.2 h2.2.2)

private lemma integrable_complex_mul_of_loc {U : Set Euclid3} {f : Euclid3 → ℂ} {ψ : Euclid3 → ℝ}
    (hre : LocallyIntegrableOn (fun x ↦ (f x).re) U volume)
    (him : LocallyIntegrableOn (fun x ↦ (f x).im) U volume)
    (hψ : IsSmoothCompactSupportedOn U ψ) :
    Integrable (fun x ↦ f x * (ψ x : ℂ)) (volume.restrict U) := by
  rw [show (fun x ↦ f x * (ψ x : ℂ)) =
      fun x ↦ (((f x).re * ψ x : ℝ) : ℂ) + Complex.I * (((f x).im * ψ x : ℝ) : ℂ) by
    ext x; apply Complex.ext <;> simp]
  exact (Complex.ofRealCLM.integrable_comp (hre.integrable_smul_right_of_hasCompactSupport
    hψ.2.1.continuous hψ.1 hψ.2.2).integrableOn).add
    ((Complex.ofRealCLM.integrable_comp (him.integrable_smul_right_of_hasCompactSupport
      hψ.2.1.continuous hψ.1 hψ.2.2).integrableOn).const_mul Complex.I)

private lemma setIntegral_ibp_unit' {Ω : Set Euclid3} {k : Fin 3} {f df : Euclid3 → ℂ}
    (h : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) f df)
    {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn Ω ψ) :
    ∫ x in Ω, f x * (partialDerivReal k ψ x : ℂ) = -∫ x in Ω, df x * (ψ x : ℂ) := by
  have hm := h.setIntegral_mul_eq hψ
  rwa [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
    neg_one_mul] at hm

private lemma ae_eq_zero_complex_of_setIntegral_mul_eq_zero {U : Set Euclid3} (hU : IsOpen U)
    {f : Euclid3 → ℂ} (hre : LocallyIntegrableOn (fun x ↦ (f x).re) U volume)
    (him : LocallyIntegrableOn (fun x ↦ (f x).im) U volume)
    (h0 : ∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn U ψ → ∫ x in U, f x * (ψ x : ℂ) = 0) :
    ∀ᵐ x ∂(volume.restrict U), f x = 0 := by
  have hae_real {g : Euclid3 → ℝ} (hg : LocallyIntegrableOn g U volume)
      (hg0 : ∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn U ψ → ∫ x in U, g x * ψ x = 0) :
      g =ᵐ[volume.restrict U] 0 :=
    (ae_restrict_iff' hU.measurableSet).mpr
      (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg fun φ hφ_cd hφ_cs hφ_sub ↦ by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ_sub hm)]]
        simpa only [smul_eq_mul, mul_comm] using hg0 φ ⟨hφ_cs, hφ_cd, hφ_sub⟩)
  have hc_int (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn U ψ) :=
    integrable_complex_mul_of_loc hre him hψ
  filter_upwards [hae_real hre fun ψ hψ ↦ by
      simpa using (Complex.reCLM.integral_comp_comm (hc_int ψ hψ)).trans
        (congrArg Complex.re (h0 ψ hψ)),
    hae_real him fun ψ hψ ↦ by
      simpa using (Complex.imCLM.integral_comp_comm (hc_int ψ hψ)).trans
        (congrArg Complex.im (h0 ψ hψ))] with x hx_re hx_im
  exact Complex.ext hx_re hx_im

private lemma contDiff_crossE1Euclid3_apply (k : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euclid3 ↦ crossE1Euclid3 x k) := by
  fin_cases k
  · exact contDiff_const
  · exact ((EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff).neg
  · exact (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff

private lemma partialDerivReal_crossE1Euclid3_self (k : Fin 3) (x : Euclid3) :
    partialDerivReal k (fun y : Euclid3 ↦ crossE1Euclid3 y k) x = 0 := by
  fin_cases k
  · exact congrFun (partialDerivReal_const 0 0) x
  · change (fderiv ℝ (fun y : Euclid3 ↦
      (-(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)) y) x)
      (EuclideanSpace.single 1 1) = 0
    rw [ContinuousLinearMap.fderiv]; simp
  · change (fderiv ℝ (fun y : Euclid3 ↦ (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ) y) x)
      (EuclideanSpace.single 2 1) = 0
    rw [ContinuousLinearMap.fderiv]; simp

private lemma partialDerivReal_mul_crossE1Euclid3 (k : Fin 3) {φ : Euclid3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Euclid3) :
    partialDerivReal k (fun y : Euclid3 ↦ crossE1Euclid3 y k * φ y) x =
      crossE1Euclid3 x k * partialDerivReal k φ x := by
  rw [partialDerivReal_apply,
    fderiv_fun_mul ((contDiff_crossE1Euclid3_apply k).differentiable (by simp) x)
      (hφ.differentiable (by simp) x)]
  have h0k := partialDerivReal_crossE1Euclid3_self k x
  rw [partialDerivReal_apply] at h0k; simp [partialDerivReal_apply, h0k]

private lemma isSmoothCompactSupportedOn_mul_crossE1Euclid3 {Ω : Set Euclid3} (k : Fin 3)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Ω φ) :
    IsSmoothCompactSupportedOn Ω (fun y : Euclid3 ↦ crossE1Euclid3 y k * φ y) :=
  ⟨hφ.1.mul_left, (contDiff_crossE1Euclid3_apply k).mul hφ.2.1,
    (tsupport_mul_subset_right (f := fun y ↦ crossE1Euclid3 y k) (g := φ)).trans hφ.2.2⟩

private lemma sum_mul_crossE1Euclid3_eq_neg (u : Vec3C) (w : Euclid3) :
    ∑ j : Fin 3, u j * ((crossE1Euclid3 w j : ℝ) : ℂ) =
      -(∑ j : Fin 3, crossE1Vec3C u j * (w j : ℂ)) := by
  simp only [Fin.sum_univ_three, crossE1Euclid3_zero, crossE1Euclid3_one, crossE1Euclid3_two,
    crossE1Vec3C_zero, crossE1Vec3C_one, crossE1Vec3C_two]; push_cast; ring

private lemma locallyIntegrableOn_complex_iff {U : Set Euclid3} {f : Euclid3 → ℂ} :
    LocallyIntegrableOn f U volume ↔
      LocallyIntegrableOn (fun x ↦ (f x).re) U volume ∧
        LocallyIntegrableOn (fun x ↦ (f x).im) U volume :=
  ⟨fun hf ↦ ⟨Complex.reCLM.locallyIntegrableOn_comp hf, Complex.imCLM.locallyIntegrableOn_comp hf⟩,
   fun ⟨hre, him⟩ ↦ by
     rw [show f = fun x ↦ ((f x).re : ℂ) + Complex.I • ((f x).im : ℂ) from
       funext fun x ↦ Complex.ext (by simp) (by simp)]
     exact (Complex.ofRealCLM.locallyIntegrableOn_comp hre).add
       ((Complex.ofRealCLM.locallyIntegrableOn_comp him).smul Complex.I)⟩

/-- Strong divergence-free condition and strong momentum PDE almost everywhere on an open set `Ω`
for a distributional solution of `IsDistributionalOseenResolventOn Ω 0 om s 0 v p` with weak
Hessian `D2v` and weak pressure gradient `Dp`. -/
theorem strong_oseen_pde_ae {Ω : Set Euclid3} (hΩ : IsOpen Ω) {om s : ℝ}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C}
    (hsol : IsDistributionalOseenResolventOn Ω 0 om s 0 v p)
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v)
    (hgradp : HasWeakGradScalarOn Ω p Dp) :
    (∀ᵐ x ∂(volume.restrict Ω), divOfGrad (Dv x) = 0) ∧
    (∀ᵐ x ∂(volume.restrict Ω),
      (Complex.I * (s : ℂ)) • v x + (om : ℂ) • rotationalDriftVal x (v x) (Dv x) -
        laplacianOfHess (D2v x) + Dp x = 0) := by
  refine ⟨divOfGrad_ae_eq_zero_of_weak_div_zero hΩ hhess.1 hsol.2.2.2.1, ?_⟩
  let R : Euclid3 → Vec3C := fun x ↦
    (Complex.I * (s : ℂ)) • v x + (om : ℂ) • rotationalDriftVal x (v x) (Dv x) -
      laplacianOfHess (D2v x) + Dp x
  have hcomp : ∀ i₀ : Fin 3, ∀ᵐ x ∂(volume.restrict Ω), R x i₀ = 0 := by
    intro i₀
    have hv_loc (j : Fin 3) : LocallyIntegrableOn (fun x ↦ v x j) Ω volume :=
      locallyIntegrableOn_complex_iff.2 ⟨(hhess.1 j 0).1.1, (hhess.1 j 0).2.1⟩
    have hDv_loc (j k : Fin 3) : LocallyIntegrableOn (fun x ↦ Dv x (j, k)) Ω volume :=
      locallyIntegrableOn_complex_iff.2 ⟨(hhess.1 j k).1.2.1, (hhess.1 j k).2.2.1⟩
    have hD2_loc (j k l : Fin 3) : LocallyIntegrableOn (fun x ↦ D2v x (j, k, l)) Ω volume :=
      locallyIntegrableOn_complex_iff.2 ⟨(hhess.2 j k l).1.1.2.1, (hhess.2 j k l).1.2.2.1⟩
    have hDp_loc (j : Fin 3) : LocallyIntegrableOn (fun x ↦ Dp x j) Ω volume :=
      locallyIntegrableOn_complex_iff.2 ⟨(hgradp j).1.2.1, (hgradp j).2.2.1⟩
    have hcross_loc : LocallyIntegrableOn (fun x ↦ crossE1Vec3C (v x) i₀) Ω volume := by
      fin_cases i₀
      · exact locallyIntegrableOn_const 0
      · exact (hv_loc 2).neg
      · exact hv_loc 1
    have hconv_loc : LocallyIntegrableOn
        (fun x ↦ directionalConvect (crossE1Euclid3 x) (Dv x) i₀) Ω volume := by
      simp only [directionalConvect_apply]
      refine locInt_finsetSum Finset.univ fun k _ ↦ ?_
      have hcont : Continuous (fun x : Euclid3 ↦ ((crossE1Euclid3 x k : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (contDiff_crossE1Euclid3_apply k).continuous
      simpa only [smul_eq_mul] using
        (hDv_loc i₀ k).continuousOn_smul hΩ.isLocallyClosed hcont.continuousOn
    have hlap_loc : LocallyIntegrableOn (fun x ↦ laplacianOfHess (D2v x) i₀) Ω volume := by
      simp only [laplacianOfHess_apply]
      exact locInt_finsetSum Finset.univ fun k _ ↦ hD2_loc i₀ k k
    have hR_loc : LocallyIntegrableOn (fun x ↦ R x i₀) Ω volume := by
      have h1 : LocallyIntegrableOn (fun x ↦ (Complex.I * (s : ℂ)) * v x i₀) Ω volume :=
        (hv_loc i₀).smul (Complex.I * (s : ℂ))
      have h2 : LocallyIntegrableOn
          (fun x ↦ (om : ℂ) * rotationalDriftVal x (v x) (Dv x) i₀) Ω volume :=
        (hcross_loc.sub hconv_loc).smul (om : ℂ)
      convert ((h1.add h2).sub hlap_loc).add (hDp_loc i₀) using 1
      ext x
      simp only [R, Pi.add_apply, Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
    obtain ⟨hR_re, hR_im⟩ := locallyIntegrableOn_complex_iff.1 hR_loc
    refine ae_eq_zero_complex_of_setIntegral_mul_eq_zero hΩ hR_re hR_im fun φ hφ ↦ ?_
    let Φ : Euclid3 → Fin 3 → ℝ := fun x j ↦ if j = i₀ then φ x else 0
    have hΦ_test : ∀ j : Fin 3, IsSmoothCompactSupportedOn Ω (fun x ↦ Φ x j) := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simpa [Φ] using hφ
      · simp only [Φ, hj, ite_false]
        exact ⟨HasCompactSupport.zero, contDiff_const, by simp⟩
    have hdist : ∫ x in Ω, ((∑ j : Fin 3, v x j *
          ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
            (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
            (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
            (∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) +
            ((0 : ℝ) : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))) -
          p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) = 0 := by
      simpa using hsol.2.2.2.2 Φ hΦ_test
    have hΦ_deriv (j k : Fin 3) (x : Euclid3) :
        partialDerivReal k (fun y ↦ Φ y j) x = if j = i₀ then partialDerivReal k φ x else 0 := by
      by_cases hj : j = i₀
      · subst hj; simp [Φ]
      · simp [Φ, hj]
    have hΦ_deriv2 (j k : Fin 3) (x : Euclid3) :
        multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x =
          if j = i₀ then
            multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x else 0 := by
      by_cases hj : j = i₀
      · subst hj; simp [Φ]
      · simp only [Φ, hj, ite_false]
        rw [multiIndexPartialDeriv_add _ _ contDiff_const, multiIndexPartialDeriv_unitMultiIndex,
          multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_const]
        exact congrFun (partialDerivReal_const k 0) x
    let g1 : Euclid3 → ℂ := fun x ↦
      ((Complex.I * (s : ℂ)) * v x i₀ + (om : ℂ) * crossE1Vec3C (v x) i₀) * (φ x : ℂ)
    let g3 : Euclid3 → ℂ := fun x ↦
      (om : ℂ) * ∑ k : Fin 3, v x i₀ *
        (partialDerivReal k (fun y ↦ crossE1Euclid3 y k * φ y) x : ℂ)
    let g4 : Euclid3 → ℂ := fun x ↦
      ∑ k : Fin 3, v x i₀ *
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)
    let g5 : Euclid3 → ℂ := fun x ↦ p x * (partialDerivReal i₀ φ x : ℂ)
    have hpt : ∀ x : Euclid3,
        (∑ j : Fin 3, v x j *
          ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
            (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
            (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
            (∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) +
            ((0 : ℝ) : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))) -
          p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ) =
        ((g1 x + g3 x) - g4 x) - g5 x := by
      intro x
      have hcr : ∑ j : Fin 3, v x j * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) =
          -(crossE1Vec3C (v x) i₀ * (φ x : ℂ)) := by
        rw [sum_mul_crossE1Euclid3_eq_neg]
        congr 1
        rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Φ, hj]) (by simp)]
        simp [Φ]
      have hterm1 : ∑ j : Fin 3, v x j * ((Complex.I * (s : ℂ)) * (Φ x j : ℂ)) =
          (Complex.I * (s : ℂ)) * v x i₀ * (φ x : ℂ) := by
        rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Φ, hj]) (by simp)]
        simp only [Φ, ite_true]; ring
      have hterm3 : ∑ j : Fin 3, v x j * ((om : ℂ) * ∑ k : Fin 3,
            ((crossE1Euclid3 x k : ℝ) : ℂ) * (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) =
          g3 x := by
        dsimp only [g3]
        simp_rw [hΦ_deriv, partialDerivReal_mul_crossE1Euclid3 _ hφ.2.1 x]
        rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj]) (by simp)]
        simp only [ite_true, Finset.mul_sum, Complex.ofReal_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hterm4 : ∑ j : Fin 3, v x j * ∑ k : Fin 3,
            (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
              (fun y ↦ Φ y j) x : ℂ) = g4 x := by
        dsimp only [g4]
        simp_rw [hΦ_deriv2]
        rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj]) (by simp)]
        simp only [ite_true, Finset.mul_sum]
      have hterm5 : ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ) =
          (partialDerivReal i₀ φ x : ℂ) := by
        simp_rw [hΦ_deriv]
        rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [hk]) (by simp)]
        simp
      have hexp : ∑ j : Fin 3, v x j *
            ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
              (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
              (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
                (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
              (∑ k : Fin 3, (multiIndexPartialDeriv
                (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) +
              ((0 : ℝ) : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ)) =
          (∑ j : Fin 3, v x j * ((Complex.I * (s : ℂ)) * (Φ x j : ℂ))) -
            (om : ℂ) * (∑ j : Fin 3, v x j *
              ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ)) +
            (∑ j : Fin 3, v x j * ((om : ℂ) * ∑ k : Fin 3,
              ((crossE1Euclid3 x k : ℝ) : ℂ) * (partialDerivReal k (fun y ↦ Φ y j) x : ℂ))) -
            (∑ j : Fin 3, v x j * ∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) := by
        simp only [Complex.ofReal_zero, zero_mul, add_zero, Finset.mul_sum,
          mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        congr 1; congr 1; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp, hterm1, hcr, hterm3, hterm4, hterm5]
      dsimp only [g1, g5]; ring
    simp_rw [hpt] at hdist
    have hi1 : Integrable g1 (volume.restrict Ω) := by
      have hloc := ((hv_loc i₀).smul (Complex.I * (s : ℂ))).add (hcross_loc.smul (om : ℂ))
      obtain ⟨hr, hi⟩ := locallyIntegrableOn_complex_iff.1 hloc
      exact integrable_complex_mul_of_loc hr hi hφ
    have hi3_k (k : Fin 3) : Integrable (fun x ↦ v x i₀ *
        (partialDerivReal k (fun y ↦ crossE1Euclid3 y k * φ y) x : ℂ)) (volume.restrict Ω) :=
      integrable_complex_mul_of_loc (hhess.1 i₀ k).1.1 (hhess.1 i₀ k).2.1
        ((isSmoothCompactSupportedOn_mul_crossE1Euclid3 k hφ).partialDerivReal k)
    have hi3 : Integrable g3 (volume.restrict Ω) :=
      (integrable_finsetSum Finset.univ fun k _ ↦ hi3_k k).const_mul _
    have hi4_k (k : Fin 3) : Integrable (fun x ↦ v x i₀ *
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ))
        (volume.restrict Ω) :=
      integrable_complex_mul_of_loc (hhess.2 i₀ k k).1.1.1 (hhess.2 i₀ k k).1.2.1
        (hφ.multiIndexPartialDeriv _)
    have hi4 : Integrable g4 (volume.restrict Ω) :=
      integrable_finsetSum Finset.univ fun k _ ↦ hi4_k k
    have hi5 : Integrable g5 (volume.restrict Ω) :=
      integrable_complex_mul_of_loc (hgradp i₀).1.1 (hgradp i₀).2.1 (hφ.partialDerivReal i₀)
    have hdist' : (((∫ x in Ω, g1 x) + (∫ x in Ω, g3 x)) - ∫ x in Ω, g4 x) -
        ∫ x in Ω, g5 x = 0 := by
      have ha1 := integral_add hi1 hi3
      have ha2 := integral_sub (hi1.add hi3) hi4
      have ha3 := integral_sub ((hi1.add hi3).sub hi4) hi5
      simp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 ha3
      rw [← ha1, ← ha2, ← ha3]
      exact hdist
    have hg3_eq : ∫ x in Ω, g3 x =
        (om : ℂ) * ∑ k : Fin 3,
          -∫ x in Ω, (Dv x (i₀, k) * (crossE1Euclid3 x k : ℂ)) * (φ x : ℂ) := by
      dsimp only [g3]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hi3_k k]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [setIntegral_ibp_unit' (hhess.1 i₀ k) (isSmoothCompactSupportedOn_mul_crossE1Euclid3 k hφ)]
      congr 1; refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      push_cast; ring
    have hg4_eq : ∫ x in Ω, g4 x = ∑ k : Fin 3, ∫ x in Ω, D2v x (i₀, k, k) * (φ x : ℂ) := by
      dsimp only [g4]
      rw [integral_finsetSum Finset.univ fun k _ ↦ hi4_k k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hm := (hhess.2 i₀ k k).1.setIntegral_mul_eq hφ
      have habs : multiIndexAbs (unitMultiIndex k + unitMultiIndex k) = 2 := by
        fin_cases k <;> simp [multiIndexAbs, unitMultiIndex, Fin.sum_univ_three]
      rw [habs] at hm; simpa using hm
    have hg5_eq : ∫ x in Ω, g5 x = -∫ x in Ω, Dp x i₀ * (φ x : ℂ) :=
      setIntegral_ibp_unit' (hgradp i₀) hφ
    rw [hg3_eq, hg4_eq, hg5_eq] at hdist'
    have hj3_k (k : Fin 3) :
        Integrable (fun x ↦ (Dv x (i₀, k) * (crossE1Euclid3 x k : ℂ)) * (φ x : ℂ))
          (volume.restrict Ω) := by
      have hcont : Continuous (fun x : Euclid3 ↦ ((crossE1Euclid3 x k : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (contDiff_crossE1Euclid3_apply k).continuous
      have hloc : LocallyIntegrableOn
          (fun x ↦ Dv x (i₀, k) * (crossE1Euclid3 x k : ℂ)) Ω volume := by
        simpa only [smul_eq_mul, mul_comm] using
          (hDv_loc i₀ k).continuousOn_smul hΩ.isLocallyClosed hcont.continuousOn
      obtain ⟨hr, hi⟩ := locallyIntegrableOn_complex_iff.1 hloc
      exact integrable_complex_mul_of_loc hr hi hφ
    have hj4_k (k : Fin 3) : Integrable (fun x ↦ D2v x (i₀, k, k) * (φ x : ℂ))
        (volume.restrict Ω) :=
      integrable_complex_mul_of_loc (hhess.2 i₀ k k).1.1.2.1 (hhess.2 i₀ k k).1.2.2.1 hφ
    have hj5 : Integrable (fun x ↦ Dp x i₀ * (φ x : ℂ)) (volume.restrict Ω) :=
      integrable_complex_mul_of_loc (hgradp i₀).1.2.1 (hgradp i₀).2.2.1 hφ
    have hcomb : ∫ x in Ω, R x i₀ * (φ x : ℂ) =
        (((∫ x in Ω, g1 x) +
          (om : ℂ) * ∑ k : Fin 3,
            -∫ x in Ω, (Dv x (i₀, k) * (crossE1Euclid3 x k : ℂ)) * (φ x : ℂ)) -
          ∑ k : Fin 3, ∫ x in Ω, D2v x (i₀, k, k) * (φ x : ℂ)) -
          (-∫ x in Ω, Dp x i₀ * (φ x : ℂ)) := by
      have hj3_sum : Integrable (fun x ↦ (om : ℂ) * ∑ k : Fin 3,
          (Dv x (i₀, k) * (crossE1Euclid3 x k : ℂ)) * (φ x : ℂ)) (volume.restrict Ω) :=
        (integrable_finsetSum Finset.univ fun k _ ↦ hj3_k k).const_mul _
      have hj4_sum : Integrable (fun x ↦ ∑ k : Fin 3, D2v x (i₀, k, k) * (φ x : ℂ))
          (volume.restrict Ω) :=
        integrable_finsetSum Finset.univ fun k _ ↦ hj4_k k
      have h3 : (om : ℂ) * ∑ k : Fin 3,
            -∫ x in Ω, (Dv x (i₀, k) * (crossE1Euclid3 x k : ℂ)) * (φ x : ℂ) =
          -(∫ x in Ω, (om : ℂ) * ∑ k : Fin 3,
            (Dv x (i₀, k) * (crossE1Euclid3 x k : ℂ)) * (φ x : ℂ)) := by
        rw [Finset.sum_neg_distrib, mul_neg,
          ← integral_finsetSum Finset.univ fun k _ ↦ hj3_k k, ← integral_const_mul]
      have h4 : ∑ k : Fin 3, ∫ x in Ω, D2v x (i₀, k, k) * (φ x : ℂ) =
          ∫ x in Ω, ∑ k : Fin 3, D2v x (i₀, k, k) * (φ x : ℂ) :=
        (integral_finsetSum Finset.univ fun k _ ↦ hj4_k k).symm
      rw [h3, h4, ← sub_eq_add_neg, sub_neg_eq_add]
      have hs1 := integral_sub hi1 hj3_sum
      have hs2 := integral_sub (hi1.sub hj3_sum) hj4_sum
      have hs3 := integral_add ((hi1.sub hj3_sum).sub hj4_sum) hj5
      simp only [Pi.sub_apply] at hs1 hs2 hs3
      rw [← hs1, ← hs2, ← hs3]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      simp only [R, g1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        rotationalDriftVal_apply, directionalConvect_apply, laplacianOfHess_apply]
      rw [add_mul, sub_mul, add_mul, mul_sub, sub_mul, mul_assoc (om : ℂ), Finset.mul_sum,
        Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      have hcomm1 : (∑ k : Fin 3, (om : ℂ) * ((crossE1Euclid3 x k : ℂ) * Dv x (i₀, k)) *
            (φ x : ℂ)) =
          ∑ k : Fin 3, (om : ℂ) * (Dv x (i₀, k) * (crossE1Euclid3 x k : ℂ) * (φ x : ℂ)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hcomm1]; ring
    exact hcomb.trans hdist'
  filter_upwards [ae_all_iff.2 hcomp] with x hx
  ext i₀; simpa [R] using hx i₀

/-- If `divOfGrad (Dv x) = 0` a.e. on an open set `Ω` and `HasWeakSpatialHessVec Ω v Dv D2v`, then
the contracted weak Hessian `∑ j, D2v x (j, j, a) = 0` almost everywhere on `Ω` for each `a`. -/
theorem sum_hess_div_ae_eq_zero {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v)
    (hdiv : ∀ᵐ x ∂(volume.restrict Ω), divOfGrad (Dv x) = 0) (a : Fin 3) :
    ∀ᵐ x ∂(volume.restrict Ω), ∑ j : Fin 3, D2v x (j, j, a) = 0 := by
  have hloc : LocallyIntegrableOn (fun x ↦ ∑ j : Fin 3, D2v x (j, j, a)) Ω volume :=
    locInt_finsetSum Finset.univ fun j _ ↦
      locallyIntegrableOn_complex_iff.2 ⟨(hhess.2 j j a).2.1.2.1, (hhess.2 j j a).2.2.2.1⟩
  obtain ⟨hre, him⟩ := locallyIntegrableOn_complex_iff.1 hloc
  refine ae_eq_zero_complex_of_setIntegral_mul_eq_zero hΩ hre him fun φ hφ ↦ ?_
  have hint_d2 (j : Fin 3) : Integrable (fun x ↦ D2v x (j, j, a) * (φ x : ℂ)) (volume.restrict Ω) :=
    integrable_complex_mul_of_loc (hhess.2 j j a).2.1.2.1 (hhess.2 j j a).2.2.2.1 hφ
  have hint_dv (j : Fin 3) :
      Integrable (fun x ↦ Dv x (j, j) * (partialDerivReal a φ x : ℂ)) (volume.restrict Ω) :=
    integrable_complex_mul_of_loc (hhess.2 j j a).2.1.1 (hhess.2 j j a).2.2.1
      (hφ.partialDerivReal a)
  calc ∫ x in Ω, (∑ j : Fin 3, D2v x (j, j, a)) * (φ x : ℂ)
      = ∑ j : Fin 3, ∫ x in Ω, D2v x (j, j, a) * (φ x : ℂ) := by
          simp_rw [Finset.sum_mul]
          exact integral_finsetSum Finset.univ fun j _ ↦ hint_d2 j
    _ = ∑ j : Fin 3, -∫ x in Ω, Dv x (j, j) * (partialDerivReal a φ x : ℂ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact (neg_eq_iff_eq_neg.2 (setIntegral_ibp_unit' (hhess.2 j j a).2 hφ)).symm
    _ = -∫ x in Ω, (∑ j : Fin 3, Dv x (j, j)) * (partialDerivReal a φ x : ℂ) := by
          rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun j _ ↦ hint_dv j]
          simp_rw [Finset.sum_mul]
    _ = 0 := by
          have hae0 : (fun x ↦ (∑ j : Fin 3, Dv x (j, j)) * (partialDerivReal a φ x : ℂ)) =ᵐ[
              volume.restrict Ω] 0 := hdiv.mono fun x hx ↦ by
            change (∑ j : Fin 3, Dv x (j, j)) * (partialDerivReal a φ x : ℂ) = 0
            rw [show ∑ j : Fin 3, Dv x (j, j) = divOfGrad (Dv x) from rfl, hx, zero_mul]
          rw [integral_eq_zero_of_ae hae0, neg_zero]

/-! ### Section 2: Weak Harmonicity of the Pressure -/

private lemma partialDerivReal_comm (j k : Fin 3) {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : Euclid3) :
    partialDerivReal j (partialDerivReal k φ) x = partialDerivReal k (partialDerivReal j φ) x := by
  have h := congrFun (multiIndexPartialDeriv_add (unitMultiIndex j) (unitMultiIndex k) hφ) x
  have h' := congrFun (multiIndexPartialDeriv_add (unitMultiIndex k) (unitMultiIndex j) hφ) x
  rw [add_comm] at h'
  simpa only [multiIndexPartialDeriv_unitMultiIndex] using h.symm.trans h'

private lemma partialDerivReal_finsetSum (j : Fin 3) {ι : Type*} (s : Finset ι)
    (f : ι → Euclid3 → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (x : Euclid3) :
    partialDerivReal j (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDerivReal j (f i) x := by
  simp only [partialDerivReal_apply]
  have hfd : HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i hi ↦ ((hf i hi).differentiable (by simp) x).hasFDerivAt
  rw [hfd.fderiv, sum_apply]

private lemma laplacian_eq_sum_partialDerivReal {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : Euclid3) :
    Δ φ x = ∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := (contDiff_succ_iff_fderiv.1 (hφ.of_le (by simp))).2.2
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
    (h1.differentiable one_ne_zero x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbk : (EuclideanSpace.basisFun (Fin 3) ℝ) k = EuclideanSpace.single k (1 : ℝ) := by
    simp [EuclideanSpace.basisFun_apply]
  rw [hbk, show partialDerivReal k (partialDerivReal k φ) x =
      fderiv ℝ (partialDerivReal k φ) x (EuclideanSpace.single k (1 : ℝ)) from
    partialDerivReal_apply k _ x]
  rfl

private lemma rotational_grad_test_identity {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (j : Fin 3) (x : Euclid3) :
    -(crossE1Euclid3 (WithLp.toLp 2 fun k ↦ partialDerivReal k φ x) j) +
        ∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k (partialDerivReal j φ) x =
      partialDerivReal j (fun y ↦ ∑ k : Fin 3, crossE1Euclid3 y k * partialDerivReal k φ y) x := by
  rw [partialDerivReal_finsetSum j Finset.univ _ fun k _ ↦
    (contDiff_crossE1Euclid3_apply k).mul (contDiff_partialDerivReal k hφ)]
  have hprod (k : Fin 3) :
      partialDerivReal j (fun y ↦ crossE1Euclid3 y k * partialDerivReal k φ y) x =
        partialDerivReal j (fun y ↦ crossE1Euclid3 y k) x * partialDerivReal k φ x +
          crossE1Euclid3 x k * partialDerivReal j (partialDerivReal k φ) x := by
    rw [partialDerivReal_apply,
      fderiv_fun_mul ((contDiff_crossE1Euclid3_apply k).differentiable (by simp) x)
        ((contDiff_partialDerivReal k hφ).differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, ← partialDerivReal_apply]
    ring
  simp_rw [hprod, partialDerivReal_comm j _ hφ x, Finset.sum_add_distrib]
  congr 1
  have h10 : partialDerivReal 0 (fun y : Euclid3 ↦ crossE1Euclid3 y 1) x = 0 := by
    change (fderiv ℝ (fun y : Euclid3 ↦
      (-(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)) y) x)
      (EuclideanSpace.single 0 1) = 0
    rw [ContinuousLinearMap.fderiv]; simp
  have h20 : partialDerivReal 0 (fun y : Euclid3 ↦ crossE1Euclid3 y 2) x = 0 := by
    change (fderiv ℝ (fun y : Euclid3 ↦ (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ) y) x)
      (EuclideanSpace.single 0 1) = 0
    rw [ContinuousLinearMap.fderiv]; simp
  have h21 : partialDerivReal 1 (fun y : Euclid3 ↦ crossE1Euclid3 y 2) x = 1 := by
    change (fderiv ℝ (fun y : Euclid3 ↦ (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ) y) x)
      (EuclideanSpace.single 1 1) = 1
    rw [ContinuousLinearMap.fderiv]; simp
  have h12 : partialDerivReal 2 (fun y : Euclid3 ↦ crossE1Euclid3 y 1) x = -1 := by
    change (fderiv ℝ (fun y : Euclid3 ↦
      (-(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)) y) x)
      (EuclideanSpace.single 2 1) = -1
    rw [ContinuousLinearMap.fderiv]; simp
  have h0j (m : Fin 3) : partialDerivReal m (fun y : Euclid3 ↦ crossE1Euclid3 y 0) x = 0 :=
    congrFun (partialDerivReal_const m 0) x
  have h11 := partialDerivReal_crossE1Euclid3_self 1 x
  have h22 := partialDerivReal_crossE1Euclid3_self 2 x
  match j with
  | 0 =>
      rw [Fin.sum_univ_three, h0j 0, h10, h20]
      simp [crossE1Euclid3_zero]
  | 1 =>
      rw [Fin.sum_univ_three, h0j 1, h11, h21]
      simp [crossE1Euclid3_one]
  | 2 =>
      rw [Fin.sum_univ_three, h0j 2, h12, h22]
      simp [crossE1Euclid3_two]

private def vec3CProjCLM (j : Fin 3) : Vec3C →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ w j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The real and imaginary parts of the pressure `p` of any distributional solution of
`IsDistributionalOseenResolventOn Ω 0 om s 0 v p` are weakly harmonic on `Ω`. -/
theorem weaklyHarmonicOn_pressure_of_oseen {Ω : Set Euclid3} (hΩ : IsOpen Ω) {om s : ℝ}
    {v : Euclid3 → Vec3C} {p : Euclid3 → ℂ}
    (hsol : IsDistributionalOseenResolventOn Ω 0 om s 0 v p) :
    WeaklyHarmonicOn volume ⟨Ω, hΩ⟩ (fun x ↦ (p x).re) ∧
    WeaklyHarmonicOn volume ⟨Ω, hΩ⟩ (fun x ↦ (p x).im) := by
  obtain ⟨hp_re, hp_im⟩ := locallyIntegrableOn_complex_iff.1 hsol.2.1
  have hv_loc (j : Fin 3) : LocallyIntegrableOn (fun x ↦ v x j) Ω volume :=
    (vec3CProjCLM j).locallyIntegrableOn_comp hsol.1
  have hlap_supp (φ : 𝓓(⟨Ω, hΩ⟩, ℝ)) :
      IsSmoothCompactSupportedOn Ω (fun y ↦ Δ (φ : Euclid3 → ℝ) y) := by
    have hφ : IsSmoothCompactSupportedOn Ω (φ : Euclid3 → ℝ) :=
      ⟨φ.hasCompactSupport, φ.contDiff, φ.tsupport_subset⟩
    have heq : (fun y ↦ Δ (φ : Euclid3 → ℝ) y) = fun y ↦
        ∑ k : Fin 3, partialDerivReal k (partialDerivReal k (φ : Euclid3 → ℝ)) y := by
      ext y; exact laplacian_eq_sum_partialDerivReal φ.contDiff y
    rw [heq]
    exact isSmoothCompactSupportedOn_finsetSum Finset.univ fun k _ ↦
      (hφ.partialDerivReal k).partialDerivReal k
  have hint_c (φ : 𝓓(⟨Ω, hΩ⟩, ℝ)) :
      ∫ x in Ω, p x * (Δ (φ : Euclid3 → ℝ) x : ℂ) = 0 := by
    have hφ : IsSmoothCompactSupportedOn Ω (φ : Euclid3 → ℝ) :=
      ⟨φ.hasCompactSupport, φ.contDiff, φ.tsupport_subset⟩
    let Φ : Euclid3 → Fin 3 → ℝ := fun x j ↦ partialDerivReal j (φ : Euclid3 → ℝ) x
    have hΦ_test : ∀ j : Fin 3, IsSmoothCompactSupportedOn Ω (fun x ↦ Φ x j) :=
      fun j ↦ hφ.partialDerivReal j
    let ψrot : Euclid3 → ℝ :=
      fun y ↦ ∑ k : Fin 3, crossE1Euclid3 y k * partialDerivReal k (φ : Euclid3 → ℝ) y
    have hψrot : IsSmoothCompactSupportedOn Ω ψrot :=
      isSmoothCompactSupportedOn_finsetSum Finset.univ fun k _ ↦
        isSmoothCompactSupportedOn_mul_crossE1Euclid3 k (hφ.partialDerivReal k)
    let ψlap : Euclid3 → ℝ := fun y ↦ Δ (φ : Euclid3 → ℝ) y
    have hψlap : IsSmoothCompactSupportedOn Ω ψlap := hlap_supp φ
    have hdist : ∫ x in Ω, ((∑ j : Fin 3, v x j *
          ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
            (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
            (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
            (∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) +
            ((0 : ℝ) : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))) -
          p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) = 0 := by
      simpa using hsol.2.2.2.2 Φ hΦ_test
    let f1 : Euclid3 → ℂ := fun x ↦
      (Complex.I * (s : ℂ)) * ∑ j : Fin 3, v x j * (partialDerivReal j (φ : Euclid3 → ℝ) x : ℂ)
    let f2 : Euclid3 → ℂ := fun x ↦
      (om : ℂ) * ∑ j : Fin 3, v x j * (partialDerivReal j ψrot x : ℂ)
    let f3 : Euclid3 → ℂ := fun x ↦ ∑ j : Fin 3, v x j * (partialDerivReal j ψlap x : ℂ)
    let f4 : Euclid3 → ℂ := fun x ↦ p x * (Δ (φ : Euclid3 → ℝ) x : ℂ)
    have hpt : ∀ x : Euclid3,
        (∑ j : Fin 3, v x j *
          ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
            (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
            (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
            (∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) +
            ((0 : ℝ) : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))) -
          p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ) =
        ((f1 x + f2 x) - f3 x) - f4 x := by
      intro x
      have hrot (j : Fin 3) :
          -((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
            ∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j) x : ℂ) =
          (partialDerivReal j ψrot x : ℂ) := by
        exact_mod_cast rotational_grad_test_identity φ.contDiff j x
      have hlap_j (j : Fin 3) :
          ∑ k : Fin 3, (multiIndexPartialDeriv
            (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ) =
          (partialDerivReal j ψlap x : ℂ) := by
        have h1 : ψlap = fun y ↦
            ∑ k : Fin 3, partialDerivReal k (partialDerivReal k (φ : Euclid3 → ℝ)) y := by
          ext y; exact laplacian_eq_sum_partialDerivReal φ.contDiff y
        have h2 : partialDerivReal j ψlap x =
            ∑ k : Fin 3, multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x := by
          rw [h1, partialDerivReal_finsetSum j Finset.univ _ fun k _ ↦
            contDiff_partialDerivReal k (contDiff_partialDerivReal k φ.contDiff)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [multiIndexPartialDeriv_add _ _ (contDiff_partialDerivReal j φ.contDiff),
            multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex,
            partialDerivReal_comm j k (contDiff_partialDerivReal k φ.contDiff) x]
          have hcomm_fn : partialDerivReal j (partialDerivReal k (φ : Euclid3 → ℝ)) =
              partialDerivReal k (partialDerivReal j (φ : Euclid3 → ℝ)) := by
            ext y; exact partialDerivReal_comm j k φ.contDiff y
          rw [hcomm_fn]
        rw [h2]; push_cast; rfl
      have hp_lap : ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ) =
          (Δ (φ : Euclid3 → ℝ) x : ℂ) := by
        rw [laplacian_eq_sum_partialDerivReal φ.contDiff x]; push_cast; rfl
      rw [hp_lap]
      have hsum_j : ∀ j : Fin 3,
          v x j * ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
            (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
            (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
            (∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) +
            ((0 : ℝ) : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ)) =
          (Complex.I * (s : ℂ)) * (v x j * (partialDerivReal j (φ : Euclid3 → ℝ) x : ℂ)) +
            (om : ℂ) * (v x j * (partialDerivReal j ψrot x : ℂ)) -
            v x j * (partialDerivReal j ψlap x : ℂ) := fun j ↦ by
        rw [hlap_j j, ← hrot j]
        simp only [Φ, Complex.ofReal_zero, zero_mul, add_zero]; ring
      dsimp only [f1, f2, f3, f4]
      simp_rw [hsum_j, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hpt] at hdist
    have hint_v (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Ω ψ) :
        Integrable (fun x ↦ ∑ j : Fin 3, v x j * (partialDerivReal j ψ x : ℂ))
          (volume.restrict Ω) :=
      integrable_finsetSum Finset.univ fun j _ ↦ by
        obtain ⟨hr, hi⟩ := locallyIntegrableOn_complex_iff.1 (hv_loc j)
        exact integrable_complex_mul_of_loc hr hi (hψ.partialDerivReal j)
    have hf1 : Integrable f1 (volume.restrict Ω) := (hint_v _ hφ).const_mul _
    have hf2 : Integrable f2 (volume.restrict Ω) := (hint_v _ hψrot).const_mul _
    have hf3 : Integrable f3 (volume.restrict Ω) := hint_v _ hψlap
    have hf4 : Integrable f4 (volume.restrict Ω) := integrable_complex_mul_of_loc hp_re hp_im hψlap
    have ha1 := integral_add hf1 hf2
    have ha2 := integral_sub (hf1.add hf2) hf3
    have ha3 := integral_sub ((hf1.add hf2).sub hf3) hf4
    simp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 ha3
    rw [ha3, ha2, ha1] at hdist
    have hz1 : ∫ x in Ω, f1 x = 0 := by
      dsimp only [f1]; rw [integral_const_mul, hsol.2.2.2.1 _ hφ, mul_zero]
    have hz2 : ∫ x in Ω, f2 x = 0 := by
      dsimp only [f2]; rw [integral_const_mul, hsol.2.2.2.1 _ hψrot, mul_zero]
    rw [hz1, hz2, hsol.2.2.2.1 _ hψlap] at hdist
    simpa [f4] using hdist
  have hcomp_int (φ : 𝓓(⟨Ω, hΩ⟩, ℝ)) :
      Integrable (fun x ↦ p x * (Δ (φ : Euclid3 → ℝ) x : ℂ)) (volume.restrict Ω) :=
    integrable_complex_mul_of_loc hp_re hp_im (hlap_supp φ)
  have hzero_compl (φ : 𝓓(⟨Ω, hΩ⟩, ℝ)) (c : ℂ →L[ℝ] ℝ) :
      ∫ x, Δ (φ : Euclid3 → ℝ) x • c (p x) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((hlap_supp φ).2.2 hm)]]
    have h := (c.integral_comp_comm (hcomp_int φ)).trans (congrArg c (hint_c φ))
    rw [map_zero] at h
    convert h using 1
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    rw [show p x * (Δ (φ : Euclid3 → ℝ) x : ℂ) = Δ (φ : Euclid3 → ℝ) x • p x by
      rw [Complex.real_smul, mul_comm], c.map_smul]
  exact ⟨weaklyHarmonicOn_iff.2 ⟨hp_re, fun φ ↦ hzero_compl φ Complex.reCLM⟩,
    weaklyHarmonicOn_iff.2 ⟨hp_im, fun φ ↦ hzero_compl φ Complex.imCLM⟩⟩

/-! ### Section 3: Interior $L^{6/5}$ Stokes Regularity Bootstrap -/

private def hessCLMOfMatrix (A : Fin 3 → Fin 3 → ℝ) : Euclid3 →L[ℝ] Euclid3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun b : Fin 3 ↦ ∑ a : Fin 3, A b a * w a
      map_add' := fun u w ↦ by ext b; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by ext b; simp [Finset.mul_sum, mul_left_comm] }

private lemma hessCLMOfMatrix_apply_basis (A : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    hessCLMOfMatrix A (euclid3Basis a) b = A b a := by
  rw [euclid3Basis_apply]
  change ∑ c : Fin 3, A b c * (EuclideanSpace.single a (1 : ℝ)) c = A b a
  rw [Finset.sum_eq_single a (fun c _ hc ↦ by simp [EuclideanSpace.single, hc]) (by simp)]
  simp [EuclideanSpace.single]

private lemma norm_hessCLMOfMatrix_le (A : Fin 3 → Fin 3 → ℝ) :
    ‖hessCLMOfMatrix A‖ ≤ ∑ b : Fin 3, ∑ a : Fin 3, |A b a| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun a _ ↦ abs_nonneg _) fun w ↦ ?_
  calc ‖hessCLMOfMatrix A w‖
      ≤ ∑ b : Fin 3, |hessCLMOfMatrix A w b| := by
          have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
            fun (b : Fin 3) _ ↦ abs_nonneg (hessCLMOfMatrix A w b)
          rw [EuclideanSpace.norm_eq]
          refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
          simpa only [Real.norm_eq_abs] using hsq
    _ ≤ ∑ b : Fin 3, ∑ a : Fin 3, |A b a| * ‖w‖ := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          change |∑ a : Fin 3, A b a * w a| ≤ _
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w a) (abs_nonneg _)
    _ = (∑ b : Fin 3, ∑ a : Fin 3, |A b a|) * ‖w‖ := by simp_rw [← Finset.sum_mul]

private lemma euclid3_eq_sum_single (v : Euclid3) :
    v = ∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ) := by
  ext k
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single k
    (fun i _ hi ↦ by simp [PiLp.smul_apply, EuclideanSpace.single, hi.symm]) (by simp)]
  simp [PiLp.smul_apply, EuclideanSpace.single]

private lemma hasWeakFDerivOn_grad_of_hess {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {g : Euclid3 → Euclid3} {A : Euclid3 → Fin 3 → Fin 3 → ℝ}
    (h : ∀ k l : Fin 3, HasMultiIndexWeakDeriv Ω (unitMultiIndex l)
      (fun x ↦ g x k) (fun x ↦ A x k l)) :
    HasWeakFDerivOn volume ⟨Ω, hΩ⟩ g (fun x ↦ hessCLMOfMatrix (A x)) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let spanK (k : Fin 3) : ℝ →L[ℝ] Euclid3 :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))
  have hg_loc : LocallyIntegrableOn g Ω volume := by
    have heq : g = fun x ↦ ∑ k : Fin 3, g x k • EuclideanSpace.single k (1 : ℝ) :=
      funext fun x ↦ euclid3_eq_sum_single (g x)
    rw [heq]
    exact locInt_finsetSum Finset.univ fun k _ ↦ (spanK k).locallyIntegrableOn_comp (h k 0).1
  refine b.hasWeakFDerivOn_of_forall hg_loc fun l ↦ ?_
  have hbl : b l = EuclideanSpace.single l (1 : ℝ) := by simp [b, EuclideanSpace.basisFun_apply]
  have hAl_loc : LocallyIntegrableOn (fun x ↦ hessCLMOfMatrix (A x) (b l)) Ω volume := by
    have heq : (fun x ↦ hessCLMOfMatrix (A x) (b l)) =
        fun x ↦ ∑ k : Fin 3, A x k l • EuclideanSpace.single k (1 : ℝ) := by
      ext x k
      rw [WithLp.ofLp_sum, Finset.sum_apply, hbl, ← euclid3Basis_apply l,
        hessCLMOfMatrix_apply_basis]
      rw [Finset.sum_eq_single k
        (fun i _ hi ↦ by simp [PiLp.smul_apply, EuclideanSpace.single, hi.symm]) (by simp)]
      simp [PiLp.smul_apply, EuclideanSpace.single]
    rw [heq]
    exact locInt_finsetSum Finset.univ fun k _ ↦ (spanK k).locallyIntegrableOn_comp (h k l).2.1
  rw [hasWeakLineDerivOn_iff hg_loc hAl_loc]
  intro φ hφ hφc hφs
  have hφ_supp : IsSmoothCompactSupportedOn Ω φ := ⟨hφc, hφ, hφs⟩
  have hline (x : Euclid3) : lineDeriv ℝ φ x (b l) = partialDerivReal l φ x := by
    rw [hbl, partialDerivReal_apply, (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hcoord (k : Fin 3) :
      ∫ x, lineDeriv ℝ φ x (b l) • g x k = -∫ x, φ x • A x k l := by
    have hid := (h k l).2.2 φ hφ_supp
    simp only [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
      neg_one_mul] at hid
    have hset1 : ∫ x, lineDeriv ℝ φ x (b l) • g x k = ∫ x in Ω, g x k * partialDerivReal l φ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ by
        simp [hline x, partialDerivReal_apply, fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (hφs hm)]]
      exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by rw [hline x, smul_eq_mul, mul_comm]
    have hset2 : ∫ x, φ x • A x k l = ∫ x in Ω, A x k l * φ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφs hm)]]
      exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by rw [smul_eq_mul, mul_comm]
    rw [hset1, hset2, hid]
  have hint_lhs : Integrable (fun x ↦ lineDeriv ℝ φ x (b l) • g x) volume :=
    hg_loc.integrable_smul_left_of_hasCompactSupport
      (by simpa only [hline] using (hφ_supp.partialDerivReal l).2.1.continuous)
      (by simpa only [hline] using (hφ_supp.partialDerivReal l).1)
      (by simpa only [hline] using (hφ_supp.partialDerivReal l).2.2)
  have hint_rhs : Integrable (fun x ↦ φ x • hessCLMOfMatrix (A x) (b l)) volume :=
    hAl_loc.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc hφs
  ext k
  change (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ) (∫ x, lineDeriv ℝ φ x (b l) • g x) =
    -((EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ) (∫ x, φ x • hessCLMOfMatrix (A x) (b l)))
  rw [← (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).integral_comp_comm hint_lhs,
    ← (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).integral_comp_comm hint_rhs]
  convert hcoord k using 2 <;> [skip; congr 1] <;> ext x
  · simp
  · change φ x • hessCLMOfMatrix (A x) (b l) k = φ x • A x k l
    rw [hbl, ← euclid3Basis_apply l, hessCLMOfMatrix_apply_basis]

private lemma memLp_of_ball_le {x₀ : Euclid3} {R : ℝ} {q p : ℝ≥0∞} (hqp : q ≤ p)
    {F : Type*} [NormedAddCommGroup F] {f : Euclid3 → F}
    (hf : MemLp f p (volume.restrict (ball x₀ R))) :
    MemLp f q (volume.restrict (ball x₀ R)) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact hf.mono_exponent hqp

private lemma memLp_real_of_memLp_vec {μ : Measure Euclid3} {p : ℝ≥0∞} {ι : Type*} [Fintype ι]
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ (f x i).re) p μ ∧ MemLp (fun x ↦ (f x i).im) p μ := by
  have hi : MemLp (fun x ↦ f x i) p μ :=
    hf.mono ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ PiLp.norm_apply_le (f x) i)
  exact ⟨hi.mono (Complex.continuous_re.comp_aestronglyMeasurable hi.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (f x i)),
    hi.mono (Complex.continuous_im.comp_aestronglyMeasurable hi.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (f x i))⟩

private lemma exists_cutoff_w1p_on_ball {x₀ : Euclid3} {r : ℝ} (hr : 0 < r)
    {q : ℝ≥0∞} {η : Euclid3 → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : tsupport η ⊆ closedBall x₀ ((3 / 2 : ℝ) * r))
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu : HasWeakFDerivOn volume ⟨ball x₀ (2 * r), isOpen_ball⟩ u (fun x ↦ innerSL ℝ (g x)))
    (hu_mem : MemLp u q (volume.restrict (ball x₀ (2 * r))))
    (hg_mem : MemLp g q (volume.restrict (ball x₀ (2 * r)))) :
    let B : Set Euclid3 := ball x₀ (2 * r)
    let G1 : Euclid3 → Euclid3 := fun x ↦ η x • g x + u x • ∇ η x
    HasWeakFDerivOn volume ⊤ (B.indicator (fun x ↦ η x • u x))
      (fun x ↦ innerSL ℝ (B.indicator G1 x)) ∧
    MemLp (B.indicator (fun x ↦ η x • u x)) q
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) ∧
    MemLp (B.indicator G1) q (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
  intro B G1
  set K : Set Euclid3 := closedBall x₀ ((3 / 2 : ℝ) * r)
  have hK : IsCompact K := isCompact_closedBall x₀ ((3 / 2 : ℝ) * r)
  have hKB : K ⊆ B := closedBall_subset_ball (by linarith)
  have hη_cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport η).trans hη_supp)
  have hgradη_cd : ContDiff ℝ ∞ (∇ η) :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.contDiff.comp (hη_cd.fderiv_right (by simp))
  have hgradη_zero : ∀ x ∉ K, ∇ η x = 0 := fun x hx ↦ ext_inner_right ℝ fun y ↦ by
    rw [inner_gradient_left, fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (hη_supp hm), zero_apply,
      inner_zero_left]
  have huη_top : HasWeakFDerivOn volume ⊤ (B.indicator (fun x ↦ η x • u x))
      (fun x ↦ innerSL ℝ (B.indicator G1 x)) :=
    ((hu.contDiff_smul_gradient hη_cd).indicator_of_isCompact hK hKB
      (ae_of_all _ fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (f := η) fun hm ↦ hx (hη_supp hm)])
      (ae_of_all _ fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (f := η) fun hm ↦ hx (hη_supp hm),
          hgradη_zero x hx])).congr_ae_deriv
      (ae_of_all _ fun x ↦ by
        change B.indicator (fun y ↦ innerSL ℝ (G1 y)) x = innerSL ℝ (B.indicator G1 x)
        by_cases hx : x ∈ B <;> simp [hx])
  obtain ⟨Cη, hCη⟩ := hη_cs.exists_bound_of_continuous hη_cd.continuous
  obtain ⟨Cgr, hCgr⟩ := (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
    by_contra fun h ↦ hx (hgradη_zero x h)).exists_bound_of_continuous hgradη_cd.continuous
  have hmulB {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Euclid3 → F}
      (hf : MemLp f q (volume.restrict B)) : MemLp (fun x ↦ η x • f x) q (volume.restrict B) :=
    (hf.norm.const_mul Cη).mono'
      (hη_cd.continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hCη x) (norm_nonneg _))
  have hG1_B : MemLp G1 q (volume.restrict B) := (hmulB hg_mem).add
    ((hu_mem.norm.const_mul Cgr).mono'
      (hu_mem.aestronglyMeasurable.smul hgradη_cd.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hCgr x) (norm_nonneg _)))
  refine ⟨huη_top, ?_, ?_⟩ <;> rw [Opens.coe_top, Measure.restrict_univ]
  · exact (memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).2
      (hmulB hu_mem)
  · exact (memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).2 hG1_B

private lemma smulRight_eq_sum_euclid3Basis (c : Euclid3 →L[ℝ] ℝ) (w : Euclid3) :
    c.smulRight w = ∑ j : Fin 3, ∑ k : Fin 3,
      (c (euclid3Basis k) * w j) • ((innerSL ℝ (euclid3Basis k)).smulRight (euclid3Basis j)) := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have hz : z = ∑ k : Fin 3, ⟪euclid3Basis k, z⟫_ℝ • euclid3Basis k :=
    (euclid3Basis.sum_repr' z).symm
  have hw : w = ∑ j : Fin 3, w j • euclid3Basis j := by
    simpa only [← real_inner_comm (euclid3Basis _), inner_euclid3Basis] using
      (euclid3Basis.sum_repr' w).symm
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  conv_lhs => rw [hz, hw]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, smul_smul, smul_smul]; congr 1; ring

private lemma memLp_cutoff_hess_on_ball {x₀ : Euclid3} {r : ℝ} {q : ℝ≥0∞} {η : Euclid3 → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : tsupport η ⊆ closedBall x₀ ((3 / 2 : ℝ) * r))
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3} {H : Euclid3 → Euclid3 →L[ℝ] Euclid3}
    (hu_mem : MemLp u q (volume.restrict (ball x₀ (2 * r))))
    (hg_mem : MemLp g q (volume.restrict (ball x₀ (2 * r))))
    (hH_mem : MemLp H q (volume.restrict (ball x₀ (2 * r)))) :
    MemLp (fun x ↦ (η x • H x + (fderiv ℝ η x).smulRight (g x)) +
        (u x • fderiv ℝ (∇ η) x + (innerSL ℝ (g x)).smulRight (∇ η x)))
      q (volume.restrict (ball x₀ (2 * r))) := by
  set B := ball x₀ (2 * r); set K := closedBall x₀ ((3 / 2 : ℝ) * r)
  have hK : IsCompact K := isCompact_closedBall x₀ ((3 / 2 : ℝ) * r)
  have hfdη_cd : ContDiff ℝ ∞ (fderiv ℝ η) := hη_cd.fderiv_right (by simp)
  have hgradη_cd : ContDiff ℝ ∞ (∇ η) :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.contDiff.comp hfdη_cd
  have hfdgr_cd : ContDiff ℝ ∞ (fderiv ℝ (∇ η)) := hgradη_cd.fderiv_right (by simp)
  have hfd0 : ∀ x ∉ K, fderiv ℝ η x = 0 := fun x hx ↦
    fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (hη_supp hm)
  have hgr0 : ∀ x ∉ K, ∇ η x = 0 := fun x hx ↦ ext_inner_right ℝ fun y ↦ by
    rw [inner_gradient_left, hfd0 x hx, zero_apply, inner_zero_left]
  have hfgr0 : ∀ x ∉ K, fderiv ℝ (∇ η) x = 0 := fun x hx ↦
    (Filter.EventuallyEq.fderiv_eq (Filter.eventually_iff_exists_mem.2
      ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hx, hgr0⟩)).trans (fderiv_const_apply 0)
  have hbd {F : Type} [NormedAddCommGroup F] {f : Euclid3 → F}
      (hf : Continuous f) (h0 : ∀ x ∉ K, f x = 0) : ∃ C, ∀ x, ‖f x‖ ≤ C :=
    (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by_contra fun h ↦ hx (h0 x h)).exists_bound_of_continuous hf
  obtain ⟨Cη, hCη⟩ := hbd hη_cd.continuous fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hη_supp hm)
  obtain ⟨Cfd, hCfd⟩ := hbd hfdη_cd.continuous hfd0
  obtain ⟨Cgr, hCgr⟩ := hbd hgradη_cd.continuous hgr0
  obtain ⟨C2, hC2⟩ := hbd hfdgr_cd.continuous hfgr0
  have hgj (j : Fin 3) : MemLp (fun x ↦ g x j) q (volume.restrict B) :=
    hg_mem.mono ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable
      hg_mem.aestronglyMeasurable) (ae_of_all _ fun x ↦ PiLp.norm_apply_le (g x) j)
  have hsmul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Euclid3 → ℝ}
      (hf : MemLp f q (volume.restrict B)) (c : F) :
      MemLp (fun x ↦ f x • c) q (volume.restrict B) :=
    (hf.norm.const_mul ‖c‖).mono' (hf.aestronglyMeasurable.smul aestronglyMeasurable_const)
      (ae_of_all _ fun x ↦ by rw [norm_smul, mul_comm])
  have h1 : MemLp (fun x ↦ η x • H x) q (volume.restrict B) :=
    (hH_mem.norm.const_mul Cη).mono'
      (hη_cd.continuous.aestronglyMeasurable.smul hH_mem.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hCη x) (norm_nonneg _))
  have h2 : MemLp (fun x ↦ (fderiv ℝ η x).smulRight (g x)) q (volume.restrict B) := by
    rw [show (fun x ↦ (fderiv ℝ η x).smulRight (g x)) = fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3,
      ((fderiv ℝ η x) (euclid3Basis k) * g x j) •
        ((innerSL ℝ (euclid3Basis k)).smulRight (euclid3Basis j)) from
      funext fun x ↦ smulRight_eq_sum_euclid3Basis _ _]
    refine memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun k _ ↦ hsmul ?_ _
    exact ((hgj j).norm.const_mul Cfd).mono'
      (((hfdη_cd.continuous.clm_apply continuous_const).aestronglyMeasurable).mul
        (hgj j).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (((fderiv ℝ η x).le_opNorm (euclid3Basis k)).trans
            (by rw [euclid3Basis.orthonormal.1 k, mul_one]; exact hCfd x)) (norm_nonneg _))
  have h3 : MemLp (fun x ↦ u x • fderiv ℝ (∇ η) x) q (volume.restrict B) :=
    (hu_mem.norm.const_mul C2).mono'
      (hu_mem.aestronglyMeasurable.smul hfdgr_cd.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC2 x) (norm_nonneg _))
  have h4 : MemLp (fun x ↦ (innerSL ℝ (g x)).smulRight (∇ η x)) q (volume.restrict B) := by
    rw [show (fun x ↦ (innerSL ℝ (g x)).smulRight (∇ η x)) = fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3,
      (g x k * ∇ η x j) • ((innerSL ℝ (euclid3Basis k)).smulRight (euclid3Basis j)) from
      funext fun x ↦ by
        rw [smulRight_eq_sum_euclid3Basis]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [innerSL_apply_apply, inner_euclid3Basis]]
    refine memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun k _ ↦ hsmul ?_ _
    exact ((hgj k).norm.const_mul Cgr).mono'
      ((hgj k).aestronglyMeasurable.mul
        ((EuclideanSpace.proj j).continuous.comp hgradη_cd.continuous).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (∇ η x) j).trans (hCgr x))
          (norm_nonneg _))
  exact (h1.add h2).add (h3.add h4)

private lemma exists_cutoff_w2p_on_ball {x₀ : Euclid3} {r : ℝ} (hr : 0 < r)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {η : Euclid3 → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : tsupport η ⊆ closedBall x₀ ((3 / 2 : ℝ) * r))
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3} {H : Euclid3 → Euclid3 →L[ℝ] Euclid3}
    (hu : HasWeakFDerivOn volume ⟨ball x₀ (2 * r), isOpen_ball⟩ u (fun x ↦ innerSL ℝ (g x)))
    (hg : HasWeakFDerivOn volume ⟨ball x₀ (2 * r), isOpen_ball⟩ g H)
    (hu_mem : MemLp u q (volume.restrict (ball x₀ (2 * r))))
    (hg_mem : MemLp g q (volume.restrict (ball x₀ (2 * r))))
    (hH_mem : MemLp H q (volume.restrict (ball x₀ (2 * r)))) :
    let B : Set Euclid3 := ball x₀ (2 * r)
    let H1 : Euclid3 → Euclid3 →L[ℝ] Euclid3 := fun x ↦
      (η x • H x + (fderiv ℝ η x).smulRight (g x)) +
        (u x • fderiv ℝ (∇ η) x + (innerSL ℝ (g x)).smulRight (∇ η x))
    ∃ w : Wkp (volume : Measure Euclid3) ⊤ q 2,
      Wkp.value 2 w =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
        B.indicator (fun x ↦ η x • u x) ∧
      Wkp.iteratedGradient 1 w =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
        B.indicator H1 ∧
      (∀ᵐ x ∂(volume : Measure Euclid3), x ∉ closedBall x₀ ((3 / 2 : ℝ) * r) →
        Wkp.value 2 w x = 0) := by
  intro B H1
  set K : Set Euclid3 := closedBall x₀ ((3 / 2 : ℝ) * r)
  let G1 : Euclid3 → Euclid3 := fun x ↦ η x • g x + u x • ∇ η x
  have hK : IsCompact K := isCompact_closedBall x₀ ((3 / 2 : ℝ) * r)
  have hgradη_cd : ContDiff ℝ ∞ (∇ η) :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.contDiff.comp (hη_cd.fderiv_right (by simp))
  have hfd0 : ∀ x ∉ K, fderiv ℝ η x = 0 := fun x hx ↦
    fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (hη_supp hm)
  have hgr0 : ∀ x ∉ K, ∇ η x = 0 := fun x hx ↦ ext_inner_right ℝ fun y ↦ by
    rw [inner_gradient_left, hfd0 x hx, zero_apply, inner_zero_left]
  have hfgr0 : ∀ x ∉ K, fderiv ℝ (∇ η) x = 0 := fun x hx ↦
    (Filter.EventuallyEq.fderiv_eq (Filter.eventually_iff_exists_mem.2
      ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hx, hgr0⟩)).trans (fderiv_const_apply 0)
  obtain ⟨huη_top, hu_top_mem, hG1_top_mem⟩ :=
    exists_cutoff_w1p_on_ball hr hη_cd hη_supp hu hu_mem hg_mem
  have hG1_top : HasWeakFDerivOn volume ⊤ (B.indicator G1) (B.indicator H1) := by
    refine ((hg.contDiff_smul hη_cd).add (hu.smul_contDiff hgradη_cd)).indicator_of_isCompact
      hK (closedBall_subset_ball (by linarith)) (ae_of_all _ fun x hx ↦ ?_)
      (ae_of_all _ fun x hx ↦ ?_)
    · simp [image_eq_zero_of_notMem_tsupport (f := η) fun hm ↦ hx (hη_supp hm), hgr0 x hx]
    · simp [image_eq_zero_of_notMem_tsupport (f := η) fun hm ↦ hx (hη_supp hm),
        hfd0 x hx, hgr0 x hx, hfgr0 x hx]
  have hH1_top : MemLp (B.indicator H1) q
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).2
      (memLp_cutoff_hess_on_ball hη_cd hη_supp hu_mem hg_mem hH_mem)
  have hu1_w : HasWeakFDerivOn volume ⊤ (hu_top_mem.toLp _)
      (fun x ↦ innerSL ℝ (hG1_top_mem.toLp _ x)) :=
    (huη_top.congr_ae hu_top_mem.coeFn_toLp.symm).congr_ae_deriv
      (hG1_top_mem.coeFn_toLp.mono fun _ hx ↦ congrArg (innerSL ℝ) hx.symm)
  let u1 : Wkp (volume : Measure Euclid3) ⊤ q 1 := W1p.mk _ _ hu1_w
  have hw2_w : HasWeakFDerivOn volume ⊤ (Wkp.iteratedGradient 0 u1) (hH1_top.toLp _) :=
    (hG1_top.congr_ae (congrArg (fun f : Lp Euclid3 q _ ↦ (f : Euclid3 → Euclid3))
      ((Wkp.iteratedGradient_zero u1).trans (W1p.gradient_mk _ _ hu1_w)) ▸
      hG1_top_mem.coeFn_toLp.symm)).congr_ae_deriv hH1_top.coeFn_toLp.symm
  let w : Wkp (volume : Measure Euclid3) ⊤ q 2 := Wkp.mk 0 u1 (hH1_top.toLp _) hw2_w
  have hw_val : Wkp.value 2 w =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
      B.indicator (fun x ↦ η x • u x) :=
    congrArg (fun f : Lp ℝ q _ ↦ (f : Euclid3 → ℝ)) ((Wkp.value_mk 0 u1 _ hw2_w).trans
      ((Wkp.value_one u1).trans (W1p.value_mk _ _ hu1_w))) ▸ hu_top_mem.coeFn_toLp
  refine ⟨w, hw_val, congrArg (fun f : Lp (Euclid3 →L[ℝ] Euclid3) q _ ↦ (f : Euclid3 → _))
    (Wkp.iteratedGradient_mk 0 u1 _ hw2_w) ▸ hH1_top.coeFn_toLp, ?_⟩
  filter_upwards [hw_val.filter_mono (le_of_eq (congrArg ae (by
    rw [Opens.coe_top, Measure.restrict_univ])))] with x hx hxK
  rw [hx]; by_cases hxB : x ∈ B
  · rw [Set.indicator_of_mem hxB]
    simp [image_eq_zero_of_notMem_tsupport (f := η) fun hm ↦ hxK (hη_supp hm)]
  · rw [Set.indicator_of_notMem hxB]

private lemma memLp_euclid3_of_entries {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {p : ℝ≥0∞}
    {F : Euclid3 → EuclideanSpace ℂ ι} (hF : ∀ i : ι, MemLp (fun x ↦ F x i) p μ) :
    MemLp F p μ := by
  refine (memLp_finsetSum Finset.univ fun i _ ↦ (hF i).norm).mono'
    ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
      (aestronglyMeasurable_iff_aemeasurable.2 (AEMeasurable.of_eval fun i ↦
        (hF i).aestronglyMeasurable.aemeasurable)))
    (ae_of_all _ fun x ↦ ?_)
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    fun (i : ι) _ ↦ norm_nonneg (F x i)
  rw [← PiLp.norm_sq_eq_of_L2] at hsq
  nlinarith [norm_nonneg (F x),
    Finset.sum_nonneg (s := Finset.univ) fun (i : ι) _ ↦ norm_nonneg (F x i)]

private lemma hasWeakGradScalarOn_sub_const {Ω : Set Euclid3} {p : Euclid3 → ℂ}
    {Dp : Euclid3 → Vec3C} (hgradp : HasWeakGradScalarOn Ω p Dp) (c : ℂ) :
    HasWeakGradScalarOn Ω (fun x ↦ p x - c) Dp := fun k ↦ by
  have hc0 : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) (fun _ ↦ c) 0 := by
    refine ⟨?_, ?_⟩
    · have h := hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k)
        (contDiff_const (c := c.re))
      have hz : multiIndexPartialDeriv (unitMultiIndex k) (fun _ : Euclid3 ↦ c.re) = 0 := by
        ext x; simp [multiIndexPartialDeriv_unitMultiIndex]
      rwa [hz] at h
    · have h := hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k)
        (contDiff_const (c := c.im))
      have hz : multiIndexPartialDeriv (unitMultiIndex k) (fun _ : Euclid3 ↦ c.im) = 0 := by
        ext x; simp [multiIndexPartialDeriv_unitMultiIndex]
      rwa [hz] at h
  simpa using (hgradp k).sub hc0

private lemma interior_cutoff_pres_field {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {pq : ℝ≥0∞} [Fact (1 ≤ pq)] {x₀ : Euclid3} {r : ℝ} (hr : 0 < r) (hBsub : ball x₀ (2 * r) ⊆ Ω)
    {η : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_supp : tsupport η ⊆ closedBall x₀ ((3 / 2 : ℝ) * r))
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C} (c : ℂ) (hgradp : HasWeakGradScalarOn Ω p Dp)
    (hpq : MemLp (fun x ↦ p x - c) pq (volume.restrict (ball x₀ (2 * r))))
    (hDpq : MemLp Dp pq (volume.restrict (ball x₀ (2 * r)))) :
    let B : Set Euclid3 := ball x₀ (2 * r)
    let K : Set Euclid3 := closedBall x₀ ((3 / 2 : ℝ) * r)
    ∃ (prRe prIm : W1p (volume : Measure Euclid3) ⊤ pq),
      (∀ᵐ x ∂(volume : Measure Euclid3), x ∉ K → W1p.value prRe x = 0) ∧
      (∀ᵐ x ∂(volume : Measure Euclid3), x ∉ K → W1p.value prIm x = 0) ∧
      (∀ a : Fin 3,
        (((gradEntryC (euclid3Basis a)).compLpL pq volume
            (lpOfTopL Euclid3 Euclid3 pq (W1p.gradient prRe)) +
          Complex.I • (gradEntryC (euclid3Basis a)).compLpL pq volume
            (lpOfTopL Euclid3 Euclid3 pq (W1p.gradient prIm)) :
          Lp ℂ pq volume) : Euclid3 → ℂ) =ᵐ[volume]
          B.indicator (fun x ↦ (η x : ℂ) * Dp x a + ((∇ η x a : ℝ) : ℂ) * (p x - c))) := by
  intro B K
  obtain ⟨hpRe_wfd, hpIm_wfd⟩ :=
    hasWeakFDerivOn_re_im_of_hasWeakGradScalarOn hΩ (hasWeakGradScalarOn_sub_const hgradp c)
  have hBo : (⟨B, isOpen_ball⟩ : Opens Euclid3) ≤ ⟨Ω, hΩ⟩ := hBsub
  have hpq_re : MemLp (fun x ↦ (p x - c).re) pq (volume.restrict B) :=
    hpq.mono (Complex.continuous_re.comp_aestronglyMeasurable hpq.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (p x - c))
  have hpq_im : MemLp (fun x ↦ (p x - c).im) pq (volume.restrict B) :=
    hpq.mono (Complex.continuous_im.comp_aestronglyMeasurable hpq.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (p x - c))
  obtain ⟨hpRe_top, hpRe_um, hpRe_gm⟩ := exists_cutoff_w1p_on_ball hr hη_cd hη_supp
    (hpRe_wfd.mono hBo) hpq_re (reVecC.comp_memLp' hDpq)
  obtain ⟨hpIm_top, hpIm_um, hpIm_gm⟩ := exists_cutoff_w1p_on_ball hr hη_cd hη_supp
    (hpIm_wfd.mono hBo) hpq_im (imVecC.comp_memLp' hDpq)
  let prRe : W1p (volume : Measure Euclid3) ⊤ pq := W1p.mk _ _
    ((hpRe_top.congr_ae hpRe_um.coeFn_toLp.symm).congr_ae_deriv
      (hpRe_gm.coeFn_toLp.mono fun _ hx ↦ congrArg (innerSL ℝ) hx.symm))
  let prIm : W1p (volume : Measure Euclid3) ⊤ pq := W1p.mk _ _
    ((hpIm_top.congr_ae hpIm_um.coeFn_toLp.symm).congr_ae_deriv
      (hpIm_gm.coeFn_toLp.mono fun _ hx ↦ congrArg (innerSL ℝ) hx.symm))
  have hsupp : ∀ {u : Euclid3 → ℝ} {pr : W1p (volume : Measure Euclid3) ⊤ pq},
      (W1p.value pr : Euclid3 → ℝ) =ᵐ[volume] B.indicator (fun x ↦ η x • u x) →
      ∀ᵐ x ∂(volume : Measure Euclid3), x ∉ K → W1p.value pr x = 0 := fun hval ↦
    hval.mono fun x hx hxK ↦ by
      rw [hx]; by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]
        simp [image_eq_zero_of_notMem_tsupport (f := η) fun hm ↦ hxK (hη_supp hm)]
      · rw [Set.indicator_of_notMem hxB]
  refine ⟨prRe, prIm,
    hsupp (by rw [W1p.value_mk]
              simpa only [Opens.coe_top, Measure.restrict_univ] using hpRe_um.coeFn_toLp),
    hsupp (by rw [W1p.value_mk]
              simpa only [Opens.coe_top, Measure.restrict_univ] using hpIm_um.coeFn_toLp),
    fun a ↦ ?_⟩
  have h7 : (W1p.gradient prRe : Euclid3 → Euclid3) =ᵐ[volume]
      B.indicator (fun x ↦ η x • reVecC (Dp x) + (p x - c).re • ∇ η x) := by
    rw [W1p.gradient_mk]; simpa only [Opens.coe_top, Measure.restrict_univ] using hpRe_gm.coeFn_toLp
  have h8 : (W1p.gradient prIm : Euclid3 → Euclid3) =ᵐ[volume]
      B.indicator (fun x ↦ η x • imVecC (Dp x) + (p x - c).im • ∇ η x) := by
    rw [W1p.gradient_mk]; simpa only [Opens.coe_top, Measure.restrict_univ] using hpIm_gm.coeFn_toLp
  let gL := (gradEntryC (euclid3Basis a)).compLpL pq (volume : Measure Euclid3)
  filter_upwards [Lp.coeFn_add (gL (lpOfTopL Euclid3 Euclid3 pq (W1p.gradient prRe)))
      (Complex.I • gL (lpOfTopL Euclid3 Euclid3 pq (W1p.gradient prIm))),
    Lp.coeFn_smul Complex.I (gL (lpOfTopL Euclid3 Euclid3 pq (W1p.gradient prIm))),
    (gradEntryC (euclid3Basis a)).coeFn_compLpL (lpOfTopL Euclid3 Euclid3 pq (W1p.gradient prRe)),
    (gradEntryC (euclid3Basis a)).coeFn_compLpL (lpOfTopL Euclid3 Euclid3 pq (W1p.gradient prIm)),
    coeFn_lpOfTopL (W1p.gradient prRe), coeFn_lpOfTopL (W1p.gradient prIm), h7, h8]
    with x e1 e2 e3 e4 e5 e6 e7 e8
  rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, e5, e6, e7, e8, gradEntryC_apply,
    gradEntryC_apply, ← real_inner_comm (euclid3Basis a), ← real_inner_comm (euclid3Basis a),
    inner_euclid3Basis, inner_euclid3Basis]
  by_cases hx : x ∈ B
  · simp only [Set.indicator_of_mem hx, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      reVecC_apply, imVecC_apply]
    apply Complex.ext <;> simp <;> ring
  · simp only [Set.indicator_of_notMem hx, PiLp.zero_apply, Complex.ofReal_zero,
      smul_zero, add_zero]

private lemma interior_cutoff_vel_field {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {pq : ℝ≥0∞} [Fact (1 ≤ pq)] {x₀ : Euclid3} {r : ℝ} (hr : 0 < r) (hBsub : ball x₀ (2 * r) ⊆ Ω)
    {η : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_supp : tsupport η ⊆ closedBall x₀ ((3 / 2 : ℝ) * r))
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v)
    (hvq : MemLp v pq (volume.restrict (ball x₀ (2 * r))))
    (hDvq : MemLp Dv pq (volume.restrict (ball x₀ (2 * r))))
    (hD2vq : MemLp D2v pq (volume.restrict (ball x₀ (2 * r)))) :
    let B : Set Euclid3 := ball x₀ (2 * r)
    let K : Set Euclid3 := closedBall x₀ ((3 / 2 : ℝ) * r)
    ∃ (wRe wIm : Fin 3 → Wkp (volume : Measure Euclid3) ⊤ pq 2),
      (∀ i, ∀ᵐ x ∂(volume : Measure Euclid3), x ∉ K → Wkp.value 2 (wRe i) x = 0) ∧
      (∀ i, ∀ᵐ x ∂(volume : Measure Euclid3), x ∉ K → Wkp.value 2 (wIm i) x = 0) ∧
      (∀ i a b : Fin 3,
        (((hessEntryC (euclid3Basis a) (euclid3Basis b)).compLpL pq volume
            (lpOfTopL Euclid3 (Euclid3 →L[ℝ] Euclid3) pq (Wkp.iteratedGradient 1 (wRe i))) +
          Complex.I • (hessEntryC (euclid3Basis a) (euclid3Basis b)).compLpL pq volume
            (lpOfTopL Euclid3 (Euclid3 →L[ℝ] Euclid3) pq (Wkp.iteratedGradient 1 (wIm i))) :
          Lp ℂ pq volume) : Euclid3 → ℂ) =ᵐ[volume]
          B.indicator (fun x ↦
            (η x : ℂ) * D2v x (i, b, a) +
            ((fderiv ℝ η x (euclid3Basis a) : ℝ) : ℂ) * Dv x (i, b) +
            ((∇ η x b : ℝ) : ℂ) * Dv x (i, a) +
            ((fderiv ℝ (∇ η) x (euclid3Basis a) b : ℝ) : ℂ) * v x i)) := by
  intro B K
  let spanK (k : Fin 3) : ℝ →L[ℝ] Euclid3 :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))
  let gRe : Fin 3 → Euclid3 → Euclid3 := fun i x ↦ WithLp.toLp 2 fun k ↦ (Dv x (i, k)).re
  let gIm : Fin 3 → Euclid3 → Euclid3 := fun i x ↦ WithLp.toLp 2 fun k ↦ (Dv x (i, k)).im
  let HRe : Fin 3 → Euclid3 → Euclid3 →L[ℝ] Euclid3 :=
    fun i x ↦ hessCLMOfMatrix (fun k l ↦ (D2v x (i, k, l)).re)
  let HIm : Fin 3 → Euclid3 → Euclid3 →L[ℝ] Euclid3 :=
    fun i x ↦ hessCLMOfMatrix (fun k l ↦ (D2v x (i, k, l)).im)
  have hmem_g (i : Fin 3) :
      MemLp (gRe i) pq (volume.restrict B) ∧ MemLp (gIm i) pq (volume.restrict B) := by
    refine ⟨?_, ?_⟩
    · rw [show gRe i = fun x ↦ ∑ k : Fin 3, (Dv x (i, k)).re • EuclideanSpace.single k (1 : ℝ)
        from funext fun x ↦ euclid3_eq_sum_single (gRe i x)]
      exact memLp_finsetSum Finset.univ fun k _ ↦
        (spanK k).comp_memLp' (memLp_real_of_memLp_vec hDvq (i, k)).1
    · rw [show gIm i = fun x ↦ ∑ k : Fin 3, (Dv x (i, k)).im • EuclideanSpace.single k (1 : ℝ)
        from funext fun x ↦ euclid3_eq_sum_single (gIm i x)]
      exact memLp_finsetSum Finset.univ fun k _ ↦
        (spanK k).comp_memLp' (memLp_real_of_memLp_vec hDvq (i, k)).2
  have hmem_H (i : Fin 3) :
      MemLp (HRe i) pq (volume.restrict B) ∧ MemLp (HIm i) pq (volume.restrict B) := by
    let mkL (f : ℂ →ₗ[ℝ] ℝ) : Hess3C →ₗ[ℝ] (Euclid3 →L[ℝ] Euclid3) :=
      { toFun := fun M ↦ hessCLMOfMatrix (fun k l ↦ f (M (i, k, l)))
        map_add' := fun _ _ ↦ by ext w b; simp [hessCLMOfMatrix, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c M ↦ by
          ext w b
          simp only [hessCLMOfMatrix, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk, WithLp.ofLp_toLp, RingHom.id_apply, smul_apply,
            PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [f.map_smul, smul_eq_mul, mul_assoc] }
    refine ⟨(memLp_finsetSum Finset.univ fun k _ ↦ memLp_finsetSum Finset.univ fun l _ ↦
        (memLp_real_of_memLp_vec hD2vq (i, k, l)).1.norm).mono'
      ((mkL Complex.reLm).continuous_of_finiteDimensional.comp_aestronglyMeasurable
        hD2vq.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (norm_hessCLMOfMatrix_le _).trans_eq (by simp only [Real.norm_eq_abs])),
      (memLp_finsetSum Finset.univ fun k _ ↦ memLp_finsetSum Finset.univ fun l _ ↦
        (memLp_real_of_memLp_vec hD2vq (i, k, l)).2.norm).mono'
      ((mkL Complex.imLm).continuous_of_finiteDimensional.comp_aestronglyMeasurable
        hD2vq.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (norm_hessCLMOfMatrix_le _).trans_eq (by simp only [Real.norm_eq_abs]))⟩
  have hBo : (⟨B, isOpen_ball⟩ : Opens Euclid3) ≤ ⟨Ω, hΩ⟩ := hBsub
  have hwRe_ex (i : Fin 3) := exists_cutoff_w2p_on_ball hr hη_cd hη_supp
    ((hasWeakFDerivOn_of_hasMultiIndexWeakDeriv hΩ fun k ↦ (hhess.1 i k).1).mono hBo)
    ((hasWeakFDerivOn_grad_of_hess hΩ fun k l ↦ (hhess.2 i k l).2.1).mono hBo)
    (memLp_real_of_memLp_vec hvq i).1 (hmem_g i).1 (hmem_H i).1
  have hwIm_ex (i : Fin 3) := exists_cutoff_w2p_on_ball hr hη_cd hη_supp
    ((hasWeakFDerivOn_of_hasMultiIndexWeakDeriv hΩ fun k ↦ (hhess.1 i k).2).mono hBo)
    ((hasWeakFDerivOn_grad_of_hess hΩ fun k l ↦ (hhess.2 i k l).2.2).mono hBo)
    (memLp_real_of_memLp_vec hvq i).2 (hmem_g i).2 (hmem_H i).2
  let wRe : Fin 3 → Wkp (volume : Measure Euclid3) ⊤ pq 2 := fun i ↦ (hwRe_ex i).choose
  let wIm : Fin 3 → Wkp (volume : Measure Euclid3) ⊤ pq 2 := fun i ↦ (hwIm_ex i).choose
  refine ⟨wRe, wIm, fun i ↦ (hwRe_ex i).choose_spec.2.2, fun i ↦ (hwIm_ex i).choose_spec.2.2,
    fun i a b ↦ ?_⟩
  have h7 : (Wkp.iteratedGradient 1 (wRe i) : Euclid3 → Euclid3 →L[ℝ] Euclid3) =ᵐ[volume]
      B.indicator (fun x ↦ (η x • HRe i x + (fderiv ℝ η x).smulRight (gRe i x)) +
        ((v x i).re • fderiv ℝ (∇ η) x + (innerSL ℝ (gRe i x)).smulRight (∇ η x))) :=
    (hwRe_ex i).choose_spec.2.1.filter_mono
      (le_of_eq (congrArg ae (by rw [Opens.coe_top, Measure.restrict_univ])))
  have h8 : (Wkp.iteratedGradient 1 (wIm i) : Euclid3 → Euclid3 →L[ℝ] Euclid3) =ᵐ[volume]
      B.indicator (fun x ↦ (η x • HIm i x + (fderiv ℝ η x).smulRight (gIm i x)) +
        ((v x i).im • fderiv ℝ (∇ η) x + (innerSL ℝ (gIm i x)).smulRight (∇ η x))) :=
    (hwIm_ex i).choose_spec.2.1.filter_mono
      (le_of_eq (congrArg ae (by rw [Opens.coe_top, Measure.restrict_univ])))
  let hL := (hessEntryC (euclid3Basis a) (euclid3Basis b)).compLpL pq (volume : Measure Euclid3)
  let uRe := lpOfTopL Euclid3 (Euclid3 →L[ℝ] Euclid3) pq (Wkp.iteratedGradient 1 (wRe i))
  let uIm := lpOfTopL Euclid3 (Euclid3 →L[ℝ] Euclid3) pq (Wkp.iteratedGradient 1 (wIm i))
  filter_upwards [Lp.coeFn_add (hL uRe) (Complex.I • hL uIm), Lp.coeFn_smul Complex.I (hL uIm),
    (hessEntryC (euclid3Basis a) (euclid3Basis b)).coeFn_compLpL uRe,
    (hessEntryC (euclid3Basis a) (euclid3Basis b)).coeFn_compLpL uIm,
    coeFn_lpOfTopL (Wkp.iteratedGradient 1 (wRe i)),
    coeFn_lpOfTopL (Wkp.iteratedGradient 1 (wIm i)), h7, h8] with x e1 e2 e3 e4 e5 e6 e7 e8
  rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, e5, e6, e7, e8, hessEntryC_apply,
    hessEntryC_apply, ← real_inner_comm (euclid3Basis b), ← real_inner_comm (euclid3Basis b),
    inner_euclid3Basis, inner_euclid3Basis]
  by_cases hx : x ∈ B
  · simp only [Set.indicator_of_mem hx, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, innerSL_apply_apply, inner_euclid3Basis,
      HRe, HIm, hessCLMOfMatrix_apply_basis, gRe, gIm]
    apply Complex.ext <;> simp <;> ring
  · simp only [Set.indicator_of_notMem hx, zero_apply, PiLp.zero_apply,
      Complex.ofReal_zero, smul_zero, add_zero]

private lemma interior_cutoff_rhs_memLp {om s : ℝ} {x₀ : Euclid3} {r : ℝ}
    {η : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {p : Euclid3 → ℂ} (c : ℂ) {p65 : ℝ≥0∞}
    (hv65 : MemLp v p65 (volume.restrict (ball x₀ (2 * r))))
    (hDv65 : MemLp Dv p65 (volume.restrict (ball x₀ (2 * r))))
    (hp65 : MemLp (fun x ↦ p x - c) p65 (volume.restrict (ball x₀ (2 * r)))) :
    let B : Set Euclid3 := ball x₀ (2 * r)
    (∀ i : Fin 3, MemLp (B.indicator fun x ↦
      -(η x : ℂ) * ((Complex.I * (s : ℂ)) * v x i + (om : ℂ) * rotationalDriftVal x (v x) (Dv x) i)
        - ∑ k : Fin 3, (((fderiv ℝ η x (euclid3Basis k) : ℝ) : ℂ) * Dv x (i, k) +
          ((∇ η x k : ℝ) : ℂ) * Dv x (i, k) +
          ((fderiv ℝ (∇ η) x (euclid3Basis k) k : ℝ) : ℂ) * v x i) +
        ((∇ η x i : ℝ) : ℂ) * (p x - c)) p65 volume) ∧
    (∀ a : Fin 3, MemLp (B.indicator fun x ↦
      ∑ j : Fin 3, (((∇ η x j : ℝ) : ℂ) * Dv x (j, a) +
        ((fderiv ℝ (∇ η) x (euclid3Basis a) j : ℝ) : ℂ) * v x j)) p65 volume) := by
  intro B
  have hfdη_cd : ContDiff ℝ ∞ (fderiv ℝ η) := hη_cd.fderiv_right (by simp)
  have hgradη_cd : ContDiff ℝ ∞ (∇ η) :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.contDiff.comp hfdη_cd
  have hfdgr_cd : ContDiff ℝ ∞ (fderiv ℝ (∇ η)) := hgradη_cd.fderiv_right (by simp)
  have hmul_c65 {φ : Euclid3 → ℝ} (hφ_cont : Continuous φ)
      {g : Euclid3 → ℂ} (hg : MemLp g p65 (volume.restrict B)) :
      MemLp (fun x ↦ (φ x : ℂ) * g x) p65 (volume.restrict B) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn
      hφ_cont.continuousOn
    exact (hg.norm.const_mul C).mono'
      ((Complex.continuous_ofReal.comp hφ_cont).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      ((ae_restrict_iff' isOpen_ball.measurableSet).2 (ae_of_all _ fun x hx ↦ by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hC x (ball_subset_closedBall hx)) (norm_nonneg _)))
  have hv65_i (i : Fin 3) : MemLp (fun x ↦ v x i) p65 (volume.restrict B) :=
    hv65.mono ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hv65.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ PiLp.norm_apply_le (v x) i)
  have hDv65_ij (i j : Fin 3) : MemLp (fun x ↦ Dv x (i, j)) p65 (volume.restrict B) :=
    hDv65.mono ((PiLp.continuous_apply 2 _ (i, j)).comp_aestronglyMeasurable
      hDv65.aestronglyMeasurable) (ae_of_all _ fun x ↦ PiLp.norm_apply_le (Dv x) (i, j))
  have hrot65 (i : Fin 3) :
      MemLp (fun x ↦ rotationalDriftVal x (v x) (Dv x) i) p65 (volume.restrict B) := by
    let R₀ : ℝ := ‖x₀‖ + 2 * r
    have hR₀ : ∀ x ∈ B, ‖x‖ ≤ R₀ := fun x hx ↦ by
      have h1 : ‖x - x₀‖ < 2 * r := by simpa [B, dist_eq_norm] using hx
      have h2 := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at h2; linarith
    have hrot_vec : MemLp (fun x ↦ rotationalDriftVal x (v x) (Dv x)) p65 (volume.restrict B) :=
      (hv65.norm.add (hDv65.norm.const_mul R₀)).mono'
        (aestronglyMeasurable_rotationalDriftVal
          hv65.aestronglyMeasurable hDv65.aestronglyMeasurable)
        ((ae_restrict_iff' isOpen_ball.measurableSet).2 (ae_of_all _ fun x hx ↦
          (norm_rotationalDriftVal_le x (v x) (Dv x)).trans
            (add_le_add_right (mul_le_mul_of_nonneg_right (hR₀ x hx) (norm_nonneg _)) _)))
    exact hrot_vec.mono ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
      hrot_vec.aestronglyMeasurable) (ae_of_all _ fun x ↦ PiLp.norm_apply_le _ i)
  have hc_grad (k : Fin 3) : Continuous fun x ↦ ∇ η x k :=
    (PiLp.continuous_apply 2 _ k).comp hgradη_cd.continuous
  have hc_fdgr (a k : Fin 3) : Continuous fun x ↦ fderiv ℝ (∇ η) x (euclid3Basis a) k :=
    (PiLp.continuous_apply 2 _ k).comp
      ((ContinuousLinearMap.apply ℝ Euclid3 (euclid3Basis a)).continuous.comp hfdgr_cd.continuous)
  constructor
  · intro i
    refine (memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).2 ?_
    have h1 := (hmul_c65 hη_cd.continuous
      (((hv65_i i).const_mul (Complex.I * (s : ℂ))).add ((hrot65 i).const_mul (om : ℂ)))).neg
    have h1' : MemLp (fun x ↦ -(η x : ℂ) * ((Complex.I * (s : ℂ)) * v x i +
        (om : ℂ) * rotationalDriftVal x (v x) (Dv x) i)) p65 (volume.restrict B) := by
      convert h1 using 1; ext x; simp only [Pi.neg_apply, Pi.add_apply]; ring
    have h2 : MemLp (fun x ↦ ∑ k : Fin 3,
        (((fderiv ℝ η x (euclid3Basis k) : ℝ) : ℂ) * Dv x (i, k) +
          ((∇ η x k : ℝ) : ℂ) * Dv x (i, k) +
          ((fderiv ℝ (∇ η) x (euclid3Basis k) k : ℝ) : ℂ) * v x i)) p65 (volume.restrict B) :=
      memLp_finsetSum Finset.univ fun k _ ↦
        ((hmul_c65 ((ContinuousLinearMap.apply ℝ ℝ (euclid3Basis k)).continuous.comp
            hfdη_cd.continuous) (hDv65_ij i k)).add
          (hmul_c65 (hc_grad k) (hDv65_ij i k))).add (hmul_c65 (hc_fdgr k k) (hv65_i i))
    exact (h1'.sub h2).add (hmul_c65 (hc_grad i) hp65)
  · intro a
    refine (memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).2 ?_
    exact memLp_finsetSum Finset.univ fun j _ ↦
      (hmul_c65 (hc_grad j) (hDv65_ij j a)).add (hmul_c65 (hc_fdgr a j) (hv65_i j))

/-- **Interior $L^{6/5}$ Stokes regularity bootstrap**: for `1 < q < 6 / 5` on any interior ball
`closedBall x₀ (2 * r) ⊆ Ω`, if `(v, Dv, D2v, p, Dp)` solves the $\lambda = 0$ rotating Oseen
equation with `v, Dv, p - c ∈ L^{6/5}(ball x₀ (2 * r))` and `D2v, Dp ∈ L^q(ball x₀ (2 * r))`,
then `D2v, Dp ∈ L^{6/5}(ball x₀ r)`. -/
theorem interior_stokes_bootstrap_six_fifths {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {q : ℝ} (hq1 : 1 < q) (hq65 : q < 6 / 5) {om s : ℝ}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C} (c : ℂ)
    {x₀ : Euclid3} {r : ℝ} (hr : 0 < r) (hB : closedBall x₀ (2 * r) ⊆ Ω)
    (hsol : IsDistributionalOseenResolventOn Ω 0 om s 0 v p)
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v) (hgradp : HasWeakGradScalarOn Ω p Dp)
    (hv65 : MemLp v (ENNReal.ofReal (6 / 5)) (volume.restrict (ball x₀ (2 * r))))
    (hDv65 : MemLp Dv (ENNReal.ofReal (6 / 5)) (volume.restrict (ball x₀ (2 * r))))
    (hp65 : MemLp (fun x ↦ p x - c) (ENNReal.ofReal (6 / 5)) (volume.restrict (ball x₀ (2 * r))))
    (hD2vq : MemLp D2v (ENNReal.ofReal q) (volume.restrict (ball x₀ (2 * r))))
    (hDpq : MemLp Dp (ENNReal.ofReal q) (volume.restrict (ball x₀ (2 * r)))) :
    MemLp D2v (ENNReal.ofReal (6 / 5)) (volume.restrict (ball x₀ r)) ∧
    MemLp Dp (ENNReal.ofReal (6 / 5)) (volume.restrict (ball x₀ r)) := by
  set B : Set Euclid3 := ball x₀ (2 * r)
  set pq : ℝ≥0∞ := ENNReal.ofReal q
  set p65 : ℝ≥0∞ := ENNReal.ofReal (6 / 5)
  have hBsub : B ⊆ Ω := ball_subset_closedBall.trans hB
  have h1q : (1 : ℝ≥0∞) < pq := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hq1
  have hqt : pq ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have h165 : (1 : ℝ≥0∞) < p65 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have h65t : p65 ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hpq_le : pq ≤ p65 := ENNReal.ofReal_le_ofReal hq65.le
  have : Fact (1 ≤ pq) := ⟨h1q.le⟩
  have : Fact (1 ≤ p65) := ⟨h165.le⟩
  let bump : ContDiffBump x₀ := ⟨r, (3 / 2 : ℝ) * r, hr, by linarith⟩
  let η : Euclid3 → ℝ := bump
  have hη_cd : ContDiff ℝ ∞ η := bump.contDiff
  have hη_supp : tsupport η ⊆ closedBall x₀ ((3 / 2 : ℝ) * r) := bump.tsupport_eq.subset
  have hη_one : EqOn η 1 (closedBall x₀ r) := fun x hx ↦ bump.one_of_mem_closedBall hx
  have hη_zero_fd : ∀ x ∈ ball x₀ r, fderiv ℝ η x = 0 := fun x hx ↦ by
    have hev : η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.eventually_iff_exists_mem.2
      ⟨ball x₀ r, isOpen_ball.mem_nhds hx, fun y hy ↦ hη_one (ball_subset_closedBall hy)⟩
    exact hev.fderiv_eq.trans (fderiv_const_apply 1)
  have hη_zero_grad : ∀ x ∈ ball x₀ r, ∇ η x = 0 := fun x hx ↦ ext_inner_right ℝ fun y ↦ by
    rw [inner_gradient_left, hη_zero_fd x hx, zero_apply, inner_zero_left]
  have hη_zero_fdgr : ∀ x ∈ ball x₀ r, fderiv ℝ (∇ η) x = 0 := fun x hx ↦
    (Filter.EventuallyEq.fderiv_eq (Filter.eventually_iff_exists_mem.2
      ⟨ball x₀ r, isOpen_ball.mem_nhds hx, hη_zero_grad⟩)).trans (fderiv_const_apply 0)
  obtain ⟨prRe, prIm, hprRe_s, hprIm_s, hDpr_ae⟩ := interior_cutoff_pres_field hΩ hr hBsub hη_cd
    hη_supp c hgradp (memLp_of_ball_le hpq_le hp65) hDpq
  obtain ⟨wRe, wIm, hwRe_s, hwIm_s, hD2w_ae⟩ := interior_cutoff_vel_field hΩ hr hBsub hη_cd hη_supp
    hhess (memLp_of_ball_le hpq_le hv65) (memLp_of_ball_le hpq_le hDv65) hD2vq
  obtain ⟨hrep_P, hrep_H⟩ := stokesWhole_rep_complex euclid3Basis h1q hqt wRe wIm prRe prIm
    (isCompact_closedBall x₀ ((3 / 2 : ℝ) * r)) hwRe_s hwIm_s hprRe_s hprIm_s
  let DprLp : Fin 3 → Lp ℂ pq (volume : Measure Euclid3) := fun a ↦
    (gradEntryC (euclid3Basis a)).compLpL pq volume
        (lpOfTopL Euclid3 Euclid3 pq (W1p.gradient prRe)) +
      Complex.I • (gradEntryC (euclid3Basis a)).compLpL pq volume
        (lpOfTopL Euclid3 Euclid3 pq (W1p.gradient prIm))
  let D2wLp : Fin 3 → Fin 3 → Fin 3 → Lp ℂ pq (volume : Measure Euclid3) := fun i a b ↦
    (hessEntryC (euclid3Basis a) (euclid3Basis b)).compLpL pq volume
        (lpOfTopL Euclid3 (Euclid3 →L[ℝ] Euclid3) pq (Wkp.iteratedGradient 1 (wRe i))) +
      Complex.I • (hessEntryC (euclid3Basis a) (euclid3Basis b)).compLpL pq volume
        (lpOfTopL Euclid3 (Euclid3 →L[ℝ] Euclid3) pq (Wkp.iteratedGradient 1 (wIm i)))
  let fLp : Fin 3 → Lp ℂ pq (volume : Measure Euclid3) :=
    fun i ↦ -(∑ k : Fin 3, D2wLp i k k) + DprLp i
  let GLp : Fin 3 → Lp ℂ pq (volume : Measure Euclid3) := fun a ↦ ∑ j : Fin 3, D2wLp j a j
  let fFun : Fin 3 → Euclid3 → ℂ := fun i ↦ B.indicator fun x ↦
    -(η x : ℂ) * ((Complex.I * (s : ℂ)) * v x i + (om : ℂ) * rotationalDriftVal x (v x) (Dv x) i) -
      ∑ k : Fin 3, (((fderiv ℝ η x (euclid3Basis k) : ℝ) : ℂ) * Dv x (i, k) +
        ((∇ η x k : ℝ) : ℂ) * Dv x (i, k) +
        ((fderiv ℝ (∇ η) x (euclid3Basis k) k : ℝ) : ℂ) * v x i) +
      ((∇ η x i : ℝ) : ℂ) * (p x - c)
  let GFun : Fin 3 → Euclid3 → ℂ := fun a ↦ B.indicator fun x ↦
    ∑ j : Fin 3, (((∇ η x j : ℝ) : ℂ) * Dv x (j, a) +
      ((fderiv ℝ (∇ η) x (euclid3Basis a) j : ℝ) : ℂ) * v x j)
  have hDpr_ae' (a : Fin 3) : (DprLp a : Euclid3 → ℂ) =ᵐ[volume]
      B.indicator (fun x ↦ (η x : ℂ) * Dp x a + ((∇ η x a : ℝ) : ℂ) * (p x - c)) := hDpr_ae a
  have hD2w_ae' (i a b : Fin 3) : (D2wLp i a b : Euclid3 → ℂ) =ᵐ[volume]
      B.indicator (fun x ↦ (η x : ℂ) * D2v x (i, b, a) +
        ((fderiv ℝ η x (euclid3Basis a) : ℝ) : ℂ) * Dv x (i, b) +
        ((∇ η x b : ℝ) : ℂ) * Dv x (i, a) +
        ((fderiv ℝ (∇ η) x (euclid3Basis a) b : ℝ) : ℂ) * v x i) := hD2w_ae i a b
  obtain ⟨hdiv_ae, hpde_ae⟩ := strong_oseen_pde_ae hΩ hsol hhess hgradp
  have hf_ae (i : Fin 3) : (fLp i : Euclid3 → ℂ) =ᵐ[volume] fFun i := by
    have hpde_ind := (ae_restrict_iff' isOpen_ball.measurableSet).1
      (ae_restrict_of_ae_restrict_of_subset hBsub hpde_ae)
    filter_upwards [Lp.coeFn_add (-(∑ k : Fin 3, D2wLp i k k)) (DprLp i),
      Lp.coeFn_neg (∑ k : Fin 3, D2wLp i k k),
      Lp.coeFn_finsetSum Finset.univ (fun k : Fin 3 ↦ D2wLp i k k),
      ae_all_iff.2 (fun k ↦ hD2w_ae' i k k), hDpr_ae' i, hpde_ind] with x e1 e2 e3 e4 e5 epde
    dsimp only [fLp, fFun]
    rw [e1, Pi.add_apply, e2, Pi.neg_apply, e3, Finset.sum_apply, e5]; simp_rw [e4]
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx]
      have hpde_i : -(∑ k : Fin 3, D2v x (i, k, k)) + Dp x i =
          -((Complex.I * (s : ℂ)) * v x i + (om : ℂ) * rotationalDriftVal x (v x) (Dv x) i) := by
        have hi := congrFun (congrArg WithLp.ofLp (epde hx)) i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply, laplacianOfHess_apply] at hi
        linear_combination hi
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; linear_combination (η x : ℂ) * hpde_i
    · simp only [Set.indicator_of_notMem hx, Finset.sum_const_zero, neg_zero, add_zero]
  have hG_ae (a : Fin 3) : (GLp a : Euclid3 → ℂ) =ᵐ[volume] GFun a := by
    have hdiv_ind := (ae_restrict_iff' isOpen_ball.measurableSet).1
      (ae_restrict_of_ae_restrict_of_subset hBsub hdiv_ae)
    have hdh_ind := (ae_restrict_iff' isOpen_ball.measurableSet).1
      (ae_restrict_of_ae_restrict_of_subset hBsub (sum_hess_div_ae_eq_zero hΩ hhess hdiv_ae a))
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Fin 3 ↦ D2wLp j a j),
      ae_all_iff.2 (fun j ↦ hD2w_ae' j a j), hdiv_ind, hdh_ind] with x e1 e2 ediv edh
    dsimp only [GLp, GFun]
    rw [e1, Finset.sum_apply]; simp_rw [e2]
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx, Finset.sum_add_distrib, ← Finset.mul_sum, edh hx,
        show ∑ j : Fin 3, Dv x (j, j) = divOfGrad (Dv x) from rfl, ediv hx, mul_zero, zero_add]
    · simp only [Set.indicator_of_notMem hx, Finset.sum_const_zero]
  have hfq_mem (i : Fin 3) : MemLp (fFun i) pq volume := (Lp.memLp (fLp i)).ae_eq (hf_ae i)
  have hGq_mem (a : Fin 3) : MemLp (GFun a) pq volume := (Lp.memLp (GLp a)).ae_eq (hG_ae a)
  obtain ⟨hf65_mem, hG65_mem⟩ :=
    interior_cutoff_rhs_memLp (om := om) (s := s) hη_cd c hv65 hDv65 hp65
  have hf_eq : fLp = fun i ↦ (hfq_mem i).toLp (fFun i) :=
    funext fun i ↦ Lp.ext ((hf_ae i).trans (hfq_mem i).coeFn_toLp.symm)
  have hG_eq : GLp = fun a ↦ (hGq_mem a).toLp (GFun a) :=
    funext fun a ↦ Lp.ext ((hG_ae a).trans (hGq_mem a).coeFn_toLp.symm)
  obtain ⟨hcons_P, hcons_H⟩ :=
    stokesWhole_consistent euclid3Basis h1q hqt h165 h65t hfq_mem hf65_mem hGq_mem hG65_mem
  let f65 := fun i ↦ (hf65_mem i).toLp (fFun i)
  let G65 := fun a ↦ (hG65_mem a).toLp (GFun a)
  have hBr_sub : ball x₀ r ⊆ B := ball_subset_ball (by linarith)
  refine ⟨memLp_euclid3_of_entries fun ⟨i, b, a⟩ ↦ ?_, memLp_euclid3_of_entries fun a ↦ ?_⟩
  · refine ((Lp.memLp (stokesWholeHess euclid3Basis h165 h65t f65 G65 i a b)).mono_measure
      Measure.restrict_le_self).ae_eq ((ae_restrict_iff' isOpen_ball.measurableSet).2 ?_)
    have h1 : (stokesWholeHess euclid3Basis h1q hqt (fun i ↦ (hfq_mem i).toLp (fFun i))
        (fun a ↦ (hGq_mem a).toLp (GFun a)) i a b : Euclid3 → ℂ) =ᵐ[volume]
        (D2wLp i a b : Euclid3 → ℂ) := by rw [← hf_eq, ← hG_eq, ← hrep_H i a b]
    exact ((hcons_H i a b).symm.trans (h1.trans (hD2w_ae' i a b))).mono fun x hx hxBr ↦ by
      rw [hx, Set.indicator_of_mem (hBr_sub hxBr), hη_one (ball_subset_closedBall hxBr),
        hη_zero_fd x hxBr, hη_zero_grad x hxBr, hη_zero_fdgr x hxBr]; simp
  · refine ((Lp.memLp (stokesWholeGradP euclid3Basis h165 h65t f65 G65 a)).mono_measure
      Measure.restrict_le_self).ae_eq ((ae_restrict_iff' isOpen_ball.measurableSet).2 ?_)
    have h1 : (stokesWholeGradP euclid3Basis h1q hqt (fun i ↦ (hfq_mem i).toLp (fFun i))
        (fun a ↦ (hGq_mem a).toLp (GFun a)) a : Euclid3 → ℂ) =ᵐ[volume]
        (DprLp a : Euclid3 → ℂ) := by rw [← hf_eq, ← hG_eq, ← hrep_P a]
    exact ((hcons_P a).symm.trans (h1.trans (hDpr_ae' a))).mono fun x hx hxBr ↦ by
      rw [hx, Set.indicator_of_mem (hBr_sub hxBr), hη_one (ball_subset_closedBall hxBr),
        hη_zero_grad x hxBr]; simp

end TauCeti.PDE
