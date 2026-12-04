/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeGreenDeriv
public import PaperLib.Probability.RandomMatrixUniversality.WignerProductLaw
public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Probability.RandomMatrixUniversality.EdgeCoordTools
import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw

/-!
# One-Step Resolvent Skewness Cancellation for Smooth Observables

Establishes the one-step resolvent skewness cancellation estimate for real symmetric standard Wigner
matrices multiplied by an abstract `C^2` coordinate observable `Φ` at any spectral parameter `z` in
the upper half-plane where a local resolvent bound holds:

## Main results

* `PaperLib.Probability.skew_main_integrand_bound`: deterministic `O(C_det · η⁻²)` and good-event
  `O(C_Φ · (Ψ² + Ψ · N⁻¹))` bounds on the leading resolvent skewness integrand
  `m_sc(z) · Φ(x) · G_{ij} + N⁻¹ ∑_{l ≠ i,j} ∂_{il}(Φ · G_{lj})`.
* `PaperLib.Probability.norm_integral_mul_resolvent_le`: full complex-entry estimate bounding
  `‖E[Φ(x) · G(x, z)_{ij}]‖` in terms of generic spectral parameters `(η, Ψ)`, observable bounds
  `(C_det, C_Φ)`, moment envelope `M`, and failure probability `δ` of the good event `Ω`.
* `PaperLib.Probability.abs_integral_mul_im_resolvent_le` and
  `PaperLib.Probability.abs_integral_mul_im_resolvent_le_of_inv_sqrt_le`: imaginary-part
  corollaries and the pure `O(Ψ²)` specialization when `N⁻¹/² ≤ Ψ`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes
  in Mathematics 28, AMS, 2017, DOI: `10.1090/cln/028`.
* T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, AMS, 2012,
  DOI: `10.1090/gsm/132`.
* J. O. Lee and J. Yin, *A necessary and sufficient condition for edge universality of Wigner
  matrices*, Duke Math. J. 163 (2014), 117–173, DOI: `10.1215/00127094-2414767`.
* L. Erdős, H.-T. Yau, and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*,
  Adv. Math. 229 (2012), 1435–1515, DOI: `10.1016/j.aim.2011.12.010`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ContDiff Matrix Matrix.Norms.L2Operator

namespace PaperLib.Probability

section SkewnessCancellation

private lemma deriv_ofReal_mul_of_contDiff {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (t : ℝ) :
    deriv (fun s ↦ (f s : ℂ) * g s) t =
      ((deriv f t : ℝ) : ℂ) * g t + (f t : ℂ) * deriv g t := by
  have hfd : HasDerivAt f (deriv f t) t :=
    ((hf.differentiable (by simp)).differentiableAt).hasDerivAt
  have hgd : HasDerivAt g (deriv g t) t :=
    ((hg.differentiable (by simp)).differentiableAt).hasDerivAt
  have hfc : HasDerivAt (fun s ↦ (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_one,
      mul_one] using (Complex.ofRealCLM.hasDerivAt (x := f t)).scomp t hfd
  exact (hfc.mul hgd).deriv

private lemma iteratedDeriv_two_ofReal_mul_of_contDiff {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ (f s : ℂ) * g s) t =
      ((iteratedDeriv 2 f t : ℝ) : ℂ) * g t +
      2 * ((iteratedDeriv 1 f t : ℝ) : ℂ) * iteratedDeriv 1 g t +
      (f t : ℂ) * iteratedDeriv 2 g t := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_cast)
  have hcd_f1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
  have hcd_g1 : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2
  have hfun : deriv (fun s ↦ (f s : ℂ) * g s) =
      fun s ↦ ((deriv f s : ℝ) : ℂ) * g s + (f s : ℂ) * deriv g s :=
    funext fun s ↦ deriv_ofReal_mul_of_contDiff hf1 hg1 s
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfun]
  have hd1 : HasDerivAt (fun s ↦ ((deriv f s : ℝ) : ℂ) * g s)
      (((deriv (deriv f) t : ℝ) : ℂ) * g t + ((deriv f t : ℝ) : ℂ) * deriv g t) t := by
    have h1 := ((hcd_f1.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    have h1c : HasDerivAt (fun s ↦ ((deriv f s : ℝ) : ℂ)) ((deriv (deriv f) t : ℝ) : ℂ) t := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_one,
        mul_one] using (Complex.ofRealCLM.hasDerivAt (x := deriv f t)).scomp t h1
    have h2 := ((hg1.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    exact h1c.mul h2
  have hd2 : HasDerivAt (fun s ↦ (f s : ℂ) * deriv g s)
      (((deriv f t : ℝ) : ℂ) * deriv g t + (f t : ℂ) * deriv (deriv g) t) t := by
    have h1 := ((hf1.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    have h1c : HasDerivAt (fun s ↦ (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_one,
        mul_one] using (Complex.ofRealCLM.hasDerivAt (x := f t)).scomp t h1
    have h2 := ((hcd_g1.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    exact h1c.mul h2
  rw [(hd1.fun_add hd2).deriv]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  ring

private lemma norm_sub_zero_le_of_contDiff_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) {x M : ℝ}
    (hM : ∀ s ∈ Set.uIcc (0 : ℝ) x, ‖deriv f s‖ ≤ M) :
    ‖f x - f 0‖ ≤ M * |x| := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) x, DifferentiableAt ℝ f s :=
    fun s _ ↦ (hf.differentiable (by simp)).differentiableAt
  have hle := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_deriv_le hd hM
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [sub_zero, Real.norm_eq_abs] using hle

private lemma norm_sub_taylor_two_le_of_contDiff_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf : ContDiff ℝ 2 f) {x M : ℝ}
    (hM : ∀ s ∈ Set.uIcc (0 : ℝ) x, ‖iteratedDeriv 2 f s‖ ≤ M) :
    ‖f x - f 0 - x • deriv f 0‖ ≤ M * |x| ^ 2 / 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast)
  have hdf : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
  let R : ℝ → E := fun t ↦ f t - f 0 - t • deriv f 0
  let R1 : ℝ → E := fun t ↦ deriv f t - deriv f 0
  have hR0 : R 0 = 0 := by simp [R]
  have hderiv_R : ∀ t : ℝ, HasDerivAt R (R1 t) t := fun t ↦ by
    have hfd : HasDerivAt f (deriv f t) t :=
      ((hf1.differentiable (by simp)).differentiableAt).hasDerivAt
    have hsm : HasDerivAt (fun u : ℝ ↦ u • deriv f 0) (deriv f 0) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (deriv f 0)
    exact (hfd.sub_const (f 0)).sub hsm
  have hR1_cont : Continuous R1 := hdf.continuous.sub continuous_const
  have hftc : ∫ t in (0 : ℝ)..x, R1 t = R x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv_R t) (hR1_cont.intervalIntegrable 0 x)
    rwa [hR0, sub_zero] at h
  have hR1_bd : ∀ t ∈ Set.uIcc (0 : ℝ) x, ‖R1 t‖ ≤ M * |t| := fun t ht ↦ by
    refine norm_sub_zero_le_of_contDiff_one hdf fun s hs ↦ ?_
    have heq : deriv (deriv f) s = iteratedDeriv 2 f s := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
    rw [heq]
    exact hM s (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht hs)
  have hbd_cont : Continuous (fun t : ℝ ↦ M * |t|) := by fun_prop
  change ‖R x‖ ≤ M * |x| ^ 2 / 2
  rw [← hftc]
  rcases le_total 0 x with hx | hx
  · have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hx
      (ae_of_all _ fun t ht ↦ hR1_bd t (Set.uIcc_of_le hx ▸ Set.Ioc_subset_Icc_self ht))
      (hbd_cont.intervalIntegrable 0 x)
    have habs_eq : Set.EqOn (fun t : ℝ ↦ M * |t|) (fun t : ℝ ↦ M * t) (Set.uIcc (0 : ℝ) x) :=
      fun t ht ↦ by rw [Set.uIcc_of_le hx] at ht; dsimp only []; rw [abs_of_nonneg ht.1]
    rw [intervalIntegral.integral_congr habs_eq, intervalIntegral.integral_const_mul,
      integral_id, zero_pow (by norm_num), sub_zero] at hle
    refine hle.trans (le_of_eq ?_)
    rw [abs_of_nonneg hx]; ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hx
      (ae_of_all _ fun t ht ↦ hR1_bd t (Set.uIcc_of_ge hx ▸ Set.Ioc_subset_Icc_self ht))
      (hbd_cont.intervalIntegrable x 0)
    have habs_eq : Set.EqOn (fun t : ℝ ↦ M * |t|) (fun t : ℝ ↦ M * (-t))
        (Set.uIcc x (0 : ℝ)) := fun t ht ↦ by
      rw [Set.uIcc_of_le hx] at ht; dsimp only []; rw [abs_of_nonpos ht.2]
    rw [intervalIntegral.integral_congr habs_eq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_neg (fun u : ℝ ↦ u), neg_zero, integral_id,
      zero_pow (by norm_num), sub_zero] at hle
    refine hle.trans (le_of_eq ?_)
    rw [abs_of_nonpos hx]; ring

private lemma wigner_weight_good_bad_bound_of_tail {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hN : 1 ≤ N) {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hfam : IsStandardRealWignerFamily N ν c₂ μ) (p : UpperTri N)
    {d : ℕ} (hd : 1 ≤ d) {f : (UpperTri N → ℝ) → E} (hf : Integrable f (Measure.pi ν))
    {Ω : Set (UpperTri N → ℝ)} (hΩ : MeasurableSet Ω)
    {A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hprob : (Measure.pi ν).real Ωᶜ ≤ δ)
    (hgood : ∀ x ∈ Ω, ‖f x‖ ≤ A * |x p| ^ d)
    (hdet : ∀ x, ‖f x‖ ≤ B * |x p| ^ d) :
    ‖∫ x, f x ∂Measure.pi ν‖ ≤
      A * μ d * (N : ℝ) ^ (-(d : ℝ) / 2) +
      B * (μ (2 * d) + 1) * (N : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt δ := by
  rcases (isStandardRealWignerFamily_def N ν c₂ μ).mp hfam with ⟨hprob_m, _, _, _, hmom⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hμ2_nn : 0 ≤ μ (2 * d) := (hmom (2 * d) (by omega)).1.le
  obtain ⟨hw1, h1_bd⟩ := integrable_eval_abs_pow_of_wignerFamily hN hfam p hd
  obtain ⟨hw2, h2_bd⟩ := integrable_eval_abs_pow_of_wignerFamily hN hfam p (by omega : 1 ≤ 2 * d)
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hzero_real : (Measure.pi ν).real Ωᶜ = 0 :=
      le_antisymm hprob MeasureTheory.measureReal_nonneg
    have hzero : (Measure.pi ν) Ωᶜ = 0 :=
      (measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).mp hzero_real
    have hae : ∀ᵐ x ∂Measure.pi ν, x ∈ Ω := by
      rw [MeasureTheory.ae_iff]
      exact hzero
    have hpt_ae : ∀ᵐ x ∂Measure.pi ν, ‖f x‖ ≤ A * |x p| ^ d :=
      hae.mono fun x hx ↦ hgood x hx
    have h1 : ‖∫ x, f x ∂Measure.pi ν‖ ≤ ∫ x, A * |x p| ^ d ∂Measure.pi ν :=
      (MeasureTheory.norm_integral_le_integral_norm f).trans
        (MeasureTheory.integral_mono_ae hf.norm (hw1.const_mul A) hpt_ae)
    have h2 : ∫ x, A * |x p| ^ d ∂Measure.pi ν ≤ A * μ d * (N : ℝ) ^ (-(d : ℝ) / 2) := by
      rw [MeasureTheory.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left h1_bd hA).trans_eq (by ring)
    simpa only [Real.sqrt_zero, mul_zero, add_zero] using h1.trans h2
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    let w : (UpperTri N → ℝ) → ℝ := fun x ↦ |x p| ^ d
    have hw_abs_pt : ∀ x, |w x| = |x p| ^ d := fun x ↦ abs_of_nonneg (by positivity)
    have hw_abs : (fun x ↦ |w x|) = fun x ↦ |x p| ^ d := funext hw_abs_pt
    have hw_sq : (fun x ↦ (w x) ^ 2) = fun x ↦ |x p| ^ (2 * d) := funext fun x ↦ by
      dsimp only [w]; rw [← pow_mul, mul_comm]
    let lam : ℝ := Real.sqrt ((N : ℝ) ^ (-(d : ℝ)) / δ)
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (Real.rpow_pos_of_pos hNpos _) hδ_pos)
    have hbase := norm_integral_le_of_good_event_weight hf (hw_abs ▸ hw1) (hw_sq ▸ hw2) hΩ hA hB
      hlam_pos (fun x hx ↦ by rw [hw_abs_pt]; exact hgood x hx)
      (fun x ↦ by rw [hw_abs_pt]; exact hdet x)
    rw [hw_abs, hw_sq] at hbase
    have h2d_pow : (-((2 * d : ℕ) : ℝ) / 2) = -(d : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; ring
    have h2_le : ∫ x, |x p| ^ (2 * d) ∂Measure.pi ν ≤ μ (2 * d) * (N : ℝ) ^ (-(d : ℝ)) := by
      simpa only [h2d_pow] using h2_bd
    have hrpow_sqrt : Real.sqrt ((N : ℝ) ^ (-(d : ℝ))) = (N : ℝ) ^ (-(d : ℝ) / 2) := by
      rw [← Real.sqrt_sq (Real.rpow_nonneg hNpos.le (-(d : ℝ) / 2)), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hNpos.le]
      congr 2; ring
    have hlam_eq : lam = (N : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt δ := by
      dsimp only [lam]
      rw [Real.sqrt_div (Real.rpow_nonneg hNpos.le _), hrpow_sqrt]
    have hlam_inv_eq : lam⁻¹ * (N : ℝ) ^ (-(d : ℝ)) =
        (N : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt δ := by
      rw [hlam_eq, inv_div]
      have hsq : Real.sqrt ((N : ℝ) ^ (-(d : ℝ))) * Real.sqrt ((N : ℝ) ^ (-(d : ℝ))) =
          (N : ℝ) ^ (-(d : ℝ)) := Real.mul_self_sqrt (Real.rpow_nonneg hNpos.le _)
      rw [hrpow_sqrt] at hsq
      have hne : (N : ℝ) ^ (-(d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
      calc Real.sqrt δ / (N : ℝ) ^ (-(d : ℝ) / 2) * (N : ℝ) ^ (-(d : ℝ))
          = Real.sqrt δ / (N : ℝ) ^ (-(d : ℝ) / 2) *
              ((N : ℝ) ^ (-(d : ℝ) / 2) * (N : ℝ) ^ (-(d : ℝ) / 2)) := by rw [hsq]
        _ = (N : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt δ := by field_simp [hne]
    have hlam_δ_eq : lam * δ = (N : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt δ := by
      rw [hlam_eq]
      have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ
      have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
      calc (N : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt δ * δ
          = (N : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt δ * (Real.sqrt δ * Real.sqrt δ) := by rw [hsq]
        _ = (N : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt δ := by field_simp [hne]
    have hA_le : A * (∫ x, |x p| ^ d ∂Measure.pi ν) ≤ A * μ d * (N : ℝ) ^ (-(d : ℝ) / 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1_bd hA
    have hB_le : B * (lam⁻¹ * (∫ x, |x p| ^ (2 * d) ∂Measure.pi ν) + lam * (Measure.pi ν).real Ωᶜ) ≤
        B * (μ (2 * d) + 1) * (N : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt δ := by
      have h_in1 : lam⁻¹ * (∫ x, |x p| ^ (2 * d) ∂Measure.pi ν) ≤
          μ (2 * d) * (N : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt δ := by
        calc lam⁻¹ * (∫ x, |x p| ^ (2 * d) ∂Measure.pi ν)
            ≤ lam⁻¹ * (μ (2 * d) * (N : ℝ) ^ (-(d : ℝ))) :=
              mul_le_mul_of_nonneg_left h2_le (inv_pos.mpr hlam_pos).le
          _ = μ (2 * d) * (lam⁻¹ * (N : ℝ) ^ (-(d : ℝ))) := by ring
          _ = μ (2 * d) * (N : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt δ := by
              rw [hlam_inv_eq]; ring
      have h_in2 : lam * (Measure.pi ν).real Ωᶜ ≤ (N : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt δ := by
        calc lam * (Measure.pi ν).real Ωᶜ
            ≤ lam * δ := mul_le_mul_of_nonneg_left hprob hlam_pos.le
          _ = (N : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt δ := hlam_δ_eq
      have h_in := add_le_add h_in1 h_in2
      calc B * (lam⁻¹ * (∫ x, |x p| ^ (2 * d) ∂Measure.pi ν) + lam * (Measure.pi ν).real Ωᶜ)
          ≤ B * (μ (2 * d) * (N : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt δ +
              (N : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt δ) :=
            mul_le_mul_of_nonneg_left h_in hB
        _ = B * (μ (2 * d) + 1) * (N : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt δ := by ring
    exact hbase.trans (add_le_add hA_le hB_le)

private lemma skew_step_bounds_l {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (Φ : ℝ → ℝ) (hΦ_cd : ContDiff ℝ 2 Φ)
    {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : z.im = η)
    {i l j : Fin N} (hil : i ≠ l) (hlj : l ≠ j) (hij : i ≠ j) :
    let G : ℝ → Matrix (Fin N) (Fin N) ℂ :=
      Matrix.perturbedResolvent A (Matrix.symmElementary i l) z
    let F : ℝ → ℂ := fun s ↦ (Φ s : ℂ) * G s l j
    ContDiff ℝ 2 F ∧
    (∀ t : ℝ, deriv F t = ((deriv Φ t : ℝ) : ℂ) * G t l j -
      (Φ t : ℂ) * (G t l i * G t l j + G t l l * G t i j)) ∧
    (∀ (t C_det : ℝ), 0 ≤ C_det →
      |Φ t| ≤ C_det → |iteratedDeriv 1 Φ t| ≤ C_det * η⁻¹ →
      |iteratedDeriv 2 Φ t| ≤ C_det * η⁻¹ ^ 2 →
      ‖iteratedDeriv 2 F t‖ ≤ 6 * C_det * η⁻¹ ^ 3) ∧
    (∀ (t Ψ C_Φ : ℝ), 0 < Ψ → Ψ ≤ 1 / 16 → 0 ≤ C_Φ →
      |Φ t| ≤ C_Φ → |iteratedDeriv 1 Φ t| ≤ C_Φ * Ψ → |iteratedDeriv 2 Φ t| ≤ C_Φ * Ψ →
      IsGoodEdgeResolvent (G t) Ψ →
      ‖iteratedDeriv 2 F t‖ ≤ 52 * C_Φ * Ψ) := by
  let G : ℝ → Matrix (Fin N) (Fin N) ℂ :=
    Matrix.perturbedResolvent A (Matrix.symmElementary i l) z
  have hB : (Matrix.symmElementary i l).IsHermitian := Matrix.isHermitian_symmElementary i l
  have hz_ne : z.im ≠ 0 := hz ▸ hη.ne'
  have hG_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ G s l j) :=
    Matrix.contDiff_perturbedResolvent_apply hA hB hz_ne l j
  have hG_cd2 : ContDiff ℝ 2 (fun s : ℝ ↦ G s l j) := hG_cd.of_le (by simp)
  have hF_cd : ContDiff ℝ 2 (fun s : ℝ ↦ (Φ s : ℂ) * G s l j) :=
    (Complex.ofRealCLM.contDiff.comp hΦ_cd).mul hG_cd2
  have hG_d1 : ∀ t : ℝ, deriv (fun s ↦ G s l j) t =
      -(G t l i * G t l j + G t l l * G t i j) := fun t ↦ by
    rw [← iteratedDeriv_one, Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz_ne 1 t l j,
      pow_one, pow_one, ← Matrix.mul_assoc, mul_symmElementary_ne_mul_apply _ _ hil l j]
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, neg_mul, one_mul, G]
  refine ⟨hF_cd, fun t ↦ ?_, fun t C_det hC0 h0 h1 h2 ↦ ?_,
    fun t Ψ C_Φ hΨ0 hΨhi hC_Φ hΦ0 hΦ1 hΦ2 hgood ↦ ?_⟩
  · rw [deriv_ofReal_mul_of_contDiff (hΦ_cd.of_le (by norm_cast)) (hG_cd.of_le (by norm_cast)) t,
      hG_d1 t]
    ring
  · rw [iteratedDeriv_two_ofReal_mul_of_contDiff hΦ_cd hG_cd2 t]
    have hBn : ‖Matrix.symmElementary i l‖ = 1 := Matrix.l2_opNorm_symmElementary_eq_one i l
    have him : |z.im| = η := by rw [hz, abs_of_pos hη]
    have hGd : ∀ m : ℕ, ‖iteratedDeriv m (fun s ↦ G s l j) t‖ ≤
        (m.factorial : ℝ) * η⁻¹ ^ (m + 1) := fun m ↦ by
      have h := Matrix.norm_iteratedDeriv_perturbedResolvent_apply_le hA hB hz_ne m t l j
      rwa [hBn, one_pow, mul_one, him] at h
    have hg0 : ‖G t l j‖ ≤ η⁻¹ := by
      simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, pow_one]
        using hGd 0
    have hg1 : ‖iteratedDeriv 1 (fun s ↦ G s l j) t‖ ≤ η⁻¹ ^ 2 := by
      simpa only [Nat.factorial_one, Nat.cast_one, one_mul] using hGd 1
    have hg2 : ‖iteratedDeriv 2 (fun s ↦ G s l j) t‖ ≤ 2 * η⁻¹ ^ 3 := by
      simpa only [Nat.factorial_two, Nat.cast_ofNat] using hGd 2
    have hη_nn : 0 ≤ η⁻¹ := (inv_pos.mpr hη).le
    have t1 : ‖((iteratedDeriv 2 Φ t : ℝ) : ℂ) * G t l j‖ ≤ C_det * η⁻¹ ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [mul_le_mul h2 hg0 (norm_nonneg _) (by positivity)]
    have t2 : ‖2 * ((iteratedDeriv 1 Φ t : ℝ) : ℂ) * iteratedDeriv 1 (fun s ↦ G s l j) t‖ ≤
        2 * C_det * η⁻¹ ^ 3 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [mul_le_mul h1 hg1 (norm_nonneg _) (by positivity)]
    have t3 : ‖(Φ t : ℂ) * iteratedDeriv 2 (fun s ↦ G s l j) t‖ ≤ 2 * C_det * η⁻¹ ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [mul_le_mul h0 hg2 (norm_nonneg _) (by positivity)]
    have hnn3 : 0 ≤ C_det * η⁻¹ ^ 3 := by positivity
    exact ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)).trans (by linarith)
  · rw [iteratedDeriv_two_ofReal_mul_of_contDiff hΦ_cd hG_cd2 t]
    obtain ⟨hd1_eq, hd2_bd⟩ :=
      iteratedDeriv_perturbedResolvent_skew_step hA hz_ne hil hlj hij hΨ0 hΨhi hgood
    rcases (isGoodEdgeResolvent_def _ Ψ).mp hgood with ⟨_, hoff, hall⟩
    have hg0 : ‖G t l j‖ ≤ 2 * Ψ := hoff l j hlj
    have hg1 : ‖iteratedDeriv 1 (fun s ↦ G s l j) t‖ ≤ 5 * Ψ := by
      rw [show iteratedDeriv 1 (fun s ↦ G s l j) t = _ from hd1_eq, norm_neg]
      have h1 : ‖G t l i * G t l j‖ ≤ 4 * Ψ ^ 2 := by
        rw [norm_mul]
        nlinarith [mul_le_mul (hoff l i hil.symm) hg0 (norm_nonneg _) (by positivity)]
      have h2 : ‖G t l l * G t i j‖ ≤ 4 * Ψ := by
        rw [norm_mul]
        nlinarith [mul_le_mul (hall l l) (hoff i j hij) (norm_nonneg _) (by norm_num)]
      nlinarith [norm_add_le (G t l i * G t l j) (G t l l * G t i j)]
    have t1 : ‖((iteratedDeriv 2 Φ t : ℝ) : ℂ) * G t l j‖ ≤ 2 * C_Φ * Ψ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [mul_le_mul hΦ2 hg0 (norm_nonneg _) (by positivity)]
    have t2 : ‖2 * ((iteratedDeriv 1 Φ t : ℝ) : ℂ) * iteratedDeriv 1 (fun s ↦ G s l j) t‖ ≤
        10 * C_Φ * Ψ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [mul_le_mul hΦ1 hg1 (norm_nonneg _) (by positivity)]
    have t3 : ‖(Φ t : ℂ) * iteratedDeriv 2 (fun s ↦ G s l j) t‖ ≤ 40 * C_Φ * Ψ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [mul_le_mul hΦ0 hd2_bd (norm_nonneg _) (by positivity)]
    have hsq : Ψ ^ 2 ≤ Ψ := by nlinarith
    have h12 : 12 * C_Φ * Ψ ^ 2 ≤ 12 * C_Φ * Ψ := by nlinarith
    exact ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)).trans (by linarith)

private lemma skew_step_bound_diag_j {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (Φ : ℝ → ℝ) (hΦ_cd : ContDiff ℝ 1 Φ)
    {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : z.im = η) {i j : Fin N} (hij : i ≠ j) :
    let G : ℝ → Matrix (Fin N) (Fin N) ℂ :=
      Matrix.perturbedResolvent A (Matrix.symmElementary i j) z
    let F : ℝ → ℂ := fun s ↦ (Φ s : ℂ) * G s j j
    ContDiff ℝ 1 F ∧
    (∀ (t C_det : ℝ), 0 ≤ C_det → |Φ t| ≤ C_det → |deriv Φ t| ≤ C_det * η⁻¹ →
      ‖deriv F t‖ ≤ 2 * C_det * η⁻¹ ^ 2) ∧
    (∀ (t Ψ C_Φ : ℝ), 0 ≤ Ψ → 0 ≤ C_Φ →
      |Φ t| ≤ C_Φ → |deriv Φ t| ≤ C_Φ * Ψ → IsGoodEdgeResolvent (G t) Ψ →
      ‖deriv F t‖ ≤ 10 * C_Φ * Ψ) := by
  let G : ℝ → Matrix (Fin N) (Fin N) ℂ :=
    Matrix.perturbedResolvent A (Matrix.symmElementary i j) z
  have hB : (Matrix.symmElementary i j).IsHermitian := Matrix.isHermitian_symmElementary i j
  have hz_ne : z.im ≠ 0 := hz ▸ hη.ne'
  have hG_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ G s j j) :=
    Matrix.contDiff_perturbedResolvent_apply hA hB hz_ne j j
  have hG_cd1 : ContDiff ℝ 1 (fun s : ℝ ↦ G s j j) := hG_cd.of_le (by simp)
  have hF_cd : ContDiff ℝ 1 (fun s ↦ (Φ s : ℂ) * G s j j) :=
    (Complex.ofRealCLM.contDiff.comp hΦ_cd).mul hG_cd1
  refine ⟨hF_cd, fun t C_det hC0 h0 h1 ↦ ?_, fun t Ψ C_Φ hΨ0 hC_Φ hΦ0 hΦ1 hgood ↦ ?_⟩
  · rw [deriv_ofReal_mul_of_contDiff hΦ_cd hG_cd1 t]
    have hBn : ‖Matrix.symmElementary i j‖ = 1 := Matrix.l2_opNorm_symmElementary_eq_one i j
    have him : |z.im| = η := by rw [hz, abs_of_pos hη]
    have hGd : ∀ m : ℕ, ‖iteratedDeriv m (fun s ↦ G s j j) t‖ ≤
        (m.factorial : ℝ) * η⁻¹ ^ (m + 1) := fun m ↦ by
      have h := Matrix.norm_iteratedDeriv_perturbedResolvent_apply_le hA hB hz_ne m t j j
      rwa [hBn, one_pow, mul_one, him] at h
    have hg0 : ‖G t j j‖ ≤ η⁻¹ := by
      simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, pow_one]
        using hGd 0
    have hg1 : ‖deriv (fun s ↦ G s j j) t‖ ≤ η⁻¹ ^ 2 := by
      simpa only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul] using hGd 1
    have hη_nn : 0 ≤ η⁻¹ := (inv_pos.mpr hη).le
    have t1 : ‖((deriv Φ t : ℝ) : ℂ) * G t j j‖ ≤ C_det * η⁻¹ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [mul_le_mul h1 hg0 (norm_nonneg _) (by positivity)]
    have t2 : ‖(Φ t : ℂ) * deriv (fun s ↦ G s j j) t‖ ≤ C_det * η⁻¹ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul h0 hg1 (norm_nonneg _) hC0
    linarith [norm_add_le (((deriv Φ t : ℝ) : ℂ) * G t j j)
      ((Φ t : ℂ) * deriv (fun s ↦ G s j j) t)]
  · rw [deriv_ofReal_mul_of_contDiff hΦ_cd hG_cd1 t]
    rcases (isGoodEdgeResolvent_def _ Ψ).mp hgood with ⟨_, hoff, hall⟩
    have hGd1 : deriv (fun s ↦ G s j j) t = -(G t j i * G t j j + G t j j * G t i j) := by
      rw [← iteratedDeriv_one, Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz_ne 1 t j j,
        pow_one, pow_one, ← Matrix.mul_assoc, mul_symmElementary_ne_mul_apply _ _ hij j j]
      simp only [Nat.factorial_one, Nat.cast_one, mul_one, neg_mul, one_mul, G]
    have hg1 : ‖deriv (fun s ↦ G s j j) t‖ ≤ 8 * Ψ := by
      rw [hGd1, norm_neg]
      have h1 : ‖G t j i * G t j j‖ ≤ 4 * Ψ := by
        rw [norm_mul]
        nlinarith [mul_le_mul (hoff j i hij.symm) (hall j j) (norm_nonneg _) (by positivity)]
      have h2 : ‖G t j j * G t i j‖ ≤ 4 * Ψ := by
        rw [norm_mul]
        nlinarith [mul_le_mul (hall j j) (hoff i j hij) (norm_nonneg _) (by norm_num)]
      linarith [norm_add_le (G t j i * G t j j) (G t j j * G t i j)]
    have t1 : ‖((deriv Φ t : ℝ) : ℂ) * G t j j‖ ≤ 2 * C_Φ * Ψ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [mul_le_mul hΦ1 (hall j j) (norm_nonneg _) (by positivity)]
    have t2 : ‖(Φ t : ℂ) * deriv (fun s ↦ G s j j) t‖ ≤ 8 * C_Φ * Ψ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [mul_le_mul hΦ0 hg1 (norm_nonneg _) (by positivity)]
    exact (norm_add_le _ _).trans (by linarith)

/-- **Resolvent skewness cancellation integrand bound**: for an abstract coordinate observable `Φ`
that is `C^1` along each off-diagonal line `s ↦ Φ (Function.update x (upperTriIdx i l) s)`
(`l ≠ i, j`), bounds the cancelled leading term
`m_sc(z) · Φ(x) · G_{ij} + N⁻¹ ∑_{l ≠ i,j} ∂_{il}(Φ · G_{lj})` deterministically
(`O(C_det · η⁻²)`) and under `IsGoodEdgeResolvent` (`O(C_Φ · (Ψ² + Ψ · N⁻¹))`). -/
theorem skew_main_integrand_bound {N : ℕ} (hN : 1 ≤ N) (x : UpperTri N → ℝ)
    (Φ : (UpperTri N → ℝ) → ℝ) {z : ℂ} {η : ℝ} (hη_pos : 0 < η) (hη_le1 : η ≤ 1)
    (hz : z.im = η) {i j : Fin N} (hij : i ≠ j) {C_det C_Φ : ℝ}
    (hC_det : 0 ≤ C_det) (hC_Φ : 0 ≤ C_Φ)
    (hΦ_cd : ∀ l ∈ (Finset.univ.erase i).erase j,
      ContDiff ℝ 1 (fun s : ℝ ↦ Φ (Function.update x (upperTriIdx i l) s)))
    (hdet_Φ0 : |Φ x| ≤ C_det)
    (hdet_Φ1 : ∀ l ∈ (Finset.univ.erase i).erase j,
      |deriv (fun s ↦ Φ (Function.update x (upperTriIdx i l) s)) (x (upperTriIdx i l))| ≤
        C_det * η⁻¹) :
    let S : Finset (Fin N) := (Finset.univ.erase i).erase j
    let m_sc : ℂ := resolventTransform (TauCeti.Probability.semicircleReal 0 1) z
    let Gx : Matrix (Fin N) (Fin N) ℂ := (symmMatrixOfUpper N x - z • 1)⁻¹
    let main : ℂ := m_sc * (Φ x : ℂ) * Gx i j +
      (N : ℂ)⁻¹ * ∑ l ∈ S,
        deriv (fun s ↦
          (Φ (Function.update x (upperTriIdx i l) s) : ℂ) *
          (symmMatrixOfUpper N (Function.update x (upperTriIdx i l) s) - z • 1)⁻¹ l j)
          (x (upperTriIdx i l))
    ‖main‖ ≤ 4 * C_det * η⁻¹ ^ 2 ∧
    (∀ Ψ : ℝ, 0 ≤ Ψ →
      ‖(N : ℂ)⁻¹ * Gx.trace - m_sc‖ ≤ Ψ →
      IsGoodEdgeResolvent Gx Ψ →
      |Φ x| ≤ C_Φ →
      (∀ l ∈ S,
        |deriv (fun s ↦ Φ (Function.update x (upperTriIdx i l) s)) (x (upperTriIdx i l))| ≤
          C_Φ * Ψ) →
      ‖main‖ ≤ 8 * C_Φ * Ψ ^ 2 + 8 * C_Φ * Ψ * (N : ℝ)⁻¹) := by
  set S : Finset (Fin N) := (Finset.univ.erase i).erase j
  set m_sc : ℂ := resolventTransform (TauCeti.Probability.semicircleReal 0 1) z
  set Gx : Matrix (Fin N) (Fin N) ℂ := (symmMatrixOfUpper N x - z • 1)⁻¹
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hz_pos : 0 < z.im := hz ▸ hη_pos
  have hz_ne : z.im ≠ 0 := hz_pos.ne'
  have hm_le1 : ‖m_sc‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos
  have hη_inv1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη_pos).mpr hη_le1
  have hS_card : (S.card : ℝ) ≤ (N : ℝ) := by
    have hc : S.card ≤ N := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
    exact_mod_cast hc
  have hS_deriv : ∀ l ∈ S,
      deriv (fun s ↦
        (Φ (Function.update x (upperTriIdx i l) s) : ℂ) *
        (symmMatrixOfUpper N (Function.update x (upperTriIdx i l) s) - z • 1)⁻¹ l j)
        (x (upperTriIdx i l)) =
      ((deriv (fun s ↦ Φ (Function.update x (upperTriIdx i l) s))
          (x (upperTriIdx i l)) : ℝ) : ℂ) * Gx l j -
        (Φ x : ℂ) * (Gx l i * Gx l j + Gx l l * Gx i j) := fun l hl ↦ by
    have hil : i ≠ l := ((Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1).symm
    set A := symmMatrixOfUpper N (Function.update x (upperTriIdx i l) 0)
    have hA : A.IsHermitian := isHermitian_symmMatrixOfUpper N _
    have hB : (Matrix.symmElementary i l).IsHermitian := Matrix.isHermitian_symmElementary i l
    have hG_eq : ∀ s : ℝ, (symmMatrixOfUpper N (Function.update x (upperTriIdx i l) s) -
        z • 1)⁻¹ = Matrix.perturbedResolvent A (Matrix.symmElementary i l) z s := fun s ↦ by
      rw [Matrix.perturbedResolvent_def, symmMatrixOfUpper_update_eq, symmElementary_upperTriIdx]
    have hcdG : ContDiff ℝ 1 (fun s : ℝ ↦
        (symmMatrixOfUpper N (Function.update x (upperTriIdx i l) s) - z • 1)⁻¹ l j) := by
      have hcd : ContDiff ℝ 1 _ :=
        (Matrix.contDiff_perturbedResolvent_apply hA hB hz_ne l j).of_le (by simp)
      simpa only [← hG_eq] using hcd
    have hGd1 : deriv (fun s ↦
        (symmMatrixOfUpper N (Function.update x (upperTriIdx i l) s) - z • 1)⁻¹ l j)
        (x (upperTriIdx i l)) = -(Gx l i * Gx l j + Gx l l * Gx i j) := by
      rw [← iteratedDeriv_one]
      simp_rw [hG_eq]
      rw [Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz_ne 1 (x (upperTriIdx i l)) l j,
        pow_one, pow_one, ← Matrix.mul_assoc, mul_symmElementary_ne_mul_apply _ _ hil l j]
      simp only [Nat.factorial_one, Nat.cast_one, mul_one, neg_mul, one_mul, ← hG_eq,
        Function.update_eq_self, Gx]
    rw [deriv_ofReal_mul_of_contDiff (hΦ_cd l hl) hcdG (x (upperTriIdx i l)), hGd1]
    simp only [Function.update_eq_self, Gx]
    ring
  have hG_det : ∀ u v : Fin N, ‖Gx u v‖ ≤ η⁻¹ := fun u v ↦ by
    have h := Matrix.norm_iteratedDeriv_perturbedResolvent_apply_le
      (isHermitian_symmMatrixOfUpper N x) (Matrix.isHermitian_symmElementary i j) hz_ne 0 0 u v
    simp only [iteratedDeriv_zero, Matrix.perturbedResolvent_def, zero_smul, add_zero,
      Nat.factorial_zero, Nat.cast_one, pow_zero, zero_add, pow_one, mul_one, one_mul, hz,
      abs_of_pos hη_pos] at h
    exact h
  refine ⟨?_, fun Ψ hΨ_nn htr hgood hΦg hΦ1g ↦ ?_⟩
  · have hterm1 : ‖m_sc * (Φ x : ℂ) * Gx i j‖ ≤ C_det * η⁻¹ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖m_sc‖ * |Φ x| ≤ C_det := by
        calc ‖m_sc‖ * |Φ x| ≤ 1 * C_det := mul_le_mul hm_le1 hdet_Φ0 (abs_nonneg _) zero_le_one
          _ = C_det := one_mul _
      calc ‖m_sc‖ * |Φ x| * ‖Gx i j‖
          ≤ C_det * η⁻¹ := mul_le_mul h1 (hG_det i j) (norm_nonneg _) (by positivity)
        _ ≤ C_det * η⁻¹ ^ 2 := by
            have hle : η⁻¹ ≤ η⁻¹ ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hterm2 : ‖(N : ℂ)⁻¹ * ∑ l ∈ S, deriv (fun s ↦
        (Φ (Function.update x (upperTriIdx i l) s) : ℂ) *
        (symmMatrixOfUpper N (Function.update x (upperTriIdx i l) s) - z • 1)⁻¹ l j)
        (x (upperTriIdx i l))‖ ≤ 3 * C_det * η⁻¹ ^ 2 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum : ‖∑ l ∈ S, deriv (fun s ↦
          (Φ (Function.update x (upperTriIdx i l) s) : ℂ) *
          (symmMatrixOfUpper N (Function.update x (upperTriIdx i l) s) - z • 1)⁻¹ l j)
          (x (upperTriIdx i l))‖ ≤ (S.card : ℝ) * (3 * C_det * η⁻¹ ^ 2) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ l ∈ S, ‖_‖
            ≤ ∑ _l ∈ S, (3 * C_det * η⁻¹ ^ 2) := Finset.sum_le_sum fun l hl ↦ by
              rw [hS_deriv l hl]
              have hd1 := hdet_Φ1 l hl
              have ha : ‖((deriv (fun s ↦ Φ (Function.update x (upperTriIdx i l) s))
                    (x (upperTriIdx i l)) : ℝ) : ℂ) * Gx l j‖ ≤ C_det * η⁻¹ ^ 2 := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                calc _ ≤ (C_det * η⁻¹) * η⁻¹ :=
                      mul_le_mul hd1 (hG_det l j) (norm_nonneg _) (by positivity)
                  _ = C_det * η⁻¹ ^ 2 := by ring
              have hb1 : ‖Gx l i * Gx l j‖ ≤ η⁻¹ ^ 2 := by
                rw [norm_mul]
                calc _ ≤ η⁻¹ * η⁻¹ :=
                      mul_le_mul (hG_det l i) (hG_det l j) (norm_nonneg _) (by positivity)
                  _ = η⁻¹ ^ 2 := by ring
              have hb2 : ‖Gx l l * Gx i j‖ ≤ η⁻¹ ^ 2 := by
                rw [norm_mul]
                calc _ ≤ η⁻¹ * η⁻¹ :=
                      mul_le_mul (hG_det l l) (hG_det i j) (norm_nonneg _) (by positivity)
                  _ = η⁻¹ ^ 2 := by ring
              have hb : ‖(Φ x : ℂ) * (Gx l i * Gx l j + Gx l l * Gx i j)‖ ≤
                  2 * C_det * η⁻¹ ^ 2 := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have hsumg := (norm_add_le _ _).trans (add_le_add hb1 hb2)
                calc _ ≤ C_det * (η⁻¹ ^ 2 + η⁻¹ ^ 2) :=
                      mul_le_mul hdet_Φ0 hsumg (norm_nonneg _) (by positivity)
                  _ = 2 * C_det * η⁻¹ ^ 2 := by ring
              linarith [norm_sub_le
                (((deriv (fun s ↦ Φ (Function.update x (upperTriIdx i l) s))
                    (x (upperTriIdx i l)) : ℝ) : ℂ) * Gx l j)
                ((Φ x : ℂ) * (Gx l i * Gx l j + Gx l l * Gx i j))]
          _ = (S.card : ℝ) * (3 * C_det * η⁻¹ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      calc (N : ℝ)⁻¹ * ‖∑ l ∈ S, _‖
          ≤ (N : ℝ)⁻¹ * ((S.card : ℝ) * (3 * C_det * η⁻¹ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (3 * C_det * η⁻¹ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hS_card (by positivity)) (by positivity)
        _ = 3 * C_det * η⁻¹ ^ 2 := by field_simp [hNpos.ne']
    linarith [norm_add_le (m_sc * (Φ x : ℂ) * Gx i j)
      ((N : ℂ)⁻¹ * ∑ l ∈ S, deriv (fun s ↦
        (Φ (Function.update x (upperTriIdx i l) s) : ℂ) *
        (symmMatrixOfUpper N (Function.update x (upperTriIdx i l) s) - z • 1)⁻¹ l j)
        (x (upperTriIdx i l)))]
  · rcases (isGoodEdgeResolvent_def Gx Ψ).mp hgood with ⟨_, hoff, hall⟩
    have hrearr : m_sc * (Φ x : ℂ) * Gx i j +
        (N : ℂ)⁻¹ * ∑ l ∈ S, deriv (fun s ↦
          (Φ (Function.update x (upperTriIdx i l) s) : ℂ) *
          (symmMatrixOfUpper N (Function.update x (upperTriIdx i l) s) - z • 1)⁻¹ l j)
          (x (upperTriIdx i l)) =
        ((Φ x : ℂ) * Gx i j) * (m_sc - (N : ℂ)⁻¹ * ∑ l ∈ S, Gx l l) +
          (N : ℂ)⁻¹ * ∑ l ∈ S,
            (((deriv (fun s ↦ Φ (Function.update x (upperTriIdx i l) s))
              (x (upperTriIdx i l)) : ℝ) : ℂ) * Gx l j) -
          (N : ℂ)⁻¹ * ∑ l ∈ S, ((Φ x : ℂ) * (Gx l i * Gx l j)) := by
      have hsum_eq : ∑ l ∈ S, deriv (fun s ↦
          (Φ (Function.update x (upperTriIdx i l) s) : ℂ) *
          (symmMatrixOfUpper N (Function.update x (upperTriIdx i l) s) - z • 1)⁻¹ l j)
          (x (upperTriIdx i l)) =
          (∑ l ∈ S, (((deriv (fun s ↦ Φ (Function.update x (upperTriIdx i l) s))
              (x (upperTriIdx i l)) : ℝ) : ℂ) * Gx l j)) -
          (∑ l ∈ S, ((Φ x : ℂ) * (Gx l i * Gx l j))) -
          ((Φ x : ℂ) * Gx i j) * ∑ l ∈ S, Gx l l := by
        rw [Finset.sum_congr rfl hS_deriv, Finset.sum_sub_distrib]
        have hsplit : ∑ l ∈ S, (Φ x : ℂ) * (Gx l i * Gx l j + Gx l l * Gx i j) =
            (∑ l ∈ S, (Φ x : ℂ) * (Gx l i * Gx l j)) +
            ((Φ x : ℂ) * Gx i j) * ∑ l ∈ S, Gx l l := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hsplit]; ring
      rw [hsum_eq]; ring
    rw [hrearr]
    have htr_split : Gx.trace = Gx i i + Gx j j + ∑ l ∈ S, Gx l l := by
      simp only [Matrix.trace, Matrix.diag_apply]
      have h1 : (Finset.univ : Finset (Fin N)) = insert i (Finset.univ.erase i) :=
        (Finset.insert_erase (Finset.mem_univ i)).symm
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have h2 : Finset.univ.erase i = insert j S := (Finset.insert_erase hj_mem).symm
      rw [h1, Finset.sum_insert (Finset.notMem_erase i _), h2,
        Finset.sum_insert (Finset.notMem_erase j _), add_assoc]
    have hdiff_tr : ‖m_sc - (N : ℂ)⁻¹ * ∑ l ∈ S, Gx l l‖ ≤ Ψ + 4 * (N : ℝ)⁻¹ := by
      have heq : m_sc - (N : ℂ)⁻¹ * ∑ l ∈ S, Gx l l =
          -(((N : ℂ)⁻¹ * Gx.trace - m_sc)) + (N : ℂ)⁻¹ * (Gx i i + Gx j j) := by
        rw [htr_split]; ring
      rw [heq]
      have hrem : ‖(N : ℂ)⁻¹ * (Gx i i + Gx j j)‖ ≤ 4 * (N : ℝ)⁻¹ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hdiag : ‖Gx i i + Gx j j‖ ≤ 4 := by
          linarith [norm_add_le (Gx i i) (Gx j j), hall i i, hall j j]
        calc (N : ℝ)⁻¹ * ‖Gx i i + Gx j j‖
            ≤ (N : ℝ)⁻¹ * 4 := mul_le_mul_of_nonneg_left hdiag (by positivity)
          _ = 4 * (N : ℝ)⁻¹ := by ring
      calc ‖-((N : ℂ)⁻¹ * Gx.trace - m_sc) + (N : ℂ)⁻¹ * (Gx i i + Gx j j)‖
          ≤ ‖-((N : ℂ)⁻¹ * Gx.trace - m_sc)‖ + ‖(N : ℂ)⁻¹ * (Gx i i + Gx j j)‖ := norm_add_le _ _
        _ = ‖(N : ℂ)⁻¹ * Gx.trace - m_sc‖ + ‖(N : ℂ)⁻¹ * (Gx i i + Gx j j)‖ := by rw [norm_neg]
        _ ≤ Ψ + 4 * (N : ℝ)⁻¹ := add_le_add htr hrem
    have ha : ‖((Φ x : ℂ) * Gx i j) * (m_sc - (N : ℂ)⁻¹ * ∑ l ∈ S, Gx l l)‖ ≤
        2 * C_Φ * Ψ ^ 2 + 8 * C_Φ * Ψ * (N : ℝ)⁻¹ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |Φ x| * ‖Gx i j‖ ≤ 2 * C_Φ * Ψ := by
        calc |Φ x| * ‖Gx i j‖ ≤ C_Φ * (2 * Ψ) :=
              mul_le_mul hΦg (hoff i j hij) (norm_nonneg _) (by positivity)
          _ = 2 * C_Φ * Ψ := by ring
      calc |Φ x| * ‖Gx i j‖ * ‖m_sc - (N : ℂ)⁻¹ * ∑ l ∈ S, Gx l l‖
          ≤ (2 * C_Φ * Ψ) * (Ψ + 4 * (N : ℝ)⁻¹) :=
            mul_le_mul h1 hdiff_tr (norm_nonneg _) (by positivity)
        _ = 2 * C_Φ * Ψ ^ 2 + 8 * C_Φ * Ψ * (N : ℝ)⁻¹ := by ring
    have hb : ‖(N : ℂ)⁻¹ * ∑ l ∈ S,
        (((deriv (fun s ↦ Φ (Function.update x (upperTriIdx i l) s))
          (x (upperTriIdx i l)) : ℝ) : ℂ) * Gx l j)‖ ≤ 2 * C_Φ * Ψ ^ 2 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum : ‖∑ l ∈ S,
          (((deriv (fun s ↦ Φ (Function.update x (upperTriIdx i l) s))
            (x (upperTriIdx i l)) : ℝ) : ℂ) * Gx l j)‖ ≤ (S.card : ℝ) * (2 * C_Φ * Ψ ^ 2) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ l ∈ S, ‖_‖ ≤ ∑ _l ∈ S, (2 * C_Φ * Ψ ^ 2) := Finset.sum_le_sum fun l hl ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              calc _ ≤ (C_Φ * Ψ) * (2 * Ψ) :=
                    mul_le_mul (hΦ1g l hl) (hoff l j (Finset.mem_erase.mp hl).1)
                      (norm_nonneg _) (by positivity)
                _ = 2 * C_Φ * Ψ ^ 2 := by ring
          _ = (S.card : ℝ) * (2 * C_Φ * Ψ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      calc (N : ℝ)⁻¹ * ‖∑ l ∈ S, _‖
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (2 * C_Φ * Ψ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (hsum.trans (mul_le_mul_of_nonneg_right hS_card (by positivity))) (by positivity)
        _ = 2 * C_Φ * Ψ ^ 2 := by field_simp [hNpos.ne']
    have hc : ‖(N : ℂ)⁻¹ * ∑ l ∈ S, ((Φ x : ℂ) * (Gx l i * Gx l j))‖ ≤ 4 * C_Φ * Ψ ^ 2 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum : ‖∑ l ∈ S, ((Φ x : ℂ) * (Gx l i * Gx l j))‖ ≤
          (S.card : ℝ) * (4 * C_Φ * Ψ ^ 2) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ l ∈ S, ‖_‖ ≤ ∑ _l ∈ S, (4 * C_Φ * Ψ ^ 2) := Finset.sum_le_sum fun l hl ↦ by
              have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
              have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have h2 : ‖Gx l i‖ * ‖Gx l j‖ ≤ 4 * Ψ ^ 2 := by
                calc _ ≤ (2 * Ψ) * (2 * Ψ) :=
                      mul_le_mul (hoff l i hli) (hoff l j hlj) (norm_nonneg _) (by positivity)
                  _ = 4 * Ψ ^ 2 := by ring
              calc |Φ x| * (‖Gx l i‖ * ‖Gx l j‖)
                  ≤ C_Φ * (4 * Ψ ^ 2) := mul_le_mul hΦg h2 (by positivity) (by positivity)
                _ = 4 * C_Φ * Ψ ^ 2 := by ring
          _ = (S.card : ℝ) * (4 * C_Φ * Ψ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      calc (N : ℝ)⁻¹ * ‖∑ l ∈ S, _‖
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (4 * C_Φ * Ψ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (hsum.trans (mul_le_mul_of_nonneg_right hS_card (by positivity))) (by positivity)
        _ = 4 * C_Φ * Ψ ^ 2 := by field_simp [hNpos.ne']
    exact ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)).trans (by linarith)

/-- **One-step resolvent skewness cancellation (complex norm bound)**: for `i ≠ j`, any spectral
parameter `z` with `0 < z.im = η ≤ 1`, and any continuous coordinate observable `Φ` that is `C^2`
along each coordinate line with continuous off-diagonal partial derivatives, bounds
`‖E[Φ(x) · G(x, z)_{ij}]‖` symbolically in `(η, Ψ, δ)` under a measurable local-law event `Ω` with
failure probability `P(Ωᶜ) ≤ δ`. -/
theorem norm_integral_mul_resolvent_le {N : ℕ} (hN1 : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hfam : IsStandardRealWignerFamily N ν c₂ μ)
    {Φ : (UpperTri N → ℝ) → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_cd : ∀ (x : UpperTri N → ℝ) (p : UpperTri N),
      ContDiff ℝ 2 (fun s : ℝ ↦ Φ (Function.update x p s)))
    (hΦ_deriv_cont : ∀ p : UpperTri N, p.1.1 ≠ p.1.2 →
      Continuous (fun x : UpperTri N → ℝ ↦
        deriv (fun s ↦ Φ (Function.update x p s)) (x p)))
    {z : ℂ} {η : ℝ} (hη_pos : 0 < η) (hη_le1 : η ≤ 1) (hz_im : z.im = η)
    {i j : Fin N} (hij : i ≠ j) {Ψ : ℝ} (hΨ0 : 0 < Ψ) (hΨhi : Ψ ≤ 1 / 16)
    {Ω : Set (UpperTri N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    {δ C_det C_Φ M : ℝ} (hδ : 0 ≤ δ) (hΩ_prob : (Measure.pi ν).real Ωᶜ ≤ δ)
    (hC_det : 0 ≤ C_det) (hC_Φ : 0 ≤ C_Φ) (hM_ge1 : 1 ≤ M)
    (hμ1 : μ 1 ≤ M) (hμ2 : μ 2 ≤ M) (hμ3 : μ 3 ≤ M) (hμ4 : μ 4 ≤ M) (hμ6 : μ 6 ≤ M)
    (hdet_Φ : ∀ (x : UpperTri N → ℝ) (p : UpperTri N) (t : ℝ) (m : ℕ), m ≤ 2 →
      |iteratedDeriv m (fun s ↦ Φ (Function.update x p s)) t| ≤ C_det * η⁻¹ ^ m)
    (hΩ_tr : ∀ x ∈ Ω,
      ‖(N : ℂ)⁻¹ * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤ Ψ)
    (hΩ_res : ∀ x ∈ Ω, ∀ p : UpperTri N, ∀ s ∈ Set.uIcc (0 : ℝ) (x p),
      IsGoodEdgeResolvent ((symmMatrixOfUpper N (Function.update x p s) - z • 1)⁻¹) Ψ)
    (hΩ_Φ : ∀ x ∈ Ω, ∀ p : UpperTri N, ∀ s ∈ Set.uIcc (0 : ℝ) (x p),
      |Φ (Function.update x p s)| ≤ C_Φ ∧
      |iteratedDeriv 1 (fun t ↦ Φ (Function.update x p t)) s| ≤ C_Φ * Ψ ∧
      |iteratedDeriv 2 (fun t ↦ Φ (Function.update x p t)) s| ≤ C_Φ * Ψ) :
    ‖∫ x, (Φ x : ℂ) * (symmMatrixOfUpper N x - z • 1)⁻¹ i j ∂Measure.pi ν‖ ≤
      100 * C_Φ * M * (Ψ ^ 2 + Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2)) +
      4 * C_det * η⁻¹ ^ 2 * δ +
      12 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  rcases (isStandardRealWignerFamily_def N ν c₂ μ).mp hfam with ⟨hprob_m, hmean, hoff_var, _, hmom⟩
  have hμ_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ μ m := fun m hm ↦ (hmom m hm).1.le
  set P : Measure (UpperTri N → ℝ) := Measure.pi ν
  set m_sc : ℂ := resolventTransform (TauCeti.Probability.semicircleReal 0 1) z
  set S : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hz_pos : 0 < z.im := hz_im ▸ hη_pos
  have hz_ne : z.im ≠ 0 := hz_pos.ne'
  have hη_inv_ge1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη_pos).mpr hη_le1
  have hη_inv_nn : 0 ≤ η⁻¹ := (inv_pos.mpr hη_pos).le
  have hS_card : (S.card : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr ((Finset.card_le_univ S).trans_eq (Fintype.card_fin N))
  have hNinv_le_half : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
  have hN_three_halves : (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 2) = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    calc (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 2)
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 2) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_add hNpos]; congr 1; norm_num
  have hη_inv_13 : η⁻¹ ≤ η⁻¹ ^ 3 := by
    calc η⁻¹ = η⁻¹ * 1 ^ 2 := by ring
      _ ≤ η⁻¹ * η⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hη_inv_ge1 2) hη_inv_nn
      _ = η⁻¹ ^ 3 := by ring
  have hη_inv_23 : η⁻¹ ^ 2 ≤ η⁻¹ ^ 3 := by
    calc η⁻¹ ^ 2 = η⁻¹ ^ 2 * 1 := (mul_one _).symm
      _ ≤ η⁻¹ ^ 2 * η⁻¹ := mul_le_mul_of_nonneg_left hη_inv_ge1 (by positivity)
      _ = η⁻¹ ^ 3 := by ring
  let Gfn : (UpperTri N → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun x ↦
    (symmMatrixOfUpper N x - z • 1)⁻¹
  let Dfn : Fin N → (UpperTri N → ℝ) → ℂ := fun l x ↦
    deriv (fun s ↦ (Φ (Function.update x (upperTriIdx i l) s) : ℂ) *
      Gfn (Function.update x (upperTriIdx i l) s) l j) (x (upperTriIdx i l))
  have hΦ_det : ∀ x, |Φ x| ≤ C_det := fun x ↦ by
    have h0 := hdet_Φ x (upperTriIdx i j) (x (upperTriIdx i j)) 0 (by omega)
    simpa only [iteratedDeriv_zero, Function.update_eq_self, pow_zero, mul_one] using h0
  have hG_det : ∀ x u v, ‖Gfn x u v‖ ≤ η⁻¹ := fun x u v ↦ by
    have h := Matrix.norm_iteratedDeriv_perturbedResolvent_apply_le
      (isHermitian_symmMatrixOfUpper N x) (Matrix.isHermitian_symmElementary i j) hz_ne 0 0 u v
    simp only [iteratedDeriv_zero, Matrix.perturbedResolvent_def, zero_smul, add_zero,
      Nat.factorial_zero, Nat.cast_one, pow_zero, zero_add, pow_one, mul_one, one_mul, hz_im,
      abs_of_pos hη_pos] at h
    exact h
  have hΦG_cont : ∀ u v : Fin N, Continuous (fun x ↦ (Φ x : ℂ) * Gfn x u v) := fun u v ↦
    (Complex.continuous_ofReal.comp hΦ_cont).mul
      (continuous_inv_sub_smul_one_symmMatrixOfUpper hz_ne u v)
  have hΦG_bd : ∀ x u v, ‖(Φ x : ℂ) * Gfn x u v‖ ≤ C_det * η⁻¹ := fun x u v ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hΦ_det x) (hG_det x u v) (norm_nonneg _) (by positivity)
  have hΦG_int : ∀ u v : Fin N, Integrable (fun x ↦ (Φ x : ℂ) * Gfn x u v) P := fun u v ↦
    Integrable.of_bound (hΦG_cont u v).aestronglyMeasurable (C_det * η⁻¹)
      (ae_of_all _ fun x ↦ hΦG_bd x u v)
  have hxΦG_int : ∀ (p : UpperTri N) (u v : Fin N),
      Integrable (fun x ↦ (x p) • ((Φ x : ℂ) * Gfn x u v)) P := fun p u v ↦ by
    have hw := (integrable_eval_abs_pow_of_wignerFamily hN1 hfam p (by omega : 1 ≤ 1)).1
    refine (hw.const_mul (C_det * η⁻¹)).mono'
      ((continuous_apply p).smul (hΦG_cont u v)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hΦG_bd x u v) (abs_nonneg _)
  have hxΦG0_int : ∀ (p : UpperTri N) (u v : Fin N),
      Integrable (fun x ↦ (x p) •
        ((Φ (Function.update x p 0) : ℂ) * Gfn (Function.update x p 0) u v)) P := fun p u v ↦ by
    have hw := (integrable_eval_abs_pow_of_wignerFamily hN1 hfam p (by omega : 1 ≤ 1)).1
    refine (hw.const_mul (C_det * η⁻¹)).mono'
      ((continuous_apply p).smul
        ((hΦG_cont u v).comp (continuous_update_zero p))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hΦG_bd (Function.update x p 0) u v) (abs_nonneg _)
  have hG_upd : ∀ (x : UpperTri N → ℝ) (p : UpperTri N) (s : ℝ),
      Gfn (Function.update x p s) = Matrix.perturbedResolvent
        (symmMatrixOfUpper N (Function.update x p 0))
        (Matrix.symmElementary p.1.1 p.1.2) z s := fun x p s ↦ by
    dsimp only [Gfn]
    rw [Matrix.perturbedResolvent_def, symmMatrixOfUpper_update_eq]
  have hG_upd_idx : ∀ (x : UpperTri N → ℝ) (i0 l : Fin N) (s : ℝ),
      Gfn (Function.update x (upperTriIdx i0 l) s) = Matrix.perturbedResolvent
        (symmMatrixOfUpper N (Function.update x (upperTriIdx i0 l) 0))
        (Matrix.symmElementary i0 l) z s := fun x i0 l s ↦ by
    rw [hG_upd, symmElementary_upperTriIdx]
  have hD_props : ∀ l ∈ S,
      Continuous (Dfn l) ∧ (∀ x, ‖Dfn l x‖ ≤ 3 * C_det * η⁻¹ ^ 2) ∧
      (∀ x, Dfn l (Function.update x (upperTriIdx i l) 0) =
        deriv (fun s ↦ (Φ (Function.update x (upperTriIdx i l) s) : ℂ) *
          Gfn (Function.update x (upperTriIdx i l) s) l j) 0) := fun l hl ↦ by
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    have hil : i ≠ l := ((Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1).symm
    have hpne : (upperTriIdx i l).1.1 ≠ (upperTriIdx i l).1.2 := upperTriIdx_ne_of_ne hil
    have hform : ∀ x, Dfn l x =
        ((deriv (fun s ↦ Φ (Function.update x (upperTriIdx i l) s))
          (x (upperTriIdx i l)) : ℝ) : ℂ) * Gfn x l j -
        (Φ x : ℂ) * (Gfn x l i * Gfn x l j + Gfn x l l * Gfn x i j) := fun x ↦ by
      have hsk := skew_step_bounds_l (symmMatrixOfUpper N (Function.update x (upperTriIdx i l) 0))
        (isHermitian_symmMatrixOfUpper N _) (fun s ↦ Φ (Function.update x (upperTriIdx i l) s))
        (hΦ_cd x (upperTriIdx i l)) hη_pos hz_im hil hlj hij
      have hdeq : Dfn l x = deriv (fun s ↦
          (Φ (Function.update x (upperTriIdx i l) s) : ℂ) *
          Matrix.perturbedResolvent (symmMatrixOfUpper N (Function.update x (upperTriIdx i l) 0))
            (Matrix.symmElementary i l) z s l j) (x (upperTriIdx i l)) := by
        dsimp only [Dfn]
        simp_rw [← hG_upd_idx]
      rw [hdeq, hsk.2.1 (x (upperTriIdx i l))]
      simp only [← hG_upd_idx, Function.update_eq_self]
    have hcont : Continuous (Dfn l) := by
      have heq : Dfn l = fun x ↦
          ((deriv (fun s ↦ Φ (Function.update x (upperTriIdx i l) s))
            (x (upperTriIdx i l)) : ℝ) : ℂ) * Gfn x l j -
          (Φ x : ℂ) * (Gfn x l i * Gfn x l j + Gfn x l l * Gfn x i j) := funext hform
      rw [heq]
      have hc1 := Complex.continuous_ofReal.comp (hΦ_deriv_cont (upperTriIdx i l) hpne)
      exact (hc1.mul (continuous_inv_sub_smul_one_symmMatrixOfUpper hz_ne l j)).sub
        ((Complex.continuous_ofReal.comp hΦ_cont).mul
          (((continuous_inv_sub_smul_one_symmMatrixOfUpper hz_ne l i).mul
              (continuous_inv_sub_smul_one_symmMatrixOfUpper hz_ne l j)).add
            ((continuous_inv_sub_smul_one_symmMatrixOfUpper hz_ne l l).mul
              (continuous_inv_sub_smul_one_symmMatrixOfUpper hz_ne i j))))
    have hbd : ∀ x, ‖Dfn l x‖ ≤ 3 * C_det * η⁻¹ ^ 2 := fun x ↦ by
      rw [hform x]
      have hd1 := hdet_Φ x (upperTriIdx i l) (x (upperTriIdx i l)) 1 (by omega)
      rw [iteratedDeriv_one, pow_one] at hd1
      have ha' : ‖((deriv (fun s ↦ Φ (Function.update x (upperTriIdx i l) s))
          (x (upperTriIdx i l)) : ℝ) : ℂ) * Gfn x l j‖ ≤ C_det * η⁻¹ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ (C_det * η⁻¹) * η⁻¹ :=
              mul_le_mul hd1 (hG_det x l j) (norm_nonneg _) (by positivity)
          _ = C_det * η⁻¹ ^ 2 := by ring
      have hb' : ‖(Φ x : ℂ) * (Gfn x l i * Gfn x l j + Gfn x l l * Gfn x i j)‖ ≤
          2 * C_det * η⁻¹ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖Gfn x l i * Gfn x l j‖ ≤ η⁻¹ ^ 2 := by
          rw [norm_mul]
          calc _ ≤ η⁻¹ * η⁻¹ := mul_le_mul (hG_det x l i) (hG_det x l j) (norm_nonneg _) hη_inv_nn
            _ = η⁻¹ ^ 2 := by ring
        have h2 : ‖Gfn x l l * Gfn x i j‖ ≤ η⁻¹ ^ 2 := by
          rw [norm_mul]
          calc _ ≤ η⁻¹ * η⁻¹ := mul_le_mul (hG_det x l l) (hG_det x i j) (norm_nonneg _) hη_inv_nn
            _ = η⁻¹ ^ 2 := by ring
        have hsumg := (norm_add_le _ _).trans (add_le_add h1 h2)
        calc _ ≤ C_det * (η⁻¹ ^ 2 + η⁻¹ ^ 2) :=
              mul_le_mul (hΦ_det x) hsumg (norm_nonneg _) (by positivity)
          _ = 2 * C_det * η⁻¹ ^ 2 := by ring
      linarith [norm_sub_le
        (((deriv (fun s ↦ Φ (Function.update x (upperTriIdx i l) s))
          (x (upperTriIdx i l)) : ℝ) : ℂ) * Gfn x l j)
        ((Φ x : ℂ) * (Gfn x l i * Gfn x l j + Gfn x l l * Gfn x i j))]
    have hzero : ∀ x, Dfn l (Function.update x (upperTriIdx i l) 0) =
        deriv (fun s ↦ (Φ (Function.update x (upperTriIdx i l) s) : ℂ) *
          Gfn (Function.update x (upperTriIdx i l) s) l j) 0 := fun x ↦ by
      simp only [Dfn, Function.update_idem, Function.update_self]
    exact ⟨hcont, hbd, hzero⟩
  have hD_int : ∀ l ∈ S, Integrable (Dfn l) P := fun l hl ↦
    Integrable.of_bound (hD_props l hl).1.aestronglyMeasurable (3 * C_det * η⁻¹ ^ 2)
      (ae_of_all _ (hD_props l hl).2.1)
  have hD0_int : ∀ l ∈ S, Integrable (fun x ↦ Dfn l (Function.update x (upperTriIdx i l) 0)) P :=
    fun l hl ↦ Integrable.of_bound
      ((hD_props l hl).1.comp (continuous_update_zero (upperTriIdx i l))).aestronglyMeasurable
      (3 * C_det * η⁻¹ ^ 2) (ae_of_all _ fun x ↦ (hD_props l hl).2.1 _)
  have hx2D0_int : ∀ l ∈ S, Integrable (fun x ↦ ((x (upperTriIdx i l)) ^ 2) •
      Dfn l (Function.update x (upperTriIdx i l) 0)) P := fun l hl ↦ by
    have hw := (integrable_eval_abs_pow_of_wignerFamily hN1 hfam (upperTriIdx i l)
      (by omega : 1 ≤ 2)).1
    refine (hw.const_mul (3 * C_det * η⁻¹ ^ 2)).mono'
      ((((continuous_apply (upperTriIdx i l)).pow 2).smul
        ((hD_props l hl).1.comp (continuous_update_zero (upperTriIdx i l)))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hD_props l hl).2.1 _) (by positivity)
  have hzero_j : ∫ x, (x (upperTriIdx i j)) •
      ((Φ (Function.update x (upperTriIdx i j) 0) : ℂ) *
        Gfn (Function.update x (upperTriIdx i j) 0) j j) ∂P = 0 := by
    rw [integral_pi_smul_indep_coord (upperTriIdx i j) (g := fun s ↦ s)
      (fun _ _ ↦ by simp only [Function.update_idem]) (hxΦG0_int (upperTriIdx i j) j j),
      hmean (upperTriIdx i j), zero_smul]
  have hzero_l : ∀ l ∈ S, ∫ x, (x (upperTriIdx i l)) •
      ((Φ (Function.update x (upperTriIdx i l) 0) : ℂ) *
        Gfn (Function.update x (upperTriIdx i l) 0) l j) ∂P = 0 := fun l _ ↦ by
    rw [integral_pi_smul_indep_coord (upperTriIdx i l) (g := fun s ↦ s)
      (fun _ _ ↦ by simp only [Function.update_idem]) (hxΦG0_int (upperTriIdx i l) l j),
      hmean (upperTriIdx i l), zero_smul]
  have hvar_l : ∀ l ∈ S, ∫ x, ((x (upperTriIdx i l)) ^ 2) •
      Dfn l (Function.update x (upperTriIdx i l) 0) ∂P =
      (N : ℂ)⁻¹ * ∫ x, Dfn l (Function.update x (upperTriIdx i l) 0) ∂P := fun l hl ↦ by
    have hil : i ≠ l := ((Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1).symm
    have hlt : (upperTriIdx i l).1.1 < (upperTriIdx i l).1.2 :=
      lt_of_le_of_ne (upperTriIdx i l).2 (upperTriIdx_ne_of_ne hil)
    rw [integral_pi_smul_indep_coord (upperTriIdx i l) (g := fun s ↦ s ^ 2)
      (fun _ _ ↦ by simp only [Function.update_idem]) (hx2D0_int l hl), hoff_var _ hlt,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hdecomp : (z + m_sc) * ∫ x, (Φ x : ℂ) * Gfn x i j ∂P =
      (∫ x, (m_sc * (Φ x : ℂ) * Gfn x i j + (N : ℂ)⁻¹ * ∑ l ∈ S, Dfn l x) ∂P) +
      (∫ x, (x (upperTriIdx i i)) • ((Φ x : ℂ) * Gfn x i j) ∂P) +
      (∫ x, (x (upperTriIdx i j)) • ((Φ x : ℂ) * Gfn x j j -
        (Φ (Function.update x (upperTriIdx i j) 0) : ℂ) *
          Gfn (Function.update x (upperTriIdx i j) 0) j j) ∂P) +
      ∑ l ∈ S, (∫ x, (x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j -
        (Φ (Function.update x (upperTriIdx i l) 0) : ℂ) *
          Gfn (Function.update x (upperTriIdx i l) 0) l j -
        (x (upperTriIdx i l)) • Dfn l (Function.update x (upperTriIdx i l) 0)) ∂P) +
      (N : ℂ)⁻¹ * ∑ l ∈ S, (∫ x, (Dfn l (Function.update x (upperTriIdx i l) 0) - Dfn l x) ∂P) := by
    have hpt : ∀ x : UpperTri N → ℝ, (z + m_sc) * ((Φ x : ℂ) * Gfn x i j) =
        m_sc * (Φ x : ℂ) * Gfn x i j +
        (x (upperTriIdx i i)) • ((Φ x : ℂ) * Gfn x i j) +
        (x (upperTriIdx i j)) • ((Φ x : ℂ) * Gfn x j j) +
        ∑ l ∈ S, (x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j) := fun x ↦ by
      have hres := resolvent_entry_eq_sum (isHermitian_symmMatrixOfUpper N x) hz_ne hij
      have hsplit : ∑ l : Fin N, symmMatrixOfUpper N x i l * Gfn x l j =
          symmMatrixOfUpper N x i i * Gfn x i j +
          symmMatrixOfUpper N x i j * Gfn x j j +
          ∑ l ∈ S, symmMatrixOfUpper N x i l * Gfn x l j := by
        have h1 : (Finset.univ : Finset (Fin N)) = insert i (Finset.univ.erase i) :=
          (Finset.insert_erase (Finset.mem_univ i)).symm
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        have h2 : Finset.univ.erase i = insert j S := (Finset.insert_erase hj_mem).symm
        rw [h1, Finset.sum_insert (Finset.notMem_erase i _), h2,
          Finset.sum_insert (Finset.notMem_erase j _), add_assoc]
      have hmul : (z + m_sc) * ((Φ x : ℂ) * Gfn x i j) =
          m_sc * (Φ x : ℂ) * Gfn x i j + (Φ x : ℂ) * (z * Gfn x i j) := by ring
      rw [hmul, hres, hsplit, mul_add, mul_add, Finset.mul_sum]
      simp only [symmMatrixOfUpper_def, Complex.real_smul]
      have hsum_eq : ∑ l ∈ S, (Φ x : ℂ) * ((x (upperTriIdx i l) : ℂ) * Gfn x l j) =
          ∑ l ∈ S, (x (upperTriIdx i l) : ℂ) * ((Φ x : ℂ) * Gfn x l j) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_eq]; ring
    have hlhs : (z + m_sc) * ∫ x, (Φ x : ℂ) * Gfn x i j ∂P =
        ∫ x, m_sc * (Φ x : ℂ) * Gfn x i j ∂P +
        ∫ x, (x (upperTriIdx i i)) • ((Φ x : ℂ) * Gfn x i j) ∂P +
        ∫ x, (x (upperTriIdx i j)) • ((Φ x : ℂ) * Gfn x j j) ∂P +
        ∑ l ∈ S, ∫ x, (x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j) ∂P := by
      rw [← integral_const_mul]
      simp_rw [hpt]
      have h1 := (hΦG_int i j).const_mul m_sc
      have h1' : Integrable (fun x ↦ m_sc * (Φ x : ℂ) * Gfn x i j) P := by
        simpa only [mul_assoc] using h1
      have h2 := hxΦG_int (upperTriIdx i i) i j
      have h3 := hxΦG_int (upperTriIdx i j) j j
      have h4 := integrable_finsetSum S fun l _ ↦ hxΦG_int (upperTriIdx i l) l j
      have h12 : Integrable (fun x ↦ m_sc * (Φ x : ℂ) * Gfn x i j +
          (x (upperTriIdx i i)) • ((Φ x : ℂ) * Gfn x i j)) P := h1'.add h2
      have h123 : Integrable (fun x ↦ m_sc * (Φ x : ℂ) * Gfn x i j +
          (x (upperTriIdx i i)) • ((Φ x : ℂ) * Gfn x i j) +
          (x (upperTriIdx i j)) • ((Φ x : ℂ) * Gfn x j j)) P := h12.add h3
      rw [integral_add h123 h4, integral_add h12 h3, integral_add h1' h2,
        integral_finsetSum S fun l _ ↦ hxΦG_int (upperTriIdx i l) l j]
    have hmain_split : ∫ x, (m_sc * (Φ x : ℂ) * Gfn x i j + (N : ℂ)⁻¹ * ∑ l ∈ S, Dfn l x) ∂P =
        (∫ x, m_sc * (Φ x : ℂ) * Gfn x i j ∂P) + (N : ℂ)⁻¹ * ∑ l ∈ S, ∫ x, Dfn l x ∂P := by
      have h1' : Integrable (fun x ↦ m_sc * (Φ x : ℂ) * Gfn x i j) P := by
        simpa only [mul_assoc] using (hΦG_int i j).const_mul m_sc
      have hsumD := integrable_finsetSum S hD_int
      rw [integral_add h1' (hsumD.const_mul _), integral_const_mul, integral_finsetSum S hD_int]
    have hj_split : ∫ x, (x (upperTriIdx i j)) • ((Φ x : ℂ) * Gfn x j j -
        (Φ (Function.update x (upperTriIdx i j) 0) : ℂ) *
          Gfn (Function.update x (upperTriIdx i j) 0) j j) ∂P =
        ∫ x, (x (upperTriIdx i j)) • ((Φ x : ℂ) * Gfn x j j) ∂P := by
      simp_rw [smul_sub]
      rw [integral_sub (hxΦG_int (upperTriIdx i j) j j) (hxΦG0_int (upperTriIdx i j) j j),
        hzero_j, sub_zero]
    have hl_split : ∑ l ∈ S, (∫ x, (x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j -
        (Φ (Function.update x (upperTriIdx i l) 0) : ℂ) *
          Gfn (Function.update x (upperTriIdx i l) 0) l j -
        (x (upperTriIdx i l)) • Dfn l (Function.update x (upperTriIdx i l) 0)) ∂P) =
        (∑ l ∈ S, ∫ x, (x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j) ∂P) -
        (N : ℂ)⁻¹ * ∑ l ∈ S, ∫ x, Dfn l (Function.update x (upperTriIdx i l) 0) ∂P := by
      have heach : ∀ l ∈ S, ∫ x, (x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j -
          (Φ (Function.update x (upperTriIdx i l) 0) : ℂ) *
            Gfn (Function.update x (upperTriIdx i l) 0) l j -
          (x (upperTriIdx i l)) • Dfn l (Function.update x (upperTriIdx i l) 0)) ∂P =
          (∫ x, (x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j) ∂P) -
          (N : ℂ)⁻¹ * ∫ x, Dfn l (Function.update x (upperTriIdx i l) 0) ∂P := fun l hl ↦ by
        have hrew : (fun x ↦ (x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j -
            (Φ (Function.update x (upperTriIdx i l) 0) : ℂ) *
              Gfn (Function.update x (upperTriIdx i l) 0) l j -
            (x (upperTriIdx i l)) • Dfn l (Function.update x (upperTriIdx i l) 0))) =
            fun x ↦ ((x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j) -
              (x (upperTriIdx i l)) • ((Φ (Function.update x (upperTriIdx i l) 0) : ℂ) *
                Gfn (Function.update x (upperTriIdx i l) 0) l j)) -
              ((x (upperTriIdx i l)) ^ 2) • Dfn l (Function.update x (upperTriIdx i l) 0) := by
          funext x; simp only [smul_sub, smul_smul, sq]
        have h12 : Integrable (fun x ↦ (x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j) -
            (x (upperTriIdx i l)) • ((Φ (Function.update x (upperTriIdx i l) 0) : ℂ) *
              Gfn (Function.update x (upperTriIdx i l) 0) l j)) P :=
          (hxΦG_int (upperTriIdx i l) l j).sub (hxΦG0_int (upperTriIdx i l) l j)
        rw [hrew, integral_sub h12 (hx2D0_int l hl),
          integral_sub (hxΦG_int (upperTriIdx i l) l j) (hxΦG0_int (upperTriIdx i l) l j),
          hzero_l l hl, sub_zero, hvar_l l hl]
      rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib, Finset.mul_sum]
    have hshift_split : (N : ℂ)⁻¹ * ∑ l ∈ S,
        (∫ x, (Dfn l (Function.update x (upperTriIdx i l) 0) - Dfn l x) ∂P) =
        (N : ℂ)⁻¹ * ∑ l ∈ S, ∫ x, Dfn l (Function.update x (upperTriIdx i l) 0) ∂P -
        (N : ℂ)⁻¹ * ∑ l ∈ S, ∫ x, Dfn l x ∂P := by
      have heach : ∀ l ∈ S, ∫ x, (Dfn l (Function.update x (upperTriIdx i l) 0) - Dfn l x) ∂P =
          (∫ x, Dfn l (Function.update x (upperTriIdx i l) 0) ∂P) - ∫ x, Dfn l x ∂P :=
        fun l hl ↦ integral_sub (hD0_int l hl) (hD_int l hl)
      rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib, mul_sub]
    rw [hlhs, hmain_split, hj_split, hl_split, hshift_split]; ring
  have hB1 : ‖∫ x, (m_sc * (Φ x : ℂ) * Gfn x i j + (N : ℂ)⁻¹ * ∑ l ∈ S, Dfn l x) ∂P‖ ≤
      8 * C_Φ * Ψ ^ 2 + 8 * C_Φ * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) + 4 * C_det * η⁻¹ ^ 2 * δ := by
    have hint : Integrable (fun x ↦ m_sc * (Φ x : ℂ) * Gfn x i j +
        (N : ℂ)⁻¹ * ∑ l ∈ S, Dfn l x) P := by
      have h1' : Integrable (fun x ↦ m_sc * (Φ x : ℂ) * Gfn x i j) P := by
        simpa only [mul_assoc] using (hΦG_int i j).const_mul m_sc
      exact h1'.add ((integrable_finsetSum S hD_int).const_mul _)
    have hbd_main := fun x ↦ skew_main_integrand_bound hN1 x Φ hη_pos hη_le1 hz_im hij hC_det hC_Φ
      (fun l _ ↦ (hΦ_cd x (upperTriIdx i l)).of_le (by norm_cast)) (hΦ_det x)
      (fun l _ ↦ by
        have h1 := hdet_Φ x (upperTriIdx i l) (x (upperTriIdx i l)) 1 (by omega)
        rwa [iteratedDeriv_one, pow_one] at h1)
    have h1 := norm_integral_le_of_good_event hint hΩ_meas
      (by positivity : 0 ≤ 8 * C_Φ * Ψ ^ 2 + 8 * C_Φ * Ψ * (N : ℝ)⁻¹)
      (fun x hx ↦ (hbd_main x).2 Ψ hΨ0.le (hΩ_tr x hx)
        (by simpa only [Function.update_eq_self] using
          hΩ_res x hx (upperTriIdx i j) (x (upperTriIdx i j)) Set.right_mem_uIcc)
        (by simpa only [Function.update_eq_self] using
          (hΩ_Φ x hx (upperTriIdx i j) (x (upperTriIdx i j)) Set.right_mem_uIcc).1)
        (fun l _ ↦ by
          simpa only [iteratedDeriv_one] using
            (hΩ_Φ x hx (upperTriIdx i l) (x (upperTriIdx i l)) Set.right_mem_uIcc).2.1))
      (fun x ↦ (hbd_main x).1)
    have hbad : 4 * C_det * η⁻¹ ^ 2 * P.real Ωᶜ ≤ 4 * C_det * η⁻¹ ^ 2 * δ :=
      mul_le_mul_of_nonneg_left hΩ_prob (by positivity)
    have hgood_le : 8 * C_Φ * Ψ * (N : ℝ)⁻¹ ≤ 8 * C_Φ * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hNinv_le_half (by positivity)
    linarith
  have hB2 : ‖∫ x, (x (upperTriIdx i i)) • ((Φ x : ℂ) * Gfn x i j) ∂P‖ ≤
      2 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
      C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by
    have h1 := wigner_weight_good_bad_bound_of_tail hN1 hfam (upperTriIdx i i) (d := 1) (by omega)
      (hxΦG_int (upperTriIdx i i) i j) hΩ_meas (by positivity : 0 ≤ 2 * C_Φ * Ψ)
      (by positivity : 0 ≤ C_det * η⁻¹) hδ hΩ_prob
      (fun x hx ↦ by
        have hGz := hΩ_res x hx (upperTriIdx i i) (x (upperTriIdx i i)) Set.right_mem_uIcc
        have hΦg := (hΩ_Φ x hx (upperTriIdx i i) (x (upperTriIdx i i)) Set.right_mem_uIcc).1
        rw [Function.update_eq_self] at hGz hΦg
        have hoff := ((isGoodEdgeResolvent_def _ Ψ).mp hGz).2.1 i j hij
        rw [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_one]
        calc |x (upperTriIdx i i)| * (|Φ x| * ‖Gfn x i j‖)
            ≤ |x (upperTriIdx i i)| * (C_Φ * (2 * Ψ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hΦg hoff (norm_nonneg _) (by positivity))
                (abs_nonneg _)
          _ = 2 * C_Φ * Ψ * |x (upperTriIdx i i)| := by ring)
      (fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, pow_one, mul_comm]
        exact mul_le_mul_of_nonneg_right (hΦG_bd x i j) (abs_nonneg _))
    rw [show (-((1 : ℕ) : ℝ) / 2) = -(1 : ℝ) / 2 by norm_num] at h1
    have hμ1_nn : 0 ≤ μ 1 := hμ_nn 1 (by omega)
    have hμ2' : μ (2 * 1) + 1 ≤ M + 1 := by rw [mul_one]; linarith
    have hμ2'_nn : 0 ≤ μ (2 * 1) + 1 := by rw [mul_one]; linarith [hμ_nn 2 (by omega)]
    exact h1.trans (add_le_add
      (calc 2 * C_Φ * Ψ * μ 1 * (N : ℝ) ^ (-(1 : ℝ) / 2)
          ≤ 2 * C_Φ * Ψ * M * (N : ℝ) ^ (-(1 : ℝ) / 2) := by gcongr
        _ = 2 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) := by ring)
      (calc C_det * η⁻¹ * (μ (2 * 1) + 1) * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ
          ≤ C_det * η⁻¹ ^ 3 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by gcongr
        _ = C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by ring))
  have hB3 : ‖∫ x, (x (upperTriIdx i j)) • ((Φ x : ℂ) * Gfn x j j -
      (Φ (Function.update x (upperTriIdx i j) 0) : ℂ) *
        Gfn (Function.update x (upperTriIdx i j) 0) j j) ∂P‖ ≤
      10 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
      2 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by
    have hint : Integrable (fun x ↦ (x (upperTriIdx i j)) • ((Φ x : ℂ) * Gfn x j j -
        (Φ (Function.update x (upperTriIdx i j) 0) : ℂ) *
          Gfn (Function.update x (upperTriIdx i j) 0) j j)) P := by
      have hrew : (fun x ↦ (x (upperTriIdx i j)) • ((Φ x : ℂ) * Gfn x j j -
          (Φ (Function.update x (upperTriIdx i j) 0) : ℂ) *
            Gfn (Function.update x (upperTriIdx i j) 0) j j)) =
          fun x ↦ (x (upperTriIdx i j)) • ((Φ x : ℂ) * Gfn x j j) -
            (x (upperTriIdx i j)) • ((Φ (Function.update x (upperTriIdx i j) 0) : ℂ) *
              Gfn (Function.update x (upperTriIdx i j) 0) j j) :=
        funext fun x ↦ smul_sub _ _ _
      rw [hrew]
      exact (hxΦG_int (upperTriIdx i j) j j).sub (hxΦG0_int (upperTriIdx i j) j j)
    have h1 := wigner_weight_good_bad_bound_of_tail hN1 hfam (upperTriIdx i j) (d := 2) (by omega)
      hint hΩ_meas (by positivity : 0 ≤ 10 * C_Φ * Ψ) (by positivity : 0 ≤ 2 * C_det * η⁻¹ ^ 2)
      hδ hΩ_prob
      (fun x hx ↦ by
        have hsk := skew_step_bound_diag_j
          (symmMatrixOfUpper N (Function.update x (upperTriIdx i j) 0))
          (isHermitian_symmMatrixOfUpper N _) (fun s ↦ Φ (Function.update x (upperTriIdx i j) s))
          ((hΦ_cd x (upperTriIdx i j)).of_le (by norm_cast)) hη_pos hz_im hij
        dsimp only at hsk
        have htay := norm_sub_zero_le_of_contDiff_one hsk.1 (x := x (upperTriIdx i j))
          (M := 10 * C_Φ * Ψ) fun s hs ↦ by
            obtain ⟨hΦg, hΦ1g, _⟩ := hΩ_Φ x hx (upperTriIdx i j) s hs
            rw [iteratedDeriv_one] at hΦ1g
            have hGz := hΩ_res x hx (upperTriIdx i j) s hs
            change IsGoodEdgeResolvent (Gfn (Function.update x (upperTriIdx i j) s)) Ψ at hGz
            rw [hG_upd_idx] at hGz
            exact hsk.2.2 s Ψ C_Φ hΨ0.le hC_Φ hΦg hΦ1g hGz
        simp_rw [← hG_upd_idx, Function.update_eq_self] at htay
        rw [norm_smul, Real.norm_eq_abs]
        calc |x (upperTriIdx i j)| * ‖_‖
            ≤ |x (upperTriIdx i j)| * (10 * C_Φ * Ψ * |x (upperTriIdx i j)|) :=
              mul_le_mul_of_nonneg_left htay (abs_nonneg _)
          _ = 10 * C_Φ * Ψ * |x (upperTriIdx i j)| ^ 2 := by ring)
      (fun x ↦ by
        have hsk := skew_step_bound_diag_j
          (symmMatrixOfUpper N (Function.update x (upperTriIdx i j) 0))
          (isHermitian_symmMatrixOfUpper N _) (fun s ↦ Φ (Function.update x (upperTriIdx i j) s))
          ((hΦ_cd x (upperTriIdx i j)).of_le (by norm_cast)) hη_pos hz_im hij
        dsimp only at hsk
        have htay := norm_sub_zero_le_of_contDiff_one hsk.1 (x := x (upperTriIdx i j))
          (M := 2 * C_det * η⁻¹ ^ 2) fun s _ ↦ by
            have h0 := hdet_Φ x (upperTriIdx i j) s 0 (by omega)
            have h1 := hdet_Φ x (upperTriIdx i j) s 1 (by omega)
            rw [iteratedDeriv_zero, pow_zero, mul_one] at h0
            rw [iteratedDeriv_one, pow_one] at h1
            exact hsk.2.1 s C_det hC_det h0 h1
        simp_rw [← hG_upd_idx, Function.update_eq_self] at htay
        rw [norm_smul, Real.norm_eq_abs]
        calc |x (upperTriIdx i j)| * ‖_‖
            ≤ |x (upperTriIdx i j)| * (2 * C_det * η⁻¹ ^ 2 * |x (upperTriIdx i j)|) :=
              mul_le_mul_of_nonneg_left htay (abs_nonneg _)
          _ = 2 * C_det * η⁻¹ ^ 2 * |x (upperTriIdx i j)| ^ 2 := by ring)
    rw [show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one] at h1
    have hμ2_nn : 0 ≤ μ 2 := hμ_nn 2 (by omega)
    have hμ4' : μ (2 * 2) + 1 ≤ M + 1 := by rw [show 2 * 2 = 4 from rfl]; linarith
    have hμ4'_nn : 0 ≤ μ (2 * 2) + 1 := by
      rw [show 2 * 2 = 4 from rfl]; linarith [hμ_nn 4 (by omega)]
    exact h1.trans (add_le_add
      (calc 10 * C_Φ * Ψ * μ 2 * (N : ℝ)⁻¹
          ≤ 10 * C_Φ * Ψ * M * (N : ℝ) ^ (-(1 : ℝ) / 2) := by gcongr
        _ = 10 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) := by ring)
      (calc 2 * C_det * η⁻¹ ^ 2 * (μ (2 * 2) + 1) * (N : ℝ)⁻¹ * Real.sqrt δ
          ≤ 2 * C_det * η⁻¹ ^ 3 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by gcongr
        _ = 2 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by ring))
  have hB45_taylor : ∀ l ∈ S, ∀ x : UpperTri N → ℝ,
      let p := upperTriIdx i l
      (‖(Φ x : ℂ) * Gfn x l j - (Φ (Function.update x p 0) : ℂ) * Gfn (Function.update x p 0) l j -
          (x p) • Dfn l (Function.update x p 0)‖ ≤ 3 * C_det * η⁻¹ ^ 3 * |x p| ^ 2) ∧
      (‖Dfn l (Function.update x p 0) - Dfn l x‖ ≤ 6 * C_det * η⁻¹ ^ 3 * |x p|) ∧
      (x ∈ Ω →
        ‖(Φ x : ℂ) * Gfn x l j -
            (Φ (Function.update x p 0) : ℂ) * Gfn (Function.update x p 0) l j -
            (x p) • Dfn l (Function.update x p 0)‖ ≤ 26 * C_Φ * Ψ * |x p| ^ 2 ∧
        ‖Dfn l (Function.update x p 0) - Dfn l x‖ ≤ 52 * C_Φ * Ψ * |x p|) := by
    intro l hl x
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    have hil : i ≠ l := ((Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1).symm
    set p := upperTriIdx i l
    have hsk := skew_step_bounds_l (symmMatrixOfUpper N (Function.update x p 0))
      (isHermitian_symmMatrixOfUpper N _) (fun s ↦ Φ (Function.update x p s))
      (hΦ_cd x p) hη_pos hz_im hil hlj hij
    dsimp only at hsk
    have hF_eq : (fun s ↦ (Φ (Function.update x p s) : ℂ) *
        Matrix.perturbedResolvent (symmMatrixOfUpper N (Function.update x p 0))
          (Matrix.symmElementary i l) z s l j) =
        fun s ↦ (Φ (Function.update x p s) : ℂ) * Gfn (Function.update x p s) l j :=
      funext fun s ↦ by rw [← hG_upd_idx]
    have hcd2 : ContDiff ℝ 2
        (fun s ↦ (Φ (Function.update x p s) : ℂ) * Gfn (Function.update x p s) l j) :=
      hF_eq ▸ hsk.1
    have hcd1 : ContDiff ℝ 1 (deriv fun s ↦
        (Φ (Function.update x p s) : ℂ) * Gfn (Function.update x p s) l j) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hcd2).2.2
    have hdeq : ∀ s, deriv (deriv fun u ↦ (Φ (Function.update x p u) : ℂ) *
          Gfn (Function.update x p u) l j) s =
        iteratedDeriv 2 (fun u ↦ (Φ (Function.update x p u) : ℂ) *
          Gfn (Function.update x p u) l j) s := fun s ↦ by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
    have hdet_2 : ∀ s, ‖iteratedDeriv 2 (fun u ↦ (Φ (Function.update x p u) : ℂ) *
        Gfn (Function.update x p u) l j) s‖ ≤ 6 * C_det * η⁻¹ ^ 3 := fun s ↦ by
      rw [← hF_eq]
      have h0 := hdet_Φ x p s 0 (by omega)
      have h1 := hdet_Φ x p s 1 (by omega)
      have h2 := hdet_Φ x p s 2 (by omega)
      rw [iteratedDeriv_zero, pow_zero, mul_one] at h0
      rw [pow_one] at h1
      exact hsk.2.2.1 s C_det hC_det h0 h1 h2
    have hdet_tay2 := norm_sub_taylor_two_le_of_contDiff_two hcd2 (x := x p)
      (M := 6 * C_det * η⁻¹ ^ 3) fun s _ ↦ hdet_2 s
    have hdet_tay1 := norm_sub_zero_le_of_contDiff_one hcd1 (x := x p)
      (M := 6 * C_det * η⁻¹ ^ 3) fun s _ ↦ by rw [hdeq s]; exact hdet_2 s
    rw [Function.update_eq_self] at hdet_tay2
    rw [← (hD_props l hl).2.2 x] at hdet_tay2 hdet_tay1
    change ‖Dfn l x - Dfn l (Function.update x p 0)‖ ≤ _ at hdet_tay1
    rw [norm_sub_rev] at hdet_tay1
    refine ⟨hdet_tay2.trans (by ring_nf; exact le_rfl), hdet_tay1, fun hx ↦ ?_⟩
    have hgood_2 : ∀ s ∈ Set.uIcc (0 : ℝ) (x p), ‖iteratedDeriv 2 (fun u ↦
        (Φ (Function.update x p u) : ℂ) * Gfn (Function.update x p u) l j) s‖ ≤
        52 * C_Φ * Ψ := fun s hs ↦ by
      rw [← hF_eq]
      obtain ⟨hΦg, hΦ1g, hΦ2g⟩ := hΩ_Φ x hx p s hs
      have hGz := hΩ_res x hx p s hs
      change IsGoodEdgeResolvent (Gfn (Function.update x p s)) Ψ at hGz
      rw [hG_upd_idx] at hGz
      exact hsk.2.2.2 s Ψ C_Φ hΨ0 hΨhi hC_Φ hΦg hΦ1g hΦ2g hGz
    have hgd_tay2 := norm_sub_taylor_two_le_of_contDiff_two hcd2 (x := x p)
      (M := 52 * C_Φ * Ψ) fun s hs ↦ hgood_2 s hs
    have hgd_tay1 := norm_sub_zero_le_of_contDiff_one hcd1 (x := x p)
      (M := 52 * C_Φ * Ψ) fun s hs ↦ by rw [hdeq s]; exact hgood_2 s hs
    rw [Function.update_eq_self] at hgd_tay2
    rw [← (hD_props l hl).2.2 x] at hgd_tay2 hgd_tay1
    change ‖Dfn l x - Dfn l (Function.update x p 0)‖ ≤ _ at hgd_tay1
    rw [norm_sub_rev] at hgd_tay1
    exact ⟨hgd_tay2.trans (by ring_nf; exact le_rfl), hgd_tay1⟩
  have hB4 : ‖∑ l ∈ S, (∫ x, (x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j -
      (Φ (Function.update x (upperTriIdx i l) 0) : ℂ) *
        Gfn (Function.update x (upperTriIdx i l) 0) l j -
      (x (upperTriIdx i l)) • Dfn l (Function.update x (upperTriIdx i l) 0)) ∂P)‖ ≤
      26 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
      3 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by
    have heach : ∀ l ∈ S, ‖∫ x, (x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j -
        (Φ (Function.update x (upperTriIdx i l) 0) : ℂ) *
          Gfn (Function.update x (upperTriIdx i l) 0) l j -
        (x (upperTriIdx i l)) • Dfn l (Function.update x (upperTriIdx i l) 0)) ∂P‖ ≤
        (N : ℝ)⁻¹ * (26 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
          3 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ) := fun l hl ↦ by
      have hint : Integrable (fun x ↦ (x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j -
          (Φ (Function.update x (upperTriIdx i l) 0) : ℂ) *
            Gfn (Function.update x (upperTriIdx i l) 0) l j -
          (x (upperTriIdx i l)) • Dfn l (Function.update x (upperTriIdx i l) 0))) P := by
        have hrew : (fun x ↦ (x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j -
            (Φ (Function.update x (upperTriIdx i l) 0) : ℂ) *
              Gfn (Function.update x (upperTriIdx i l) 0) l j -
            (x (upperTriIdx i l)) • Dfn l (Function.update x (upperTriIdx i l) 0))) =
            fun x ↦ ((x (upperTriIdx i l)) • ((Φ x : ℂ) * Gfn x l j) -
              (x (upperTriIdx i l)) • ((Φ (Function.update x (upperTriIdx i l) 0) : ℂ) *
                Gfn (Function.update x (upperTriIdx i l) 0) l j)) -
              ((x (upperTriIdx i l)) ^ 2) • Dfn l (Function.update x (upperTriIdx i l) 0) := by
          funext x; simp only [smul_sub, smul_smul, sq]
        rw [hrew]
        exact ((hxΦG_int (upperTriIdx i l) l j).sub (hxΦG0_int (upperTriIdx i l) l j)).sub
          (hx2D0_int l hl)
      have h1 := wigner_weight_good_bad_bound_of_tail hN1 hfam (upperTriIdx i l) (d := 3)
        (by omega) hint hΩ_meas (by positivity : 0 ≤ 26 * C_Φ * Ψ)
        (by positivity : 0 ≤ 3 * C_det * η⁻¹ ^ 3) hδ hΩ_prob
        (fun x hx ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          calc |x (upperTriIdx i l)| * ‖_‖
              ≤ |x (upperTriIdx i l)| * (26 * C_Φ * Ψ * |x (upperTriIdx i l)| ^ 2) :=
                mul_le_mul_of_nonneg_left ((hB45_taylor l hl x).2.2 hx).1 (abs_nonneg _)
            _ = 26 * C_Φ * Ψ * |x (upperTriIdx i l)| ^ 3 := by ring)
        (fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          calc |x (upperTriIdx i l)| * ‖_‖
              ≤ |x (upperTriIdx i l)| * (3 * C_det * η⁻¹ ^ 3 * |x (upperTriIdx i l)| ^ 2) :=
                mul_le_mul_of_nonneg_left (hB45_taylor l hl x).1 (abs_nonneg _)
            _ = 3 * C_det * η⁻¹ ^ 3 * |x (upperTriIdx i l)| ^ 3 := by ring)
      have hrpow_eq : (N : ℝ) ^ (-((3 : ℕ) : ℝ) / 2) = (N : ℝ)⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [show (-((3 : ℕ) : ℝ) / 2) = -(3 : ℝ) / 2 by norm_num, ← Real.rpow_neg_one (N : ℝ),
          ← Real.rpow_add hNpos]
        congr 1; norm_num
      rw [hrpow_eq] at h1
      have hμ3_nn : 0 ≤ μ 3 := hμ_nn 3 (by omega)
      have hμ6' : μ (2 * 3) + 1 ≤ M + 1 := by rw [show 2 * 3 = 6 from rfl]; linarith
      have hμ6'_nn : 0 ≤ μ (2 * 3) + 1 := by
        rw [show 2 * 3 = 6 from rfl]; linarith [hμ_nn 6 (by omega)]
      calc ‖∫ x, _ ∂P‖
          ≤ 26 * C_Φ * Ψ * μ 3 * ((N : ℝ)⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 2)) +
              3 * C_det * η⁻¹ ^ 3 * (μ (2 * 3) + 1) *
                ((N : ℝ)⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 2)) * Real.sqrt δ := h1
        _ ≤ 26 * C_Φ * Ψ * M * ((N : ℝ)⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 2)) +
              3 * C_det * η⁻¹ ^ 3 * (M + 1) *
                ((N : ℝ)⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 2)) * Real.sqrt δ := by gcongr
        _ = (N : ℝ)⁻¹ * (26 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
              3 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ) := by ring
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l ∈ S, ‖_‖
        ≤ ∑ _l ∈ S, ((N : ℝ)⁻¹ * (26 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
            3 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ)) :=
          Finset.sum_le_sum heach
      _ = (S.card : ℝ) * ((N : ℝ)⁻¹ * (26 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
            3 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((N : ℝ)⁻¹ * (26 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
            3 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ)) :=
          mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ = 26 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
            3 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by
          field_simp [hNpos.ne']
  have hB5 : ‖(N : ℂ)⁻¹ * ∑ l ∈ S,
      (∫ x, (Dfn l (Function.update x (upperTriIdx i l) 0) - Dfn l x) ∂P)‖ ≤
      52 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
      6 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by
    have heach : ∀ l ∈ S, ‖∫ x, (Dfn l (Function.update x (upperTriIdx i l) 0) - Dfn l x) ∂P‖ ≤
        52 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
        6 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := fun l hl ↦ by
      have h1 := wigner_weight_good_bad_bound_of_tail hN1 hfam (upperTriIdx i l) (d := 1)
        (by omega) ((hD0_int l hl).sub (hD_int l hl)) hΩ_meas
        (by positivity : 0 ≤ 52 * C_Φ * Ψ) (by positivity : 0 ≤ 6 * C_det * η⁻¹ ^ 3)
        hδ hΩ_prob
        (fun x hx ↦ by rw [pow_one]; exact ((hB45_taylor l hl x).2.2 hx).2)
        (fun x ↦ by rw [pow_one]; exact (hB45_taylor l hl x).2.1)
      rw [show (-((1 : ℕ) : ℝ) / 2) = -(1 : ℝ) / 2 by norm_num] at h1
      have hμ1_nn : 0 ≤ μ 1 := hμ_nn 1 (by omega)
      have hμ2' : μ (2 * 1) + 1 ≤ M + 1 := by rw [mul_one]; linarith
      have hμ2'_nn : 0 ≤ μ (2 * 1) + 1 := by rw [mul_one]; linarith [hμ_nn 2 (by omega)]
      calc ‖∫ x, _ ∂P‖
          ≤ 52 * C_Φ * Ψ * μ 1 * (N : ℝ) ^ (-(1 : ℝ) / 2) +
              6 * C_det * η⁻¹ ^ 3 * (μ (2 * 1) + 1) * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := h1
        _ ≤ 52 * C_Φ * Ψ * M * (N : ℝ) ^ (-(1 : ℝ) / 2) +
              6 * C_det * η⁻¹ ^ 3 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by gcongr
        _ = 52 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
              6 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by ring
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ l ∈ S, (∫ x, (Dfn l (Function.update x (upperTriIdx i l) 0) - Dfn l x) ∂P)‖ ≤
        (S.card : ℝ) * (52 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
          6 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum heach).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
    calc (N : ℝ)⁻¹ * ‖∑ l ∈ S, _‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (52 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
            6 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ)) :=
          mul_le_mul_of_nonneg_left
            (hsum.trans (mul_le_mul_of_nonneg_right hS_card (by positivity))) (by positivity)
      _ = 52 * C_Φ * M * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) +
            6 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by
          field_simp [hNpos.ne']
  have hzm1 : 1 ≤ ‖z + m_sc‖ := je_one_le_norm_add_resTrans_semi hz_pos
  have hmul_norm : ‖∫ x, (Φ x : ℂ) * Gfn x i j ∂P‖ ≤
      ‖(z + m_sc) * ∫ x, (Φ x : ℂ) * Gfn x i j ∂P‖ := by
    rw [norm_mul]
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hzm1 (norm_nonneg _))
  have htri : ‖(z + m_sc) * ∫ x, (Φ x : ℂ) * Gfn x i j ∂P‖ ≤
      (8 * C_Φ * Ψ ^ 2 + (8 + 90 * M) * C_Φ * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2)) +
      4 * C_det * η⁻¹ ^ 2 * δ +
      12 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by
    rw [hdecomp]
    exact ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add hB1 hB2)) hB3)) hB4)) hB5)).trans (by linarith)
  have hgood_tot : 8 * C_Φ * Ψ ^ 2 + (8 + 90 * M) * C_Φ * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤
      100 * C_Φ * M * (Ψ ^ 2 + Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2)) := by
    have h1 : 8 * C_Φ * Ψ ^ 2 ≤ 100 * C_Φ * M * Ψ ^ 2 := by
      calc 8 * C_Φ * Ψ ^ 2 = 8 * (C_Φ * Ψ ^ 2) := by ring
        _ ≤ (100 * M) * (C_Φ * Ψ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 100 * C_Φ * M * Ψ ^ 2 := by ring
    have h2 : (8 + 90 * M) * C_Φ * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤
        100 * C_Φ * M * (Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2)) := by
      calc (8 + 90 * M) * C_Φ * Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2)
          = (8 + 90 * M) * (C_Φ * (Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2))) := by ring
        _ ≤ (100 * M) * (C_Φ * (Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 100 * C_Φ * M * (Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
    linarith
  exact hmul_norm.trans (htri.trans (by linarith))

/-- **One-step resolvent skewness cancellation (imaginary-part estimate)**: bounds
`|E[Φ(x) · Im G(x, z)_{ij}]|` under the same abstract `C^2` observable and local-law hypotheses
as `PaperLib.Probability.norm_integral_mul_resolvent_le`. -/
theorem abs_integral_mul_im_resolvent_le {N : ℕ} (hN1 : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hfam : IsStandardRealWignerFamily N ν c₂ μ)
    {Φ : (UpperTri N → ℝ) → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_cd : ∀ (x : UpperTri N → ℝ) (p : UpperTri N),
      ContDiff ℝ 2 (fun s : ℝ ↦ Φ (Function.update x p s)))
    (hΦ_deriv_cont : ∀ p : UpperTri N, p.1.1 ≠ p.1.2 →
      Continuous (fun x : UpperTri N → ℝ ↦
        deriv (fun s ↦ Φ (Function.update x p s)) (x p)))
    {z : ℂ} {η : ℝ} (hη_pos : 0 < η) (hη_le1 : η ≤ 1) (hz_im : z.im = η)
    {i j : Fin N} (hij : i ≠ j) {Ψ : ℝ} (hΨ0 : 0 < Ψ) (hΨhi : Ψ ≤ 1 / 16)
    {Ω : Set (UpperTri N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    {δ C_det C_Φ M : ℝ} (hδ : 0 ≤ δ) (hΩ_prob : (Measure.pi ν).real Ωᶜ ≤ δ)
    (hC_det : 0 ≤ C_det) (hC_Φ : 0 ≤ C_Φ) (hM_ge1 : 1 ≤ M)
    (hμ1 : μ 1 ≤ M) (hμ2 : μ 2 ≤ M) (hμ3 : μ 3 ≤ M) (hμ4 : μ 4 ≤ M) (hμ6 : μ 6 ≤ M)
    (hdet_Φ : ∀ (x : UpperTri N → ℝ) (p : UpperTri N) (t : ℝ) (m : ℕ), m ≤ 2 →
      |iteratedDeriv m (fun s ↦ Φ (Function.update x p s)) t| ≤ C_det * η⁻¹ ^ m)
    (hΩ_tr : ∀ x ∈ Ω,
      ‖(N : ℂ)⁻¹ * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤ Ψ)
    (hΩ_res : ∀ x ∈ Ω, ∀ p : UpperTri N, ∀ s ∈ Set.uIcc (0 : ℝ) (x p),
      IsGoodEdgeResolvent ((symmMatrixOfUpper N (Function.update x p s) - z • 1)⁻¹) Ψ)
    (hΩ_Φ : ∀ x ∈ Ω, ∀ p : UpperTri N, ∀ s ∈ Set.uIcc (0 : ℝ) (x p),
      |Φ (Function.update x p s)| ≤ C_Φ ∧
      |iteratedDeriv 1 (fun t ↦ Φ (Function.update x p t)) s| ≤ C_Φ * Ψ ∧
      |iteratedDeriv 2 (fun t ↦ Φ (Function.update x p t)) s| ≤ C_Φ * Ψ) :
    |∫ x, Φ x * ((symmMatrixOfUpper N x - z • 1)⁻¹ i j).im ∂Measure.pi ν| ≤
      100 * C_Φ * M * (Ψ ^ 2 + Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2)) +
      4 * C_det * η⁻¹ ^ 2 * δ +
      12 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by
  rcases (isStandardRealWignerFamily_def N ν c₂ μ).mp hfam with ⟨hprob_m, _, _, _, _⟩
  have hz_ne : z.im ≠ 0 := (hz_im ▸ hη_pos).ne'
  have hΦG_cont : Continuous (fun x ↦ (Φ x : ℂ) * (symmMatrixOfUpper N x - z • 1)⁻¹ i j) :=
    (Complex.continuous_ofReal.comp hΦ_cont).mul
      (continuous_inv_sub_smul_one_symmMatrixOfUpper hz_ne i j)
  have hΦ_det : ∀ x, |Φ x| ≤ C_det := fun x ↦ by
    have h0 := hdet_Φ x (upperTriIdx i j) (x (upperTriIdx i j)) 0 (by omega)
    simpa only [iteratedDeriv_zero, Function.update_eq_self, pow_zero, mul_one] using h0
  have hG_det : ∀ x, ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i j‖ ≤ η⁻¹ := fun x ↦ by
    have h := Matrix.norm_iteratedDeriv_perturbedResolvent_apply_le
      (isHermitian_symmMatrixOfUpper N x) (Matrix.isHermitian_symmElementary i j) hz_ne 0 0 i j
    simpa only [iteratedDeriv_zero, Matrix.perturbedResolvent_def, zero_smul, add_zero,
      Nat.factorial_zero, Nat.cast_one, pow_zero, zero_add, pow_one, mul_one, one_mul, hz_im,
      abs_of_pos hη_pos] using h
  have hΦG_int : Integrable (fun x ↦ (Φ x : ℂ) * (symmMatrixOfUpper N x - z • 1)⁻¹ i j)
      (Measure.pi ν) :=
    Integrable.of_bound hΦG_cont.aestronglyMeasurable (C_det * η⁻¹)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hΦ_det x) (hG_det x) (norm_nonneg _) (by positivity))
  have him_eq : ∫ x, Φ x * ((symmMatrixOfUpper N x - z • 1)⁻¹ i j).im ∂Measure.pi ν =
      (∫ x, (Φ x : ℂ) * (symmMatrixOfUpper N x - z • 1)⁻¹ i j ∂Measure.pi ν).im := by
    have hcomm := Complex.imCLM.integral_comp_comm hΦG_int
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.im_ofReal_mul] using hcomm
  rw [him_eq]
  exact (Complex.abs_im_le_norm _).trans
    (norm_integral_mul_resolvent_le hN1 hfam hΦ_cont hΦ_cd hΦ_deriv_cont hη_pos hη_le1 hz_im hij
      hΨ0 hΨhi hΩ_meas hδ hΩ_prob hC_det hC_Φ hM_ge1 hμ1 hμ2 hμ3 hμ4 hμ6 hdet_Φ hΩ_tr hΩ_res
      hΩ_Φ)

/-- **Pure `O(Ψ²)` skewness cancellation estimate**: when `N⁻¹/² ≤ Ψ` (standard local-law regime),
the `Ψ · N⁻¹/²` remainder in `PaperLib.Probability.abs_integral_mul_im_resolvent_le` is absorbed
into `200 * C_Φ * M * Ψ²`. -/
theorem abs_integral_mul_im_resolvent_le_of_inv_sqrt_le {N : ℕ} (hN1 : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hfam : IsStandardRealWignerFamily N ν c₂ μ)
    {Φ : (UpperTri N → ℝ) → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_cd : ∀ (x : UpperTri N → ℝ) (p : UpperTri N),
      ContDiff ℝ 2 (fun s : ℝ ↦ Φ (Function.update x p s)))
    (hΦ_deriv_cont : ∀ p : UpperTri N, p.1.1 ≠ p.1.2 →
      Continuous (fun x : UpperTri N → ℝ ↦
        deriv (fun s ↦ Φ (Function.update x p s)) (x p)))
    {z : ℂ} {η : ℝ} (hη_pos : 0 < η) (hη_le1 : η ≤ 1) (hz_im : z.im = η)
    {i j : Fin N} (hij : i ≠ j) {Ψ : ℝ} (hΨ0 : 0 < Ψ) (hΨhi : Ψ ≤ 1 / 16)
    (hΨ_lo : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ Ψ)
    {Ω : Set (UpperTri N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    {δ C_det C_Φ M : ℝ} (hδ : 0 ≤ δ) (hΩ_prob : (Measure.pi ν).real Ωᶜ ≤ δ)
    (hC_det : 0 ≤ C_det) (hC_Φ : 0 ≤ C_Φ) (hM_ge1 : 1 ≤ M)
    (hμ1 : μ 1 ≤ M) (hμ2 : μ 2 ≤ M) (hμ3 : μ 3 ≤ M) (hμ4 : μ 4 ≤ M) (hμ6 : μ 6 ≤ M)
    (hdet_Φ : ∀ (x : UpperTri N → ℝ) (p : UpperTri N) (t : ℝ) (m : ℕ), m ≤ 2 →
      |iteratedDeriv m (fun s ↦ Φ (Function.update x p s)) t| ≤ C_det * η⁻¹ ^ m)
    (hΩ_tr : ∀ x ∈ Ω,
      ‖(N : ℂ)⁻¹ * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤ Ψ)
    (hΩ_res : ∀ x ∈ Ω, ∀ p : UpperTri N, ∀ s ∈ Set.uIcc (0 : ℝ) (x p),
      IsGoodEdgeResolvent ((symmMatrixOfUpper N (Function.update x p s) - z • 1)⁻¹) Ψ)
    (hΩ_Φ : ∀ x ∈ Ω, ∀ p : UpperTri N, ∀ s ∈ Set.uIcc (0 : ℝ) (x p),
      |Φ (Function.update x p s)| ≤ C_Φ ∧
      |iteratedDeriv 1 (fun t ↦ Φ (Function.update x p t)) s| ≤ C_Φ * Ψ ∧
      |iteratedDeriv 2 (fun t ↦ Φ (Function.update x p t)) s| ≤ C_Φ * Ψ) :
    |∫ x, Φ x * ((symmMatrixOfUpper N x - z • 1)⁻¹ i j).im ∂Measure.pi ν| ≤
      200 * C_Φ * M * Ψ ^ 2 +
      4 * C_det * η⁻¹ ^ 2 * δ +
      12 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt δ := by
  have hbase := abs_integral_mul_im_resolvent_le hN1 hfam hΦ_cont hΦ_cd hΦ_deriv_cont hη_pos hη_le1
    hz_im hij hΨ0 hΨhi hΩ_meas hδ hΩ_prob hC_det hC_Φ hM_ge1 hμ1 hμ2 hμ3 hμ4 hμ6 hdet_Φ hΩ_tr
    hΩ_res hΩ_Φ
  have hsq : Ψ ^ 2 + Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * Ψ ^ 2 := by nlinarith
  have hle : 100 * C_Φ * M * (Ψ ^ 2 + Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2)) ≤ 200 * C_Φ * M * Ψ ^ 2 := by
    calc 100 * C_Φ * M * (Ψ ^ 2 + Ψ * (N : ℝ) ^ (-(1 : ℝ) / 2))
        ≤ 100 * C_Φ * M * (2 * Ψ ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 200 * C_Φ * M * Ψ ^ 2 := by ring
  exact hbase.trans (by linarith)

end SkewnessCancellation

end PaperLib.Probability
