module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiAlphaVar

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Second-Derivative Bounds, Variance Stability, and Weak-* Continuity of Pullbacks

Establishes:
1. Second spatial derivative bounds for `tiltStep` and `parisiTiltPullback` independent of `B₀`.
2. Variance derivative and uniform Lipschitz stability `abs_tiltStep_var_sub_le` of `tiltStep`
   in `v ≥ 0`.
3. Uniform `O(|t₁ - t₂|)` and weak-* stability of `deriv (parisiDyadicBackward ...)`,
   `parisiPullbackGradSq`, and `parisiDyadicDt`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ParisiTiltVar

private lemma le_mul_one_add_pow_zero {a C z : ℝ} (hC : 0 ≤ C) (ha : |a| ≤ C) :
    |a| ≤ C * (1 + |z| ^ 0) := by
  rw [pow_zero]; linarith

private lemma integrable_exp_alpha_step_mul_bdd (α v : ℝ) {f φ : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ)
    (hφm : AEStronglyMeasurable φ (gaussianReal 0 1))
    {C : ℝ} (hC : 0 ≤ C) (hφb : ∀ z, |φ z| ≤ C) :
    Integrable (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * φ z)
      (gaussianReal 0 1) :=
  integrable_exp_alpha_step_mul_pow hf x hφm (C := C) (k := 0) fun z ↦
    le_mul_one_add_pow_zero hC (hφb z)

private lemma parisiTiltExpect_one (α v : ℝ) {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) :
    parisiTiltExpect α v f x (fun _ ↦ 1) = 1 := by
  rw [parisiTiltExpect_def]
  simp only [mul_one, ← parisiTiltZ_def]
  exact inv_mul_cancel₀ (parisiTiltZ_pos hf x).ne'

private lemma parisiTiltExpect_add_bdd (α v : ℝ) {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) {φ ψ : ℝ → ℝ}
    (hφm : AEStronglyMeasurable φ (gaussianReal 0 1))
    (hψm : AEStronglyMeasurable ψ (gaussianReal 0 1))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hφb : ∀ z, |φ z| ≤ C₁) (hψb : ∀ z, |ψ z| ≤ C₂) :
    parisiTiltExpect α v f x (fun z ↦ φ z + ψ z) =
      parisiTiltExpect α v f x φ + parisiTiltExpect α v f x ψ := by
  rw [parisiTiltExpect_def, parisiTiltExpect_def, parisiTiltExpect_def]
  have h1 := integrable_exp_alpha_step_mul_bdd α v hf x hφm hC₁ hφb
  have h2 := integrable_exp_alpha_step_mul_bdd α v hf x hψm hC₂ hψb
  have heq : (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * (φ z + ψ z)) =
      fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * φ z +
        Real.exp (α * f (x + z * Real.sqrt v)) * ψ z := funext fun z ↦ by ring
  rw [heq, integral_add h1 h2, mul_add]

private lemma parisiTiltExpect_sub_bdd (α v : ℝ) {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) {φ ψ : ℝ → ℝ}
    (hφm : AEStronglyMeasurable φ (gaussianReal 0 1))
    (hψm : AEStronglyMeasurable ψ (gaussianReal 0 1))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hφb : ∀ z, |φ z| ≤ C₁) (hψb : ∀ z, |ψ z| ≤ C₂) :
    parisiTiltExpect α v f x (fun z ↦ φ z - ψ z) =
      parisiTiltExpect α v f x φ - parisiTiltExpect α v f x ψ := by
  rw [parisiTiltExpect_def, parisiTiltExpect_def, parisiTiltExpect_def]
  have h1 := integrable_exp_alpha_step_mul_bdd α v hf x hφm hC₁ hφb
  have h2 := integrable_exp_alpha_step_mul_bdd α v hf x hψm hC₂ hψb
  have heq : (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * (φ z - ψ z)) =
      fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * φ z -
        Real.exp (α * f (x + z * Real.sqrt v)) * ψ z := funext fun z ↦ by ring
  rw [heq, integral_sub h1 h2, mul_sub]

private lemma parisiTiltExpect_const_mul (α v c : ℝ) (f : ℝ → ℝ) (x : ℝ)
    (φ : ℝ → ℝ) :
    parisiTiltExpect α v f x (fun z ↦ c * φ z) =
      c * parisiTiltExpect α v f x φ := by
  rw [parisiTiltExpect_def, parisiTiltExpect_def]
  have heq : (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * (c * φ z)) =
      fun z ↦ c * (Real.exp (α * f (x + z * Real.sqrt v)) * φ z) :=
    funext fun z ↦ by ring
  rw [heq, integral_const_mul]; ring

private lemma parisiTiltExpect_mul_sub_sq (α v : ℝ) {f φ g : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x c : ℝ)
    (hφm : AEStronglyMeasurable φ (gaussianReal 0 1))
    (hgm : AEStronglyMeasurable g (gaussianReal 0 1))
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hφb : ∀ z, |φ z| ≤ B₀) (hgb : ∀ z, |g z| ≤ B₁) :
    parisiTiltExpect α v f x (fun z ↦ φ z * (g z - c) ^ 2) =
      parisiTiltExpect α v f x (fun z ↦ φ z * g z ^ 2) -
        2 * c * parisiTiltExpect α v f x (fun z ↦ φ z * g z) +
        c ^ 2 * parisiTiltExpect α v f x φ := by
  let f1 : ℝ → ℝ := fun z ↦ φ z * g z ^ 2
  let f2 : ℝ → ℝ := fun z ↦ 2 * c * (φ z * g z)
  let f3 : ℝ → ℝ := fun z ↦ c ^ 2 * φ z
  have hpow : (fun z ↦ φ z * (g z - c) ^ 2) = fun z ↦ (f1 z - f2 z) + f3 z :=
    funext fun z ↦ by dsimp only [f1, f2, f3]; ring
  rw [hpow]
  have hm1 : AEStronglyMeasurable f1 (gaussianReal 0 1) := hφm.mul (hgm.pow 2)
  have hm2 : AEStronglyMeasurable f2 (gaussianReal 0 1) :=
    aestronglyMeasurable_const.mul (hφm.mul hgm)
  have hm3 : AEStronglyMeasurable f3 (gaussianReal 0 1) := aestronglyMeasurable_const.mul hφm
  have hb1 : ∀ z, |f1 z| ≤ B₀ * B₁ ^ 2 := fun z ↦ by
    dsimp only [f1]; rw [abs_mul, abs_pow]
    exact mul_le_mul (hφb z) (pow_le_pow_left₀ (abs_nonneg _) (hgb z) 2) (by positivity) hB₀
  have hb2 : ∀ z, |f2 z| ≤ 2 * |c| * (B₀ * B₁) := fun z ↦ by
    dsimp only [f2]; rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hφb z) (hgb z) (abs_nonneg _) hB₀) (by positivity)
  have hb3 : ∀ z, |f3 z| ≤ c ^ 2 * B₀ := fun z ↦ by
    dsimp only [f3]; rw [abs_mul, abs_sq]
    exact mul_le_mul_of_nonneg_left (hφb z) (sq_nonneg c)
  have hA := parisiTiltExpect_add_bdd α v hf x (hm1.sub hm2) hm3
    (by positivity) (by positivity)
    (fun z ↦ (abs_sub _ _).trans (add_le_add (hb1 z) (hb2 z))) hb3
  rw [show (f1 - f2 : ℝ → ℝ) = fun z ↦ f1 z - f2 z from rfl] at hA
  have hB := parisiTiltExpect_sub_bdd α v hf x hm1 hm2 (by positivity) (by positivity) hb1 hb2
  rw [hA, hB, parisiTiltExpect_const_mul, parisiTiltExpect_const_mul]

private lemma hasParisiBounds_deriv2_props {M : ℝ} {f : ℝ → ℝ} (hf : HasParisiBounds M f) :
    ContDiff ℝ 2 (deriv f) ∧ Continuous (deriv f) ∧ Differentiable ℝ (deriv f) ∧
      ContDiff ℝ 1 (deriv (deriv f)) ∧ Continuous (deriv (deriv f)) ∧
      ∀ y, |deriv (deriv f) y| ≤ 1 := by
  have hf2_cd : ContDiff ℝ 2 (deriv f) := ((contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff).2.2
  have hf3_cd : ContDiff ℝ 1 (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf2_cd).2.2
  refine ⟨hf2_cd, hf2_cd.continuous, hf2_cd.differentiable (by decide), hf3_cd,
    hf3_cd.continuous, fun y ↦ ?_⟩
  rw [abs_of_nonneg (hf.deriv2_nonneg y)]
  linarith [hf.deriv2_le_one_sub_sq y, sq_nonneg (deriv f y)]

lemma hasDerivAt_deriv_tiltStep_x {α v M : ℝ} {f φ : ℝ → ℝ}
    (hf : HasParisiBounds M f)
    (hφ_diff : Differentiable ℝ φ) (hφ1_diff : Differentiable ℝ (deriv φ))
    (hφ2_cont : Continuous (deriv (deriv φ)))
    {B₀ B₁ B₂ : ℝ} (hφ_bd : ∀ y, |φ y| ≤ B₀)
    (hφ1_bd : ∀ y, |deriv φ y| ≤ B₁)
    (hφ2_bd : ∀ y, |deriv (deriv φ) y| ≤ B₂) (x₀ : ℝ) :
    HasDerivAt (deriv (tiltStep α v f φ))
      (tiltStep α v f (deriv (deriv φ)) x₀ +
        2 * α * parisiTiltCov α v f x₀
          (fun z ↦ deriv φ (x₀ + z * Real.sqrt v))
          (fun z ↦ deriv f (x₀ + z * Real.sqrt v)) +
        α * parisiTiltCov α v f x₀
          (fun z ↦ φ (x₀ + z * Real.sqrt v))
          (fun z ↦ deriv (deriv f) (x₀ + z * Real.sqrt v)) +
        α ^ 2 * parisiTiltCov α v f x₀
          (fun z ↦ φ (x₀ + z * Real.sqrt v))
          (fun z ↦ (deriv f (x₀ + z * Real.sqrt v) -
            tiltStep α v f (deriv f) x₀) ^ 2)) x₀ := by
  have hf_lip := hf.lipschitz_one
  have hf_diff : Differentiable ℝ f := hf.contDiff.differentiable (by decide)
  obtain ⟨hf2_cd, hf1_cont, hf1_diff, hf3_cd, hf2_cont, hf2_bd⟩ := hasParisiBounds_deriv2_props hf
  have heq : deriv (tiltStep α v f φ) = fun x ↦
      tiltStep α v f (deriv φ) x +
        α * (tiltStep α v f (fun y ↦ φ y * deriv f y) x -
          tiltStep α v f φ x * tiltStep α v f (deriv f) x) := by
    ext x
    rw [(hasDerivAt_tiltStep_x hf_lip hf_diff hf1_cont hf.abs_deriv_le_one
      hφ_diff hφ1_diff.continuous hφ_bd hφ1_bd x).deriv, parisiTiltCov_def,
      tiltStep_def, tiltStep_def, tiltStep_def]
    congr 2
  rw [heq]
  have hd_φ1 := hasDerivAt_tiltStep_x (α := α) (v := v) hf_lip hf_diff
    hf1_cont hf.abs_deriv_le_one hφ1_diff hφ2_cont hφ1_bd hφ2_bd x₀
  have hprod_diff : Differentiable ℝ (fun y ↦ φ y * deriv f y) := hφ_diff.mul hf1_diff
  have hprod_deriv : deriv (fun y ↦ φ y * deriv f y) =
      fun y ↦ deriv φ y * deriv f y + φ y * deriv (deriv f) y :=
    funext fun y ↦ ((hφ_diff y).hasDerivAt.mul (hf1_diff y).hasDerivAt).deriv
  have hprod_cont : Continuous (deriv (fun y ↦ φ y * deriv f y)) := by
    rw [hprod_deriv]
    exact (hφ1_diff.continuous.mul hf1_cont).add (hφ_diff.continuous.mul hf2_cont)
  have hprod_bd : ∀ y, |φ y * deriv f y| ≤ |B₀| := fun y ↦ by
    rw [abs_mul]; exact (mul_le_mul ((hφ_bd y).trans (le_abs_self B₀))
      (hf.abs_deriv_le_one y) (abs_nonneg _) (abs_nonneg B₀)).trans_eq (mul_one _)
  have hprod1_bd : ∀ y, |deriv (fun y ↦ φ y * deriv f y) y| ≤ |B₁| + |B₀| := fun y ↦ by
    rw [hprod_deriv]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    have h1 := (mul_le_mul ((hφ1_bd y).trans (le_abs_self B₁)) (hf.abs_deriv_le_one y)
      (abs_nonneg _) (abs_nonneg B₁)).trans_eq (mul_one _)
    have h2 := (mul_le_mul ((hφ_bd y).trans (le_abs_self B₀)) (hf2_bd y)
      (abs_nonneg _) (abs_nonneg B₀)).trans_eq (mul_one _)
    linarith
  have hd_prod := hasDerivAt_tiltStep_x (α := α) (v := v) hf_lip hf_diff
    hf1_cont hf.abs_deriv_le_one hprod_diff hprod_cont hprod_bd hprod1_bd x₀
  have hd_φ := hasDerivAt_tiltStep_x (α := α) (v := v) hf_lip hf_diff hf1_cont
    hf.abs_deriv_le_one hφ_diff hφ1_diff.continuous hφ_bd hφ1_bd x₀
  have hd_f' := hasDerivAt_tiltStep_x (α := α) (v := v) hf_lip hf_diff
    hf1_cont hf.abs_deriv_le_one hf1_diff hf2_cont hf.abs_deriv_le_one hf2_bd x₀
  refine (hd_φ1.add ((hd_prod.sub (hd_φ.mul hd_f')).const_mul α)).congr_deriv ?_
  let γ : Measure ℝ := gaussianReal 0 1
  have hconn : Continuous (fun z ↦ x₀ + z * Real.sqrt v) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hmφ : AEStronglyMeasurable (fun z ↦ φ (x₀ + z * Real.sqrt v)) γ :=
    (hφ_diff.continuous.comp hconn).aestronglyMeasurable
  have hmφ1 : AEStronglyMeasurable (fun z ↦ deriv φ (x₀ + z * Real.sqrt v)) γ :=
    (hφ1_diff.continuous.comp hconn).aestronglyMeasurable
  have hmf1 : AEStronglyMeasurable (fun z ↦ deriv f (x₀ + z * Real.sqrt v)) γ :=
    (hf1_cont.comp hconn).aestronglyMeasurable
  have hmf2 : AEStronglyMeasurable (fun z ↦ deriv (deriv f) (x₀ + z * Real.sqrt v)) γ :=
    (hf2_cont.comp hconn).aestronglyMeasurable
  have hm1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) γ :=
    continuous_const.aestronglyMeasurable
  let E := parisiTiltExpect α v f x₀
  let mf1 : ℝ := E (fun z ↦ deriv f (x₀ + z * Real.sqrt v))
  have hprod_eq : tiltStep α v f (deriv (fun y ↦ φ y * deriv f y)) x₀ =
      E (fun z ↦ deriv φ (x₀ + z * Real.sqrt v) * deriv f (x₀ + z * Real.sqrt v)) +
        E (fun z ↦ φ (x₀ + z * Real.sqrt v) * deriv (deriv f) (x₀ + z * Real.sqrt v)) := by
    rw [tiltStep_def, show (fun z ↦ deriv (fun y ↦ φ y * deriv f y) (x₀ + z * Real.sqrt v)) =
      fun z ↦ deriv φ (x₀ + z * Real.sqrt v) * deriv f (x₀ + z * Real.sqrt v) +
        φ (x₀ + z * Real.sqrt v) * deriv (deriv f) (x₀ + z * Real.sqrt v) from
      funext fun z ↦ congrFun hprod_deriv _]
    exact parisiTiltExpect_add_bdd α v hf_lip x₀ (hmφ1.mul hmf1) (hmφ.mul hmf2)
      (abs_nonneg B₁) (abs_nonneg B₀)
      (fun z ↦ by rw [abs_mul]; exact (mul_le_mul ((hφ1_bd _).trans (le_abs_self B₁))
        (hf.abs_deriv_le_one _) (abs_nonneg _) (abs_nonneg B₁)).trans_eq (mul_one _))
      (fun z ↦ by rw [abs_mul]; exact (mul_le_mul ((hφ_bd _).trans (le_abs_self B₀))
        (hf2_bd _) (abs_nonneg _) (abs_nonneg B₀)).trans_eq (mul_one _))
  have hsq_exp := parisiTiltExpect_mul_sub_sq α v hf_lip x₀ mf1 hmφ hmf1
    (abs_nonneg B₀) zero_le_one (fun z ↦ (hφ_bd _).trans (le_abs_self B₀))
    (fun z ↦ hf.abs_deriv_le_one _)
  have hsq2_exp := parisiTiltExpect_mul_sub_sq α v hf_lip x₀ mf1 hm1 hmf1
    zero_le_one zero_le_one (fun _ ↦ by rw [abs_one]) (fun z ↦ hf.abs_deriv_le_one _)
  simp only [one_mul, parisiTiltExpect_one α v hf_lip x₀, mul_one] at hsq2_exp
  rw [hprod_eq]
  simp only [parisiTiltCov_def, tiltStep_def]
  dsimp only [E, mf1]
  rw [hsq_exp, hsq2_exp]
  simp only [sq, mul_assoc]
  ring

lemma continuous_deriv2_tiltStep {α v M : ℝ} {f φ : ℝ → ℝ}
    (hf : HasParisiBounds M f)
    (hφ_diff : Differentiable ℝ φ) (hφ1_diff : Differentiable ℝ (deriv φ))
    (hφ2_cont : Continuous (deriv (deriv φ)))
    {B₀ B₁ B₂ : ℝ} (hφ_bd : ∀ y, |φ y| ≤ B₀)
    (hφ1_bd : ∀ y, |deriv φ y| ≤ B₁)
    (hφ2_bd : ∀ y, |deriv (deriv φ) y| ≤ B₂) :
    Continuous (deriv (deriv (tiltStep α v f φ))) := by
  have hf_lip := hf.lipschitz_one
  obtain ⟨hf2_cd, hf1_cont, -, hf3_cd, hf2_cont, hf2_bd⟩ := hasParisiBounds_deriv2_props hf
  have heq : deriv (deriv (tiltStep α v f φ)) = fun x ↦
      tiltStep α v f (deriv (deriv φ)) x +
        2 * α * (tiltStep α v f (fun y ↦ deriv φ y * deriv f y) x -
          tiltStep α v f (deriv φ) x * tiltStep α v f (deriv f) x) +
        α * (tiltStep α v f (fun y ↦ φ y * deriv (deriv f) y) x -
          tiltStep α v f φ x * tiltStep α v f (deriv (deriv f)) x) +
        α ^ 2 * (tiltStep α v f (fun y ↦ φ y * deriv f y ^ 2) x -
          2 * tiltStep α v f (deriv f) x *
            tiltStep α v f (fun y ↦ φ y * deriv f y) x +
          tiltStep α v f (deriv f) x ^ 2 * tiltStep α v f φ x -
          tiltStep α v f φ x * (tiltStep α v f (fun y ↦ deriv f y ^ 2) x -
            tiltStep α v f (deriv f) x ^ 2)) := by
    ext x
    rw [(hasDerivAt_deriv_tiltStep_x hf hφ_diff hφ1_diff hφ2_cont
      hφ_bd hφ1_bd hφ2_bd x).deriv]
    simp only [parisiTiltCov_def, tiltStep_def]
    let γ : Measure ℝ := gaussianReal 0 1
    let mf1 := parisiTiltExpect α v f x (fun z ↦ deriv f (x + z * Real.sqrt v))
    have hconn : Continuous (fun z ↦ x + z * Real.sqrt v) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hmφ : AEStronglyMeasurable (fun z ↦ φ (x + z * Real.sqrt v)) γ :=
      (hφ_diff.continuous.comp hconn).aestronglyMeasurable
    have hmf1 : AEStronglyMeasurable (fun z ↦ deriv f (x + z * Real.sqrt v)) γ :=
      (hf1_cont.comp hconn).aestronglyMeasurable
    have hm1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) γ :=
      continuous_const.aestronglyMeasurable
    have h1 := parisiTiltExpect_mul_sub_sq α v hf_lip x mf1 hmφ hmf1
      (abs_nonneg B₀) zero_le_one (fun z ↦ (hφ_bd _).trans (le_abs_self B₀))
      (fun z ↦ hf.abs_deriv_le_one _)
    have h2 := parisiTiltExpect_mul_sub_sq α v hf_lip x mf1 hm1 hmf1
      zero_le_one zero_le_one (fun _ ↦ by rw [abs_one]) (fun z ↦ hf.abs_deriv_le_one _)
    simp only [one_mul, parisiTiltExpect_one α v hf_lip x, mul_one] at h2
    rw [h1, h2]; ring
  rw [heq]
  have hcφ := continuous_tiltStep (α := α) (v := v) hf_lip hφ_diff.continuous hφ_bd
  have hcφ1 := continuous_tiltStep (α := α) (v := v) hf_lip hφ1_diff.continuous hφ1_bd
  have hcφ2 := continuous_tiltStep (α := α) (v := v) hf_lip hφ2_cont hφ2_bd
  have hcf1 := continuous_tiltStep (α := α) (v := v) hf_lip hf1_cont (B := 1) hf.abs_deriv_le_one
  have hcf2 := continuous_tiltStep (α := α) (v := v) hf_lip hf2_cont (B := 1) hf2_bd
  have hc_φ1f1 : Continuous (tiltStep α v f (fun y ↦ deriv φ y * deriv f y)) :=
    continuous_tiltStep hf_lip (hφ1_diff.continuous.mul hf1_cont) (B := |B₁|) fun y ↦ by
      rw [abs_mul]; exact (mul_le_mul ((hφ1_bd y).trans (le_abs_self B₁))
        (hf.abs_deriv_le_one y) (abs_nonneg _) (abs_nonneg B₁)).trans_eq (mul_one _)
  have hc_φf2 : Continuous (tiltStep α v f (fun y ↦ φ y * deriv (deriv f) y)) :=
    continuous_tiltStep hf_lip (hφ_diff.continuous.mul hf2_cont) (B := |B₀|) fun y ↦ by
      rw [abs_mul]; exact (mul_le_mul ((hφ_bd y).trans (le_abs_self B₀))
        (hf2_bd y) (abs_nonneg _) (abs_nonneg B₀)).trans_eq (mul_one _)
  have hc_f1sq : Continuous (tiltStep α v f (fun y ↦ deriv f y ^ 2)) :=
    continuous_tiltStep hf_lip (by simp_rw [sq]; exact hf1_cont.mul hf1_cont) (B := 1) fun y ↦ by
      rw [abs_sq, sq_le_one_iff_abs_le_one]; exact hf.abs_deriv_le_one y
  have hc_φf1 : Continuous (tiltStep α v f (fun y ↦ φ y * deriv f y)) :=
    continuous_tiltStep hf_lip (hφ_diff.continuous.mul hf1_cont) (B := |B₀|) fun y ↦ by
      rw [abs_mul]; exact (mul_le_mul ((hφ_bd y).trans (le_abs_self B₀))
        (hf.abs_deriv_le_one y) (abs_nonneg _) (abs_nonneg B₀)).trans_eq (mul_one _)
  have hc_φf1sq : Continuous (tiltStep α v f (fun y ↦ φ y * deriv f y ^ 2)) :=
    continuous_tiltStep hf_lip
      (hφ_diff.continuous.mul (by simp_rw [sq]; exact hf1_cont.mul hf1_cont))
      (B := |B₀|) fun y ↦ by
        rw [abs_mul, abs_sq]
        have hsq : deriv f y ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one]; exact hf.abs_deriv_le_one y
        exact (mul_le_mul ((hφ_bd y).trans (le_abs_self B₀)) hsq
          (sq_nonneg _) (abs_nonneg B₀)).trans_eq (mul_one _)
  refine (((hcφ2.add (continuous_const.mul (hc_φ1f1.sub (hcφ1.mul hcf1)))).add
    (continuous_const.mul (hc_φf2.sub (hcφ.mul hcf2)))).add
    (continuous_const.mul ?_))
  exact (((hc_φf1sq.sub ((continuous_const.mul hcf1).mul hc_φf1)).add
    ((hcf1.pow 2).mul hcφ)).sub (hcφ.mul (hc_f1sq.sub (hcf1.pow 2))))

lemma abs_deriv2_tiltStep_le {α v V M : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hv0 : 0 ≤ v) (hvV : v ≤ V) (hM : 0 ≤ M) {f φ : ℝ → ℝ}
    (hf : HasParisiBounds M f)
    (hφ_diff : Differentiable ℝ φ) (hφ1_diff : Differentiable ℝ (deriv φ))
    (hφ2_cont : Continuous (deriv (deriv φ)))
    {B₀ B₁ B₂ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hφ_bd : ∀ y, |φ y| ≤ B₀) (hφ1_bd : ∀ y, |deriv φ y| ≤ B₁)
    (hφ2_bd : ∀ y, |deriv (deriv φ) y| ≤ B₂) (x : ℝ) :
    |deriv (deriv (tiltStep α v f φ)) x| ≤
      (1 + 2 * parisiCovBound V * v) * B₂ +
        parisiCovBound V * (M + 4) * v * B₁ := by
  have hf_lip := hf.lipschitz_one
  obtain ⟨hf2_cd, hf1_cont, -, hf3_cd, hf2_cont, hf2_bd⟩ := hasParisiBounds_deriv2_props hf
  rw [(hasDerivAt_deriv_tiltStep_x hf hφ_diff hφ1_diff hφ2_cont
    hφ_bd hφ1_bd hφ2_bd x).deriv]
  have h1 : |tiltStep α v f (deriv (deriv φ)) x| ≤ B₂ :=
    abs_tiltStep_le hf_lip hφ2_cont hB₂ hφ2_bd x
  have hconn : Continuous (fun z ↦ x + z * Real.sqrt v) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hlip_of : ∀ {g : ℝ → ℝ} {L : ℝ}, Differentiable ℝ g →
      (∀ y, |deriv g y| ≤ L) → ∀ z₁ z₂,
      |g (x + z₁ * Real.sqrt v) - g (x + z₂ * Real.sqrt v)| ≤
        L * Real.sqrt v * |z₁ - z₂| := fun {g L} hg hgbd z₁ z₂ ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := deriv g) (C := L)
      (fun y _ ↦ (hg y).hasDerivAt.hasDerivWithinAt)
      (fun y _ ↦ by simpa [Real.norm_eq_abs] using hgbd y) convex_univ
      (mem_univ (x + z₂ * Real.sqrt v)) (mem_univ (x + z₁ * Real.sqrt v))
    simp only [Real.norm_eq_abs] at hmv
    calc |g (x + z₁ * Real.sqrt v) - g (x + z₂ * Real.sqrt v)|
        ≤ L * |(x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v)| := hmv
      _ = L * Real.sqrt v * |z₁ - z₂| := by
          rw [show (x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v) =
            (z₁ - z₂) * Real.sqrt v by ring, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg v)]
          ring
  have hφ_lipz := hlip_of hφ_diff hφ1_bd
  have hφ1_lipz := hlip_of hφ1_diff hφ2_bd
  have hf1_lipz : ∀ z₁ z₂,
      |deriv f (x + z₁ * Real.sqrt v) - deriv f (x + z₂ * Real.sqrt v)| ≤
        1 * Real.sqrt v * |z₁ - z₂| := fun z₁ z₂ ↦ by
    calc |deriv f (x + z₁ * Real.sqrt v) - deriv f (x + z₂ * Real.sqrt v)|
        ≤ |(x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v)| :=
          hf.deriv_lipschitz_one _ _
      _ = 1 * Real.sqrt v * |z₁ - z₂| := by
          rw [show (x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v) =
            (z₁ - z₂) * Real.sqrt v by ring, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg v)]
          ring
  have hf2_lipz : ∀ z₁ z₂,
      |deriv (deriv f) (x + z₁ * Real.sqrt v) -
          deriv (deriv f) (x + z₂ * Real.sqrt v)| ≤
        M * Real.sqrt v * |z₁ - z₂| := fun z₁ z₂ ↦ by
    calc |deriv (deriv f) (x + z₁ * Real.sqrt v) -
            deriv (deriv f) (x + z₂ * Real.sqrt v)|
        ≤ M * |(x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v)| :=
          hf.deriv2_lipschitz hM _ _
      _ = M * Real.sqrt v * |z₁ - z₂| := by
          rw [show (x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v) =
            (z₁ - z₂) * Real.sqrt v by ring, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg v)]
          ring
  let mf1 := tiltStep α v f (deriv f) x
  have hmf1_bd : |mf1| ≤ 1 :=
    abs_tiltStep_le hf_lip hf1_cont zero_le_one hf.abs_deriv_le_one x
  have hsq_lipz : ∀ z₁ z₂,
      |(deriv f (x + z₁ * Real.sqrt v) - mf1) ^ 2 -
        (deriv f (x + z₂ * Real.sqrt v) - mf1) ^ 2| ≤
        4 * Real.sqrt v * |z₁ - z₂| := by
    intro z₁ z₂
    rw [show (deriv f (x + z₁ * Real.sqrt v) - mf1) ^ 2 -
        (deriv f (x + z₂ * Real.sqrt v) - mf1) ^ 2 =
      ((deriv f (x + z₁ * Real.sqrt v) - mf1) +
        (deriv f (x + z₂ * Real.sqrt v) - mf1)) *
        (deriv f (x + z₁ * Real.sqrt v) - deriv f (x + z₂ * Real.sqrt v))
      by ring, abs_mul]
    have hsum : |(deriv f (x + z₁ * Real.sqrt v) - mf1) +
        (deriv f (x + z₂ * Real.sqrt v) - mf1)| ≤ 4 := by
      refine (abs_add_le _ _).trans ?_
      have ha : |deriv f (x + z₁ * Real.sqrt v) - mf1| ≤ 2 := by
        have h1' := hf.abs_deriv_le_one (x + z₁ * Real.sqrt v)
        linarith [abs_sub (deriv f (x + z₁ * Real.sqrt v)) mf1]
      have hb : |deriv f (x + z₂ * Real.sqrt v) - mf1| ≤ 2 := by
        have h1' := hf.abs_deriv_le_one (x + z₂ * Real.sqrt v)
        linarith [abs_sub (deriv f (x + z₂ * Real.sqrt v)) mf1]
      linarith
    calc |(deriv f (x + z₁ * Real.sqrt v) - mf1) +
            (deriv f (x + z₂ * Real.sqrt v) - mf1)| *
          |deriv f (x + z₁ * Real.sqrt v) - deriv f (x + z₂ * Real.sqrt v)|
        ≤ 4 * (1 * Real.sqrt v * |z₁ - z₂|) :=
          mul_le_mul hsum (hf1_lipz z₁ z₂) (abs_nonneg _) (by norm_num)
      _ = 4 * Real.sqrt v * |z₁ - z₂| := by ring
  have hcov1 : |parisiTiltCov α v f x (fun z ↦ deriv φ (x + z * Real.sqrt v))
        (fun z ↦ deriv f (x + z * Real.sqrt v))| ≤
      parisiCovBound V * B₂ * v := by
    have hcov := abs_parisiTiltCov_le_of_lip hα0 hα1 hv0 hvV hf_lip x
      (hφ1_diff.continuous.comp hconn).aestronglyMeasurable
      (hf1_cont.comp hconn).aestronglyMeasurable
      (C₁ := B₁) (C₂ := 1) (k₁ := 0) (k₂ := 0)
      (fun z ↦ le_mul_one_add_pow_zero hB₁ (hφ1_bd _))
      (fun z ↦ le_mul_one_add_pow_zero zero_le_one (hf.abs_deriv_le_one _))
      hB₂ zero_le_one hφ1_lipz hf1_lipz
    rw [← parisiCovBound_def, mul_one] at hcov
    exact hcov
  have hcov2 : |parisiTiltCov α v f x (fun z ↦ φ (x + z * Real.sqrt v))
        (fun z ↦ deriv (deriv f) (x + z * Real.sqrt v))| ≤
      parisiCovBound V * B₁ * M * v := by
    have hcov := abs_parisiTiltCov_le_of_lip hα0 hα1 hv0 hvV hf_lip x
      (hφ_diff.continuous.comp hconn).aestronglyMeasurable
      (hf2_cont.comp hconn).aestronglyMeasurable
      (C₁ := B₀) (C₂ := 1) (k₁ := 0) (k₂ := 0)
      (fun z ↦ le_mul_one_add_pow_zero hB₀ (hφ_bd _))
      (fun z ↦ le_mul_one_add_pow_zero zero_le_one (hf2_bd _))
      hB₁ hM hφ_lipz hf2_lipz
    rw [← parisiCovBound_def] at hcov
    exact hcov
  have hcov3 : |parisiTiltCov α v f x (fun z ↦ φ (x + z * Real.sqrt v))
        (fun z ↦ (deriv f (x + z * Real.sqrt v) - mf1) ^ 2)| ≤
      parisiCovBound V * B₁ * 4 * v := by
    have hcov := abs_parisiTiltCov_le_of_lip hα0 hα1 hv0 hvV hf_lip x
      (hφ_diff.continuous.comp hconn).aestronglyMeasurable
      (((hf1_cont.comp hconn).sub continuous_const).pow 2).aestronglyMeasurable
      (C₁ := B₀) (C₂ := 4) (k₁ := 0) (k₂ := 0)
      (fun z ↦ le_mul_one_add_pow_zero hB₀ (hφ_bd _))
      (fun z ↦ le_mul_one_add_pow_zero (by norm_num) (by
        dsimp only [Pi.pow_apply, Pi.sub_apply, Function.comp_apply]
        rw [abs_sq]
        have ha : |deriv f (x + z * Real.sqrt v) - mf1| ≤ 2 := by
          have h1' := hf.abs_deriv_le_one (x + z * Real.sqrt v)
          linarith [abs_sub (deriv f (x + z * Real.sqrt v)) mf1]
        have ha2 := abs_le.mp ha
        dsimp only [mf1] at ha2
        nlinarith))
      hB₁ (by norm_num) hφ_lipz hsq_lipz
    rw [← parisiCovBound_def] at hcov
    exact hcov
  have hcb_nn : 0 ≤ parisiCovBound V := parisiCovBound_nonneg V
  have ht1 : |2 * α * parisiTiltCov α v f x
        (fun z ↦ deriv φ (x + z * Real.sqrt v))
        (fun z ↦ deriv f (x + z * Real.sqrt v))| ≤
      2 * parisiCovBound V * v * B₂ := by
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hα0]
    calc 2 * α * |parisiTiltCov α v f x
            (fun z ↦ deriv φ (x + z * Real.sqrt v))
            (fun z ↦ deriv f (x + z * Real.sqrt v))|
        ≤ 2 * 1 * (parisiCovBound V * B₂ * v) := by gcongr
      _ = 2 * parisiCovBound V * v * B₂ := by ring
  have ht2 : |α * parisiTiltCov α v f x (fun z ↦ φ (x + z * Real.sqrt v))
        (fun z ↦ deriv (deriv f) (x + z * Real.sqrt v))| ≤
      parisiCovBound V * M * v * B₁ := by
    rw [abs_mul, abs_of_nonneg hα0]
    calc α * |parisiTiltCov α v f x (fun z ↦ φ (x + z * Real.sqrt v))
            (fun z ↦ deriv (deriv f) (x + z * Real.sqrt v))|
        ≤ 1 * (parisiCovBound V * B₁ * M * v) := by gcongr
      _ = parisiCovBound V * M * v * B₁ := by ring
  have ht3 : |α ^ 2 * parisiTiltCov α v f x (fun z ↦ φ (x + z * Real.sqrt v))
        (fun z ↦ (deriv f (x + z * Real.sqrt v) - mf1) ^ 2)| ≤
      4 * parisiCovBound V * v * B₁ := by
    rw [abs_mul, abs_pow, abs_of_nonneg hα0]
    have hα2 : α ^ 2 ≤ 1 := by nlinarith
    calc α ^ 2 * |parisiTiltCov α v f x (fun z ↦ φ (x + z * Real.sqrt v))
            (fun z ↦ (deriv f (x + z * Real.sqrt v) - mf1) ^ 2)|
        ≤ 1 * (parisiCovBound V * B₁ * 4 * v) := by gcongr
      _ = 4 * parisiCovBound V * v * B₁ := by ring
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h1 ht1)) ht2)) ht3)
  linarith

private lemma parisiCovBound_mono {V₁ V₂ : ℝ} (hV : V₁ ≤ V₂) (_hV₁ : 0 ≤ V₁) :
    parisiCovBound V₁ ≤ parisiCovBound V₂ := by
  have hmom : ∀ k, parisiMomConst V₁ k ≤ parisiMomConst V₂ k := fun k ↦ by
    rw [parisiMomConst_def, parisiMomConst_def]
    have hsq : Real.sqrt V₁ ≤ Real.sqrt V₂ := Real.sqrt_le_sqrt hV
    refine mul_le_mul (Real.exp_le_exp.mpr hsq) (integral_mono
      (((integrable_exp_mul_abs_gaussianReal (Real.sqrt V₁)).add
        (integrable_exp_mul_abs_mul_pow_gaussianReal (Real.sqrt V₁) k)).congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply]; ring))
      (((integrable_exp_mul_abs_gaussianReal (Real.sqrt V₂)).add
        (integrable_exp_mul_abs_mul_pow_gaussianReal (Real.sqrt V₂) k)).congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply]; ring))
      fun z ↦ mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg z])) (by positivity))
      (integral_nonneg fun z ↦ by positivity) (Real.exp_pos _).le
  rw [parisiCovBound_def, parisiCovBound_def]
  have h0 := hmom 0; have h2 := hmom 2
  have h0nn := parisiMomConst_nonneg V₁ 0; have h2nn := parisiMomConst_nonneg V₂ 2
  nlinarith

lemma hasBounds2_parisiTiltPullback {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {V : ℝ} (hV : pSpinCovDeriv β 1 ≤ V) (ζ : ParisiMeasure) (n r k : ℕ)
    (hrk : r + k ≤ 2 ^ n)
    {φ : ℝ → ℝ} (hφ_diff : Differentiable ℝ φ)
    (hφ1_diff : Differentiable ℝ (deriv φ))
    (hφ2_cont : Continuous (deriv (deriv φ)))
    {B₀ B₁ B₂ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hφ_bd : ∀ y, |φ y| ≤ B₀) (hφ1_bd : ∀ y, |deriv φ y| ≤ B₁)
    (hφ2_bd : ∀ y, |deriv (deriv φ) y| ≤ B₂) :
    let M₀ : ℝ := 3 * Real.exp (3 * parisiCovBound V * V) - 1
    let c := parisiCovBound V
    let K := c * (M₀ + 4) * Real.exp (c * V) * B₁
    let ΔV := pSpinCovDeriv β (((r + k : ℕ) : ℝ) / (2 : ℝ) ^ n) -
      pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)
    Differentiable ℝ (parisiTiltPullback β ζ n r k φ) ∧
      Differentiable ℝ (deriv (parisiTiltPullback β ζ n r k φ)) ∧
      Continuous (deriv (deriv (parisiTiltPullback β ζ n r k φ))) ∧
      (∀ y, |parisiTiltPullback β ζ n r k φ y| ≤ B₀) ∧
      (∀ y, |deriv (parisiTiltPullback β ζ n r k φ) y| ≤
        Real.exp (c * V) * B₁) ∧
      ∀ y, |deriv (deriv (parisiTiltPullback β ζ n r k φ)) y| ≤
        Real.exp (2 * c * ΔV) * (B₂ + K * ΔV) := by
  let M₀ : ℝ := 3 * Real.exp (3 * parisiCovBound V * V) - 1
  let c := parisiCovBound V
  let K := c * (M₀ + 4) * Real.exp (c * V) * B₁
  have hV_nn : 0 ≤ pSpinCovDeriv β 1 := pSpinCovDeriv_nonneg zero_le_one
  have hV0 : 0 ≤ V := hV_nn.trans hV
  have hc0 : 0 ≤ c := parisiCovBound_nonneg V
  have hM₀0 : 0 ≤ M₀ := by
    have h1 : 1 ≤ Real.exp (3 * c * V) := Real.one_le_exp (by positivity)
    dsimp only [M₀]; linarith
  have hK0 : 0 ≤ K := by positivity
  have hrec : ∀ j s, s + j ≤ 2 ^ n →
      let Δ := pSpinCovDeriv β (((s + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv β ((s : ℝ) / (2 : ℝ) ^ n)
      Differentiable ℝ (parisiTiltPullback β ζ n s j φ) ∧
        Differentiable ℝ (deriv (parisiTiltPullback β ζ n s j φ)) ∧
        Continuous (deriv (deriv (parisiTiltPullback β ζ n s j φ))) ∧
        (∀ y, |deriv (parisiTiltPullback β ζ n s j φ) y| ≤
          Real.exp (c * Δ) * B₁) ∧
        ∀ y, |deriv (deriv (parisiTiltPullback β ζ n s j φ)) y| ≤
          Real.exp (2 * c * Δ) * (B₂ + K * Δ) := by
    intro j
    induction j with
    | zero =>
      intro s _
      refine ⟨hφ_diff, hφ1_diff, hφ2_cont, fun y ↦ ?_, fun y ↦ ?_⟩ <;>
        simp [parisiTiltPullback_zero, hφ1_bd y, hφ2_bd y]
    | succ j ih =>
      intro s hsj
      obtain ⟨ih_d1, ih_d2, ih_c2, ih_b1, ih_b2⟩ := ih (s + 1) (by omega)
      let qS : ℝ := (s : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let α := parisiCDF ζ qS
      let v := pSpinCovDeriv β qNext - pSpinCovDeriv β qS
      let f := parisiDyadicBackward β ζ n (2 ^ n - (s + 1))
      let ψ := parisiTiltPullback β ζ n (s + 1) j φ
      have hqS0 : 0 ≤ qS := by positivity
      have hqLe : qS ≤ qNext := by
        dsimp only [qS, qNext]; gcongr; exact_mod_cast Nat.le_succ s
      have hqNext1 : qNext ≤ 1 := by
        dsimp only [qNext]; rw [div_le_one (by positivity)]
        exact_mod_cast (by omega : s + 1 ≤ 2 ^ n)
      have hv0 : 0 ≤ v := sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ
        ⟨hqS0, hqLe.trans hqNext1⟩ ⟨hqS0.trans hqLe, hqNext1⟩ hqLe)
      have hvV : v ≤ V := by
        have hle := monotoneOn_pSpinCovDeriv hβ ⟨hqS0.trans hqLe, hqNext1⟩
          ⟨zero_le_one, le_rfl⟩ hqNext1
        linarith [pSpinCovDeriv_nonneg hqS0 (β := β)]
      have hfb_raw := hasParisiBounds_parisiDyadicBackward hβ ζ n
        (2 ^ n - (s + 1)) (Nat.sub_le _ _)
      have hM_le : 3 * Real.exp (3 * parisiCovBound (pSpinCovDeriv β 1) *
            (pSpinCovDeriv β 1 -
              pSpinCovDeriv β
                (((2 ^ n - (2 ^ n - (s + 1)) : ℕ) : ℝ) / (2 : ℝ) ^ n))) - 1 ≤
          M₀ := by
        have hcb_le := parisiCovBound_mono hV hV_nn
        have hq0 : 0 ≤ (((2 ^ n - (2 ^ n - (s + 1)) : ℕ) : ℝ) /
            (2 : ℝ) ^ n) := by positivity
        have hq1 : (((2 ^ n - (2 ^ n - (s + 1)) : ℕ) : ℝ) /
            (2 : ℝ) ^ n) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le (2 ^ n) _
        have hdiff_nn : 0 ≤ pSpinCovDeriv β 1 -
            pSpinCovDeriv β
              (((2 ^ n - (2 ^ n - (s + 1)) : ℕ) : ℝ) / (2 : ℝ) ^ n) :=
          sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨hq0, hq1⟩
            ⟨zero_le_one, le_rfl⟩ hq1)
        have hdiff_le : pSpinCovDeriv β 1 -
            pSpinCovDeriv β
              (((2 ^ n - (2 ^ n - (s + 1)) : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ V := by
          linarith [pSpinCovDeriv_nonneg hq0 (β := β)]
        have hmul : 3 * parisiCovBound (pSpinCovDeriv β 1) *
            (pSpinCovDeriv β 1 -
              pSpinCovDeriv β
                (((2 ^ n - (2 ^ n - (s + 1)) : ℕ) : ℝ) / (2 : ℝ) ^ n)) ≤
            3 * c * V := by
          have hcb0 := parisiCovBound_nonneg (pSpinCovDeriv β 1)
          nlinarith
        dsimp only [M₀, c]; gcongr
      have hfb : HasParisiBounds M₀ f :=
        ⟨hfb_raw.contDiff, hfb_raw.abs_deriv_le_one, hfb_raw.deriv2_nonneg,
          hfb_raw.deriv2_le_one_sub_sq, fun y ↦ (hfb_raw.abs_deriv3_le y).trans hM_le⟩
      have hψ_bd : ∀ y, |ψ y| ≤ B₀ := fun y ↦
        abs_parisiTiltPullback_le β ζ n (s + 1) j hφ_diff.continuous hB₀ hφ_bd y
      let Δ' := pSpinCovDeriv β (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv β (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)
      have hqNextJ1 : (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : s + 1 + j ≤ 2 ^ n)
      have hΔ'_nn : 0 ≤ Δ' := sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ
        ⟨by positivity, hqNext1⟩ ⟨by positivity, hqNextJ1⟩
        (div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.le_add_right (s + 1) j) (by positivity)))
      have hΔ'_le : Δ' ≤ V := by
        have hle := monotoneOn_pSpinCovDeriv hβ ⟨by positivity, hqNextJ1⟩
          ⟨zero_le_one, le_rfl⟩ hqNextJ1
        linarith [pSpinCovDeriv_nonneg
          (by positivity : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) (β := β)]
      let B₁' := Real.exp (c * Δ') * B₁
      let B₂' := Real.exp (2 * c * Δ') * (B₂ + K * Δ')
      have hB₁'0 : 0 ≤ B₁' := by positivity
      have hB₂'0 : 0 ≤ B₂' := by positivity
      have heq_step : parisiTiltPullback β ζ n s (j + 1) φ = tiltStep α v f ψ :=
        rfl
      have hdiff1 : Differentiable ℝ (parisiTiltPullback β ζ n s (j + 1) φ) :=
        fun y ↦ by
          rw [heq_step]
          have hf1_cont : Continuous (deriv f) :=
            ((contDiff_succ_iff_deriv (n := 2)).mp hfb.contDiff).2.2.continuous
          exact (hasDerivAt_tiltStep_x hfb.lipschitz_one
            (hfb.contDiff.differentiable (by decide)) hf1_cont
            hfb.abs_deriv_le_one ih_d1 ih_d2.continuous hψ_bd ih_b1
            y).differentiableAt
      have hdiff2 : Differentiable ℝ
          (deriv (parisiTiltPullback β ζ n s (j + 1) φ)) := fun y ↦ by
        rw [heq_step]
        exact (hasDerivAt_deriv_tiltStep_x hfb ih_d1 ih_d2 ih_c2
          hψ_bd ih_b1 ih_b2 y).differentiableAt
      have hcont2 : Continuous
          (deriv (deriv (parisiTiltPullback β ζ n s (j + 1) φ))) := by
        rw [heq_step]
        exact continuous_deriv2_tiltStep hfb ih_d1 ih_d2 ih_c2 hψ_bd ih_b1 ih_b2
      have hΔ_sum : pSpinCovDeriv β (((s + (j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β ((s : ℝ) / (2 : ℝ) ^ n) = v + Δ' := by
        dsimp only [v, Δ', qNext, qS]
        rw [show s + (j + 1) = s + 1 + j by ring]; ring
      refine ⟨hdiff1, hdiff2, hcont2, fun y ↦ ?_, fun y ↦ ?_⟩
      · rw [heq_step]
        have hd1 := abs_deriv_tiltStep_le (parisiCDF_nonnegGen ζ qS)
          (parisiCDF_le_oneGen ζ qS) hv0 hvV hfb ih_d1 ih_d2.continuous hB₀ hB₁'0
          hψ_bd ih_b1 y
        have hexp1 : 1 + c * v ≤ Real.exp (c * v) := by
          linarith [Real.add_one_le_exp (c * v)]
        calc |deriv (tiltStep α v f ψ) y|
            ≤ (1 + c * v) * B₁' := hd1
          _ ≤ Real.exp (c * v) * B₁' := mul_le_mul_of_nonneg_right hexp1 hB₁'0
          _ = Real.exp (c * (v + Δ')) * B₁ := by
              dsimp only [B₁']; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          _ = _ := by rw [hΔ_sum]
      · rw [heq_step]
        have hd2 := abs_deriv2_tiltStep_le (parisiCDF_nonnegGen ζ qS)
          (parisiCDF_le_oneGen ζ qS) hv0 hvV hM₀0 hfb ih_d1 ih_d2 ih_c2 hB₀
          hB₁'0 hB₂'0 hψ_bd ih_b1 ih_b2 y
        have hexp2 : 1 + 2 * c * v ≤ Real.exp (2 * c * v) := by
          linarith [Real.add_one_le_exp (2 * c * v)]
        have hexp_ge1 : 1 ≤ Real.exp (2 * c * (v + Δ')) :=
          Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hc0)
            (add_nonneg hv0 hΔ'_nn))
        have hK_step : c * (M₀ + 4) * v * B₁' ≤
            Real.exp (2 * c * (v + Δ')) * (K * v) := by
          have hle1 : c * (M₀ + 4) * Real.exp (c * Δ') * B₁ ≤ K := by
            dsimp only [K]; gcongr
          calc c * (M₀ + 4) * v * (Real.exp (c * Δ') * B₁)
              = (c * (M₀ + 4) * Real.exp (c * Δ') * B₁) * v := by ring
            _ ≤ K * v := mul_le_mul_of_nonneg_right hle1 hv0
            _ = 1 * (K * v) := (one_mul _).symm
            _ ≤ Real.exp (2 * c * (v + Δ')) * (K * v) :=
                mul_le_mul_of_nonneg_right hexp_ge1 (mul_nonneg hK0 hv0)
        calc |deriv (deriv (tiltStep α v f ψ)) y|
            ≤ (1 + 2 * c * v) * B₂' + c * (M₀ + 4) * v * B₁' := hd2
          _ ≤ Real.exp (2 * c * v) * B₂' +
                Real.exp (2 * c * (v + Δ')) * (K * v) :=
              add_le_add (mul_le_mul_of_nonneg_right hexp2 hB₂'0) hK_step
          _ = Real.exp (2 * c * (v + Δ')) * (B₂ + K * (v + Δ')) := by
              dsimp only [B₂']; rw [← mul_assoc, ← Real.exp_add]; ring_nf
          _ = _ := by rw [hΔ_sum]
  obtain ⟨hd1, hd2, hc2, hb1, hb2⟩ := hrec k r hrk
  have hΔ_le : pSpinCovDeriv β (((r + k : ℕ) : ℝ) / (2 : ℝ) ^ n) -
      pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n) ≤ V := by
    have hq1 : (((r + k : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hrk
    have hle := monotoneOn_pSpinCovDeriv hβ ⟨by positivity, hq1⟩
      ⟨zero_le_one, le_rfl⟩ hq1
    linarith [pSpinCovDeriv_nonneg
      (by positivity : (0 : ℝ) ≤ (r : ℝ) / (2 : ℝ) ^ n) (β := β)]
  refine ⟨hd1, hd2, hc2,
    fun y ↦ abs_parisiTiltPullback_le β ζ n r k hφ_diff.continuous hB₀ hφ_bd y,
    fun y ↦ (hb1 y).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by gcongr)) hB₁), hb2⟩

lemma hasBounds2_parisiPullbackGradSq_seed {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β)
    {V : ℝ} (hV : pSpinCovDeriv β 1 ≤ V) (ζ : ParisiMeasure) (n k : ℕ)
    (_hk : k ≤ 2 ^ n) :
    let g := parisiDyadicBackward β ζ n (2 ^ n - k)
    let φ : ℝ → ℝ := fun y ↦ (deriv g y) ^ 2
    let M₀ : ℝ := 3 * Real.exp (3 * parisiCovBound V * V) - 1
    Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧
      Continuous (deriv (deriv φ)) ∧
      (∀ y, |φ y| ≤ 1) ∧ (∀ y, |deriv φ y| ≤ 2) ∧
      ∀ y, |deriv (deriv φ) y| ≤ 2 + 2 * M₀ := by
  let g := parisiDyadicBackward β ζ n (2 ^ n - k)
  let M₀ : ℝ := 3 * Real.exp (3 * parisiCovBound V * V) - 1
  have hV_nn : 0 ≤ pSpinCovDeriv β 1 := pSpinCovDeriv_nonneg zero_le_one
  have hg_raw := hasParisiBounds_parisiDyadicBackward hβ ζ n (2 ^ n - k)
    (Nat.sub_le _ _)
  have hM_le : 3 * Real.exp (3 * parisiCovBound (pSpinCovDeriv β 1) *
        (pSpinCovDeriv β 1 -
          pSpinCovDeriv β (((2 ^ n - (2 ^ n - k) : ℕ) : ℝ) / (2 : ℝ) ^ n))) -
      1 ≤ M₀ := by
    have hcb_le := parisiCovBound_mono hV hV_nn
    have hq0 : 0 ≤ (((2 ^ n - (2 ^ n - k) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
      positivity
    have hq1 : (((2 ^ n - (2 ^ n - k) : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le (2 ^ n) _
    have hdiff_le : pSpinCovDeriv β 1 -
        pSpinCovDeriv β (((2 ^ n - (2 ^ n - k) : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤
        V := by
      linarith [pSpinCovDeriv_nonneg hq0 (β := β)]
    have hdiff_nn : 0 ≤ pSpinCovDeriv β 1 -
        pSpinCovDeriv β (((2 ^ n - (2 ^ n - k) : ℕ) : ℝ) / (2 : ℝ) ^ n) :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨hq0, hq1⟩
        ⟨zero_le_one, le_rfl⟩ hq1)
    have hcb0 := parisiCovBound_nonneg (pSpinCovDeriv β 1)
    have hmul : 3 * parisiCovBound (pSpinCovDeriv β 1) * (pSpinCovDeriv β 1 -
        pSpinCovDeriv β (((2 ^ n - (2 ^ n - k) : ℕ) : ℝ) / (2 : ℝ) ^ n)) ≤
        3 * parisiCovBound V * V := by nlinarith
    dsimp only [M₀]; gcongr
  have hg1_cd : ContDiff ℝ 2 (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hg_raw.contDiff).2.2
  have hg2_cd : ContDiff ℝ 1 (deriv (deriv g)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hg1_cd).2.2
  have hg3_cd : ContDiff ℝ 0 (deriv (deriv (deriv g))) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hg2_cd).2.2
  have hg1_diff : Differentiable ℝ (deriv g) :=
    hg1_cd.differentiable (by decide)
  have hg2_diff : Differentiable ℝ (deriv (deriv g)) :=
    hg2_cd.differentiable (by decide)
  have hg3_cont : Continuous (deriv (deriv (deriv g))) := hg3_cd.continuous
  have hg2_bd : ∀ y, |deriv (deriv g) y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hg_raw.deriv2_nonneg y)]
    linarith [hg_raw.deriv2_le_one_sub_sq y, sq_nonneg (deriv g y)]
  have hg3_bd : ∀ y, |deriv (deriv (deriv g)) y| ≤ M₀ := fun y ↦
    (hg_raw.abs_deriv3_le y).trans hM_le
  have hd1 : deriv (fun y ↦ (deriv g y) ^ 2) =
      fun y ↦ 2 * deriv g y * deriv (deriv g) y := by
    ext y
    exact ((hg1_diff y).hasDerivAt.pow 2).deriv.trans (by ring)
  have hd2 : deriv (deriv (fun y ↦ (deriv g y) ^ 2)) =
      fun y ↦ 2 * deriv (deriv g) y ^ 2 +
        2 * deriv g y * deriv (deriv (deriv g)) y := by
    rw [hd1]; ext y
    have h1 := (((hasDerivAt_const y (2 : ℝ)).mul
      (hg1_diff y).hasDerivAt).mul (hg2_diff y).hasDerivAt).deriv
    dsimp only [Pi.mul_apply] at h1
    exact h1.trans (by ring)
  refine ⟨hg1_diff.pow 2, ?_, ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [hd1]; exact ((differentiable_const (2 : ℝ)).mul hg1_diff).mul hg2_diff
  · rw [hd2]
    exact (continuous_const.mul (hg2_diff.continuous.pow 2)).add
      ((continuous_const.mul hg1_diff.continuous).mul hg3_cont)
  · rw [abs_sq, sq_le_one_iff_abs_le_one]; exact hg_raw.abs_deriv_le_one y
  · rw [hd1, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    calc 2 * |deriv g y| * |deriv (deriv g) y| ≤ 2 * 1 * 1 := by
          gcongr <;> [exact hg_raw.abs_deriv_le_one y; exact hg2_bd y]
      _ = 2 := by ring
  · rw [hd2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_sq, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    have h1 : 2 * (deriv (deriv g) y) ^ 2 ≤ 2 * 1 := by
      gcongr; rw [← sq_abs]
      nlinarith [hg2_bd y, abs_nonneg (deriv (deriv g) y)]
    have h2 : 2 * |deriv g y| * |deriv (deriv (deriv g)) y| ≤ 2 * 1 * M₀ := by
      gcongr <;> [exact hg_raw.abs_deriv_le_one y; exact hg3_bd y]
    linarith

private lemma hasDerivAt_tiltStep_var_pos {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f φ : ℝ → ℝ} (hf : HasParisiBounds M f)
    (hφ_diff : Differentiable ℝ φ) (hφ1_diff : Differentiable ℝ (deriv φ))
    (hφ2_cont : Continuous (deriv (deriv φ)))
    {B₀ B₁ B₂ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hφ_bd : ∀ y, |φ y| ≤ B₀)
    (hφ1_bd : ∀ y, |deriv φ y| ≤ B₁) (hφ2_bd : ∀ y, |deriv (deriv φ) y| ≤ B₂)
    {v₀ : ℝ} (hv₀ : 0 < v₀) (x₀ : ℝ) :
    HasDerivAt (fun v ↦ tiltStep α v f φ x₀)
      ((1 / 2 : ℝ) * (tiltStep α v₀ f (deriv (deriv φ)) x₀ +
        2 * α * tiltStep α v₀ f (fun y ↦ deriv φ y * deriv f y) x₀ +
        α * parisiTiltCov α v₀ f x₀ (fun z ↦ φ (x₀ + z * Real.sqrt v₀))
          (fun z ↦ deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
            α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2))) v₀ := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hf_lip := hf.lipschitz_one
  have hf1_diff : Differentiable ℝ f := hf.contDiff.differentiable (by decide)
  obtain ⟨hf2_cd, hf1_cont, hf2_diff, hf3_cd, hf2_cont, hf2_bd⟩ :=
    hasParisiBounds_deriv2_props hf
  have hsqrt0 : Real.sqrt v₀ ≠ 0 := (Real.sqrt_pos.mpr hv₀).ne'
  have hsh : ∀ {g : ℝ → ℝ} {z v : ℝ}, Differentiable ℝ g → 0 < v →
      HasDerivAt (fun w ↦ g (x₀ + z * Real.sqrt w))
        (deriv g (x₀ + z * Real.sqrt v) * (z * (2 * Real.sqrt v)⁻¹)) v :=
    fun {g z v} hg hv ↦ by
      have hsq : HasDerivAt (fun w ↦ x₀ + z * Real.sqrt w)
          (z * (2 * Real.sqrt v)⁻¹) v := by
        have h0 := ((Real.hasDerivAt_sqrt hv.ne').const_mul z).const_add x₀
        rwa [one_div] at h0
      exact (hg _).hasDerivAt.comp v hsq
  have hs : Metric.ball v₀ (v₀ / 2) ∈ 𝓝 v₀ := Metric.ball_mem_nhds v₀ (half_pos hv₀)
  let c : ℝ := α * Real.sqrt (2 * v₀)
  let Kz : ℝ := α * (2 * Real.sqrt (v₀ / 2))⁻¹ * Real.exp (α * f x₀)
  let Kn : ℝ := (B₁ + α * B₀) * (2 * Real.sqrt (v₀ / 2))⁻¹ * Real.exp (α * f x₀)
  let Z : ℝ → ℝ := fun v ↦ ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) ∂γ
  let N : ℝ → ℝ := fun v ↦
    ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * φ (x₀ + z * Real.sqrt v) ∂γ
  let N' : ℝ → ℝ → ℝ := fun v z ↦
    Real.exp (α * f (x₀ + z * Real.sqrt v)) *
      (deriv φ (x₀ + z * Real.sqrt v) + α * φ (x₀ + z * Real.sqrt v) *
        deriv f (x₀ + z * Real.sqrt v)) * (z * (2 * Real.sqrt v)⁻¹)
  have hball_bd : ∀ {v z : ℝ}, v ∈ Metric.ball v₀ (v₀ / 2) →
      0 < v ∧ (2 * Real.sqrt v)⁻¹ ≤ (2 * Real.sqrt (v₀ / 2))⁻¹ ∧
      Real.exp (α * f (x₀ + z * Real.sqrt v)) ≤
        Real.exp (α * f x₀) * Real.exp (c * |z|) := by
    intro v z hv
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
    have hv_pos : 0 < v := by linarith
    have hv_lb : v₀ / 2 < v := by linarith
    have hv_ub : v < 2 * v₀ := by linarith
    have hinv_le : (2 * Real.sqrt v)⁻¹ ≤ (2 * Real.sqrt (v₀ / 2))⁻¹ :=
      inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv_lb.le) zero_le_two)
    have hsq_ub : Real.sqrt v ≤ Real.sqrt (2 * v₀) := Real.sqrt_le_sqrt hv_ub.le
    have hexp : Real.exp (α * f (x₀ + z * Real.sqrt v)) ≤
        Real.exp (α * f x₀) * Real.exp (c * |z|) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hd := hf_lip (x₀ + z * Real.sqrt v) x₀
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
      have h1 : f (x₀ + z * Real.sqrt v) - f x₀ ≤ |z| * Real.sqrt (2 * v₀) :=
        (le_abs_self _).trans
          (hd.trans (mul_le_mul_of_nonneg_left hsq_ub (abs_nonneg z)))
      nlinarith [hα0]
    exact ⟨hv_pos, hinv_le, hexp⟩
  have hv₀_mem : v₀ ∈ Metric.ball v₀ (v₀ / 2) := Metric.mem_ball_self (half_pos hv₀)
  have hconn₀ : Continuous (fun z ↦ x₀ + z * Real.sqrt v₀) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hmZ' : AEStronglyMeasurable (fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
      (α * (deriv f (x₀ + z * Real.sqrt v₀) * (z * (2 * Real.sqrt v₀)⁻¹)))) γ :=
    (integrable_exp_alpha_step hf_lip x₀ (α := α) (v := v₀)).aestronglyMeasurable.mul
      (continuous_const.mul ((hf1_cont.comp hconn₀).mul
        (continuous_id.mul continuous_const))).aestronglyMeasurable
  have hZ_diff : HasDerivAt Z (∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
      (α * (deriv f (x₀ + z * Real.sqrt v₀) *
        (z * (2 * Real.sqrt v₀)⁻¹))) ∂γ) v₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun v z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v)) *
        (α * (deriv f (x₀ + z * Real.sqrt v) * (z * (2 * Real.sqrt v)⁻¹)))) hs
      (Eventually.of_forall fun v ↦ (integrable_exp_alpha_step hf_lip x₀
        (α := α) (v := v)).aestronglyMeasurable)
      (integrable_exp_alpha_step hf_lip x₀ (α := α) (v := v₀)) hmZ'
      (ae_of_all _ fun z v hv ↦ ?_)
      ((integrable_exp_mul_abs_mul_pow_gaussianReal c 1).const_mul Kz)
      (ae_of_all _ fun z v hv ↦ ?_)).2
    · obtain ⟨_, hinv_le, hexp⟩ := hball_bd (z := z) hv
      have h2sq : 0 ≤ (2 * Real.sqrt v)⁻¹ :=
        inv_nonneg.mpr (mul_nonneg zero_le_two (Real.sqrt_nonneg v))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_nonneg hα0, abs_mul, abs_mul, abs_of_nonneg h2sq, pow_one]
      calc Real.exp (α * f (x₀ + z * Real.sqrt v)) *
              (α * (|deriv f (x₀ + z * Real.sqrt v)| * (|z| * (2 * Real.sqrt v)⁻¹)))
          ≤ (Real.exp (α * f x₀) * Real.exp (c * |z|)) *
              (α * (1 * (|z| * (2 * Real.sqrt (v₀ / 2))⁻¹))) := by
            gcongr; exact hf.abs_deriv_le_one _
        _ = Kz * (Real.exp (c * |z|) * |z|) := by dsimp only [Kz]; ring
    · obtain ⟨hv_pos, _, _⟩ := hball_bd (z := z) hv
      exact ((hsh hf1_diff hv_pos).const_mul α).exp
  have hN_int : Integrable (fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
      φ (x₀ + z * Real.sqrt v₀)) γ :=
    integrable_exp_alpha_step_mul_bdd α v₀ hf_lip x₀
      (hφ_diff.continuous.comp hconn₀).aestronglyMeasurable hB₀ fun z ↦ hφ_bd _
  have hN'_meas : AEStronglyMeasurable (N' v₀) γ :=
    (((integrable_exp_alpha_step hf_lip x₀
        (α := α) (v := v₀)).aestronglyMeasurable.mul
      ((hφ1_diff.continuous.comp hconn₀).add
        ((continuous_const.mul (hφ_diff.continuous.comp hconn₀)).mul
          (hf1_cont.comp hconn₀))).aestronglyMeasurable).mul
      (continuous_id.mul continuous_const).aestronglyMeasurable)
  have hfac_bd : ∀ v z, |deriv φ (x₀ + z * Real.sqrt v) +
      α * φ (x₀ + z * Real.sqrt v) * deriv f (x₀ + z * Real.sqrt v)| ≤
      B₁ + α * B₀ := fun v z ↦ by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hα0]
    have h1 : |deriv φ (x₀ + z * Real.sqrt v)| ≤ B₁ := hφ1_bd _
    have h2 : α * |φ (x₀ + z * Real.sqrt v)| * |deriv f (x₀ + z * Real.sqrt v)| ≤
        α * B₀ * 1 := by
      gcongr
      · exact hφ_bd _
      · exact hf.abs_deriv_le_one _
    linarith
  have hN_diff : HasDerivAt N (∫ z, N' v₀ z ∂γ) v₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Eventually.of_forall fun v ↦
        ((integrable_exp_alpha_step hf_lip x₀
            (α := α) (v := v)).aestronglyMeasurable.mul
          (hφ_diff.continuous.comp (continuous_const.add
            (continuous_id.mul continuous_const))).aestronglyMeasurable))
      hN_int hN'_meas (ae_of_all _ fun z v hv ↦ ?_)
      ((integrable_exp_mul_abs_mul_pow_gaussianReal c 1).const_mul Kn)
      (ae_of_all _ fun z v hv ↦ ?_)).2
    · obtain ⟨_, hinv_le, hexp⟩ := hball_bd (z := z) hv
      have hfac := hfac_bd v z
      have h2sq : 0 ≤ (2 * Real.sqrt v)⁻¹ :=
        inv_nonneg.mpr (mul_nonneg zero_le_two (Real.sqrt_nonneg v))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_nonneg h2sq, pow_one]
      calc Real.exp (α * f (x₀ + z * Real.sqrt v)) *
              |deriv φ (x₀ + z * Real.sqrt v) + α * φ (x₀ + z * Real.sqrt v) *
                deriv f (x₀ + z * Real.sqrt v)| * (|z| * (2 * Real.sqrt v)⁻¹)
          ≤ (Real.exp (α * f x₀) * Real.exp (c * |z|)) * (B₁ + α * B₀) *
              (|z| * (2 * Real.sqrt (v₀ / 2))⁻¹) := by gcongr
        _ = Kn * (Real.exp (c * |z|) * |z|) := by dsimp only [Kn]; ring
    · obtain ⟨hv_pos, _, _⟩ := hball_bd (z := z) hv
      have h1 := ((hsh (g := f) (z := z) hf1_diff hv_pos).const_mul α).exp
      have h2 := hsh (g := φ) (z := z) hφ_diff hv_pos
      exact (h1.mul h2).congr_deriv (by dsimp only [N']; ring)
  let ψZ : ℝ → ℝ := fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v₀)) * α *
    deriv f (x₀ + z * Real.sqrt v₀) * (2 * Real.sqrt v₀)⁻¹
  let ψN : ℝ → ℝ := fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
    (deriv φ (x₀ + z * Real.sqrt v₀) + α * φ (x₀ + z * Real.sqrt v₀) *
      deriv f (x₀ + z * Real.sqrt v₀)) * (2 * Real.sqrt v₀)⁻¹
  have hu : Differentiable ℝ (fun z ↦ x₀ + z * Real.sqrt v₀) :=
    (differentiable_const x₀).add (differentiable_id.mul_const (Real.sqrt v₀))
  have hψZ_diff : Differentiable ℝ ψZ :=
    (((((hf1_diff.comp hu).const_mul α).exp).mul_const α).mul
      (hf2_diff.comp hu)).mul_const _
  have hψN_diff : Differentiable ℝ ψN :=
    ((((hf1_diff.comp hu).const_mul α).exp).mul ((hφ1_diff.comp hu).add
      (((hφ_diff.comp hu).const_mul α).mul (hf2_diff.comp hu)))).mul_const _
  have hψZ_deriv : ∀ z, deriv ψZ z = (1 / 2 : ℝ) * α *
      (Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
        (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
          α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2)) := fun z ↦ by
    have huz : HasDerivAt (fun w ↦ x₀ + w * Real.sqrt v₀) (Real.sqrt v₀) z :=
      (((hasDerivAt_id z).mul_const (Real.sqrt v₀)).const_add x₀).congr_deriv (by ring)
    have h_exp : HasDerivAt (fun w ↦ Real.exp (α * f (x₀ + w * Real.sqrt v₀)))
        (Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
          (α * (deriv f (x₀ + z * Real.sqrt v₀) * Real.sqrt v₀))) z :=
      (((hf1_diff _).hasDerivAt.comp z huz).const_mul α).exp
    have h_d1 : HasDerivAt (fun w ↦ deriv f (x₀ + w * Real.sqrt v₀))
        (deriv (deriv f) (x₀ + z * Real.sqrt v₀) * Real.sqrt v₀) z :=
      (hf2_diff _).hasDerivAt.comp z huz
    have hcomp : HasDerivAt ψZ _ z :=
      (((h_exp.mul_const α).mul h_d1).mul_const (2 * Real.sqrt v₀)⁻¹)
    rw [hcomp.deriv]; field_simp [hsqrt0]; ring
  have hψN_deriv : ∀ z, deriv ψN z =
      (1 / 2 : ℝ) * Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
        (deriv (deriv φ) (x₀ + z * Real.sqrt v₀) +
          2 * α * (deriv φ (x₀ + z * Real.sqrt v₀) * deriv f (x₀ + z * Real.sqrt v₀)) +
          α * φ (x₀ + z * Real.sqrt v₀) *
            (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
              α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2)) := fun z ↦ by
    have huz : HasDerivAt (fun w ↦ x₀ + w * Real.sqrt v₀) (Real.sqrt v₀) z :=
      (((hasDerivAt_id z).mul_const (Real.sqrt v₀)).const_add x₀).congr_deriv (by ring)
    have h_exp : HasDerivAt (fun w ↦ Real.exp (α * f (x₀ + w * Real.sqrt v₀)))
        (Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
          (α * (deriv f (x₀ + z * Real.sqrt v₀) * Real.sqrt v₀))) z :=
      (((hf1_diff _).hasDerivAt.comp z huz).const_mul α).exp
    have h_φ1 : HasDerivAt (fun w ↦ deriv φ (x₀ + w * Real.sqrt v₀))
        (deriv (deriv φ) (x₀ + z * Real.sqrt v₀) * Real.sqrt v₀) z :=
      (hφ1_diff _).hasDerivAt.comp z huz
    have h_φ0 : HasDerivAt (fun w ↦ φ (x₀ + w * Real.sqrt v₀))
        (deriv φ (x₀ + z * Real.sqrt v₀) * Real.sqrt v₀) z :=
      (hφ_diff _).hasDerivAt.comp z huz
    have h_f1 : HasDerivAt (fun w ↦ deriv f (x₀ + w * Real.sqrt v₀))
        (deriv (deriv f) (x₀ + z * Real.sqrt v₀) * Real.sqrt v₀) z :=
      (hf2_diff _).hasDerivAt.comp z huz
    have hcomp : HasDerivAt ψN _ z :=
      (h_exp.mul (h_φ1.add ((h_φ0.const_mul α).mul h_f1))).mul_const (2 * Real.sqrt v₀)⁻¹
    rw [hcomp.deriv]
    dsimp only [Pi.add_apply, Pi.mul_apply]
    field_simp [hsqrt0]; ring
  have hpsi_bd : ∀ y, |deriv (deriv f) y + α * deriv f y ^ 2| ≤ 2 := fun y ↦ by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hα0, abs_pow]
    have h1 := hf2_bd y
    have h2 : |deriv f y| ^ 2 ≤ 1 := by nlinarith [hf.abs_deriv_le_one y, abs_nonneg (deriv f y)]
    nlinarith [hα1]
  have hxψZ : Integrable (fun z ↦ z * ψZ z) γ := by
    have h_eq : (fun z ↦ z * ψZ z) = fun z ↦
        Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
          (α * (deriv f (x₀ + z * Real.sqrt v₀) * (z * (2 * Real.sqrt v₀)⁻¹))) :=
      funext fun z ↦ by dsimp only [ψZ]; ring
    rw [h_eq]
    refine ((integrable_exp_mul_abs_mul_pow_gaussianReal c 1).const_mul Kz).mono' hmZ'
      (ae_of_all _ fun z ↦ ?_)
    obtain ⟨_, hinv_le, hexp⟩ := hball_bd (z := z) hv₀_mem
    have h2sq : 0 ≤ (2 * Real.sqrt v₀)⁻¹ :=
      inv_nonneg.mpr (mul_nonneg zero_le_two (Real.sqrt_nonneg v₀))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
      abs_of_nonneg hα0, abs_mul, abs_mul, abs_of_nonneg h2sq, pow_one]
    calc Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
            (α * (|deriv f (x₀ + z * Real.sqrt v₀)| * (|z| * (2 * Real.sqrt v₀)⁻¹)))
        ≤ (Real.exp (α * f x₀) * Real.exp (c * |z|)) *
            (α * (1 * (|z| * (2 * Real.sqrt (v₀ / 2))⁻¹))) := by
          gcongr; exact hf.abs_deriv_le_one _
      _ = Kz * (Real.exp (c * |z|) * |z|) := by dsimp only [Kz]; ring
  have hdψZ : Integrable (deriv ψZ) γ := by
    rw [show deriv ψZ = fun z ↦ (1 / 2 : ℝ) * α *
      (Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
        (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
          α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2)) from funext hψZ_deriv]
    have hm : AEStronglyMeasurable (fun z ↦ deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
        α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2) γ :=
      ((hf2_cont.comp hconn₀).add
        (continuous_const.mul ((hf1_cont.comp hconn₀).pow 2))).aestronglyMeasurable
    exact (integrable_exp_alpha_step_mul_bdd α v₀ hf_lip x₀ hm
      (by norm_num) fun z ↦ hpsi_bd _).const_mul ((1 / 2 : ℝ) * α)
  have hxψN : Integrable (fun z ↦ z * ψN z) γ := by
    have h_eq : (fun z ↦ z * ψN z) = N' v₀ :=
      funext fun z ↦ by dsimp only [ψN, N']; ring
    rw [h_eq]
    refine ((integrable_exp_mul_abs_mul_pow_gaussianReal c 1).const_mul Kn).mono'
      hN'_meas (ae_of_all _ fun z ↦ ?_)
    obtain ⟨_, hinv_le, hexp⟩ := hball_bd (z := z) hv₀_mem
    have hfac := hfac_bd v₀ z
    have h2sq : 0 ≤ (2 * Real.sqrt v₀)⁻¹ :=
      inv_nonneg.mpr (mul_nonneg zero_le_two (Real.sqrt_nonneg v₀))
    dsimp only [N']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
      abs_of_nonneg h2sq, pow_one]
    calc Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
            |deriv φ (x₀ + z * Real.sqrt v₀) + α * φ (x₀ + z * Real.sqrt v₀) *
              deriv f (x₀ + z * Real.sqrt v₀)| * (|z| * (2 * Real.sqrt v₀)⁻¹)
        ≤ (Real.exp (α * f x₀) * Real.exp (c * |z|)) * (B₁ + α * B₀) *
            (|z| * (2 * Real.sqrt (v₀ / 2))⁻¹) := by gcongr
      _ = Kn * (Real.exp (c * |z|) * |z|) := by dsimp only [Kn]; ring
  have hdψN : Integrable (deriv ψN) γ := by
    rw [show deriv ψN = fun z ↦ (1 / 2 : ℝ) *
      (Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
        (deriv (deriv φ) (x₀ + z * Real.sqrt v₀) +
          2 * α * (deriv φ (x₀ + z * Real.sqrt v₀) * deriv f (x₀ + z * Real.sqrt v₀)) +
          α * φ (x₀ + z * Real.sqrt v₀) *
            (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
              α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2))) from funext fun z ↦ by
      rw [hψN_deriv z]; ring]
    have hm : AEStronglyMeasurable (fun z ↦ deriv (deriv φ) (x₀ + z * Real.sqrt v₀) +
        2 * α * (deriv φ (x₀ + z * Real.sqrt v₀) * deriv f (x₀ + z * Real.sqrt v₀)) +
        α * φ (x₀ + z * Real.sqrt v₀) * (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
          α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2)) γ :=
      (((hφ2_cont.comp hconn₀).add (continuous_const.mul
        ((hφ1_diff.continuous.comp hconn₀).mul (hf1_cont.comp hconn₀)))).add
        ((continuous_const.mul (hφ_diff.continuous.comp hconn₀)).mul
          ((hf2_cont.comp hconn₀).add (continuous_const.mul
            ((hf1_cont.comp hconn₀).pow 2))))).aestronglyMeasurable
    refine (integrable_exp_alpha_step_mul_bdd α v₀ hf_lip x₀ hm
      (by positivity : 0 ≤ B₂ + 2 * B₁ + 2 * B₀) fun z ↦ ?_).const_mul (1 / 2 : ℝ)
    have ht1 : |deriv (deriv φ) (x₀ + z * Real.sqrt v₀)| ≤ B₂ := hφ2_bd _
    have ht2 : |2 * α * (deriv φ (x₀ + z * Real.sqrt v₀) *
        deriv f (x₀ + z * Real.sqrt v₀))| ≤ 2 * B₁ := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hα0, abs_mul]
      calc 2 * α * (|deriv φ (x₀ + z * Real.sqrt v₀)| * |deriv f (x₀ + z * Real.sqrt v₀)|)
          ≤ 2 * 1 * (B₁ * 1) := by
            gcongr
            · exact hφ1_bd _
            · exact hf.abs_deriv_le_one _
        _ = 2 * B₁ := by ring
    have ht3 : |α * φ (x₀ + z * Real.sqrt v₀) * (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
        α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2)| ≤ 2 * B₀ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hα0]
      calc α * |φ (x₀ + z * Real.sqrt v₀)| * |deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
              α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2|
          ≤ 1 * B₀ * 2 := by
            gcongr
            · exact hφ_bd _
            · exact hpsi_bd _
        _ = 2 * B₀ := by ring
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
  have hibpZ := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    ψZ hψZ_diff hxψZ hdψZ
  have hibpN := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    ψN hψN_diff hxψN hdψN
  have hZ_rew : (∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
      (α * (deriv f (x₀ + z * Real.sqrt v₀) * (z * (2 * Real.sqrt v₀)⁻¹))) ∂γ) =
      ∫ z, z * ψZ z ∂γ :=
    integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [ψZ]; ring)
  have hN_rew : (∫ z, N' v₀ z ∂γ) = ∫ z, z * ψN z ∂γ :=
    integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [N', ψN]; ring)
  rw [hZ_rew, hibpZ] at hZ_diff
  rw [hN_rew, hibpN] at hN_diff
  have hZ_pos := parisiTiltZ_pos (α := α) (v := v₀) hf_lip x₀
  have hZ_eq : Z v₀ = parisiTiltZ α v₀ f x₀ := (parisiTiltZ_def α v₀ f x₀).symm
  have hdiv := hN_diff.div hZ_diff (hZ_eq ▸ hZ_pos.ne')
  have heq_fun : (fun v ↦ tiltStep α v f φ x₀) = fun v ↦ N v / Z v := by
    ext v; rw [tiltStep_def, parisiTiltExpect_def, parisiTiltZ_def, div_eq_inv_mul]
  rw [heq_fun]
  refine hdiv.congr_deriv ?_
  have hi1 : Integrable (fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
      deriv (deriv φ) (x₀ + z * Real.sqrt v₀)) γ :=
    integrable_exp_alpha_step_mul_bdd α v₀ hf_lip x₀
      (hφ2_cont.comp hconn₀).aestronglyMeasurable hB₂ fun z ↦ hφ2_bd _
  have hi2 : Integrable (fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
      (2 * α * (deriv φ (x₀ + z * Real.sqrt v₀) * deriv f (x₀ + z * Real.sqrt v₀)))) γ :=
    integrable_exp_alpha_step_mul_bdd α v₀ hf_lip x₀
      (continuous_const.mul ((hφ1_diff.continuous.comp hconn₀).mul
        (hf1_cont.comp hconn₀))).aestronglyMeasurable
      (by positivity : 0 ≤ 2 * α * B₁) fun z ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hα0, abs_mul]
        calc 2 * α * (|deriv φ (x₀ + z * Real.sqrt v₀)| *
              |deriv f (x₀ + z * Real.sqrt v₀)|)
            ≤ 2 * α * (B₁ * 1) := by
              gcongr
              · exact hφ1_bd _
              · exact hf.abs_deriv_le_one _
          _ = 2 * α * B₁ := by ring
  have hi3 : Integrable (fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
      (α * (φ (x₀ + z * Real.sqrt v₀) * (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
        α * deriv f (x₀ + z * Real.sqrt v₀) ^ 2)))) γ :=
    integrable_exp_alpha_step_mul_bdd α v₀ hf_lip x₀
      (continuous_const.mul ((hφ_diff.continuous.comp hconn₀).mul
        ((hf2_cont.comp hconn₀).add
          (continuous_const.mul ((hf1_cont.comp hconn₀).pow 2))))).aestronglyMeasurable
      (by positivity : 0 ≤ α * B₀ * 2) fun z ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg hα0]
        calc α * (|φ (x₀ + z * Real.sqrt v₀)| * |deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
                α * deriv f (x₀ + z * Real.sqrt v₀) ^ 2|)
            ≤ α * (B₀ * 2) := by
              gcongr
              · exact hφ_bd _
              · exact hpsi_bd _
          _ = α * B₀ * 2 := by ring
  have hI_N : (∫ z, deriv ψN z ∂γ) = (1 / 2 : ℝ) *
      ((∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
          deriv (deriv φ) (x₀ + z * Real.sqrt v₀) ∂γ) +
       2 * α * (∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
         (deriv φ (x₀ + z * Real.sqrt v₀) * deriv f (x₀ + z * Real.sqrt v₀)) ∂γ) +
       α * (∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
         (φ (x₀ + z * Real.sqrt v₀) * (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
           α * deriv f (x₀ + z * Real.sqrt v₀) ^ 2)) ∂γ)) := by
    let g1 := fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
      deriv (deriv φ) (x₀ + z * Real.sqrt v₀)
    let g2 := fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
      (2 * α * (deriv φ (x₀ + z * Real.sqrt v₀) * deriv f (x₀ + z * Real.sqrt v₀)))
    let g3 := fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
      (α * (φ (x₀ + z * Real.sqrt v₀) * (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
        α * deriv f (x₀ + z * Real.sqrt v₀) ^ 2)))
    have hsum1 : (∫ z, deriv ψN z ∂γ) =
        (1 / 2 : ℝ) * ∫ z, (g1 z + g2 z) + g3 z ∂γ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only [g1, g2, g3]; rw [hψN_deriv z]; ring)
    have ha12 : (∫ z, g1 z + g2 z ∂γ) = (∫ z, g1 z ∂γ) + ∫ z, g2 z ∂γ :=
      integral_add hi1 hi2
    have ha123 : (∫ z, (g1 z + g2 z) + g3 z ∂γ) =
        (∫ z, g1 z + g2 z ∂γ) + ∫ z, g3 z ∂γ :=
      integral_add (hi1.add hi2) hi3
    have hc2 : (∫ z, g2 z ∂γ) = 2 * α * ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
        (deriv φ (x₀ + z * Real.sqrt v₀) * deriv f (x₀ + z * Real.sqrt v₀)) ∂γ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [g2]; ring)
    have hc3 : (∫ z, g3 z ∂γ) = α * ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
        (φ (x₀ + z * Real.sqrt v₀) * (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
          α * deriv f (x₀ + z * Real.sqrt v₀) ^ 2)) ∂γ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [g3]; ring)
    rw [hsum1, ha123, ha12, hc2, hc3]
  have hI_Z : (∫ z, deriv ψZ z ∂γ) = (1 / 2 : ℝ) * α *
      ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
        (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
          α * deriv f (x₀ + z * Real.sqrt v₀) ^ 2) ∂γ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by rw [hψZ_deriv z])
  have hN_eq : N v₀ = ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
      φ (x₀ + z * Real.sqrt v₀) ∂γ := rfl
  rw [hI_N, hI_Z, hZ_eq, hN_eq]
  simp only [tiltStep_def, parisiTiltCov_def, parisiTiltExpect_def]
  dsimp only [γ]
  have hZne : parisiTiltZ α v₀ f x₀ ≠ 0 := hZ_pos.ne'
  field_simp [hZne]
  have hcomm : ∀ z : ℝ,
      x₀ + Real.sqrt v₀ * z = x₀ + z * Real.sqrt v₀ := fun z ↦ by ring
  simp only [hcomm]
  ring

private lemma continuousWithinAt_tiltStep_var_zero {α : ℝ} (hα0 : 0 ≤ α)
    {f φ : ℝ → ℝ} (hf_lip : ∀ a b, |f a - f b| ≤ |a - b|) (hf_cont : Continuous f)
    (hφ_cont : Continuous φ) {B₀ : ℝ} (hφ_bd : ∀ y, |φ y| ≤ B₀) (x₀ : ℝ) :
    ContinuousWithinAt (fun v ↦ tiltStep α v f φ x₀) (Set.Ici 0) 0 := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hexp_bd : ∀ {v : ℝ}, v ≤ 1 → ∀ z,
      Real.exp (α * f (x₀ + z * Real.sqrt v)) ≤
        Real.exp (α * |f x₀|) * Real.exp (α * |z|) := by
    intro v hv z
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hd := hf_lip (x₀ + z * Real.sqrt v) x₀
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
    have h1 : f (x₀ + z * Real.sqrt v) - f x₀ ≤ |z| :=
      (le_abs_self _).trans (hd.trans (mul_le_of_le_one_right (abs_nonneg z)
        (Real.sqrt_le_one.mpr hv)))
    nlinarith [le_abs_self (f x₀), hα0]
  have hZ_cont : ContinuousWithinAt (fun v ↦ parisiTiltZ α v f x₀) (Set.Ici 0) 0 := by
    have heq : (fun v ↦ parisiTiltZ α v f x₀) =
        fun v ↦ ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) ∂γ := funext fun v ↦ rfl
    rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ Real.exp (α * |f x₀|) * Real.exp (α * |z|))
      (Eventually.of_forall fun v ↦ (integrable_exp_alpha_step hf_lip x₀
        (α := α) (v := v)).aestronglyMeasurable)
      (eventually_nhdsWithin_of_eventually_nhds
        (eventually_of_mem (Iic_mem_nhds one_pos) fun v hv ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hexp_bd hv z))
      ((integrable_exp_mul_abs_gaussianReal α).const_mul _)
      (ae_of_all _ fun z ↦ (Real.continuous_exp.comp (continuous_const.mul (hf_cont.comp
        (continuous_const.add
          (continuous_const.mul Real.continuous_sqrt))))).continuousWithinAt)
  have hN_cont : ContinuousWithinAt (fun v ↦
      ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) *
        φ (x₀ + z * Real.sqrt v) ∂γ) (Set.Ici 0) 0 := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ |B₀| * (Real.exp (α * |f x₀|) * Real.exp (α * |z|)))
      (Eventually.of_forall fun v ↦
        ((integrable_exp_alpha_step hf_lip x₀
            (α := α) (v := v)).aestronglyMeasurable.mul
          (hφ_cont.comp (continuous_const.add
            (continuous_id.mul continuous_const))).aestronglyMeasurable))
      (eventually_nhdsWithin_of_eventually_nhds
        (eventually_of_mem (Iic_mem_nhds one_pos) fun v hv ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm |B₀|]
          exact mul_le_mul (hexp_bd hv z) ((hφ_bd _).trans (le_abs_self B₀))
            (abs_nonneg _) (by positivity)))
      ((integrable_exp_mul_abs_gaussianReal α).const_mul _ |>.const_mul _)
      (ae_of_all _ fun z ↦ ((Real.continuous_exp.comp (continuous_const.mul
        (hf_cont.comp (continuous_const.add
          (continuous_const.mul Real.continuous_sqrt))))).mul
        (hφ_cont.comp (continuous_const.add
          (continuous_const.mul Real.continuous_sqrt)))).continuousWithinAt)
  have heq : (fun v ↦ tiltStep α v f φ x₀) = fun v ↦
      (parisiTiltZ α v f x₀)⁻¹ *
        ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * φ (x₀ + z * Real.sqrt v) ∂γ :=
    funext fun v ↦ by rw [tiltStep_def, parisiTiltExpect_def]
  rw [heq]
  exact ((hZ_cont.inv₀ (parisiTiltZ_pos hf_lip x₀).ne').mul hN_cont)

theorem abs_tiltStep_var_sub_le {α M v₁ v₂ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) {f φ : ℝ → ℝ} (hf : HasParisiBounds M f)
    (hφ_diff : Differentiable ℝ φ) (hφ1_diff : Differentiable ℝ (deriv φ))
    (hφ2_cont : Continuous (deriv (deriv φ)))
    {B₀ B₁ B₂ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hφ_bd : ∀ y, |φ y| ≤ B₀) (hφ1_bd : ∀ y, |deriv φ y| ≤ B₁)
    (hφ2_bd : ∀ y, |deriv (deriv φ) y| ≤ B₂) (x₀ : ℝ) :
    |tiltStep α v₁ f φ x₀ - tiltStep α v₂ f φ x₀| ≤
      ((1 / 2 : ℝ) * B₂ + B₁ + B₀) * |v₁ - v₂| := by
  have hf_lip := hf.lipschitz_one
  have hf_cont : Continuous f := hf.contDiff.continuous
  have hf2_cd : ContDiff ℝ 2 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff).2.2
  have hf1_cont : Continuous (deriv f) := hf2_cd.continuous
  have hf2_cont : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf2_cd).2.2.continuous
  have hf2_bd : ∀ y, |deriv (deriv f) y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hf.deriv2_nonneg y)]
    linarith [hf.deriv2_le_one_sub_sq y, sq_nonneg (deriv f y)]
  let C : ℝ := (1 / 2 : ℝ) * B₂ + B₁ + B₀
  have hC_nn : 0 ≤ C := by positivity
  have h_lt : ∀ a b : ℝ, 0 ≤ a → a < b →
      |tiltStep α b f φ x₀ - tiltStep α a f φ x₀| ≤ C * (b - a) := by
    intro a b ha hab
    have hcont : ContinuousOn (fun v ↦ tiltStep α v f φ x₀) (Set.Icc a b) := by
      intro v hv
      rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
      · rcases eq_or_lt_of_le ha with rfl | ha_pos
        · exact (continuousWithinAt_tiltStep_var_zero hα0 hf_lip hf_cont
            hφ_diff.continuous hφ_bd x₀).mono Set.Icc_subset_Ici_self
        · exact (hasDerivAt_tiltStep_var_pos hα0 hα1 hf hφ_diff hφ1_diff hφ2_cont
            hB₀ hB₁ hB₂ hφ_bd hφ1_bd hφ2_bd ha_pos x₀).continuousAt.continuousWithinAt
      · exact (hasDerivAt_tiltStep_var_pos hα0 hα1 hf hφ_diff hφ1_diff hφ2_cont
          hB₀ hB₁ hB₂ hφ_bd hφ1_bd hφ2_bd (ha.trans_lt hv_pos)
          x₀).continuousAt.continuousWithinAt
    let D : ℝ → ℝ := fun v ↦ (1 / 2 : ℝ) *
      (tiltStep α v f (deriv (deriv φ)) x₀ +
        2 * α * tiltStep α v f (fun y ↦ deriv φ y * deriv f y) x₀ +
        α * parisiTiltCov α v f x₀ (fun z ↦ φ (x₀ + z * Real.sqrt v))
          (fun z ↦ deriv (deriv f) (x₀ + z * Real.sqrt v) +
            α * (deriv f (x₀ + z * Real.sqrt v)) ^ 2))
    have hderiv : ∀ v ∈ Set.Ioo a b,
        HasDerivAt (fun w ↦ tiltStep α w f φ x₀) (D v) v :=
      fun v hv ↦ hasDerivAt_tiltStep_var_pos hα0 hα1 hf hφ_diff hφ1_diff hφ2_cont
        hB₀ hB₁ hB₂ hφ_bd hφ1_bd hφ2_bd (ha.trans_lt hv.1) x₀
    obtain ⟨ξ, _, hξ_eq⟩ := exists_hasDerivAt_eq_slope
      (fun w ↦ tiltStep α w f φ x₀) D hab hcont hderiv
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hξ_eq
    have hD_bd : |D ξ| ≤ C := by
      have h1 : |tiltStep α ξ f (deriv (deriv φ)) x₀| ≤ B₂ :=
        abs_tiltStep_le hf_lip hφ2_cont hB₂ hφ2_bd x₀
      have h2 : |tiltStep α ξ f (fun y ↦ deriv φ y * deriv f y) x₀| ≤ B₁ :=
        abs_tiltStep_le hf_lip (hφ1_diff.continuous.mul hf1_cont) hB₁
          (fun y ↦ by
            dsimp only [Pi.mul_apply]; rw [abs_mul]
            calc |deriv φ y| * |deriv f y| ≤ B₁ * 1 :=
                  mul_le_mul (hφ1_bd y) (hf.abs_deriv_le_one y) (abs_nonneg _) hB₁
              _ = B₁ := mul_one _) x₀
      have hpsi01 : ∀ y, |deriv (deriv f) y + α * deriv f y ^ 2| ≤ 1 := fun y ↦ by
        have hnn : 0 ≤ deriv (deriv f) y + α * deriv f y ^ 2 :=
          add_nonneg (hf.deriv2_nonneg y) (mul_nonneg hα0 (sq_nonneg _))
        rw [abs_of_nonneg hnn]
        nlinarith [hf.deriv2_le_one_sub_sq y, sq_nonneg (deriv f y)]
      have hpsi_cont : Continuous fun y ↦ deriv (deriv f) y + α * deriv f y ^ 2 :=
        hf2_cont.add (continuous_const.mul (hf1_cont.pow 2))
      have hφpsi_cont : Continuous
          fun y ↦ φ y * (deriv (deriv f) y + α * deriv f y ^ 2) :=
        hφ_diff.continuous.mul hpsi_cont
      have h3 : |parisiTiltCov α ξ f x₀ (fun z ↦ φ (x₀ + z * Real.sqrt ξ))
            (fun z ↦ deriv (deriv f) (x₀ + z * Real.sqrt ξ) +
              α * (deriv f (x₀ + z * Real.sqrt ξ)) ^ 2)| ≤ 2 * B₀ := by
        rw [parisiTiltCov_def]
        have he1 : |parisiTiltExpect α ξ f x₀
            (fun z ↦ φ (x₀ + z * Real.sqrt ξ) *
              (deriv (deriv f) (x₀ + z * Real.sqrt ξ) +
                α * (deriv f (x₀ + z * Real.sqrt ξ)) ^ 2))| ≤ B₀ := by
          rw [← tiltStep_def α ξ f
            (fun y ↦ φ y * (deriv (deriv f) y + α * deriv f y ^ 2)) x₀]
          exact abs_tiltStep_le hf_lip hφpsi_cont hB₀
            (fun y ↦ by
              rw [abs_mul]
              exact (mul_le_mul (hφ_bd y) (hpsi01 y) (abs_nonneg _) hB₀).trans_eq
                (mul_one _))
            x₀
        have he2 : |parisiTiltExpect α ξ f x₀ (fun z ↦ φ (x₀ + z * Real.sqrt ξ))| ≤
            B₀ := by
          rw [← tiltStep_def]; exact abs_tiltStep_le hf_lip hφ_diff.continuous hB₀ hφ_bd x₀
        have he3 : |parisiTiltExpect α ξ f x₀
            (fun z ↦ deriv (deriv f) (x₀ + z * Real.sqrt ξ) +
              α * (deriv f (x₀ + z * Real.sqrt ξ)) ^ 2)| ≤ 1 := by
          rw [← tiltStep_def α ξ f (fun y ↦ deriv (deriv f) y + α * deriv f y ^ 2) x₀]
          exact abs_tiltStep_le hf_lip hpsi_cont zero_le_one hpsi01 x₀
        have he_prod : |parisiTiltExpect α ξ f x₀ (fun z ↦ φ (x₀ + z * Real.sqrt ξ)) *
            parisiTiltExpect α ξ f x₀ (fun z ↦ deriv (deriv f) (x₀ + z * Real.sqrt ξ) +
              α * (deriv f (x₀ + z * Real.sqrt ξ)) ^ 2)| ≤ B₀ := by
          rw [abs_mul]
          exact (mul_le_mul he2 he3 (abs_nonneg _) hB₀).trans_eq (mul_one _)
        exact (abs_sub _ _).trans (by linarith)
      have he_abs : |D ξ| ≤ (1 / 2 : ℝ) * (B₂ + 2 * B₁ + 2 * B₀) := by
        dsimp only [D]
        rw [abs_mul, abs_of_nonneg (by norm_num)]
        have ht1 : |tiltStep α ξ f (deriv (deriv φ)) x₀ +
            2 * α * tiltStep α ξ f (fun y ↦ deriv φ y * deriv f y) x₀| ≤
            B₂ + 2 * B₁ := by
          refine (abs_add_le _ _).trans (add_le_add h1 ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hα0]
          calc 2 * α * |tiltStep α ξ f (fun y ↦ deriv φ y * deriv f y) x₀|
              ≤ 2 * 1 * B₁ := mul_le_mul
                (mul_le_mul_of_nonneg_left hα1 zero_le_two) h2 (abs_nonneg _) (by positivity)
            _ = 2 * B₁ := by ring
        have ht2 : |α * parisiTiltCov α ξ f x₀ (fun z ↦ φ (x₀ + z * Real.sqrt ξ))
            (fun z ↦ deriv (deriv f) (x₀ + z * Real.sqrt ξ) +
              α * (deriv f (x₀ + z * Real.sqrt ξ)) ^ 2)| ≤ 2 * B₀ := by
          rw [abs_mul, abs_of_nonneg hα0]
          exact (mul_le_mul hα1 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add ht1 ht2)) (by norm_num)
      dsimp only [C]; linarith
    calc |tiltStep α b f φ x₀ - tiltStep α a f φ x₀| = |D ξ * (b - a)| := by
          rw [hξ_eq]
      _ = |D ξ| * (b - a) := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hab.le)]
      _ ≤ C * (b - a) := mul_le_mul_of_nonneg_right hD_bd (sub_nonneg.mpr hab.le)
  rcases lt_trichotomy v₁ v₂ with h | rfl | h
  · rw [abs_sub_comm (tiltStep α v₁ f φ x₀), abs_sub_comm v₁ v₂,
      abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact h_lt v₁ v₂ hv₁ h
  · simp
  · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact h_lt v₂ v₁ hv₂ h

end ParisiTiltVar

end ProbabilityTheory
