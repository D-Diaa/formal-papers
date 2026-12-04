/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.LogSobolev.HolleyStroock
public import PaperLib.Probability.Concentration.TorusLogSobolev.HeatSemigroup

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Density

/-!
# Torus Logarithmic Sobolev Inequalities, Holley–Stroock Transfer, and KL–Fisher Bounds

This module defines the logarithmic Sobolev inequality `IsTorusLogSobolev` on the $d$-dimensional
Euclidean quotient torus `Dynamics.EuclideanTorus d` (with Fisher-information factor `4 * κ`),
proves its foundational structural properties, and develops Holley–Stroock transfer and relative
Fisher-information bounds:

1. **Structural properties**: monotonicity `.mono`, dimension-`0` triviality
   `isTorusLogSobolev_of_subsingleton`, nonnegativity `.nonneg` under `[NeZero d]`, and smooth
   test-function reduction `.of_smooth` via `euclideanTorusHeatSemigroup`.
2. **Holley–Stroock bounded perturbation transfer**: `.tilted` on `ρ.tilted V` via
   `MeasureTheory.Measure.entropy_tilted_le_div`.
3. **Relative-entropy / Fisher-information bounds**: `.klDiv_le_of_density` for `C¹` positive
   densities and `.klDiv_le_of_hasTorusWeakGrad` for continuous positive densities with weak
   gradients, proved by heat-semigroup smoothing and `L²` convergence.
4. **Non-vacuity witnesses**: `isTorusLogSobolev_euclideanTorusHaar_zero`, the explicit Fourier
   mode `cosMode` with exact gradient and Laplacian eigenfunction identity, and
   `not_isTorusLogSobolev_euclideanTorusHaar_neg`.

## Main declarations

* `PaperLib.ProbabilityTheory.IsTorusLogSobolev`,
  `PaperLib.ProbabilityTheory.isTorusLogSobolev_def`,
  `PaperLib.ProbabilityTheory.isTorusLogSobolev_iff`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.mono`,
  `PaperLib.ProbabilityTheory.isTorusLogSobolev_of_subsingleton`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.nonneg`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.of_smooth`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.tilted`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.klDiv_le_of_density`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.klDiv_le_of_hasTorusWeakGrad`.
* `PaperLib.ProbabilityTheory.isTorusLogSobolev_euclideanTorusHaar_zero`,
  `PaperLib.ProbabilityTheory.cosMode`,
  `PaperLib.ProbabilityTheory.cosMode_mk`, `PaperLib.ProbabilityTheory.isTorusContDiff_cosMode`,
  `PaperLib.ProbabilityTheory.torusGrad_cosMode_mk`,
  `PaperLib.ProbabilityTheory.euclideanTorusLaplacian_cosMode`,
  `PaperLib.ProbabilityTheory.not_isTorusLogSobolev_euclideanTorusHaar_neg`.
-/

public section

noncomputable section

open Complex Filter Function InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Torus Log-Sobolev Inequality, Holley–Stroock, and KL–Fisher Bounds -/

section TorusLogSobolev

variable {d : ℕ}

/-- A measure `ρ` on `Dynamics.EuclideanTorus d` satisfies the **torus logarithmic Sobolev
inequality** with constant `κ` if `Ent_ρ(f²) ≤ 4 κ ∫ ‖∇f‖² dρ` for every `C¹` function `f`.
Here `4 κ` matches `ℋ(f² ρ | ρ) ≤ κ ℐ(f² ρ | ρ)` where `ℐ(f² ρ | ρ) = 4 ∫ ‖∇f‖² dρ`. -/
@[expose] def IsTorusLogSobolev (ρ : Measure (Dynamics.EuclideanTorus d)) (κ : ℝ) : Prop :=
  ∀ f : Dynamics.EuclideanTorus d → ℝ, IsTorusContDiff 1 f →
    ρ.entropy (fun z ↦ f z ^ 2) ≤ 4 * κ * ∫ z, ‖torusGrad f z‖ ^ 2 ∂ρ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsTorusLogSobolev`. -/
lemma isTorusLogSobolev_def (ρ : Measure (Dynamics.EuclideanTorus d)) (κ : ℝ) :
    IsTorusLogSobolev ρ κ =
      (∀ f : Dynamics.EuclideanTorus d → ℝ, IsTorusContDiff 1 f →
        ρ.entropy (fun z ↦ f z ^ 2) ≤ 4 * κ * ∫ z, ‖torusGrad f z‖ ^ 2 ∂ρ) := rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsTorusLogSobolev`. -/
lemma isTorusLogSobolev_iff (ρ : Measure (Dynamics.EuclideanTorus d)) (κ : ℝ) :
    IsTorusLogSobolev ρ κ ↔
      ∀ f : Dynamics.EuclideanTorus d → ℝ, IsTorusContDiff 1 f →
        ρ.entropy (fun z ↦ f z ^ 2) ≤ 4 * κ * ∫ z, ‖torusGrad f z‖ ^ 2 ∂ρ := Iff.rfl

/-- Monotonicity of `IsTorusLogSobolev` in the constant `κ`. -/
theorem IsTorusLogSobolev.mono {ρ : Measure (Dynamics.EuclideanTorus d)} {κ κ' : ℝ}
    (h : IsTorusLogSobolev ρ κ) (hκ : κ ≤ κ') : IsTorusLogSobolev ρ κ' := fun f hf ↦
  (h f hf).trans
    (mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- In dimension `0`, every probability measure on `Dynamics.EuclideanTorus 0` satisfies
`IsTorusLogSobolev ρ κ` for every real `κ`. -/
theorem isTorusLogSobolev_of_subsingleton (ρ : Measure (Dynamics.EuclideanTorus 0))
    [IsProbabilityMeasure ρ] (κ : ℝ) : IsTorusLogSobolev ρ κ := by
  intro f _
  have hf_const : (fun z : Dynamics.EuclideanTorus 0 ↦ f z ^ 2) = fun _ ↦ f 0 ^ 2 :=
    funext fun z ↦ by rw [Subsingleton.elim z 0]
  have hg0 : ∀ z : Dynamics.EuclideanTorus 0, torusGrad f z = 0 := fun _ ↦ Subsingleton.elim _ _
  rw [hf_const, Measure.entropy_const]
  simp [hg0]

private def fourierCosMode (d : ℕ) [NeZero d] (k : ℕ) (z : Dynamics.EuclideanTorus d) : ℝ :=
  (UnitAddTorus.mFourier (Pi.single ⟨0, NeZero.pos d⟩ (k : ℤ))
    (Dynamics.euclideanTorusHomeomorphUnitAddTorus d z)).re

private def fourierSinMode (d : ℕ) [NeZero d] (k : ℕ) (z : Dynamics.EuclideanTorus d) : ℝ :=
  (UnitAddTorus.mFourier (Pi.single ⟨0, NeZero.pos d⟩ (k : ℤ))
    (Dynamics.euclideanTorusHomeomorphUnitAddTorus d z)).im

private lemma fourierMode_comp_mk (d : ℕ) [NeZero d] (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier (Pi.single ⟨0, NeZero.pos d⟩ (k : ℤ))
        (Dynamics.euclideanTorusHomeomorphUnitAddTorus d (Dynamics.euclideanTorusMk d x)) =
      Complex.exp (↑(2 * π * (k : ℝ) * x.ofLp ⟨0, NeZero.pos d⟩) * Complex.I) := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  change (∏ j : Fin d, fourier ((Pi.single i₀ (k : ℤ) : Fin d → ℤ) j)
      (Dynamics.euclideanTorusHomeomorphUnitAddTorus d (Dynamics.euclideanTorusMk d x) j)) = _
  rw [Finset.prod_eq_single i₀
    (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun h ↦ absurd (Finset.mem_univ i₀) h)]
  rw [Pi.single_eq_same, Dynamics.euclideanTorusHomeomorphUnitAddTorus_mk, fourier_coe_apply]
  congr 1
  push_cast
  ring

private lemma fourierCosMode_mk (d : ℕ) [NeZero d] (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierCosMode d k (Dynamics.euclideanTorusMk d x) =
      Real.cos (2 * π * (k : ℝ) * x.ofLp ⟨0, NeZero.pos d⟩) := by
  rw [fourierCosMode, fourierMode_comp_mk]
  exact Complex.exp_ofReal_mul_I_re _

private lemma fourierSinMode_mk (d : ℕ) [NeZero d] (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierSinMode d k (Dynamics.euclideanTorusMk d x) =
      Real.sin (2 * π * (k : ℝ) * x.ofLp ⟨0, NeZero.pos d⟩) := by
  rw [fourierSinMode, fourierMode_comp_mk]
  exact Complex.exp_ofReal_mul_I_im _

private lemma entropy_sq_ge_of_abs_le_one {ρ : Measure (Dynamics.EuclideanTorus d)}
    [IsProbabilityMeasure ρ] {K : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ‖t * Real.log t‖ ≤ K)
    {φ : Dynamics.EuclideanTorus d → ℝ} (hφc : Continuous φ) (hφ1 : ∀ z, |φ z| ≤ 1) :
    -(K + 1) ≤ ρ.entropy (fun z ↦ φ z ^ 2) := by
  have hsq_le : ∀ z, φ z ^ 2 ∈ Icc (0 : ℝ) 1 := fun z ↦
    ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr (hφ1 z)⟩
  have h1 : -K ≤ ∫ z, φ z ^ 2 * Real.log (φ z ^ 2) ∂ρ := by
    have hnorm : ‖∫ z, φ z ^ 2 * Real.log (φ z ^ 2) ∂ρ‖ ≤ K :=
      (norm_integral_le_of_norm_le_const (C := K) (.of_forall fun z ↦ hK _ (hsq_le z))).trans_eq
        (by simp)
    linarith [neg_abs_le (∫ z, φ z ^ 2 * Real.log (φ z ^ 2) ∂ρ),
      Real.norm_eq_abs (∫ z, φ z ^ 2 * Real.log (φ z ^ 2) ∂ρ)]
  have h2 : ∫ z, φ z ^ 2 ∂ρ ≤ 1 :=
    (integral_mono ((hφc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const 1) fun z ↦ (hsq_le z).2).trans_eq (by simp)
  have h20 : 0 ≤ ∫ z, φ z ^ 2 ∂ρ := integral_nonneg fun _ ↦ sq_nonneg _
  have hlog : (∫ z, φ z ^ 2 ∂ρ) * Real.log (∫ z, φ z ^ 2 ∂ρ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h20 (Real.log_nonpos h20 h2)
  rw [Measure.entropy_def]
  linarith

/-- For `NeZero d`, any probability measure satisfying `IsTorusLogSobolev ρ κ` has `0 ≤ κ`. -/
theorem IsTorusLogSobolev.nonneg [NeZero d] {ρ : Measure (Dynamics.EuclideanTorus d)}
    [IsProbabilityMeasure ρ] {κ : ℝ} (hLSI : IsTorusLogSobolev ρ κ) : 0 ≤ κ := by
  by_contra hκ_neg
  push Not at hκ_neg
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hL_norm : ‖L‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · rw [one_mul, Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i₀).trans_eq' rfl
    · have h1 : L (EuclideanSpace.single i₀ (1 : ℝ)) = 1 := by simp [L]
      have hn : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by simp
      simpa [h1, hn] using L.le_opNorm (EuclideanSpace.single i₀ (1 : ℝ))
  have hL_grad (a : ℝ) (θ θ' : ℝ → ℝ) (hdθ : ∀ t, HasDerivAt θ (θ' t) t)
      (x : EuclideanSpace ℝ (Fin d)) :
      ‖∇ (fun y ↦ θ (a * L y)) x‖ = |a| * |θ' (a * L x)| := by
    have hd := (hdθ (a * L x)).comp_hasFDerivAt x (L.hasFDerivAt.const_mul a)
    rw [TauCeti.norm_gradient_eq_norm_fderiv,
      show (fun y ↦ θ (a * L y)) = θ ∘ fun y ↦ a * L y from rfl, hd.fderiv, smul_smul,
      norm_smul, hL_norm, mul_one, Real.norm_eq_abs, abs_mul, mul_comm]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have hstep (k : ℕ) : (2 * π * ((k : ℝ) + 1)) ^ 2 * (-4 * κ) ≤ 2 * (K + 1) := by
    let n := k + 1
    let a : ℝ := 2 * π * (n : ℝ)
    have hcos_cd : IsTorusContDiff 1 (fourierCosMode d n) := by
      rw [isTorusContDiff_iff]
      have heq : fourierCosMode d n ∘ Dynamics.euclideanTorusMk d =
          fun x ↦ Real.cos (a * L x) := funext fun x ↦ by
        simp [fourierCosMode_mk, a, L, i₀, mul_assoc]
      rw [heq]
      exact Real.contDiff_cos.comp (contDiff_const.mul L.contDiff)
    have hsin_cd : IsTorusContDiff 1 (fourierSinMode d n) := by
      rw [isTorusContDiff_iff]
      have heq : fourierSinMode d n ∘ Dynamics.euclideanTorusMk d =
          fun x ↦ Real.sin (a * L x) := funext fun x ↦ by
        simp [fourierSinMode_mk, a, L, i₀, mul_assoc]
      rw [heq]
      exact Real.contDiff_sin.comp (contDiff_const.mul L.contDiff)
    have hcos_ent_low : -(K + 1) ≤ ρ.entropy (fun z ↦ fourierCosMode d n z ^ 2) :=
      entropy_sq_ge_of_abs_le_one hK hcos_cd.continuous fun z ↦ by
        obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
        rw [fourierCosMode_mk]
        exact Real.abs_cos_le_one _
    have hsin_ent_low : -(K + 1) ≤ ρ.entropy (fun z ↦ fourierSinMode d n z ^ 2) :=
      entropy_sq_ge_of_abs_le_one hK hsin_cd.continuous fun z ↦ by
        obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
        rw [fourierSinMode_mk]
        exact Real.abs_sin_le_one _
    have hgrad_sum : ∀ z, ‖torusGrad (fourierCosMode d n) z‖ ^ 2 +
        ‖torusGrad (fourierSinMode d n) z‖ ^ 2 = a ^ 2 := fun z ↦ by
      obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
      rw [torusGrad_mk, torusGrad_mk]
      have hc : fourierCosMode d n ∘ Dynamics.euclideanTorusMk d = fun y ↦ Real.cos (a * L y) :=
        funext fun y ↦ by simp [fourierCosMode_mk, a, L, i₀, mul_assoc]
      have hs : fourierSinMode d n ∘ Dynamics.euclideanTorusMk d = fun y ↦ Real.sin (a * L y) :=
        funext fun y ↦ by simp [fourierSinMode_mk, a, L, i₀, mul_assoc]
      rw [hc, hs, hL_grad a Real.cos (fun t ↦ -Real.sin t) (fun t ↦ Real.hasDerivAt_cos t) x,
        hL_grad a Real.sin Real.cos Real.hasDerivAt_sin x]
      rw [abs_neg, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, ← mul_add,
        Real.sin_sq_add_cos_sq, mul_one]
    have hlsi_c := hLSI (fourierCosMode d n) hcos_cd
    have hlsi_s := hLSI (fourierSinMode d n) hsin_cd
    have hint_c : Integrable (fun z ↦ ‖torusGrad (fourierCosMode d n) z‖ ^ 2) ρ :=
      ((continuous_torusGrad hcos_cd).norm.pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint_s : Integrable (fun z ↦ ‖torusGrad (fourierSinMode d n) z‖ ^ 2) ρ :=
      ((continuous_torusGrad hsin_cd).norm.pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hsum_int : (∫ z, ‖torusGrad (fourierCosMode d n) z‖ ^ 2 ∂ρ) +
        ∫ z, ‖torusGrad (fourierSinMode d n) z‖ ^ 2 ∂ρ = a ^ 2 := by
      rw [← integral_add hint_c hint_s]
      simp_rw [hgrad_sum]
      simp
    have ha_eq : a = 2 * π * ((k : ℝ) + 1) := by dsimp [a, n]; push_cast; ring
    rw [← ha_eq]
    nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (K + 1) / (-4 * κ))
  have hk_ge : (k : ℝ) ≤ (2 * π * ((k : ℝ) + 1)) ^ 2 := by
    have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
    have h1 : ((k : ℝ) + 1) ≤ 2 * π * ((k : ℝ) + 1) := by nlinarith
    nlinarith [sq_nonneg ((k : ℝ) + 1)]
  have hpos : 0 < -4 * κ := by linarith
  have hlt := ((div_lt_iff₀ hpos).mp hk).trans_le (mul_le_mul_of_nonneg_right hk_ge hpos.le)
  linarith [hstep k]

/-- **Smooth reduction for `IsTorusLogSobolev`**: to prove `IsTorusLogSobolev ρ κ` for a finite
Borel measure `ρ`, it suffices to prove it for all `C^∞` functions (`IsTorusContDiff ∞`). -/
theorem IsTorusLogSobolev.of_smooth {ρ : Measure (Dynamics.EuclideanTorus d)} [IsFiniteMeasure ρ]
    {κ : ℝ} (hsmooth : ∀ f : Dynamics.EuclideanTorus d → ℝ, IsTorusContDiff ∞ f →
      ρ.entropy (fun z ↦ f z ^ 2) ≤ 4 * κ * ∫ z, ‖torusGrad f z‖ ^ 2 ∂ρ) :
    IsTorusLogSobolev ρ κ := by
  intro f hf
  let f_t : ℝ → Dynamics.EuclideanTorus d → ℝ := fun t ↦ euclideanTorusHeatSemigroup t f
  have hstep : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ρ.entropy (fun z ↦ f_t t z ^ 2) ≤ 4 * κ * ∫ z, ‖torusGrad (f_t t) z‖ ^ 2 ∂ρ :=
    eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
      hsmooth (f_t t)
        (isTorusContDiff_euclideanTorusHeatSemigroup ht hf.integrable_euclideanTorusHaar)
  have hf_cont := hf.continuous
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.bddAbove_image hf_cont.abs.continuousOn
  have hf_bdd : ∀ z, |f z| ≤ max M₀ 0 := fun z ↦
    (hM₀ ⟨z, mem_univ z, rfl⟩).trans (le_max_left _ _)
  have hft_bdd : ∀ t > 0, ∀ z, |f_t t z| ≤ max M₀ 0 := fun t ht z ↦
    abs_le.mpr ⟨le_euclideanTorusHeatSemigroup_of_le ht hf.integrable_euclideanTorusHaar
        (fun w ↦ (abs_le.mp (hf_bdd w)).1) z,
      euclideanTorusHeatSemigroup_le_of_le ht hf.integrable_euclideanTorusHaar
        (fun w ↦ (abs_le.mp (hf_bdd w)).2) z⟩
  have hg_cont := continuous_torusGrad hf
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.bddAbove_image hg_cont.norm.continuousOn
  have hg_bdd : ∀ z, ‖torusGrad f z‖ ≤ max M₁ 0 := fun z ↦
    (hM₁ ⟨z, mem_univ z, rfl⟩).trans (le_max_left _ _)
  have hgt_bdd : ∀ t > 0, ∀ z, ‖torusGrad (f_t t) z‖ ≤ max M₁ 0 := fun t ht z ↦ by
    rw [torusGrad_euclideanTorusHeatSemigroup_eq ht (HasTorusWeakGrad.of_isTorusContDiff hf) z]
    exact norm_euclideanTorusHeatSemigroup_le ht hg_bdd z
  have ht_f := Metric.tendstoUniformly_iff.mp (tendstoUniformly_euclideanTorusHeatSemigroup hf_cont)
  have ht_g := Metric.tendstoUniformly_iff.mp (tendstoUniformly_euclideanTorusHeatSemigroup hg_cont)
  have hf_lim : ∀ z, Tendsto (fun t ↦ f_t t z) (𝓝[>] 0) (𝓝 (f z)) := fun z ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ (ht_f ε hε).mono fun t ht ↦ by
      rw [dist_comm]; exact ht z
  have hg_lim : ∀ z, Tendsto (fun t ↦ torusGrad (f_t t) z) (𝓝[>] 0) (𝓝 (torusGrad f z)) :=
    fun z ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
      ((ht_g ε hε).and self_mem_nhdsWithin).mono fun t ⟨ht, ht0⟩ ↦ by
        rw [torusGrad_euclideanTorusHeatSemigroup_eq ht0 (HasTorusWeakGrad.of_isTorusContDiff hf) z,
          dist_comm]
        exact ht z
  obtain ⟨Kml, hKml⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := (max M₀ 0) ^ 2)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
  have hlim_ent : Tendsto (fun t ↦ ρ.entropy (fun z ↦ f_t t z ^ 2)) (𝓝[>] 0)
      (𝓝 (ρ.entropy (fun z ↦ f z ^ 2))) := by
    simp_rw [Measure.entropy_def]
    refine (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Kml) ?_ ?_
      (integrable_const Kml) ?_).sub (Real.continuous_mul_log.continuousAt.tendsto.comp
        (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (max M₀ 0) ^ 2) ?_ ?_
          (integrable_const _) ?_))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (Real.continuous_mul_log.comp
        ((isTorusContDiff_euclideanTorusHeatSemigroup ht
          hf.integrable_euclideanTorusHaar).continuous.pow 2)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact .of_forall fun z ↦ hKml _ ⟨sq_nonneg _, by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hft_bdd t ht z) 2⟩
    · exact .of_forall fun z ↦ Real.continuous_mul_log.continuousAt.tendsto.comp ((hf_lim z).pow 2)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact ((isTorusContDiff_euclideanTorusHeatSemigroup ht
        hf.integrable_euclideanTorusHaar).continuous.pow 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact .of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hft_bdd t ht z) 2
    · exact .of_forall fun z ↦ (hf_lim z).pow 2
  have hlim_en : Tendsto (fun t ↦ 4 * κ * ∫ z, ‖torusGrad (f_t t) z‖ ^ 2 ∂ρ) (𝓝[>] 0)
      (𝓝 (4 * κ * ∫ z, ‖torusGrad f z‖ ^ 2 ∂ρ)) :=
    (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (max M₁ 0) ^ 2)
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
        ((continuous_torusGrad ((isTorusContDiff_euclideanTorusHeatSemigroup ht
          hf.integrable_euclideanTorusHaar).of_le (by simp))).norm.pow 2).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ .of_forall fun z ↦ by
        dsimp only [Pi.pow_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgt_bdd t ht z) 2)
      (integrable_const _) (.of_forall fun z ↦ (hg_lim z).norm.pow 2)).const_mul _
  exact le_of_tendsto_of_tendsto hlim_ent hlim_en hstep

/-- **Holley–Stroock bounded perturbation theorem on the torus**: if `ρ` satisfies
`IsTorusLogSobolev ρ κ` (`0 ≤ κ`) and `V : Dynamics.EuclideanTorus d → ℝ` satisfies
`∀ᵐ z ∂ρ, V z ∈ Set.Icc a b`, then `ρ.tilted V` satisfies
`IsTorusLogSobolev (ρ.tilted V) (Real.exp (b - a) * κ)`. -/
theorem IsTorusLogSobolev.tilted {ρ : Measure (Dynamics.EuclideanTorus d)} [IsProbabilityMeasure ρ]
    {κ : ℝ} (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 ≤ κ)
    {V : Dynamics.EuclideanTorus d → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V ρ) (hV : ∀ᵐ z ∂ρ, V z ∈ Icc a b) :
    IsTorusLogSobolev (ρ.tilted V) (Real.exp (b - a) * κ) := by
  have hexp : Integrable (fun z ↦ Real.exp (V z)) ρ :=
    (integrable_const (Real.exp b)).mono' (Real.continuous_exp.comp_aestronglyMeasurable hVm)
      (hV.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr hz.2)
  have hZ_pos : 0 < ∫ z, Real.exp (V z) ∂ρ := integral_exp_pos hexp
  have : IsProbabilityMeasure (ρ.tilted V) := isProbabilityMeasure_tilted hexp
  intro f hf
  have hf2 : Integrable (fun z ↦ f z ^ 2) ρ :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf2log : Integrable (fun z ↦ f z ^ 2 * Real.log (f z ^ 2)) ρ :=
    (Real.continuous_mul_log.comp (hf.continuous.pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hdg_t : Integrable (fun z ↦ ‖torusGrad f z‖ ^ 2) (ρ.tilted V) :=
    ((continuous_torusGrad hf).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdg_ρ : Integrable (fun z ↦ ‖torusGrad f z‖ ^ 2) ρ :=
    ((continuous_torusGrad hf).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hent := Measure.entropy_tilted_le_div hVm (hV.mono fun _ hx ↦ hx.2)
    (.of_forall fun _ ↦ sq_nonneg _) hf2 hf2log
  have hdir : ∫ z, ‖torusGrad f z‖ ^ 2 ∂ρ ≤
      ((∫ y, Real.exp (V y) ∂ρ) * Real.exp (-a)) *
        ∫ z, ‖torusGrad f z‖ ^ 2 ∂(ρ.tilted V) := by
    have hint_t : Integrable (fun z ↦ (Real.exp (V z) / ∫ y, Real.exp (V y) ∂ρ) *
        ‖torusGrad f z‖ ^ 2) ρ := by
      have h1 := (integrable_tilted_iff hexp (fun z ↦ ‖torusGrad f z‖ ^ 2)).mp hdg_t
      exact (h1.div_const (∫ y, Real.exp (V y) ∂ρ)).congr (.of_forall fun z ↦ by
        simp only [smul_eq_mul]; ring)
    have hlow : (Real.exp a / ∫ y, Real.exp (V y) ∂ρ) * ∫ z, ‖torusGrad f z‖ ^ 2 ∂ρ ≤
        ∫ z, ‖torusGrad f z‖ ^ 2 ∂(ρ.tilted V) := by
      calc (Real.exp a / ∫ y, Real.exp (V y) ∂ρ) * ∫ z, ‖torusGrad f z‖ ^ 2 ∂ρ
          = ∫ z, (Real.exp a / ∫ y, Real.exp (V y) ∂ρ) * ‖torusGrad f z‖ ^ 2 ∂ρ :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ z, (Real.exp (V z) / ∫ y, Real.exp (V y) ∂ρ) * ‖torusGrad f z‖ ^ 2 ∂ρ := by
            refine integral_mono_ae (hdg_ρ.const_mul _) hint_t ?_
            filter_upwards [hV] with z hz
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hz.1) hZ_pos.le) (sq_nonneg _)
        _ = ∫ z, ‖torusGrad f z‖ ^ 2 ∂(ρ.tilted V) := by
            rw [integral_tilted]; rfl
    have hmul := mul_le_mul_of_nonneg_left hlow (mul_nonneg hZ_pos.le (Real.exp_pos (-a)).le)
    have hcancel : (∫ y, Real.exp (V y) ∂ρ) * Real.exp (-a) *
        ((Real.exp a / ∫ y, Real.exp (V y) ∂ρ) * ∫ z, ‖torusGrad f z‖ ^ 2 ∂ρ) =
        ∫ z, ‖torusGrad f z‖ ^ 2 ∂ρ := by
      rw [Real.exp_neg]
      field_simp [hZ_pos.ne', (Real.exp_pos a).ne']
    linarith
  have hcoef : (Real.exp b / ∫ y, Real.exp (V y) ∂ρ) *
      (4 * κ * ((∫ y, Real.exp (V y) ∂ρ) * Real.exp (-a))) =
      4 * (Real.exp (b - a) * κ) := by
    rw [Real.exp_sub, Real.exp_neg]
    field_simp [hZ_pos.ne', (Real.exp_pos a).ne']
  calc (ρ.tilted V).entropy (fun z ↦ f z ^ 2)
      ≤ (Real.exp b / ∫ y, Real.exp (V y) ∂ρ) * ρ.entropy (fun z ↦ f z ^ 2) := hent
    _ ≤ (Real.exp b / ∫ y, Real.exp (V y) ∂ρ) * (4 * κ * ∫ z, ‖torusGrad f z‖ ^ 2 ∂ρ) :=
        mul_le_mul_of_nonneg_left (hLSI f hf) (div_nonneg (Real.exp_pos b).le hZ_pos.le)
    _ ≤ (Real.exp b / ∫ y, Real.exp (V y) ∂ρ) *
          (4 * κ * (((∫ y, Real.exp (V y) ∂ρ) * Real.exp (-a)) *
            ∫ z, ‖torusGrad f z‖ ^ 2 ∂(ρ.tilted V))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdir (by linarith))
          (div_nonneg (Real.exp_pos b).le hZ_pos.le)
    _ = 4 * (Real.exp (b - a) * κ) * ∫ z, ‖torusGrad f z‖ ^ 2 ∂(ρ.tilted V) := by
        rw [← hcoef]; ring

private lemma withDensity_div_eq {ρ ν : Measure (Dynamics.EuclideanTorus d)}
    {q p : Dynamics.EuclideanTorus d → ℝ}
    (hρ : ρ = (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (q z))
    (hq_cont : Continuous q) (hq_pos : ∀ z, 0 < q z)
    (hν : ν = (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (p z))
    (hp_cont : Continuous p) :
    ν = ρ.withDensity fun z ↦ ENNReal.ofReal (p z / q z) := by
  have hq_m : Measurable (fun z ↦ ENNReal.ofReal (q z)) :=
    ENNReal.measurable_ofReal.comp hq_cont.measurable
  have hpq_m : Measurable (fun z ↦ ENNReal.ofReal (p z / q z)) :=
    ENNReal.measurable_ofReal.comp (hp_cont.div hq_cont fun z ↦ (hq_pos z).ne').measurable
  rw [hρ, hν, ← withDensity_mul (euclideanTorusHaar d) hq_m hpq_m]
  congr 1 with z
  change ENNReal.ofReal (p z) = ENNReal.ofReal (q z) * ENNReal.ofReal (p z / q z)
  rw [← ENNReal.ofReal_mul (hq_pos z).le, mul_div_cancel₀ _ (hq_pos z).ne']

private lemma integral_div_eq_one {ρ ν : Measure (Dynamics.EuclideanTorus d)}
    [IsProbabilityMeasure ν] {q p : Dynamics.EuclideanTorus d → ℝ}
    (hρ : ρ = (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (q z))
    (hq_cont : Continuous q) (hq_pos : ∀ z, 0 < q z)
    (hν : ν = (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (p z))
    (hp_cont : Continuous p) (hp_pos : ∀ z, 0 < p z) :
    ∫ z, p z / q z ∂ρ = 1 := by
  rw [hρ, TauCeti.Probability.integral_withDensity_ofReal hq_cont.aemeasurable
    (.of_forall fun z ↦ (hq_pos z).le)]
  have hfun : (fun z ↦ q z • (p z / q z)) = p := funext fun z ↦ by
    rw [smul_eq_mul, mul_div_cancel₀ _ (hq_pos z).ne']
  rw [hfun]
  have hmass := TauCeti.Probability.measureReal_withDensity_ofReal (μ := euclideanTorusHaar d)
    (ρ := p) (s := univ) (.of_forall fun z ↦ (hp_pos z).le) MeasurableSet.univ
    hp_cont.aemeasurable
  rw [← hν, probReal_univ, setIntegral_univ] at hmass
  exact hmass.symm

private lemma klDiv_withDensity_of_continuous_pos {ρ ν : Measure (Dynamics.EuclideanTorus d)}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] {q p : Dynamics.EuclideanTorus d → ℝ}
    (hρ : ρ = (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (q z))
    (hq_cont : Continuous q) (hq_pos : ∀ z, 0 < q z)
    (hν : ν = (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (p z))
    (hp_cont : Continuous p) (hp_pos : ∀ z, 0 < p z) :
    InformationTheory.klDiv ν ρ = ENNReal.ofReal (ρ.entropy (fun z ↦ p z / q z)) := by
  have hpq_cont : Continuous fun z ↦ p z / q z :=
    hp_cont.div hq_cont fun z ↦ (hq_pos z).ne'
  rw [withDensity_div_eq hρ hq_cont hq_pos hν hp_cont,
    Measure.klDiv_withDensity_eq_ofReal_entropy
      (.of_forall fun z ↦ div_nonneg (hp_pos z).le (hq_pos z).le)
      (hpq_cont.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((Real.continuous_mul_log.comp hpq_cont).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      (integral_div_eq_one hρ hq_cont hq_pos hν hp_cont hp_pos)]

/-- **KL divergence–Fisher information bound for `C¹` positive densities**: if `ρ = q · m`
satisfies `IsTorusLogSobolev ρ κ` with `q > 0` `C¹` and `ν = p · m` has `p > 0` `C¹`, then
`klDiv ν ρ ≤ ENNReal.ofReal (κ * ∫ z, ‖(p z)⁻¹ • ∇ p z - ∇ (log ∘ q) z‖² * p z ∂m)`. -/
theorem IsTorusLogSobolev.klDiv_le_of_density {ρ ν : Measure (Dynamics.EuclideanTorus d)}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] {κ : ℝ} (hLSI : IsTorusLogSobolev ρ κ)
    {q p : Dynamics.EuclideanTorus d → ℝ}
    (hρ : ρ = (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (q z))
    (hq_cd : IsTorusContDiff 1 q) (hq_pos : ∀ z, 0 < q z)
    (hν : ν = (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (p z))
    (hp_cd : IsTorusContDiff 1 p) (hp_pos : ∀ z, 0 < p z) :
    InformationTheory.klDiv ν ρ ≤
      ENNReal.ofReal (κ * ∫ z,
        ‖(p z)⁻¹ • torusGrad p z - torusGrad (Real.log ∘ q) z‖ ^ 2 * p z
          ∂euclideanTorusHaar d) := by
  let f : Dynamics.EuclideanTorus d → ℝ := fun z ↦ Real.sqrt (p z / q z)
  have hf_cd : IsTorusContDiff 1 f :=
    (hp_cd.div hq_cd fun z ↦ (hq_pos z).ne').sqrt fun z ↦ div_pos (hp_pos z) (hq_pos z)
  have hf_sq : (fun z ↦ f z ^ 2) = fun z ↦ p z / q z := funext fun z ↦
    Real.sq_sqrt (div_nonneg (hp_pos z).le (hq_pos z).le)
  rw [klDiv_withDensity_of_continuous_pos hρ hq_cd.continuous hq_pos hν hp_cd.continuous hp_pos,
    ← hf_sq]
  apply ENNReal.ofReal_le_ofReal
  have hlsi := hLSI f hf_cd
  have hgrad_f : ∀ z, torusGrad f z =
      (f z / 2) • ((p z)⁻¹ • torusGrad p z - torusGrad (Real.log ∘ q) z) := fun z ↦ by
    have hf_exp : f = fun w ↦ Real.exp ((1 / 2 : ℝ) * (Real.log (p w) - Real.log (q w))) := by
      ext w
      dsimp [f]
      rw [← Real.log_div (hp_pos w).ne' (hq_pos w).ne', Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos (div_pos (hp_pos w) (hq_pos w)), mul_comm]
    have hlog_cd : IsTorusContDiff 1 (fun w ↦ (1 / 2 : ℝ) * (Real.log (p w) - Real.log (q w))) :=
      ((hp_cd.log hp_pos).sub (hq_cd.log hq_pos)).const_smul (1 / 2)
    have heq_f : torusGrad f z =
        torusGrad (fun w ↦ Real.exp ((1 / 2 : ℝ) * (Real.log (p w) - Real.log (q w)))) z := by
      rw [hf_exp]
    rw [heq_f, torusGrad_exp hlog_cd, ← congrFun hf_exp z, torusGrad_const_smul,
      torusGrad_sub (hp_cd.log hp_pos) (hq_cd.log hq_pos),
      torusGrad_log hp_cd (fun w ↦ (hp_pos w).ne')]
    have hq_eq : (fun w ↦ Real.log (q w)) = Real.log ∘ q := rfl
    rw [hq_eq, smul_smul, one_div, ← div_eq_mul_inv]
  have hfish : 4 * ∫ z, ‖torusGrad f z‖ ^ 2 ∂ρ =
      ∫ z, ‖(p z)⁻¹ • torusGrad p z - torusGrad (Real.log ∘ q) z‖ ^ 2 * p z
        ∂euclideanTorusHaar d := by
    rw [hρ, TauCeti.Probability.integral_withDensity_ofReal hq_cd.continuous.aemeasurable
      (.of_forall fun z ↦ (hq_pos z).le), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [smul_eq_mul, hgrad_f z, norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _)
      zero_le_two), mul_pow, div_pow, Real.sq_sqrt (div_nonneg (hp_pos z).le (hq_pos z).le)]
    have hqz := (hq_pos z).ne'
    field_simp [hqz]
    ring
  have hfish' : 4 * κ * ∫ z, ‖torusGrad f z‖ ^ 2 ∂ρ =
      κ * ∫ z, ‖(p z)⁻¹ • torusGrad p z - torusGrad (Real.log ∘ q) z‖ ^ 2 * p z
        ∂euclideanTorusHaar d := by
    rw [mul_comm 4 κ, mul_assoc, hfish]
  linarith

/-- **KL divergence–Fisher information bound for continuous positive `HasTorusWeakGrad` densities**:
approximates `p` via `euclideanTorusHeatSemigroup t p` as `t → 0⁺` using `klDiv_le_of_density`,
`torusGrad_euclideanTorusHeatSemigroup_eq`, and
`tendsto_integral_norm_sq_torusGrad_euclideanTorusHeatSemigroup_sub`. -/
theorem IsTorusLogSobolev.klDiv_le_of_hasTorusWeakGrad
    {ρ ν : Measure (Dynamics.EuclideanTorus d)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {κ : ℝ} (hLSI : IsTorusLogSobolev ρ κ) {q p : Dynamics.EuclideanTorus d → ℝ}
    {g : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)}
    (hρ : ρ = (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (q z))
    (hq_cd : IsTorusContDiff 1 q) (hq_pos : ∀ z, 0 < q z)
    (hν : ν = (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (p z))
    (hp_cont : Continuous p) (hp_pos : ∀ z, 0 < p z)
    (hpg : HasTorusWeakGrad p g) :
    InformationTheory.klDiv ν ρ ≤
      ENNReal.ofReal (κ * ∫ z,
        ‖(p z)⁻¹ • g z - torusGrad (Real.log ∘ q) z‖ ^ 2 * p z
          ∂euclideanTorusHaar d) := by
  obtain ⟨c_p, _, hc_p_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hp_cont.continuousOn
  obtain ⟨M_p, hM_p⟩ := isCompact_univ.bddAbove_image hp_cont.continuousOn
  obtain ⟨c_q, _, hc_q_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    hq_cd.continuous.continuousOn
  have hc_p_pos : 0 < p c_p := hp_pos c_p
  have hc_q_pos : 0 < q c_q := hq_pos c_q
  have hp_low : ∀ z, p c_p ≤ p z := fun z ↦ hc_p_min (mem_univ z)
  have hp_upp : ∀ z, p z ≤ M_p := fun z ↦ hM_p ⟨z, mem_univ z, rfl⟩
  have hM_p_pos : 0 < M_p := lt_of_lt_of_le (hp_pos 0) (hp_upp 0)
  have hq_low : ∀ z, q c_q ≤ q z := fun z ↦ hc_q_min (mem_univ z)
  have hp_int : Integrable p (euclideanTorusHaar d) := hpg.1
  have hp_mass : ∫ z, p z ∂euclideanTorusHaar d = 1 := by
    have hm := TauCeti.Probability.measureReal_withDensity_ofReal (μ := euclideanTorusHaar d)
      (ρ := p) (s := univ) (.of_forall fun z ↦ (hp_pos z).le) MeasurableSet.univ
      hp_cont.aemeasurable
    rw [← hν, probReal_univ, setIntegral_univ] at hm
    exact hm.symm
  let p_t : ℝ → Dynamics.EuclideanTorus d → ℝ := fun t ↦ euclideanTorusHeatSemigroup t p
  let ν_t : ℝ → Measure (Dynamics.EuclideanTorus d) := fun t ↦
    (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (p_t t z)
  have hpt_low : ∀ t > 0, ∀ z, p c_p ≤ p_t t z := fun t ht z ↦
    le_euclideanTorusHeatSemigroup_of_le ht hp_int hp_low z
  have hpt_upp : ∀ t > 0, ∀ z, p_t t z ≤ M_p := fun t ht z ↦
    euclideanTorusHeatSemigroup_le_of_le ht hp_int hp_upp z
  have hpt_pos : ∀ t > 0, ∀ z, 0 < p_t t z := fun t ht z ↦ lt_of_lt_of_le hc_p_pos (hpt_low t ht z)
  have hνt_prob : ∀ t > 0, IsProbabilityMeasure (ν_t t) := fun t ht ↦ ⟨by
    have hpt_cont := (isTorusContDiff_euclideanTorusHeatSemigroup ht hp_int).continuous
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (hpt_cont.integrable_of_hasCompactSupport (.of_compactSpace _))
        (.of_forall fun z ↦ (hpt_pos t ht z).le),
      integral_euclideanTorusHeatSemigroup ht hp_int, hp_mass, ENNReal.ofReal_one]⟩
  have hstep : ∀ᶠ t in 𝓝[>] (0 : ℝ), InformationTheory.klDiv (ν_t t) ρ ≤
      ENNReal.ofReal (κ * ∫ z,
        ‖(p_t t z)⁻¹ • euclideanTorusHeatSemigroup t g z - torusGrad (Real.log ∘ q) z‖ ^ 2 * p_t t z
          ∂euclideanTorusHaar d) :=
    eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
      have _ := hνt_prob t ht
      have hpt_cd : IsTorusContDiff 1 (p_t t) :=
        (isTorusContDiff_euclideanTorusHeatSemigroup ht hp_int).of_le (by simp)
      have hkl := hLSI.klDiv_le_of_density hρ hq_cd hq_pos (rfl) hpt_cd (hpt_pos t ht)
      have heq : (fun z ↦ ‖(p_t t z)⁻¹ • torusGrad (p_t t) z -
          torusGrad (Real.log ∘ q) z‖ ^ 2 * p_t t z) =
          fun z ↦ ‖(p_t t z)⁻¹ • euclideanTorusHeatSemigroup t g z -
            torusGrad (Real.log ∘ q) z‖ ^ 2 * p_t t z :=
        funext fun z ↦ by rw [torusGrad_euclideanTorusHeatSemigroup_eq ht hpg z]
      rwa [← heq]
  have h_unif :=
    Metric.tendstoUniformly_iff.mp (tendstoUniformly_euclideanTorusHeatSemigroup hp_cont)
  have hpt_lim : ∀ z, Tendsto (fun t ↦ p_t t z) (𝓝[>] 0) (𝓝 (p z)) := fun z ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ (h_unif ε hε).mono fun t ht ↦ by
      rw [dist_comm]; exact ht z
  have h_lhs_tend : Tendsto (fun t ↦ ρ.entropy (fun z ↦ p_t t z / q z)) (𝓝[>] 0)
      (𝓝 (ρ.entropy (fun z ↦ p z / q z))) := by
    obtain ⟨Kml, hKml⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := M_p / q c_q)).exists_bound_of_continuousOn
        Real.continuous_mul_log.continuousOn
    have hpq_upp : ∀ t > 0, ∀ z, p_t t z / q z ∈ Icc (0 : ℝ) (M_p / q c_q) := fun t ht z ↦
      ⟨div_nonneg (hpt_pos t ht z).le (hq_pos z).le,
        div_le_div₀ (by linarith [hc_p_pos.le, hpt_low t ht z, hpt_upp t ht z])
          (hpt_upp t ht z) hc_q_pos (hq_low z)⟩
    simp_rw [Measure.entropy_def]
    refine (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Kml) ?_ ?_
      (integrable_const Kml) ?_).sub (Real.continuous_mul_log.continuousAt.tendsto.comp
        (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_p / q c_q) ?_ ?_
          (integrable_const _) ?_))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hpt_c := (isTorusContDiff_euclideanTorusHeatSemigroup ht hp_int).continuous
      exact (Real.continuous_mul_log.comp (hpt_c.div hq_cd.continuous
        fun z ↦ (hq_pos z).ne')).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact .of_forall fun z ↦ hKml _ (hpq_upp t ht z)
    · exact .of_forall fun z ↦ Real.continuous_mul_log.continuousAt.tendsto.comp
        ((hpt_lim z).div_const (q z))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hpt_c := (isTorusContDiff_euclideanTorusHeatSemigroup ht hp_int).continuous
      exact (hpt_c.div hq_cd.continuous fun z ↦ (hq_pos z).ne').aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact .of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (hpq_upp t ht z).1]
        exact (hpq_upp t ht z).2
    · exact .of_forall fun z ↦ (hpt_lim z).div_const (q z)
  have h_kl_lhs : (fun t ↦ InformationTheory.klDiv (ν_t t) ρ) =ᶠ[𝓝[>] 0]
      fun t ↦ ENNReal.ofReal (ρ.entropy (fun z ↦ p_t t z / q z)) :=
    eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
      have _ := hνt_prob t ht
      exact klDiv_withDensity_of_continuous_pos hρ hq_cd.continuous hq_pos rfl
        (isTorusContDiff_euclideanTorusHeatSemigroup ht hp_int).continuous (hpt_pos t ht)
  have h_kl_ν : InformationTheory.klDiv ν ρ = ENNReal.ofReal (ρ.entropy (fun z ↦ p z / q z)) :=
    klDiv_withDensity_of_continuous_pos hρ hq_cd.continuous hq_pos hν hp_cont hp_pos
  have h_lhs_enn : Tendsto (fun t ↦ InformationTheory.klDiv (ν_t t) ρ) (𝓝[>] 0)
      (𝓝 (InformationTheory.klDiv ν ρ)) := by
    rw [h_kl_ν]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_lhs_tend).congr' h_kl_lhs.symm
  let q_log_grad := torusGrad (Real.log ∘ q)
  have hq_log_grad_c : Continuous q_log_grad := continuous_torusGrad (hq_cd.log hq_pos)
  let A : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (p z)⁻¹ • g z - q_log_grad z
  let A_t : ℝ → Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d) :=
    fun t z ↦ (p_t t z)⁻¹ • euclideanTorusHeatSemigroup t g z - q_log_grad z
  have hA_mem : MemLp A 2 (euclideanTorusHaar d) := by
    refine MemLp.sub ?_ (hq_log_grad_c.memLp_of_hasCompactSupport (.of_compactSpace _))
    have hin_c : Continuous fun z ↦ (p z)⁻¹ :=
      hp_cont.inv₀ fun z ↦ (hp_pos z).ne'
    exact (hin_c.memLp_of_hasCompactSupport (.of_compactSpace _) (p := ⊤)).smul hpg.2.1
  have hAt_mem : ∀ t > 0, MemLp (A_t t) 2 (euclideanTorusHaar d) := fun t ht ↦ by
    have hpt_c := (isTorusContDiff_euclideanTorusHeatSemigroup ht hp_int).continuous
    have hgt_c := (isTorusContDiff_euclideanTorusHeatSemigroup ht
      (hpg.2.1.integrable one_le_two)).continuous
    exact (((hpt_c.inv₀ fun z ↦ (hpt_pos t ht z).ne').smul hgt_c).sub
      hq_log_grad_c).memLp_of_hasCompactSupport (.of_compactSpace _)
  have h_gt_tend : Tendsto (fun t ↦ ∫ z, ‖euclideanTorusHeatSemigroup t g z - g z‖ ^ 2
      ∂euclideanTorusHaar d) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_integral_norm_sq_torusGrad_euclideanTorusHeatSemigroup_sub hpg).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ integral_congr_ae (.of_forall fun z ↦
      by dsimp only; rw [torusGrad_euclideanTorusHeatSemigroup_eq ht hpg z])
  have h_At_diff : Tendsto (fun t ↦ ∫ z, ‖A_t t z - A z‖ ^ 2 ∂euclideanTorusHaar d)
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let I_g := ∫ z, ‖g z‖ ^ 2 ∂euclideanTorusHaar d
    have hIg_nn : 0 ≤ I_g := integral_nonneg fun _ ↦ sq_nonneg _
    have h_gt_ev := (Metric.tendsto_nhds.mp h_gt_tend)
      (ε * (p c_p) ^ 2 / 4) (by positivity)
    have h_pt_ev := h_unif (√(ε / (4 * (I_g + 1))) * (p c_p) ^ 2) (by positivity)
    filter_upwards [h_gt_ev, h_pt_ev, self_mem_nhdsWithin] with t hgt hpt (ht : 0 < t)
    have hgt' : ∫ z, ‖euclideanTorusHeatSemigroup t g z - g z‖ ^ 2 ∂euclideanTorusHaar d <
        ε * (p c_p) ^ 2 / 4 := by
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hgt
      exact hgt
    have h_inv_bd : ∀ z, |(p_t t z)⁻¹ - (p z)⁻¹| ≤ √(ε / (4 * (I_g + 1))) := fun z ↦ by
      have hdist := hpt z
      rw [Real.dist_eq] at hdist
      have heq : |(p_t t z)⁻¹ - (p z)⁻¹| = |p z - p_t t z| / (p_t t z * p z) := by
        rw [inv_sub_inv (hpt_pos t ht z).ne' (hp_pos z).ne', abs_div,
          abs_of_pos (mul_pos (hpt_pos t ht z) (hp_pos z))]
      rw [heq, div_le_iff₀ (mul_pos (hpt_pos t ht z) (hp_pos z))]
      have hden : (p c_p) ^ 2 ≤ p_t t z * p z := by
        rw [sq]
        exact mul_le_mul (hpt_low t ht z) (hp_low z) hc_p_pos.le (hpt_pos t ht z).le
      calc |p z - p_t t z| ≤ √(ε / (4 * (I_g + 1))) * (p c_p) ^ 2 := hdist.le
        _ ≤ √(ε / (4 * (I_g + 1))) * (p_t t z * p z) :=
            mul_le_mul_of_nonneg_left hden (Real.sqrt_nonneg _)
    have hpt_le : ∀ z, ‖A_t t z - A z‖ ^ 2 ≤
        2 * (p c_p)⁻¹ ^ 2 * ‖euclideanTorusHeatSemigroup t g z - g z‖ ^ 2 +
          2 * (ε / (4 * (I_g + 1))) * ‖g z‖ ^ 2 := fun z ↦ by
      have hsub : A_t t z - A z = (p_t t z)⁻¹ • (euclideanTorusHeatSemigroup t g z - g z) +
          ((p_t t z)⁻¹ - (p z)⁻¹) • g z := by
        dsimp [A_t, A]; rw [smul_sub, sub_smul]; abel
      rw [hsub]
      have htri : ‖(p_t t z)⁻¹ • (euclideanTorusHeatSemigroup t g z - g z) +
          ((p_t t z)⁻¹ - (p z)⁻¹) • g z‖ ≤
          (p c_p)⁻¹ * ‖euclideanTorusHeatSemigroup t g z - g z‖ +
            √(ε / (4 * (I_g + 1))) * ‖g z‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpt_pos t ht z).le)]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ hc_p_pos (hpt_low t ht z)) (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (h_inv_bd z) (norm_nonneg _)
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : ((p c_p)⁻¹ * ‖euclideanTorusHeatSemigroup t g z - g z‖ +
          √(ε / (4 * (I_g + 1))) * ‖g z‖) ^ 2 ≤
          2 * ((p c_p)⁻¹ * ‖euclideanTorusHeatSemigroup t g z - g z‖) ^ 2 +
            2 * (√(ε / (4 * (I_g + 1))) * ‖g z‖) ^ 2 := by
        nlinarith [sq_nonneg ((p c_p)⁻¹ * ‖euclideanTorusHeatSemigroup t g z - g z‖ -
          √(ε / (4 * (I_g + 1))) * ‖g z‖)]
      have hsq3 : (√(ε / (4 * (I_g + 1))) * ‖g z‖) ^ 2 =
          (ε / (4 * (I_g + 1))) * ‖g z‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith [hsq1.trans hsq2, hsq3,
        show 2 * ((p c_p)⁻¹ * ‖euclideanTorusHeatSemigroup t g z - g z‖) ^ 2 =
          2 * (p c_p)⁻¹ ^ 2 * ‖euclideanTorusHeatSemigroup t g z - g z‖ ^ 2 by ring]
    have h_gt_int : Integrable (fun z ↦ ‖euclideanTorusHeatSemigroup t g z - g z‖ ^ 2)
        (euclideanTorusHaar d) := by
      have hgt_m : MemLp (euclideanTorusHeatSemigroup t g) 2 (euclideanTorusHaar d) :=
        (isTorusContDiff_euclideanTorusHeatSemigroup ht
          (hpg.2.1.integrable one_le_two)).continuous.memLp_of_hasCompactSupport
          (.of_compactSpace _)
      exact (hgt_m.sub hpg.2.1).norm.integrable_sq
    have h_At_diff_sq : Integrable (fun z ↦ ‖A_t t z - A z‖ ^ 2) (euclideanTorusHaar d) :=
      ((hAt_mem t ht).sub hA_mem).norm.integrable_sq
    have h_g_sq : Integrable (fun z ↦ ‖g z‖ ^ 2) (euclideanTorusHaar d) :=
      hpg.2.1.norm.integrable_sq
    have h_sum_c : Integrable (fun z ↦
        2 * (p c_p)⁻¹ ^ 2 * ‖euclideanTorusHeatSemigroup t g z - g z‖ ^ 2 +
        2 * (ε / (4 * (I_g + 1))) * ‖g z‖ ^ 2) (euclideanTorusHaar d) :=
      (h_gt_int.const_mul _).add (h_g_sq.const_mul _)
    have h_mono := integral_mono h_At_diff_sq h_sum_c hpt_le
    rw [integral_add (h_gt_int.const_mul _) (h_g_sq.const_mul _),
      integral_const_mul, integral_const_mul] at h_mono
    have h_term1 : 2 * (p c_p)⁻¹ ^ 2 *
        ∫ z, ‖euclideanTorusHeatSemigroup t g z - g z‖ ^ 2 ∂euclideanTorusHaar d < ε / 2 := by
      rw [inv_pow]
      have hcancel : 2 * ((p c_p) ^ 2)⁻¹ * (ε * (p c_p) ^ 2 / 4) = ε / 2 := by
        field_simp [hc_p_pos.ne']
        norm_num
      calc 2 * ((p c_p) ^ 2)⁻¹ *
            ∫ z, ‖euclideanTorusHeatSemigroup t g z - g z‖ ^ 2 ∂euclideanTorusHaar d
          < 2 * ((p c_p) ^ 2)⁻¹ * (ε * (p c_p) ^ 2 / 4) :=
            mul_lt_mul_of_pos_left hgt' (by positivity)
        _ = ε / 2 := hcancel
    have h_term2 : 2 * (ε / (4 * (I_g + 1))) * I_g < ε / 2 := by
      have hdiv : I_g / (I_g + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have heq : 2 * (ε / (4 * (I_g + 1))) * I_g = (ε / 2) * (I_g / (I_g + 1)) := by
        field_simp
        ring
      calc 2 * (ε / (4 * (I_g + 1))) * I_g = (ε / 2) * (I_g / (I_g + 1)) := heq
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hdiv (half_pos hε)
        _ = ε / 2 := mul_one _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    linarith
  have h_rhs_int_tend : Tendsto (fun t ↦ ∫ z, ‖A_t t z‖ ^ 2 * p_t t z ∂euclideanTorusHaar d)
      (𝓝[>] 0) (𝓝 (∫ z, ‖A z‖ ^ 2 * p z ∂euclideanTorusHaar d)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let I_A := ∫ z, ‖A z‖ ^ 2 ∂euclideanTorusHaar d
    have hIA_nn : 0 ≤ I_A := integral_nonneg fun _ ↦ sq_nonneg _
    let B : ℝ := 4 + 6 * I_A + 1
    have hB_pos : 0 < B := by dsimp [B]; linarith
    let r : ℝ := 2 * M_p * B / ε
    have hr_pos : 0 < r := by dsimp [r]; positivity
    let δ₁ : ℝ := min 1 (ε / (4 * M_p * (r / 2 + 1)))
    let δ₂ : ℝ := ε / (4 * (2 * (1 + I_A) + 1))
    have hAt_ev := (Metric.tendsto_nhds.mp h_At_diff) δ₁ (by dsimp [δ₁]; positivity)
    have hpt_ev := h_unif δ₂ (by dsimp [δ₂]; positivity)
    filter_upwards [hAt_ev, hpt_ev, self_mem_nhdsWithin] with t hAt_d hpt_d (ht : 0 < t)
    have h_diff_lt : ∫ z, ‖A_t t z - A z‖ ^ 2 ∂euclideanTorusHaar d < δ₁ := by
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hAt_d
      exact hAt_d
    have h_diff_le1 : ∫ z, ‖A_t t z - A z‖ ^ 2 ∂euclideanTorusHaar d ≤ 1 :=
      h_diff_lt.le.trans (min_le_left _ _)
    have h_diff_sq : Integrable (fun z ↦ ‖A_t t z - A z‖ ^ 2) (euclideanTorusHaar d) :=
      ((hAt_mem t ht).sub hA_mem).norm.integrable_sq
    have h_At_sq : Integrable (fun z ↦ ‖A_t t z‖ ^ 2) (euclideanTorusHaar d) :=
      (hAt_mem t ht).norm.integrable_sq
    have h_A_sq : Integrable (fun z ↦ ‖A z‖ ^ 2) (euclideanTorusHaar d) :=
      hA_mem.norm.integrable_sq
    have h_sum_sq : Integrable (fun z ↦ (‖A_t t z‖ + ‖A z‖) ^ 2) (euclideanTorusHaar d) := by
      convert ((hAt_mem t ht).norm.add hA_mem.norm).norm.integrable_sq using 1
      ext z
      simp [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h_At_l2_le : ∫ z, ‖A_t t z‖ ^ 2 ∂euclideanTorusHaar d ≤ 2 * (1 + I_A) := by
      have hpt_sq : ∀ z, ‖A_t t z‖ ^ 2 ≤ 2 * ‖A_t t z - A z‖ ^ 2 + 2 * ‖A z‖ ^ 2 := fun z ↦ by
        have htri : ‖A_t t z‖ ≤ ‖A_t t z - A z‖ + ‖A z‖ := by
          simpa using norm_add_le (A_t t z - A z) (A z)
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖A_t t z - A z‖ - ‖A z‖)]
      have h12 : Integrable (fun z ↦ 2 * ‖A_t t z - A z‖ ^ 2 + 2 * ‖A z‖ ^ 2)
          (euclideanTorusHaar d) :=
        (h_diff_sq.const_mul 2).add (h_A_sq.const_mul 2)
      have h_mono := integral_mono h_At_sq h12 hpt_sq
      rw [integral_add (h_diff_sq.const_mul 2) (h_A_sq.const_mul 2),
        integral_const_mul, integral_const_mul] at h_mono
      linarith
    have h_sum_l2_le : ∫ z, (‖A_t t z‖ + ‖A z‖) ^ 2 ∂euclideanTorusHaar d ≤ B := by
      have hpt_sq : ∀ z, (‖A_t t z‖ + ‖A z‖) ^ 2 ≤ 2 * ‖A_t t z‖ ^ 2 + 2 * ‖A z‖ ^ 2 := fun z ↦ by
        nlinarith [sq_nonneg (‖A_t t z‖ - ‖A z‖)]
      have h12 : Integrable (fun z ↦ 2 * ‖A_t t z‖ ^ 2 + 2 * ‖A z‖ ^ 2)
          (euclideanTorusHaar d) :=
        (h_At_sq.const_mul 2).add (h_A_sq.const_mul 2)
      have h_mono := integral_mono h_sum_sq h12 hpt_sq
      rw [integral_add (h_At_sq.const_mul 2) (h_A_sq.const_mul 2),
        integral_const_mul, integral_const_mul] at h_mono
      dsimp [B]
      linarith
    have h_int1 : Integrable (fun z ↦ ‖A_t t z‖ ^ 2 * p_t t z) (euclideanTorusHaar d) :=
      h_At_sq.mul_bdd
        (isTorusContDiff_euclideanTorusHeatSemigroup ht hp_int).continuous.aestronglyMeasurable
        (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (hpt_pos t ht z).le]; exact hpt_upp t ht z)
    have h_int2 : Integrable (fun z ↦ ‖A z‖ ^ 2 * p z) (euclideanTorusHaar d) :=
      h_A_sq.mul_bdd hp_cont.aestronglyMeasurable
        (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hp_pos z).le]; exact hp_upp z)
    have h_int_mid : Integrable (fun z ↦ ‖A_t t z‖ ^ 2 * p z) (euclideanTorusHaar d) :=
      h_At_sq.mul_bdd hp_cont.aestronglyMeasurable
        (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hp_pos z).le]; exact hp_upp z)
    have h_split : |∫ z, ‖A_t t z‖ ^ 2 * p_t t z ∂euclideanTorusHaar d -
        ∫ z, ‖A z‖ ^ 2 * p z ∂euclideanTorusHaar d| ≤
        |∫ z, ‖A_t t z‖ ^ 2 * (p_t t z - p z) ∂euclideanTorusHaar d| +
          |∫ z, (‖A_t t z‖ ^ 2 - ‖A z‖ ^ 2) * p z ∂euclideanTorusHaar d| := by
      have heq1 : ∫ z, ‖A_t t z‖ ^ 2 * (p_t t z - p z) ∂euclideanTorusHaar d =
          ∫ z, ‖A_t t z‖ ^ 2 * p_t t z ∂euclideanTorusHaar d -
            ∫ z, ‖A_t t z‖ ^ 2 * p z ∂euclideanTorusHaar d := by
        simp_rw [mul_sub]
        exact integral_sub h_int1 h_int_mid
      have heq2 : ∫ z, (‖A_t t z‖ ^ 2 - ‖A z‖ ^ 2) * p z ∂euclideanTorusHaar d =
          ∫ z, ‖A_t t z‖ ^ 2 * p z ∂euclideanTorusHaar d -
            ∫ z, ‖A z‖ ^ 2 * p z ∂euclideanTorusHaar d := by
        simp_rw [sub_mul]
        exact integral_sub h_int_mid h_int2
      rw [heq1, heq2]
      exact abs_sub_le _ _ _
    have h_p1 : |∫ z, ‖A_t t z‖ ^ 2 * (p_t t z - p z) ∂euclideanTorusHaar d| < ε / 2 := by
      have h_le : |∫ z, ‖A_t t z‖ ^ 2 * (p_t t z - p z) ∂euclideanTorusHaar d| ≤
          δ₂ * ∫ z, ‖A_t t z‖ ^ 2 ∂euclideanTorusHaar d := by
        refine (abs_integral_le_integral_abs).trans ?_
        rw [← integral_const_mul]
        refine integral_mono (h_int1.sub h_int_mid |>.congr (.of_forall fun z ↦ by
          simp [mul_sub])).abs (h_At_sq.const_mul δ₂) fun z ↦ ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (‖A_t t z‖ ^ 2)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hd := hpt_d z
        rw [Real.dist_eq, abs_sub_comm] at hd
        exact hd.le
      calc |∫ z, ‖A_t t z‖ ^ 2 * (p_t t z - p z) ∂euclideanTorusHaar d|
          ≤ δ₂ * ∫ z, ‖A_t t z‖ ^ 2 ∂euclideanTorusHaar d := h_le
        _ ≤ δ₂ * (2 * (1 + I_A)) := mul_le_mul_of_nonneg_left h_At_l2_le (by dsimp [δ₂]; positivity)
        _ < ε / 2 := by
            dsimp [δ₂]
            have hfrac : (2 * (1 + I_A)) / (2 * (1 + I_A) + 1) < 1 :=
              (div_lt_one (by linarith)).mpr (by linarith)
            have heq : ε / (4 * (2 * (1 + I_A) + 1)) * (2 * (1 + I_A)) =
                (ε / 4) * ((2 * (1 + I_A)) / (2 * (1 + I_A) + 1)) := by
              field_simp
            calc ε / (4 * (2 * (1 + I_A) + 1)) * (2 * (1 + I_A))
                = (ε / 4) * ((2 * (1 + I_A)) / (2 * (1 + I_A) + 1)) := heq
              _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left hfrac (by positivity)
              _ < ε / 2 := by linarith
    have h_p2 : |∫ z, (‖A_t t z‖ ^ 2 - ‖A z‖ ^ 2) * p z ∂euclideanTorusHaar d| < ε / 2 := by
      have h_amgm : ∀ z, |(‖A_t t z‖ ^ 2 - ‖A z‖ ^ 2) * p z| ≤
          M_p * ((r / 2) * ‖A_t t z - A z‖ ^ 2 + (2 * r)⁻¹ * (‖A_t t z‖ + ‖A z‖) ^ 2) :=
        fun z ↦ by
          have hsq_diff : |‖A_t t z‖ ^ 2 - ‖A z‖ ^ 2| ≤
              ‖A_t t z - A z‖ * (‖A_t t z‖ + ‖A z‖) := by
            rw [sq_sub_sq, mul_comm, abs_mul,
              abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
              (add_nonneg (norm_nonneg _) (norm_nonneg _))
          have ham : ‖A_t t z - A z‖ * (‖A_t t z‖ + ‖A z‖) ≤
              (r / 2) * ‖A_t t z - A z‖ ^ 2 + (2 * r)⁻¹ * (‖A_t t z‖ + ‖A z‖) ^ 2 := by
            have h0 : 0 ≤ (√r * ‖A_t t z - A z‖ - (√r)⁻¹ * (‖A_t t z‖ + ‖A z‖)) ^ 2 :=
              sq_nonneg _
            have hmul : (√r * ‖A_t t z - A z‖ - (√r)⁻¹ * (‖A_t t z‖ + ‖A z‖)) ^ 2 =
                r * ‖A_t t z - A z‖ ^ 2 - 2 * ‖A_t t z - A z‖ * (‖A_t t z‖ + ‖A z‖) +
                  r⁻¹ * (‖A_t t z‖ + ‖A z‖) ^ 2 := by
              have hsr : √r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
              field_simp [hsr]
              rw [Real.sq_sqrt hr_pos.le]
              ring
            rw [mul_inv]
            linarith
          rw [abs_mul, abs_of_pos (hp_pos z), mul_comm _ (p z)]
          exact mul_le_mul (hp_upp z) (hsq_diff.trans ham) (abs_nonneg _) hM_p_pos.le
      have h_inner_bound : Integrable (fun z ↦ (r / 2) * ‖A_t t z - A z‖ ^ 2 +
          (2 * r)⁻¹ * (‖A_t t z‖ + ‖A z‖) ^ 2) (euclideanTorusHaar d) :=
        (h_diff_sq.const_mul _).add (h_sum_sq.const_mul _)
      have h_int_bound : Integrable (fun z ↦ M_p * ((r / 2) * ‖A_t t z - A z‖ ^ 2 +
          (2 * r)⁻¹ * (‖A_t t z‖ + ‖A z‖) ^ 2)) (euclideanTorusHaar d) :=
        h_inner_bound.const_mul _
      have h_mono := (abs_integral_le_integral_abs).trans
        (integral_mono ((h_int_mid.sub h_int2).congr (.of_forall fun z ↦ by simp [sub_mul])).abs
          h_int_bound h_amgm)
      rw [integral_const_mul, integral_add (h_diff_sq.const_mul _) (h_sum_sq.const_mul _),
        integral_const_mul, integral_const_mul] at h_mono
      have h_part1 : M_p * ((r / 2) * ∫ z, ‖A_t t z - A z‖ ^ 2 ∂euclideanTorusHaar d) < ε / 4 := by
        have hlt : (r / 2) * ∫ z, ‖A_t t z - A z‖ ^ 2 ∂euclideanTorusHaar d < (r / 2 + 1) * δ₁ := by
          nlinarith [integral_nonneg (μ := euclideanTorusHaar d) fun z ↦ sq_nonneg ‖A_t t z - A z‖]
        have hle1 : M_p * ((r / 2 + 1) * δ₁) ≤ ε / 4 := by
          have h1 : δ₁ ≤ ε / (4 * M_p * (r / 2 + 1)) := min_le_right _ _
          have h2 : M_p * ((r / 2 + 1) * (ε / (4 * M_p * (r / 2 + 1)))) = ε / 4 := by
            field_simp [hM_p_pos.ne', (by positivity : r / 2 + 1 ≠ 0)]
          calc M_p * ((r / 2 + 1) * δ₁)
              ≤ M_p * ((r / 2 + 1) * (ε / (4 * M_p * (r / 2 + 1)))) := by gcongr
            _ = ε / 4 := h2
        exact (mul_lt_mul_of_pos_left hlt hM_p_pos).trans_le hle1
      have h_part2 : M_p * ((2 * r)⁻¹ * ∫ z, (‖A_t t z‖ + ‖A z‖) ^ 2 ∂euclideanTorusHaar d) ≤
          ε / 4 := by
        calc M_p * ((2 * r)⁻¹ * ∫ z, (‖A_t t z‖ + ‖A z‖) ^ 2 ∂euclideanTorusHaar d)
            ≤ M_p * ((2 * r)⁻¹ * B) := by gcongr
          _ = ε / 4 := by
              dsimp [r]
              field_simp [hM_p_pos.ne', hB_pos.ne', hε.ne']
              norm_num
      linarith
    rw [Real.dist_eq]
    linarith
  have h_rhs_enn : Tendsto (fun t ↦ ENNReal.ofReal (κ * ∫ z,
        ‖(p_t t z)⁻¹ • euclideanTorusHeatSemigroup t g z - torusGrad (Real.log ∘ q) z‖ ^ 2 * p_t t z
          ∂euclideanTorusHaar d)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (κ * ∫ z,
        ‖(p z)⁻¹ • g z - torusGrad (Real.log ∘ q) z‖ ^ 2 * p z ∂euclideanTorusHaar d))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h_rhs_int_tend.const_mul κ)
  exact le_of_tendsto_of_tendsto h_lhs_enn h_rhs_enn hstep

end TorusLogSobolev

/-! ### 2. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness: in dimension `0`, `euclideanTorusHaar 0` satisfies `IsTorusLogSobolev`
with constant `0`. -/
theorem isTorusLogSobolev_euclideanTorusHaar_zero :
    IsTorusLogSobolev (euclideanTorusHaar 0) 0 :=
  isTorusLogSobolev_of_subsingleton (euclideanTorusHaar 0) 0

/-- Concrete Fourier cosine mode `z ↦ cos (2π x₀)` on `Dynamics.EuclideanTorus (d + 1)`. -/
@[expose] def cosMode (d : ℕ) (z : Dynamics.EuclideanTorus (d + 1)) : ℝ :=
  (UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ))
    (Dynamics.euclideanTorusHomeomorphUnitAddTorus (d + 1) z)).re

/-- Lift evaluation of `PaperLib.ProbabilityTheory.cosMode`. -/
@[simp, grind =]
theorem cosMode_mk (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    cosMode d (Dynamics.euclideanTorusMk (d + 1) x) =
      Real.cos (2 * π * x.ofLp 0) := by
  rw [cosMode, UnitAddTorus.mFourier_single, Dynamics.euclideanTorusHomeomorphUnitAddTorus_mk]
  change (fourier (1 : ℤ) ((x.ofLp 0 : ℝ) : AddCircle (1 : ℝ))).re = _
  rw [fourier_coe_apply]
  simp only [Int.cast_one, Complex.ofReal_one, div_one, mul_one]
  rw [show (2 : ℂ) * ↑π * Complex.I * ↑(x.ofLp 0) =
      ↑(2 * π * x.ofLp 0) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

/-- `PaperLib.ProbabilityTheory.cosMode d` is `C^∞` (`IsTorusContDiff ∞`). -/
theorem isTorusContDiff_cosMode (d : ℕ) : IsTorusContDiff ∞ (cosMode d) := by
  rw [isTorusContDiff_iff]
  have heq : cosMode d ∘ Dynamics.euclideanTorusMk (d + 1) =
      fun x ↦ Real.cos (2 * π * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1)) x)) :=
    funext (cosMode_mk d)
  rw [heq]
  exact Real.contDiff_cos.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).contDiff)

/-- Exact gradient formula for `PaperLib.ProbabilityTheory.cosMode d`. -/
theorem torusGrad_cosMode_mk (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    torusGrad (cosMode d) (Dynamics.euclideanTorusMk (d + 1) x) =
      (-(2 * π * Real.sin (2 * π * x.ofLp 0))) • EuclideanSpace.single (0 : Fin (d + 1)) 1 := by
  rw [torusGrad_mk]
  let L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have heq : cosMode d ∘ Dynamics.euclideanTorusMk (d + 1) = fun y ↦ Real.cos (2 * π * L y) :=
    funext (cosMode_mk d)
  have hd : HasFDerivAt (fun y ↦ Real.cos (2 * π * L y))
      ((-(2 * π * Real.sin (2 * π * L x))) • L) x := by
    have h := (Real.hasDerivAt_cos (2 * π * L x)).comp_hasFDerivAt x
      (L.hasFDerivAt.const_mul (2 * π))
    refine h.congr_fderiv ?_
    ext v; simp; ring
  rw [heq]
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hd.fderiv]
  simp only [smul_apply, smul_eq_mul, L, PiLp.proj_apply, PiLp.inner_apply, PiLp.smul_apply,
    PiLp.single_apply, RCLike.inner_apply, conj_trivial, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Exact Laplacian eigenfunction identity
`euclideanTorusLaplacian (cosMode d) z = -(2π)² * cosMode d z`. -/
theorem euclideanTorusLaplacian_cosMode (d : ℕ) (z : Dynamics.EuclideanTorus (d + 1)) :
    euclideanTorusLaplacian (cosMode d) z = -(2 * π) ^ 2 * cosMode d z := by
  have hcd : IsTorusContDiff 2 (cosMode d) := (isTorusContDiff_cosMode d).of_le (by simp)
  rw [euclideanTorusLaplacian_eq_torusDiv_torusGrad hcd]
  let sinM : Dynamics.EuclideanTorus (d + 1) → ℝ := fourierSinMode (d + 1) 1
  have hsin_cd : IsTorusContDiff 1 sinM := by
    rw [isTorusContDiff_iff]
    have heq : sinM ∘ Dynamics.euclideanTorusMk (d + 1) =
        fun x ↦ Real.sin (2 * π * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1)) x)) :=
      funext fun x ↦ by
        simp only [Function.comp_apply, sinM, fourierSinMode_mk, Nat.cast_one, mul_one,
          Fin.mk_zero]
        rfl
    rw [heq]
    exact Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).contDiff)
  have hgrad_eq : torusGrad (cosMode d) =
      fun w ↦ (-(2 * π) • sinM w) • EuclideanSpace.single (0 : Fin (d + 1)) 1 := by
    ext1 w
    obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk (d + 1) w
    rw [torusGrad_cosMode_mk]
    simp only [sinM, fourierSinMode_mk, Nat.cast_one, mul_one, smul_eq_mul, Fin.mk_zero]
    ring_nf
  have hgrad_sin : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      torusGrad sinM (Dynamics.euclideanTorusMk (d + 1) x) =
        (2 * π * Real.cos (2 * π * x.ofLp 0)) • EuclideanSpace.single (0 : Fin (d + 1)) 1 := by
    intro x
    rw [torusGrad_mk]
    let L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have heq : sinM ∘ Dynamics.euclideanTorusMk (d + 1) = fun y ↦ Real.sin (2 * π * L y) :=
      funext fun y ↦ by
        simp only [Function.comp_apply, sinM, fourierSinMode_mk, Nat.cast_one, mul_one, L,
          Fin.mk_zero]
        rfl
    have hd : HasFDerivAt (fun y ↦ Real.sin (2 * π * L y))
        ((2 * π * Real.cos (2 * π * L x)) • L) x := by
      have h := (Real.hasDerivAt_sin (2 * π * L x)).comp_hasFDerivAt x
        (L.hasFDerivAt.const_mul (2 * π))
      refine h.congr_fderiv ?_
      ext v; simp; ring
    rw [heq]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hd.fderiv]
    simp only [smul_apply, smul_eq_mul, L, PiLp.proj_apply, PiLp.inner_apply, PiLp.smul_apply,
      PiLp.single_apply, RCLike.inner_apply, conj_trivial, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hdiv0 : ∀ w, torusDiv (fun _ : Dynamics.EuclideanTorus (d + 1) ↦
      EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) w = 0 := fun w ↦ by
    obtain ⟨y, rfl⟩ := Dynamics.surjective_euclideanTorusMk (d + 1) w
    have hconst : (fun _ : Dynamics.EuclideanTorus (d + 1) ↦
        EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) ∘
        Dynamics.euclideanTorusMk (d + 1) =
        fun _ ↦ EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) := rfl
    rw [torusDiv_mk, hconst]
    simp only [fderiv_const_apply, zero_apply, PiLp.zero_apply, Finset.sum_const_zero]
  rw [hgrad_eq, torusDiv_smul (hsin_cd.const_smul (-(2 * π))) (isTorusContDiff_const 1 _),
    hdiv0, mul_zero, zero_add]
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk (d + 1) z
  rw [show (fun w ↦ -(2 * π) • sinM w) = -(2 * π) • sinM from rfl,
    torusGrad_smul (-(2 * π)) sinM, hgrad_sin, cosMode_mk, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hn : ‖EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)‖ = 1 := by simp
  rw [hn]
  ring

/-- Negative separation witness: in positive dimension `d + 1`, `euclideanTorusHaar (d + 1)`
does not satisfy `IsTorusLogSobolev` with negative constant `-1`. -/
theorem not_isTorusLogSobolev_euclideanTorusHaar_neg (d : ℕ) :
    ¬ IsTorusLogSobolev (euclideanTorusHaar (d + 1)) (-1) := fun h ↦ by
  have hnn := h.nonneg
  linarith

end Witnesses

end PaperLib.ProbabilityTheory
