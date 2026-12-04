/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.WeylBumps

/-!
# Global Weyl Commutator, Anticommutator, and Sandwich Remainder Bounds

This module proves global `C^N` Weyl calculus remainder estimates parameterized by general Fourier
moments `∫ ‖w‖^p * ‖𝓕 Θ w‖` of a Schwartz cutoff `Θ : 𝓢(CoordinateSpace (n + n), ℂ)` and
derivative bounds on symbols `h`, `q`, `e`, together with their `S⁰₀,₀` specializations for
rescaled compactly supported phase-space cutoffs `Θ = (ρ₀ : ℂ) • schwartzRescaleBump z₀ hρ φ`
(`ρ₀ ≥ 1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.Analysis.Pseudodifferential.weylAnticomm_sub_two_mul_eq_integral`: exact symmetric
  second-order Taylor integral representation for
  `weylProdLeft Θ h z + weylProdRight h Θ z - 2 * Θ z * h z`.
* `PaperLib.Analysis.Pseudodifferential.weylAnticomm_sub_two_mul_bounds`: global `C^N` derivative
  bounds on the Weyl anticommutator remainder in terms of `∫ ‖w‖^(i+2) * ‖𝓕 Θ w‖`.
* `PaperLib.Analysis.Pseudodifferential.exists_weylAnticomm_sub_two_mul_bounds`: `S⁰₀,₀`
  anticommutator remainder bound for rescaled compactly supported cutoffs.
* `PaperLib.Analysis.Pseudodifferential.weylComm_eq_integral`: exact symmetric first-order integral
  representation for the Weyl commutator `weylProdRight q Θ z - weylProdLeft Θ q z`.
* `PaperLib.Analysis.Pseudodifferential.weylComm_bounds`: global `C^N` derivative bounds on the
  Weyl commutator in terms of `∫ ‖w‖^(i+1) * ‖𝓕 Θ w‖`.
* `PaperLib.Analysis.Pseudodifferential.exists_weylComm_bounds`: `S⁰₀,₀` commutator bound for
  rescaled compactly supported cutoffs.
* `PaperLib.Analysis.Pseudodifferential.weylSandwich_sub_mul_sq_bounds`: global `C^N` derivative
  bounds on the Weyl sandwich remainder `weylSandwich Θ e Θ z - Θ z * Θ z * e z` in terms of
  Fourier moments of `Θ`.
* `PaperLib.Analysis.Pseudodifferential.exists_weylSandwich_sub_mul_sq_global_S00`: `S⁰₀,₀`
  sandwich remainder bound for rescaled compactly supported cutoffs.

## References

* L. Hörmander, *The Weyl calculus of pseudo-differential operators*, Comm. Pure Appl. Math.
  **32** (1979), no. 3, 359–443, doi:10.1002/cpa.3160320304.
* N. Lerner, *Metrics on the Phase Space and Non-Selfadjoint Pseudo-Differential Operators*,
  Birkhäuser Basel, 2010, doi:10.1007/978-3-7643-8510-1.
* M. Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics **138**, American
  Mathematical Society, 2012, doi:10.1090/gsm/138.
-/

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap ENNReal Topology

namespace PaperLib.Analysis.Pseudodifferential

open TauCeti TauCeti.Symbol

section WeylCommutatorHelpers

/-- Fixing the first variable of a jointly `C^m` function yields a `C^m` function of the second
variable. Stated polymorphically to avoid unfolding `CoordinateSpace` during elaboration. -/
private lemma contDiff_snd_of_joint
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : WithTop ℕ∞} {f : E₁ → E₂ → F}
    (hf : ContDiff ℝ m (fun p : E₁ × E₂ ↦ f p.1 p.2)) (x : E₁) :
    ContDiff ℝ m (f x) :=
  hf.comp (contDiff_prodMk_right x)

/-- Norm bound `‖(1/2) • J w‖ ≤ ‖w‖` for the symplectic rotation. -/
private lemma norm_half_sympJ_le {n : ℕ} (w : CoordinateSpace (n + n)) :
    ‖(1 / 2 : ℝ) • sympJ n w‖ ≤ ‖w‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
  linarith [norm_nonneg w]

/-- Norm of a Bochner integral bounded by the integral of an a.e. dominating function. -/
private lemma norm_integral_le_of_ae_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {g : α → ℝ}
    (hg : Integrable g μ) (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) :
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, g x ∂μ :=
  (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hg hfg)

/-- Fourier transform of a complex scalar multiple of a Schwartz function. -/
private lemma fourier_smul_schwartz {n : ℕ} (c : ℂ)
    (ψ : 𝓢(CoordinateSpace (n + n), ℂ)) (w : CoordinateSpace (n + n)) :
    𝓕 (c • ψ) w = c * 𝓕 ψ w := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [smul_apply, smul_eq_mul, Circle.smul_def]; ring

/-- Scaled Fourier moment bound for `Θ = (ρ₀ : ℂ) • schwartzRescaleBump z₀ hρ φ`. -/
private lemma integral_norm_pow_mul_fourier_scaled {n : ℕ}
    (z₀ : CoordinateSpace (n + n)) {ρ₀ C_F B_φ : ℝ} (hρ : 0 < ρ₀)
    (φ : 𝓢(CoordinateSpace (n + n), ℂ)) {P : ℕ}
    (hCF : ∫ ξ : CoordinateSpace (n + n), (1 + ‖ξ‖) ^ P * ‖𝓕 φ ξ‖ ≤ C_F * B_φ)
    {m : ℕ} (hm : m ≤ P) :
    ∫ w : CoordinateSpace (n + n),
      ‖w‖ ^ m * ‖𝓕 ((ρ₀ : ℂ) • schwartzRescaleBump z₀ hρ φ) w‖ ≤
      ρ₀ * ρ₀⁻¹ ^ m * (C_F * B_φ) := by
  let ψ := schwartzRescaleBump z₀ hρ φ
  have hrew : (fun w : CoordinateSpace (n + n) ↦ ‖w‖ ^ m * ‖𝓕 ((ρ₀ : ℂ) • ψ) w‖) =
      fun w ↦ ρ₀ * (‖w‖ ^ m * ‖𝓕 ψ w‖) := by
    funext w
    rw [fourier_smul_schwartz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]; ring
  rw [hrew, integral_const_mul, integral_norm_pow_mul_fourier_schwartzRescaleBump z₀ hρ φ m]
  have h1 : ∫ ξ : CoordinateSpace (n + n), ‖ξ‖ ^ m * ‖𝓕 φ ξ‖ ≤ C_F * B_φ := by
    have hpt : ∀ ξ : CoordinateSpace (n + n),
        ‖ξ‖ ^ m * ‖𝓕 φ ξ‖ ≤ (1 + ‖ξ‖) ^ P * ‖𝓕 φ ξ‖ := fun ξ ↦ by
      gcongr
      calc ‖ξ‖ ^ m ≤ (1 + ‖ξ‖) ^ m := by gcongr; linarith
        _ ≤ (1 + ‖ξ‖) ^ P := pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) hm
    exact (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
      (integrable_one_add_norm_pow_mul_schwartz (𝓕 φ) P) (.of_forall hpt)).trans hCF
  calc ρ₀ * (ρ₀⁻¹ ^ m * ∫ ξ, ‖ξ‖ ^ m * ‖𝓕 φ ξ‖)
      ≤ ρ₀ * (ρ₀⁻¹ ^ m * (C_F * B_φ)) := by gcongr
    _ = ρ₀ * ρ₀⁻¹ ^ m * (C_F * B_φ) := by ring

/-- Smoothness of `q ↦ 𝐞 (f q)` from a smooth real-valued map `f`. -/
private lemma contDiff_fourierChar {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : Q → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun q ↦ (𝐞 (f q) : ℂ)) := by
  have heq : (fun q ↦ (𝐞 (f q) : ℂ)) =
      fun q ↦ Complex.exp (((2 * π : ℂ) * Complex.I) * (f q : ℂ)) := by
    funext q; rw [Real.fourierChar_apply]; congr 1; push_cast; ring
  rw [heq]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf)).cexp

/-- Smoothness of `q ↦ 𝐞 ⟪z q, w q⟫` from smooth real-valued maps `z, w`. -/
private lemma contDiff_fourierChar_inner {Q E : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z w : Q → E} (hz : ContDiff ℝ ∞ z) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun q ↦ (𝐞 (⟪z q, w q⟫) : ℂ)) :=
  contDiff_fourierChar (hz.inner ℝ hw)

/-- Smoothness of `y ↦ D^m f (y + w) (v, ..., v)` for `f ∈ C^{N+m}`. -/
private lemma contDiff_iteratedFDeriv_apply_const_add
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N m : ℕ} {f : E → F} (hf : ContDiff ℝ ((N + m : ℕ) : ℕ∞) f) (v w : E) :
    ContDiff ℝ N (fun y ↦ iteratedFDeriv ℝ m f (y + w) (fun _ ↦ v)) :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) F (fun _ ↦ v)).contDiff.comp
    (hf.iteratedFDeriv_right (m := N) (by exact_mod_cast le_rfl))).comp
    (contDiff_id.add contDiff_const)

/-- Almost-everywhere membership `p.2 ∈ Icc 0 1` under `μ.prod (volume.restrict (Icc 0 1))`. -/
private lemma ae_snd_mem_Icc {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    ∀ᵐ p : X × ℝ ∂(μ.prod (volume.restrict (Set.Icc (0 : ℝ) 1))),
      p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)]
  exact .of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc

/-- Elementary bound `(2 * π) ^ i ≤ (2 * π + 1) ^ N` for `i ≤ N`. -/
private lemma two_pi_pow_le {i N : ℕ} (hi : i ≤ N) : (2 * π) ^ i ≤ (2 * π + 1) ^ N :=
  (pow_le_pow_left₀ (by positivity) (by linarith) i).trans
    (pow_le_pow_right₀ (by linarith [Real.pi_pos]) hi)

/-- Symmetric 1D first-order FTC on `Icc 0 1`:
`q (z + v) - q (z - v) = ∫ t in Icc 0 1, (D¹ q (z + t • v) v + D¹ q (z - t • v) v)`. -/
private lemma ftc_symm_one_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → ℂ} (hq : ContDiff ℝ 1 q) (z v : E) :
    q (z + v) - q (z - v) =
      ∫ t in Set.Icc (0 : ℝ) 1,
        (fderiv ℝ q (z + t • v) v + fderiv ℝ q (z - t • v) v) := by
  have hlin_p : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hlin_m : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z - s • v) (-v) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_sub z
  have hd_p : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ q (z + s • v)) (fderiv ℝ q (z + t • v) v) t :=
    fun t ↦ (hq.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hlin_p t)
  have hd_m : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -q (z - s • v)) (fderiv ℝ q (z - t • v) v) t :=
    fun t ↦ by
      have h1 := ((hq.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hlin_m t)).neg
      change HasDerivAt (fun s : ℝ ↦ -q (z - s • v)) (-fderiv ℝ q (z - t • v) (-v)) t at h1
      rwa [map_neg, neg_neg] at h1
  have hcont_p : Continuous fun t : ℝ ↦ fderiv ℝ q (z + t • v) v :=
    ((hq.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hcont_m : Continuous fun t : ℝ ↦ fderiv ℝ q (z - t • v) v :=
    ((hq.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ q (z + s • v) + (-q (z - s • v)))
    (f' := fun t : ℝ ↦ fderiv ℝ q (z + t • v) v + fderiv ℝ q (z - t • v) v)
    (a := 0) (b := 1) (fun t _ ↦ (hd_p t).add (hd_m t))
    ((hcont_p.add hcont_m).intervalIntegrable 0 1)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hftc]
  simp only [one_smul, zero_smul, add_zero, sub_zero]
  ring

/-- Symmetric 1D second-order Taylor formula on `Icc 0 1`:
`h (z + v) + h (z - v) - 2 * h z =
  ∫ t in Icc 0 1, (1 - t) * (D² h (z + t • v) (v, v) + D² h (z - t • v) (v, v))`. -/
private lemma taylor_symm_two_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℂ} (hh : ContDiff ℝ 2 h) (z v : E) :
    h (z + v) + h (z - v) - 2 * h z =
      ∫ t in Set.Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) *
        (iteratedFDeriv ℝ 2 h (z + t • v) (fun _ ↦ v) +
          iteratedFDeriv ℝ 2 h (z - t • v) (fun _ ↦ v)) := by
  have h1d : ∀ w : E,
      h (z + w) - h z - fderiv ℝ h z w =
        ∫ t in Set.Icc (0 : ℝ) 1,
          ((1 - t : ℝ) : ℂ) * iteratedFDeriv ℝ 2 h (z + t • w) (fun _ ↦ w) := fun w ↦ by
    have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z + s • w) w t := fun t ↦ by
      simpa using ((hasDerivAt_id t).smul_const w).const_add z
    have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ h (z + s • w)) (fderiv ℝ h (z + t • w) w) t :=
      fun t ↦ (hh.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hlin t)
    have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ fderiv ℝ h (z + s • w) w)
        (iteratedFDeriv ℝ 2 h (z + t • w) (fun _ ↦ w)) t := fun t ↦ by
      have hfd : HasFDerivAt (fun y ↦ fderiv ℝ h y w)
          ((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ (fderiv ℝ h) (z + t • w)))
          (z + t • w) :=
        (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp (z + t • w)
          (((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt)
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply]
        using hfd.comp_hasDerivAt t (hlin t)
    have hc1 : Continuous fun t : ℝ ↦ fderiv ℝ h (z + t • w) w :=
      ((hh.continuous_fderiv (by norm_num)).comp
        (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hc2 : Continuous fun t : ℝ ↦ iteratedFDeriv ℝ 2 h (z + t • w) (fun _ ↦ w) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℂ (fun _ ↦ w)).continuous.comp
        ((hh.continuous_iteratedFDeriv le_rfl).comp
          (continuous_const.add (continuous_id.smul continuous_const)))
    simpa only [one_smul, zero_smul, add_zero] using taylor_order_two_Icc hd1 hd2 hc1 hc2
  have hp := h1d v
  have hm := h1d (-v)
  have hm' : h (z - v) - h z + fderiv ℝ h z v =
      ∫ t in Set.Icc (0 : ℝ) 1,
        ((1 - t : ℝ) : ℂ) * iteratedFDeriv ℝ 2 h (z - t • v) (fun _ ↦ v) := by
    rw [← sub_eq_add_neg, map_neg, sub_neg_eq_add] at hm
    rw [hm]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hneg2 : iteratedFDeriv ℝ 2 h (z + t • (-v)) (fun _ : Fin 2 ↦ -v) =
        iteratedFDeriv ℝ 2 h (z - t • v) (fun _ : Fin 2 ↦ v) := by
      have hsm : (fun _ : Fin 2 ↦ -v) = fun _ : Fin 2 ↦ (-1 : ℝ) • v := by ext _; simp
      rw [smul_neg, ← sub_eq_add_neg, hsm, ContinuousMultilinearMap.map_smul_univ]; simp
    dsimp only; rw [hneg2]
  have hint : ∀ w : E, Integrable (fun t : ℝ ↦
      ((1 - t : ℝ) : ℂ) * iteratedFDeriv ℝ 2 h (z + t • w) (fun _ ↦ w))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun w ↦
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℂ (fun _ ↦ w)).continuous.comp
        ((hh.continuous_iteratedFDeriv le_rfl).comp (continuous_const.add
          (continuous_id.smul continuous_const))))).continuousOn.integrableOn_Icc
  have hint_m : Integrable (fun t : ℝ ↦
      ((1 - t : ℝ) : ℂ) * iteratedFDeriv ℝ 2 h (z - t • v) (fun _ ↦ v))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (hint (-v)).congr (.of_forall fun t ↦ by
      have hsm : (fun _ : Fin 2 ↦ -v) = fun _ : Fin 2 ↦ (-1 : ℝ) • v := by ext _; simp
      dsimp only; rw [smul_neg, ← sub_eq_add_neg, hsm, ContinuousMultilinearMap.map_smul_univ]
      simp)
  calc h (z + v) + h (z - v) - 2 * h z
      = (h (z + v) - h z - fderiv ℝ h z v) + (h (z - v) - h z + fderiv ℝ h z v) := by ring
    _ = (∫ t in Set.Icc (0 : ℝ) 1,
          ((1 - t : ℝ) : ℂ) * iteratedFDeriv ℝ 2 h (z + t • v) (fun _ ↦ v)) +
        (∫ t in Set.Icc (0 : ℝ) 1,
          ((1 - t : ℝ) : ℂ) * iteratedFDeriv ℝ 2 h (z - t • v) (fun _ ↦ v)) := by rw [hp, hm']
    _ = ∫ t in Set.Icc (0 : ℝ) 1,
          (((1 - t : ℝ) : ℂ) * iteratedFDeriv ℝ 2 h (z + t • v) (fun _ ↦ v) +
           ((1 - t : ℝ) : ℂ) * iteratedFDeriv ℝ 2 h (z - t • v) (fun _ ↦ v)) :=
        (integral_add (hint v) hint_m).symm
    _ = _ := integral_congr_ae (.of_forall fun t ↦ by ring)

/-- Integrability of `‖w‖^m * ‖𝓕 Θ w‖` for any Schwartz function `Θ`. -/
private lemma integrable_norm_pow_mul_fourier {n : ℕ}
    (Θ : 𝓢(CoordinateSpace (n + n), ℂ)) (m : ℕ) :
    Integrable (fun w : CoordinateSpace (n + n) ↦ ‖w‖ ^ m * ‖𝓕 Θ w‖) volume := by
  refine (integrable_one_add_norm_pow_mul_schwartz (𝓕 Θ) m).mono'
    ((continuous_norm.pow m).mul (𝓕 Θ).continuous.norm).aestronglyMeasurable
    (.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr; linarith

/-- Integrability of `w ↦ 𝐞 ⟪z, w⟫ * 𝓕 Θ w * f (z + s • (1/2) J w)` for `|s| ≤ 1` and a
continuous polynomially bounded symbol `f`. -/
private lemma integrable_fourierChar_mul_fourier_mul_shift {n : ℕ}
    {f : CoordinateSpace (n + n) → ℂ} {Cf : ℝ} {Mf : ℕ}
    (hf : Continuous f) (hf_poly : ∀ y, ‖f y‖ ≤ Cf * (1 + ‖y‖) ^ Mf)
    (Θ : 𝓢(CoordinateSpace (n + n), ℂ)) (z : CoordinateSpace (n + n))
    {s : ℝ} (hs : |s| ≤ 1) :
    Integrable (fun w : CoordinateSpace (n + n) ↦
      (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * f (z + s • ((1 / 2 : ℝ) • sympJ n w))) volume := by
  have hCf0 : 0 ≤ Cf := by
    have h0 := hf_poly 0; simp only [norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hc : Continuous fun w : CoordinateSpace (n + n) ↦
      (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * f (z + s • ((1 / 2 : ℝ) • sympJ n w)) := by
    have h1 : Continuous fun w : CoordinateSpace (n + n) ↦ (𝐞 (⟪z, w⟫) : ℂ) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_const.inner continuous_id))
    have h2 : Continuous fun w : CoordinateSpace (n + n) ↦
        z + s • ((1 / 2 : ℝ) • sympJ n w) :=
      continuous_const.add (((sympJ n).continuous.const_smul (1 / 2 : ℝ)).const_smul s)
    exact (h1.mul (𝓕 Θ).continuous).mul (hf.comp h2)
  refine ((integrable_one_add_norm_pow_mul_schwartz (𝓕 Θ) Mf).const_mul
    (Cf * (1 + ‖z‖) ^ Mf)).mono' hc.aestronglyMeasurable (.of_forall fun w ↦ ?_)
  rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
  have hsw : ‖s • ((1 / 2 : ℝ) • sympJ n w)‖ ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |s| * ‖(1 / 2 : ℝ) • sympJ n w‖ ≤ 1 * ‖w‖ :=
          mul_le_mul hs (norm_half_sympJ_le w) (norm_nonneg _) zero_le_one
      _ = ‖w‖ := one_mul _
  have hpeet : (1 + ‖z + s • ((1 / 2 : ℝ) • sympJ n w)‖) ^ Mf ≤
      (1 + ‖z‖) ^ Mf * (1 + ‖w‖) ^ Mf :=
    (one_add_norm_add_pow_le z _ Mf).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) Mf)
        (by positivity))
  calc ‖𝓕 Θ w‖ * ‖f (z + s • ((1 / 2 : ℝ) • sympJ n w))‖
      ≤ ‖𝓕 Θ w‖ * (Cf * ((1 + ‖z‖) ^ Mf * (1 + ‖w‖) ^ Mf)) := by
        gcongr; exact (hf_poly _).trans (mul_le_mul_of_nonneg_left hpeet hCf0)
    _ = Cf * (1 + ‖z‖) ^ Mf * ((1 + ‖w‖) ^ Mf * ‖𝓕 Θ w‖) := by ring

/-- Integral over `μ.prod (volume.restrict (Icc 0 1))` of a `t`-independent function times `1`. -/
private lemma integral_prod_Icc_const_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] (f : X → ℝ) :
    ∫ p : X × ℝ, f p.1 * (1 : ℝ) ∂(μ.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) =
      ∫ x, f x ∂μ := by
  rw [integral_prod_mul f (fun _ : ℝ ↦ (1 : ℝ)), integral_const, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one,
    smul_eq_mul, mul_one, mul_one]

/-- Binomial sum bound `∑ i ≤ k, f i ≤ 2^N * A` when `f i ≤ C(k, i) * A`, `k ≤ N`, `0 ≤ A`. -/
private lemma sum_choose_mul_le_two_pow {k N : ℕ} (hk : k ≤ N) {A : ℝ} (hA : 0 ≤ A)
    {f : ℕ → ℝ} (hf : ∀ i ∈ Finset.range (k + 1), f i ≤ (k.choose i : ℝ) * A) :
    ∑ i ∈ Finset.range (k + 1), f i ≤ (2 : ℝ) ^ N * A := by
  calc ∑ i ∈ Finset.range (k + 1), f i
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A := Finset.sum_le_sum hf
    _ = (2 : ℝ) ^ k * A := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; norm_cast
    _ ≤ (2 : ℝ) ^ N * A := by gcongr; exact one_le_two

/-- Joint `C^N` differentiability and dominated bound on `U` yield `C^N` and the `‖D^k ∫ U‖`
bound for `R = fun z ↦ ∫ p, U p z ∂μ`. -/
private lemma contDiff_and_norm_iteratedFDeriv_integral_le
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P]
    [OpensMeasurableSpace P] [SecondCountableTopology P] {μ : Measure P}
    {n N : ℕ} {U : P → CoordinateSpace (n + n) → ℂ} {R : CoordinateSpace (n + n) → ℂ}
    {bnd : ℕ → P → ℝ}
    (hR_eq : R = fun z ↦ ∫ p, U p z ∂μ)
    (hU_joint : ContDiff ℝ N (fun q : P × CoordinateSpace (n + n) ↦ U q.1 q.2))
    (hbnd_int : ∀ k ≤ N, Integrable (bnd k) μ)
    (hU_pt : ∀ k ≤ N, ∀ᵐ p ∂μ, ∀ z, ‖iteratedFDeriv ℝ k (U p) z‖ ≤ bnd k p)
    {M : ℕ → ℝ} (hInt_le : ∀ k ≤ N, ∫ p, bnd k p ∂μ ≤ M k) :
    ContDiff ℝ N R ∧ ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k R z‖ ≤ M k := by
  have hU_cd : ∀ p, ContDiff ℝ N (U p) := fun p ↦ contDiff_snd_of_joint hU_joint p
  have hmeas : ∀ k ≤ N, ∀ x, AEStronglyMeasurable (fun p ↦ iteratedFDeriv ℝ k (U p) x) μ :=
    fun k hk x ↦ (continuous_iteratedFDeriv_param hU_joint hk x).aestronglyMeasurable
  refine ⟨by rw [hR_eq]; exact contDiff_integral (.of_forall hU_cd) hmeas hbnd_int hU_pt,
    fun k hk z ↦ ?_⟩
  rw [hR_eq, iteratedFDeriv_integral (.of_forall hU_cd) hmeas hbnd_int hU_pt hk]
  exact (norm_integral_le_of_ae_le (hbnd_int k hk)
    ((hU_pt k hk).mono fun p hp ↦ hp z)).trans (hInt_le k hk)

end WeylCommutatorHelpers

section WeylAnticommBounds

/-- Exact integral representation for the Weyl anticommutator remainder
`weylProdLeft Θ h z + weylProdRight h Θ z - 2 * Θ z * h z`. -/
public theorem weylAnticomm_sub_two_mul_eq_integral {n : ℕ}
    {h : CoordinateSpace (n + n) → ℂ} {Ch M₂ : ℝ} {Mh : ℕ}
    (hh : ContDiff ℝ 2 h)
    (hh_poly : ∀ y, ‖h y‖ ≤ Ch * (1 + ‖y‖) ^ Mh)
    (hh2_bd : ∀ y, ‖iteratedFDeriv ℝ 2 h y‖ ≤ M₂)
    (Θ : 𝓢(CoordinateSpace (n + n), ℂ)) (z : CoordinateSpace (n + n)) :
    weylProdLeft Θ h z + weylProdRight h Θ z - 2 * Θ z * h z =
      ∫ p : CoordinateSpace (n + n) × ℝ,
        ((1 - p.2 : ℝ) : ℂ) * (𝐞 (⟪z, p.1⟫) : ℂ) * 𝓕 Θ p.1 *
          (iteratedFDeriv ℝ 2 h (z + p.2 • ((1 / 2 : ℝ) • sympJ n p.1))
              (fun _ ↦ (1 / 2 : ℝ) • sympJ n p.1) +
            iteratedFDeriv ℝ 2 h (z - p.2 • ((1 / 2 : ℝ) • sympJ n p.1))
              (fun _ ↦ (1 / 2 : ℝ) • sympJ n p.1))
        ∂(volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hh2_bd 0)
  let v : CoordinateSpace (n + n) → CoordinateSpace (n + n) := fun w ↦ (1 / 2 : ℝ) • sympJ n w
  have hv_le : ∀ w, ‖v w‖ ≤ ‖w‖ := norm_half_sympJ_le
  have hint_shift : ∀ s : ℝ, |s| ≤ 1 →
      Integrable (fun w : CoordinateSpace (n + n) ↦
        (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * h (z + s • v w)) volume := fun s hs ↦
    integrable_fourierChar_mul_fourier_mul_shift hh.continuous hh_poly Θ z hs
  have hint_L : Integrable (fun w ↦ (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * h (z - v w)) volume :=
    (hint_shift (-1) (by norm_num)).congr (.of_forall fun w ↦ by
      simp only [neg_one_smul, ← sub_eq_add_neg])
  have hint_R : Integrable (fun w ↦ (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * h (z + v w)) volume :=
    (hint_shift 1 (by norm_num)).congr (.of_forall fun w ↦ by simp only [one_smul])
  have hint_0 : Integrable (fun w ↦ (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * (2 * h z)) volume :=
    ((hint_shift 0 (by norm_num)).const_mul 2).congr (.of_forall fun w ↦ by
      simp only [zero_smul, add_zero]; ring)
  have h2Θ : 2 * Θ z * h z = ∫ w, (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * (2 * h z) := by
    have hinv : ∫ w : CoordinateSpace (n + n), (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w = Θ z := by
      simpa [weylProdLeft_eq, mul_one] using weylProdLeft_one Θ z
    rw [integral_mul_const, hinv]; ring
  let F : CoordinateSpace (n + n) × ℝ → ℂ := fun p ↦
    ((1 - p.2 : ℝ) : ℂ) * (𝐞 (⟪z, p.1⟫) : ℂ) * 𝓕 Θ p.1 *
      (iteratedFDeriv ℝ 2 h (z + p.2 • v p.1) (fun _ ↦ v p.1) +
        iteratedFDeriv ℝ 2 h (z - p.2 • v p.1) (fun _ ↦ v p.1))
  have hF_int : Integrable F (volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    have hcont_v : Continuous fun p : CoordinateSpace (n + n) × ℝ ↦ v p.1 :=
      ((sympJ n).continuous.comp continuous_fst).const_smul (1 / 2 : ℝ)
    have hcont_d2 : ∀ sgn : ℝ, Continuous fun p : CoordinateSpace (n + n) × ℝ ↦
        iteratedFDeriv ℝ 2 h (z + (sgn * p.2) • v p.1) (fun _ ↦ v p.1) := fun sgn ↦
      continuous_eval.comp (((hh.continuous_iteratedFDeriv le_rfl).comp
        (continuous_const.add ((continuous_const.mul continuous_snd).smul hcont_v))).prodMk
          (continuous_pi fun _ ↦ hcont_v))
    have hcont_F : Continuous F := by
      have hph : Continuous fun p : CoordinateSpace (n + n) × ℝ ↦ (𝐞 (⟪z, p.1⟫) : ℂ) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_const.inner continuous_fst))
      refine (((Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_snd)).mul hph).mul
        ((𝓕 Θ).continuous.comp continuous_fst)).mul ?_
      have hsum_eq : (fun p : CoordinateSpace (n + n) × ℝ ↦
            iteratedFDeriv ℝ 2 h (z + p.2 • v p.1) (fun _ ↦ v p.1) +
            iteratedFDeriv ℝ 2 h (z - p.2 • v p.1) (fun _ ↦ v p.1)) =
          fun p ↦ iteratedFDeriv ℝ 2 h (z + ((1 : ℝ) * p.2) • v p.1) (fun _ ↦ v p.1) +
            iteratedFDeriv ℝ 2 h (z + ((-1 : ℝ) * p.2) • v p.1) (fun _ ↦ v p.1) :=
        funext fun p ↦ by rw [one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg]
      rw [hsum_eq]; exact (hcont_d2 1).add (hcont_d2 (-1))
    have hdom : Integrable (fun p : CoordinateSpace (n + n) × ℝ ↦
        (2 * M₂) * (((1 + ‖p.1‖) ^ 2 * ‖𝓕 Θ p.1‖) * (1 : ℝ)))
        (volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
      ((integrable_one_add_norm_pow_mul_schwartz (𝓕 Θ) 2).mul_prod
        (integrable_const (1 : ℝ))).const_mul (2 * M₂)
    refine hdom.mono' hcont_F.aestronglyMeasurable ?_
    filter_upwards [ae_snd_mem_Icc (volume : Measure (CoordinateSpace (n + n)))] with ⟨w, t⟩ ht
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.2]), Circle.norm_coe, mul_one]
    have hbd_op : ∀ y, ‖iteratedFDeriv ℝ 2 h y (fun _ ↦ v w)‖ ≤ M₂ * (1 + ‖w‖) ^ 2 := fun y ↦ by
      have hle := (iteratedFDeriv ℝ 2 h y).le_opNorm (fun _ : Fin 2 ↦ v w)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      exact hle.trans (mul_le_mul (hh2_bd y) (pow_le_pow_left₀ (norm_nonneg _)
        (by linarith [hv_le w]) 2) (by positivity) hM₂0)
    have hsum : ‖iteratedFDeriv ℝ 2 h (z + t • v w) (fun _ ↦ v w) +
          iteratedFDeriv ℝ 2 h (z - t • v w) (fun _ ↦ v w)‖ ≤ 2 * M₂ * (1 + ‖w‖) ^ 2 :=
      (norm_add_le _ _).trans (by linarith [hbd_op (z + t • v w), hbd_op (z - t • v w)])
    calc (1 - t) * ‖𝓕 Θ w‖ * ‖iteratedFDeriv ℝ 2 h (z + t • v w) (fun _ ↦ v w) +
            iteratedFDeriv ℝ 2 h (z - t • v w) (fun _ ↦ v w)‖
        ≤ 1 * ‖𝓕 Θ w‖ * (2 * M₂ * (1 + ‖w‖) ^ 2) := by gcongr; linarith [ht.1]
      _ = 2 * M₂ * ((1 + ‖w‖) ^ 2 * ‖𝓕 Θ w‖ * 1) := by ring
  have hint_LR : Integrable (fun w ↦ (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * h (z - v w) +
      (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * h (z + v w)) volume := hint_L.add hint_R
  have hsub_int : (∫ w, (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * h (z - v w)) +
      (∫ w, (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * h (z + v w)) -
      (∫ w, (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * (2 * h z)) =
      ∫ w, ((𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * h (z - v w) +
        (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * h (z + v w) -
        (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * (2 * h z)) := by
    rw [← integral_add hint_L hint_R, ← integral_sub hint_LR hint_0]
  rw [weylProdLeft_eq, weylProdRight_eq, h2Θ, hsub_int, integral_prod _ hF_int]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  have h1 : (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * h (z - v w) + (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * h (z + v w) -
      (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * (2 * h z) =
      ((𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w) * (h (z + v w) + h (z - v w) - 2 * h z) := by ring
  rw [h1, taylor_symm_two_Icc hh z (v w), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [F]; ring

/-- **Fourier-moment Weyl anticommutator remainder bounds.**
For any Schwartz cutoff `Θ` and `h ∈ C^{N+2}` of polynomial growth satisfying
`‖D^{j+2} h y‖ ≤ M_d j` (`j ≤ N`), the remainder
`R z = weylProdLeft Θ h z + weylProdRight h Θ z - 2 * Θ z * h z` is globally `C^N` with
`‖D^k R z‖ ≤ 2 * ∑ i ≤ k, C(k, i) * (2π)^i * M_d (k - i) * ∫ ‖w‖^(i+2) * ‖𝓕 Θ w‖`. -/
public theorem weylAnticomm_sub_two_mul_bounds {n N : ℕ}
    (Θ : 𝓢(CoordinateSpace (n + n), ℂ))
    {h : CoordinateSpace (n + n) → ℂ} {M_d : ℕ → ℝ}
    (hh : ContDiff ℝ ((N + 2 : ℕ) : ℕ∞) h)
    (hh_poly : ∃ (Ch : ℝ) (Mh : ℕ), ∀ y, ‖h y‖ ≤ Ch * (1 + ‖y‖) ^ Mh)
    (hh_deriv : ∀ j ≤ N, ∀ y, ‖iteratedFDeriv ℝ (j + 2) h y‖ ≤ M_d j) :
    let R := fun z ↦ weylProdLeft Θ h z + weylProdRight h Θ z - 2 * Θ z * h z
    ContDiff ℝ N R ∧ ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k R z‖ ≤
      2 * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * π) ^ i * M_d (k - i) *
        ∫ w : CoordinateSpace (n + n), ‖w‖ ^ (i + 2) * ‖𝓕 Θ w‖ := by
  obtain ⟨Ch, Mh, hh_poly'⟩ := hh_poly
  let R := fun z ↦ weylProdLeft Θ h z + weylProdRight h Θ z - 2 * Θ z * h z
  let v : CoordinateSpace (n + n) → CoordinateSpace (n + n) := fun w ↦ (1 / 2 : ℝ) • sympJ n w
  have hv_le : ∀ w, ‖v w‖ ≤ ‖w‖ := norm_half_sympJ_le
  let μ : Measure (CoordinateSpace (n + n) × ℝ) :=
    volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))
  let U : (CoordinateSpace (n + n) × ℝ) → CoordinateSpace (n + n) → ℂ := fun p z ↦
    ((1 - p.2 : ℝ) : ℂ) * (𝐞 (⟪z, p.1⟫) : ℂ) * 𝓕 Θ p.1 *
      (iteratedFDeriv ℝ 2 h (z + p.2 • v p.1) (fun _ ↦ v p.1) +
        iteratedFDeriv ℝ 2 h (z - p.2 • v p.1) (fun _ ↦ v p.1))
  have hR_eq : R = fun z ↦ ∫ p, U p z ∂μ := funext fun z ↦
    weylAnticomm_sub_two_mul_eq_integral
      (hh.of_le (m := ((2 : ℕ) : ℕ∞)) (by exact_mod_cast (by omega : 2 ≤ N + 2)))
      hh_poly' (hh_deriv 0 (Nat.zero_le N)) Θ z
  have hU_joint : ContDiff ℝ N
      (fun q : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦ U q.1 q.2) := by
    dsimp only [U, v]
    have h1t : ContDiff ℝ ∞
        (fun q : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦
          ((1 - q.1.2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst.snd)
    have hph := contDiff_fourierChar_inner
      (z := fun q : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦ q.2)
      (w := fun q ↦ q.1.1) contDiff_snd contDiff_fst.fst
    have hFΘ : ContDiff ℝ ∞
        (fun q : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦ 𝓕 Θ q.1.1) :=
      (𝓕 Θ).smooth'.comp contDiff_fst.fst
    have hv_inf : ContDiff ℝ ∞
        (fun q : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦
          (1 / 2 : ℝ) • sympJ n q.1.1) :=
      ((sympJ n).toContinuousLinearMap.contDiff.comp contDiff_fst.fst).const_smul (1 / 2 : ℝ)
    have hd2_h : ContDiff ℝ N (fderiv ℝ (fderiv ℝ h)) :=
      (hh.fderiv_right (m := ((N + 1 : ℕ) : ℕ∞))
        (by exact_mod_cast (by omega : N + 1 + 1 ≤ N + 2))).fderiv_right
        (m := N) (by exact_mod_cast le_rfl)
    have hd2_sgn : ∀ sgn : ℝ, ContDiff ℝ N
        (fun q : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦
          iteratedFDeriv ℝ 2 h (q.2 + (sgn * q.1.2) • ((1 / 2 : ℝ) • sympJ n q.1.1))
            (fun _ ↦ (1 / 2 : ℝ) • sympJ n q.1.1)) := fun sgn ↦ by
      have heq : (fun q : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦
            iteratedFDeriv ℝ 2 h (q.2 + (sgn * q.1.2) • ((1 / 2 : ℝ) • sympJ n q.1.1))
              (fun _ ↦ (1 / 2 : ℝ) • sympJ n q.1.1)) =
          fun q ↦ fderiv ℝ (fderiv ℝ h) (q.2 + (sgn * q.1.2) • ((1 / 2 : ℝ) • sympJ n q.1.1))
            ((1 / 2 : ℝ) • sympJ n q.1.1) ((1 / 2 : ℝ) • sympJ n q.1.1) := by
        funext q; rw [iteratedFDeriv_two_apply]
      rw [heq]
      have harg : ContDiff ℝ ∞
          (fun q : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦
            q.2 + (sgn * q.1.2) • ((1 / 2 : ℝ) • sympJ n q.1.1)) :=
        contDiff_snd.add ((contDiff_const.mul contDiff_fst.snd).smul hv_inf)
      exact ((hd2_h.comp (harg.of_le (mod_cast le_top))).clm_apply
        (hv_inf.of_le (mod_cast le_top))).clm_apply (hv_inf.of_le (mod_cast le_top))
    refine (((h1t.of_le (mod_cast le_top)).mul (hph.of_le (mod_cast le_top))).mul
      (hFΘ.of_le (mod_cast le_top))).mul ?_
    have hsum_eq : (fun q : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦
          iteratedFDeriv ℝ 2 h (q.2 + q.1.2 • ((1 / 2 : ℝ) • sympJ n q.1.1))
            (fun _ ↦ (1 / 2 : ℝ) • sympJ n q.1.1) +
          iteratedFDeriv ℝ 2 h (q.2 - q.1.2 • ((1 / 2 : ℝ) • sympJ n q.1.1))
            (fun _ ↦ (1 / 2 : ℝ) • sympJ n q.1.1)) =
        fun q ↦ iteratedFDeriv ℝ 2 h (q.2 + ((1 : ℝ) * q.1.2) • ((1 / 2 : ℝ) • sympJ n q.1.1))
            (fun _ ↦ (1 / 2 : ℝ) • sympJ n q.1.1) +
          iteratedFDeriv ℝ 2 h (q.2 + ((-1 : ℝ) * q.1.2) • ((1 / 2 : ℝ) • sympJ n q.1.1))
            (fun _ ↦ (1 / 2 : ℝ) • sympJ n q.1.1) :=
      funext fun q ↦ by rw [one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg]
    rw [hsum_eq]; exact (hd2_sgn 1).add (hd2_sgn (-1))
  have hU_cd : ∀ p, ContDiff ℝ N (U p) := fun p ↦ contDiff_snd_of_joint hU_joint p
  let bnd : ℕ → (CoordinateSpace (n + n) × ℝ) → ℝ := fun k p ↦
    2 * ‖𝓕 Θ p.1‖ *
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * π) ^ i * M_d (k - i) *
        ‖p.1‖ ^ (i + 2) * (1 : ℝ)
  have hU_pt : ∀ k ≤ N, ∀ᵐ p ∂μ, ∀ z, ‖iteratedFDeriv ℝ k (U p) z‖ ≤ bnd k p := by
    intro k hk
    filter_upwards [ae_snd_mem_Icc (volume : Measure (CoordinateSpace (n + n)))] with ⟨w, t⟩ ht z
    let ph : CoordinateSpace (n + n) → ℂ := fun y ↦ (𝐞 (⟪y, w⟫) : ℂ)
    let gp : CoordinateSpace (n + n) → ℂ :=
      fun y ↦ iteratedFDeriv ℝ 2 h (y + t • v w) (fun _ ↦ v w)
    let gm : CoordinateSpace (n + n) → ℂ :=
      fun y ↦ iteratedFDeriv ℝ 2 h (y + (-t) • v w) (fun _ ↦ v w)
    have hU_eq : U (w, t) = fun y ↦ (((1 - t : ℝ) : ℂ) * 𝓕 Θ w) • (ph y * (gp y + gm y)) := by
      funext y; dsimp only [U, ph, gp, gm]
      rw [smul_eq_mul, neg_smul, ← sub_eq_add_neg]; ring
    have hph_cd : ContDiff ℝ N ph :=
      (contDiff_fourierChar_inner contDiff_id contDiff_const).of_le (mod_cast le_top)
    have hgp_cd : ContDiff ℝ N gp := contDiff_iteratedFDeriv_apply_const_add hh (v w) (t • v w)
    have hgm_cd : ContDiff ℝ N gm := contDiff_iteratedFDeriv_apply_const_add hh (v w) ((-t) • v w)
    have hc_le : ‖((1 - t : ℝ) : ℂ) * 𝓕 Θ w‖ ≤ ‖𝓕 Θ w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
      calc (1 - t) * ‖𝓕 Θ w‖ ≤ 1 * ‖𝓕 Θ w‖ := by gcongr; linarith [ht.1]
        _ = ‖𝓕 Θ w‖ := one_mul _
    rw [hU_eq, iteratedFDeriv_const_smul_apply'
      ((hph_cd.mul (hgp_cd.add hgm_cd)).contDiffAt.of_le (by exact_mod_cast hk)), norm_smul]
    refine (mul_le_mul hc_le
      (norm_iteratedFDeriv_mul_le hph_cd (hgp_cd.add hgm_cd) z (by exact_mod_cast hk))
      (norm_nonneg _) (norm_nonneg _)).trans ?_
    dsimp only [bnd]
    rw [show 2 * ‖𝓕 Θ w‖ * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (2 * π) ^ i * M_d (k - i) * ‖w‖ ^ (i + 2) * 1 =
        ‖𝓕 Θ w‖ * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (2 * π * ‖w‖) ^ i * (2 * ‖w‖ ^ 2 * M_d (k - i)) by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_pow, pow_add]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (norm_nonneg _)
    rw [Finset.mem_range] at hi
    have hph_i := norm_iteratedFDeriv_fourierChar_inner_le w i z
    have hadd_eq := iteratedFDeriv_add_apply (x := z)
      (hgp_cd.contDiffAt.of_le (by exact_mod_cast (by omega : k - i ≤ N)))
      (hgm_cd.contDiffAt.of_le (by exact_mod_cast (by omega : k - i ≤ N)))
    have hg_bd : ∀ s : ℝ, ‖iteratedFDeriv ℝ (k - i)
        (fun y ↦ iteratedFDeriv ℝ 2 h (y + s • v w) (fun _ ↦ v w)) z‖ ≤
        ‖w‖ ^ 2 * M_d (k - i) := fun s ↦
      (norm_iteratedFDeriv_apply_const_le_normed (m := 2) (j := k - i)
        (hh.of_le (by exact_mod_cast (by omega : k - i + 2 ≤ N + 2))) (v w) (s • v w) z).trans
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hv_le w) 2)
          (hh_deriv (k - i) (by omega) _) (norm_nonneg _) (by positivity))
    have hsum_le : ‖iteratedFDeriv ℝ (k - i) (fun y ↦ gp y + gm y) z‖ ≤
        2 * ‖w‖ ^ 2 * M_d (k - i) := by
      change ‖iteratedFDeriv ℝ (k - i) (gp + gm) z‖ ≤ _
      rw [hadd_eq]; exact (norm_add_le _ _).trans (by linarith [hg_bd t, hg_bd (-t)])
    gcongr
  have hint_term : ∀ m : ℕ, Integrable (fun p : CoordinateSpace (n + n) × ℝ ↦
      (‖p.1‖ ^ m * ‖𝓕 Θ p.1‖) * (1 : ℝ)) μ := fun m ↦
    (integrable_norm_pow_mul_fourier Θ m).mul_prod (integrable_const (1 : ℝ))
  have hbnd_eq : ∀ k, bnd k = fun p ↦ ∑ i ∈ Finset.range (k + 1),
      (2 * (k.choose i : ℝ) * (2 * π) ^ i * M_d (k - i)) *
        ((‖p.1‖ ^ (i + 2) * ‖𝓕 Θ p.1‖) * (1 : ℝ)) := fun k ↦ by
    funext ⟨w, t⟩; dsimp only [bnd]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hbnd_int : ∀ k ≤ N, Integrable (bnd k) μ := fun k _ ↦ by
    rw [hbnd_eq]; exact integrable_finsetSum _ fun i _ ↦ (hint_term (i + 2)).const_mul _
  refine contDiff_and_norm_iteratedFDeriv_integral_le (R := R) hR_eq hU_joint hbnd_int hU_pt
    fun k hk ↦ le_of_eq ?_
  rw [hbnd_eq, integral_finsetSum _ fun i _ ↦ (hint_term (i + 2)).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [μ]
  rw [integral_const_mul, integral_prod_Icc_const_one (fun w ↦ ‖w‖ ^ (i + 2) * ‖𝓕 Θ w‖)]; ring

/-- **Global `S⁰₀,₀` Weyl anticommutator remainder bound.**
For `Θ = (ρ₀ : ℂ) • schwartzRescaleBump z₀ hρ φ` (`ρ₀ ≥ 1`) and `h ∈ C^{N+2}` with
`‖D² h‖ ≤ M_h ρ₀` and `‖D^{j+2} h‖ ≤ M_h` (`1 ≤ j ≤ N`),
`R z = weylProdLeft Θ h z + weylProdRight h Θ z - 2 * Θ z * h z` is globally `C^N` with
`‖D^k R z‖ ≤ C * M_h * B_φ` for all `k ≤ N` and all `z`. -/
public theorem exists_weylAnticomm_sub_two_mul_bounds (n : ℕ) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (h : CoordinateSpace (n + n) → ℂ) (z₀ : CoordinateSpace (n + n))
        (ρ₀ M_h B_φ : ℝ) (hρ : 1 ≤ ρ₀) (φ : 𝓢(CoordinateSpace (n + n), ℂ)),
        0 ≤ M_h → 0 ≤ B_φ →
        ContDiff ℝ ((N + 2 : ℕ) : ℕ∞) h →
        (∃ (Ch : ℝ) (Mh : ℕ), ∀ y, ‖h y‖ ≤ Ch * (1 + ‖y‖) ^ Mh) →
        (∀ y, ‖iteratedFDeriv ℝ 2 h y‖ ≤ M_h * ρ₀) →
        (∀ j, 1 ≤ j → j ≤ N → ∀ y, ‖iteratedFDeriv ℝ (j + 2) h y‖ ≤ M_h) →
        (∀ z, c < ‖z‖ → φ z = 0) →
        (∀ k ≤ K, ∀ z, ‖iteratedFDeriv ℝ k φ z‖ ≤ B_φ) →
        let Θ : 𝓢(CoordinateSpace (n + n), ℂ) :=
          (ρ₀ : ℂ) • schwartzRescaleBump z₀ (by linarith : 0 < ρ₀) φ
        let R := fun z ↦ weylProdLeft Θ h z + weylProdRight h Θ z - 2 * Θ z * h z
        ContDiff ℝ N R ∧ ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k R z‖ ≤ C * M_h * B_φ := by
  obtain ⟨K, C_F, hCF0, hCF⟩ :=
    exists_integral_fourier_moment_of_support_subset n hc (N + 2)
  let C : ℝ := 2 * (2 : ℝ) ^ N * (2 * π + 1) ^ N * C_F
  refine ⟨K, C, by positivity,
    fun h z₀ ρ₀ M_h B_φ hρ φ hM hB hh hh_poly hh2 hh_hi hsupp hderiv ↦ ?_⟩
  have hρ_pos : 0 < ρ₀ := by linarith
  let Θ : 𝓢(CoordinateSpace (n + n), ℂ) := (ρ₀ : ℂ) • schwartzRescaleBump z₀ hρ_pos φ
  let M_d : ℕ → ℝ := fun j ↦ if j = 0 then M_h * ρ₀ else M_h
  have hMd_bd : ∀ j ≤ N, ∀ y, ‖iteratedFDeriv ℝ (j + 2) h y‖ ≤ M_d j := fun j hj y ↦ by
    dsimp only [M_d]; split_ifs with h0
    · subst h0; exact hh2 y
    · exact hh_hi j (by omega) hj y
  obtain ⟨hR_cd, hR_bd⟩ := weylAnticomm_sub_two_mul_bounds Θ hh hh_poly hMd_bd
  refine ⟨hR_cd, fun k hk z ↦ (hR_bd k hk z).trans ?_⟩
  have hCF_φ := hCF φ B_φ hB hsupp hderiv
  have hterm_le : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (2 * π) ^ i * M_d (k - i) *
          ∫ w : CoordinateSpace (n + n), ‖w‖ ^ (i + 2) * ‖𝓕 Θ w‖ ≤
        (k.choose i : ℝ) * ((2 * π + 1) ^ N * C_F * M_h * B_φ) := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hI := integral_norm_pow_mul_fourier_scaled z₀ hρ_pos φ hCF_φ (m := i + 2) (by omega)
    have hMd_nn : 0 ≤ M_d (k - i) := by dsimp only [M_d]; split_ifs <;> positivity
    have hρ_cancel : M_d (k - i) * (ρ₀ * ρ₀⁻¹ ^ (i + 2)) ≤ M_h := by
      dsimp only [M_d]; split_ifs with h0
      · have hinv : ρ₀ * (ρ₀ * ρ₀⁻¹ ^ (i + 2)) ≤ 1 := by
          rw [inv_pow, show ρ₀ * (ρ₀ * (ρ₀ ^ (i + 2))⁻¹) = ρ₀ ^ 2 / ρ₀ ^ (i + 2) by
            rw [div_eq_mul_inv]; ring, div_le_one (by positivity)]
          exact pow_le_pow_right₀ hρ (by omega)
        calc M_h * ρ₀ * (ρ₀ * ρ₀⁻¹ ^ (i + 2))
            = M_h * (ρ₀ * (ρ₀ * ρ₀⁻¹ ^ (i + 2))) := by ring
          _ ≤ M_h * 1 := mul_le_mul_of_nonneg_left hinv hM
          _ = M_h := mul_one _
      · have hinv : ρ₀ * ρ₀⁻¹ ^ (i + 2) ≤ 1 := by
          rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
          calc ρ₀ = ρ₀ ^ 1 := (pow_one ρ₀).symm
            _ ≤ ρ₀ ^ (i + 2) := pow_le_pow_right₀ hρ (by omega)
        calc M_h * (ρ₀ * ρ₀⁻¹ ^ (i + 2))
            ≤ M_h * 1 := mul_le_mul_of_nonneg_left hinv hM
          _ = M_h := mul_one _
    have h2pi := two_pi_pow_le (i := i) (N := N) (by omega)
    calc (k.choose i : ℝ) * (2 * π) ^ i * M_d (k - i) * ∫ w, ‖w‖ ^ (i + 2) * ‖𝓕 Θ w‖
        ≤ (k.choose i : ℝ) * (2 * π) ^ i * M_d (k - i) *
            (ρ₀ * ρ₀⁻¹ ^ (i + 2) * (C_F * B_φ)) := by gcongr
      _ = (k.choose i : ℝ) * (2 * π) ^ i * (M_d (k - i) * (ρ₀ * ρ₀⁻¹ ^ (i + 2))) *
            (C_F * B_φ) := by ring
      _ ≤ (k.choose i : ℝ) * (2 * π + 1) ^ N * M_h * (C_F * B_φ) := by gcongr
      _ = (k.choose i : ℝ) * ((2 * π + 1) ^ N * C_F * M_h * B_φ) := by ring
  have hsum := sum_choose_mul_le_two_pow hk (by positivity) hterm_le
  calc 2 * ∑ i ∈ Finset.range (k + 1), _
      ≤ 2 * ((2 : ℝ) ^ N * ((2 * π + 1) ^ N * C_F * M_h * B_φ)) :=
        mul_le_mul_of_nonneg_left hsum zero_le_two
    _ = C * M_h * B_φ := by dsimp only [C]; ring

end WeylAnticommBounds

section WeylCommBounds

/-- Exact integral representation for the Weyl commutator
`weylProdRight q Θ z - weylProdLeft Θ q z`. -/
public theorem weylComm_eq_integral {n : ℕ}
    {q : CoordinateSpace (n + n) → ℂ} {Cq M₁ : ℝ} {Mq : ℕ}
    (hq : ContDiff ℝ 1 q)
    (hq_poly : ∀ y, ‖q y‖ ≤ Cq * (1 + ‖y‖) ^ Mq)
    (hq1_bd : ∀ y, ‖fderiv ℝ q y‖ ≤ M₁)
    (Θ : 𝓢(CoordinateSpace (n + n), ℂ)) (z : CoordinateSpace (n + n)) :
    weylProdRight q Θ z - weylProdLeft Θ q z =
      ∫ p : CoordinateSpace (n + n) × ℝ,
        (𝐞 (⟪z, p.1⟫) : ℂ) * 𝓕 Θ p.1 *
          (fderiv ℝ q (z + p.2 • ((1 / 2 : ℝ) • sympJ n p.1)) ((1 / 2 : ℝ) • sympJ n p.1) +
            fderiv ℝ q (z - p.2 • ((1 / 2 : ℝ) • sympJ n p.1)) ((1 / 2 : ℝ) • sympJ n p.1))
        ∂(volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hq1_bd 0)
  let v : CoordinateSpace (n + n) → CoordinateSpace (n + n) := fun w ↦ (1 / 2 : ℝ) • sympJ n w
  have hv_le : ∀ w, ‖v w‖ ≤ ‖w‖ := norm_half_sympJ_le
  have hint_shift : ∀ s : ℝ, |s| ≤ 1 →
      Integrable (fun w : CoordinateSpace (n + n) ↦
        (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * q (z + s • v w)) volume := fun s hs ↦
    integrable_fourierChar_mul_fourier_mul_shift hq.continuous hq_poly Θ z hs
  have hint_R : Integrable (fun w ↦ (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * q (z + v w)) volume :=
    (hint_shift 1 (by norm_num)).congr (.of_forall fun w ↦ by simp only [one_smul])
  have hint_L : Integrable (fun w ↦ (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * q (z - v w)) volume :=
    (hint_shift (-1) (by norm_num)).congr (.of_forall fun w ↦ by
      simp only [neg_one_smul, ← sub_eq_add_neg])
  let F : CoordinateSpace (n + n) × ℝ → ℂ := fun p ↦
    (𝐞 (⟪z, p.1⟫) : ℂ) * 𝓕 Θ p.1 *
      (fderiv ℝ q (z + p.2 • v p.1) (v p.1) + fderiv ℝ q (z - p.2 • v p.1) (v p.1))
  have hF_int : Integrable F (volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    have hcont_v : Continuous fun p : CoordinateSpace (n + n) × ℝ ↦ v p.1 :=
      ((sympJ n).continuous.comp continuous_fst).const_smul (1 / 2 : ℝ)
    have hcont_d1 : ∀ sgn : ℝ, Continuous fun p : CoordinateSpace (n + n) × ℝ ↦
        fderiv ℝ q (z + (sgn * p.2) • v p.1) (v p.1) := fun sgn ↦
      ((hq.continuous_fderiv one_ne_zero).comp
        (continuous_const.add ((continuous_const.mul continuous_snd).smul hcont_v))).clm_apply
        hcont_v
    have hcont_F : Continuous F := by
      have hph : Continuous fun p : CoordinateSpace (n + n) × ℝ ↦ (𝐞 (⟪z, p.1⟫) : ℂ) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_const.inner continuous_fst))
      refine (hph.mul ((𝓕 Θ).continuous.comp continuous_fst)).mul ?_
      have hsum_eq : (fun p : CoordinateSpace (n + n) × ℝ ↦
            fderiv ℝ q (z + p.2 • v p.1) (v p.1) + fderiv ℝ q (z - p.2 • v p.1) (v p.1)) =
          fun p ↦ fderiv ℝ q (z + ((1 : ℝ) * p.2) • v p.1) (v p.1) +
            fderiv ℝ q (z + ((-1 : ℝ) * p.2) • v p.1) (v p.1) :=
        funext fun p ↦ by rw [one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg]
      rw [hsum_eq]; exact (hcont_d1 1).add (hcont_d1 (-1))
    have hdom : Integrable (fun p : CoordinateSpace (n + n) × ℝ ↦
        (2 * M₁) * (((1 + ‖p.1‖) ^ 1 * ‖𝓕 Θ p.1‖) * (1 : ℝ)))
        (volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
      ((integrable_one_add_norm_pow_mul_schwartz (𝓕 Θ) 1).mul_prod
        (integrable_const (1 : ℝ))).const_mul (2 * M₁)
    refine hdom.mono' hcont_F.aestronglyMeasurable (.of_forall fun ⟨w, t⟩ ↦ ?_)
    dsimp only [F]
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, pow_one, mul_one]
    have hbd_op : ∀ y, ‖fderiv ℝ q y (v w)‖ ≤ M₁ * (1 + ‖w‖) := fun y ↦
      ((fderiv ℝ q y).le_opNorm (v w)).trans
        (mul_le_mul (hq1_bd y) (by linarith [hv_le w]) (norm_nonneg _) hM₁0)
    have hsum : ‖fderiv ℝ q (z + t • v w) (v w) + fderiv ℝ q (z - t • v w) (v w)‖ ≤
        2 * M₁ * (1 + ‖w‖) :=
      (norm_add_le _ _).trans (by linarith [hbd_op (z + t • v w), hbd_op (z - t • v w)])
    calc ‖𝓕 Θ w‖ * ‖fderiv ℝ q (z + t • v w) (v w) + fderiv ℝ q (z - t • v w) (v w)‖
        ≤ ‖𝓕 Θ w‖ * (2 * M₁ * (1 + ‖w‖)) := by gcongr
      _ = 2 * M₁ * ((1 + ‖w‖) * ‖𝓕 Θ w‖) := by ring
  rw [weylProdRight_eq, weylProdLeft_eq, ← integral_sub hint_R hint_L, integral_prod _ hF_int]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  have h1 : (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * q (z + v w) - (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w * q (z - v w) =
      ((𝐞 (⟪z, w⟫) : ℂ) * 𝓕 Θ w) * (q (z + v w) - q (z - v w)) := by ring
  rw [h1, ftc_symm_one_Icc hq z (v w), ← integral_const_mul]

/-- **Fourier-moment Weyl commutator bounds.**
For any Schwartz cutoff `Θ` and `q ∈ C^{N+1}` of polynomial growth satisfying
`‖D^{j+1} q y‖ ≤ M_d j` (`j ≤ N`), `R z = weylProdRight q Θ z - weylProdLeft Θ q z` is
globally `C^N` with
`‖D^k R z‖ ≤ 2 * ∑ i ≤ k, C(k, i) * (2π)^i * M_d (k - i) * ∫ ‖w‖^(i+1) * ‖𝓕 Θ w‖`. -/
public theorem weylComm_bounds {n N : ℕ}
    (Θ : 𝓢(CoordinateSpace (n + n), ℂ))
    {q : CoordinateSpace (n + n) → ℂ} {M_d : ℕ → ℝ}
    (hq : ContDiff ℝ ((N + 1 : ℕ) : ℕ∞) q)
    (hq_poly : ∃ (Cq : ℝ) (Mq : ℕ), ∀ y, ‖q y‖ ≤ Cq * (1 + ‖y‖) ^ Mq)
    (hq_deriv : ∀ j ≤ N, ∀ y, ‖iteratedFDeriv ℝ (j + 1) q y‖ ≤ M_d j) :
    let R := fun z ↦ weylProdRight q Θ z - weylProdLeft Θ q z
    ContDiff ℝ N R ∧ ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k R z‖ ≤
      2 * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * π) ^ i * M_d (k - i) *
        ∫ w : CoordinateSpace (n + n), ‖w‖ ^ (i + 1) * ‖𝓕 Θ w‖ := by
  obtain ⟨Cq, Mq, hq_poly'⟩ := hq_poly
  let R := fun z ↦ weylProdRight q Θ z - weylProdLeft Θ q z
  let v : CoordinateSpace (n + n) → CoordinateSpace (n + n) := fun w ↦ (1 / 2 : ℝ) • sympJ n w
  have hv_le : ∀ w, ‖v w‖ ≤ ‖w‖ := norm_half_sympJ_le
  let μ : Measure (CoordinateSpace (n + n) × ℝ) :=
    volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))
  let U : (CoordinateSpace (n + n) × ℝ) → CoordinateSpace (n + n) → ℂ := fun p z ↦
    (𝐞 (⟪z, p.1⟫) : ℂ) * 𝓕 Θ p.1 *
      (fderiv ℝ q (z + p.2 • v p.1) (v p.1) + fderiv ℝ q (z - p.2 • v p.1) (v p.1))
  have hq1_bd : ∀ y, ‖fderiv ℝ q y‖ ≤ M_d 0 := fun y ↦ by
    simpa [norm_iteratedFDeriv_one] using hq_deriv 0 (Nat.zero_le N) y
  have hR_eq : R = fun z ↦ ∫ p, U p z ∂μ := funext fun z ↦
    weylComm_eq_integral
      (hq.of_le (m := ((1 : ℕ) : ℕ∞)) (by exact_mod_cast (by omega : 1 ≤ N + 1)))
      hq_poly' hq1_bd Θ z
  have hU_joint : ContDiff ℝ N
      (fun r : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦ U r.1 r.2) := by
    dsimp only [U, v]
    have hph := contDiff_fourierChar_inner
      (z := fun r : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦ r.2)
      (w := fun r ↦ r.1.1) contDiff_snd contDiff_fst.fst
    have hFΘ : ContDiff ℝ ∞
        (fun r : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦ 𝓕 Θ r.1.1) :=
      (𝓕 Θ).smooth'.comp contDiff_fst.fst
    have hv_inf : ContDiff ℝ ∞
        (fun r : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦
          (1 / 2 : ℝ) • sympJ n r.1.1) :=
      ((sympJ n).toContinuousLinearMap.contDiff.comp contDiff_fst.fst).const_smul (1 / 2 : ℝ)
    have hdq : ContDiff ℝ N (fderiv ℝ q) :=
      hq.fderiv_right (m := N) (by exact_mod_cast le_rfl)
    have hd1_sgn : ∀ sgn : ℝ, ContDiff ℝ N
        (fun r : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦
          fderiv ℝ q (r.2 + (sgn * r.1.2) • ((1 / 2 : ℝ) • sympJ n r.1.1))
            ((1 / 2 : ℝ) • sympJ n r.1.1)) := fun sgn ↦
      (hdq.comp ((contDiff_snd.add
        ((contDiff_const.mul contDiff_fst.snd).smul hv_inf)).of_le (mod_cast le_top))).clm_apply
        (hv_inf.of_le (mod_cast le_top))
    refine ((hph.of_le (mod_cast le_top)).mul (hFΘ.of_le (mod_cast le_top))).mul ?_
    have hsum_eq : (fun r : (CoordinateSpace (n + n) × ℝ) × CoordinateSpace (n + n) ↦
          fderiv ℝ q (r.2 + r.1.2 • ((1 / 2 : ℝ) • sympJ n r.1.1))
            ((1 / 2 : ℝ) • sympJ n r.1.1) +
          fderiv ℝ q (r.2 - r.1.2 • ((1 / 2 : ℝ) • sympJ n r.1.1))
            ((1 / 2 : ℝ) • sympJ n r.1.1)) =
        fun r ↦ fderiv ℝ q (r.2 + ((1 : ℝ) * r.1.2) • ((1 / 2 : ℝ) • sympJ n r.1.1))
            ((1 / 2 : ℝ) • sympJ n r.1.1) +
          fderiv ℝ q (r.2 + ((-1 : ℝ) * r.1.2) • ((1 / 2 : ℝ) • sympJ n r.1.1))
            ((1 / 2 : ℝ) • sympJ n r.1.1) :=
      funext fun r ↦ by rw [one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg]
    rw [hsum_eq]; exact (hd1_sgn 1).add (hd1_sgn (-1))
  have hU_cd : ∀ p, ContDiff ℝ N (U p) := fun p ↦ contDiff_snd_of_joint hU_joint p
  let bnd : ℕ → (CoordinateSpace (n + n) × ℝ) → ℝ := fun k p ↦
    2 * ‖𝓕 Θ p.1‖ *
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * π) ^ i * M_d (k - i) *
        ‖p.1‖ ^ (i + 1) * (1 : ℝ)
  have hU_pt : ∀ k ≤ N, ∀ᵐ p ∂μ, ∀ z, ‖iteratedFDeriv ℝ k (U p) z‖ ≤ bnd k p := by
    intro k hk
    refine .of_forall fun ⟨w, t⟩ z ↦ ?_
    let ph : CoordinateSpace (n + n) → ℂ := fun y ↦ (𝐞 (⟪y, w⟫) : ℂ)
    let gp : CoordinateSpace (n + n) → ℂ :=
      fun y ↦ iteratedFDeriv ℝ 1 q (y + t • v w) (fun _ ↦ v w)
    let gm : CoordinateSpace (n + n) → ℂ :=
      fun y ↦ iteratedFDeriv ℝ 1 q (y + (-t) • v w) (fun _ ↦ v w)
    have hU_eq : U (w, t) = fun y ↦ (𝓕 Θ w) • (ph y * (gp y + gm y)) := by
      funext y; dsimp only [U, ph, gp, gm]
      rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, smul_eq_mul, neg_smul,
        ← sub_eq_add_neg]; ring
    have hph_cd : ContDiff ℝ N ph :=
      (contDiff_fourierChar_inner contDiff_id contDiff_const).of_le (mod_cast le_top)
    have hgp_cd : ContDiff ℝ N gp := contDiff_iteratedFDeriv_apply_const_add hq (v w) (t • v w)
    have hgm_cd : ContDiff ℝ N gm := contDiff_iteratedFDeriv_apply_const_add hq (v w) ((-t) • v w)
    rw [hU_eq, iteratedFDeriv_const_smul_apply'
      ((hph_cd.mul (hgp_cd.add hgm_cd)).contDiffAt.of_le (by exact_mod_cast hk)), norm_smul]
    refine (mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_mul_le hph_cd (hgp_cd.add hgm_cd) z (by exact_mod_cast hk))
      (norm_nonneg _)).trans ?_
    dsimp only [bnd]
    rw [show 2 * ‖𝓕 Θ w‖ * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (2 * π) ^ i * M_d (k - i) * ‖w‖ ^ (i + 1) * 1 =
        ‖𝓕 Θ w‖ * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (2 * π * ‖w‖) ^ i * (2 * ‖w‖ * M_d (k - i)) by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_pow, pow_succ]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (norm_nonneg _)
    rw [Finset.mem_range] at hi
    have hph_i := norm_iteratedFDeriv_fourierChar_inner_le w i z
    have hadd_eq := iteratedFDeriv_add_apply (x := z)
      (hgp_cd.contDiffAt.of_le (by exact_mod_cast (by omega : k - i ≤ N)))
      (hgm_cd.contDiffAt.of_le (by exact_mod_cast (by omega : k - i ≤ N)))
    have hg_bd : ∀ s : ℝ, ‖iteratedFDeriv ℝ (k - i)
        (fun y ↦ iteratedFDeriv ℝ 1 q (y + s • v w) (fun _ ↦ v w)) z‖ ≤
        ‖w‖ * M_d (k - i) := fun s ↦ by
      refine (norm_iteratedFDeriv_apply_const_le_normed (m := 1) (j := k - i)
        (hq.of_le (by exact_mod_cast (by omega : k - i + 1 ≤ N + 1))) (v w) (s • v w) z).trans ?_
      rw [pow_one]
      exact mul_le_mul (hv_le w) (hq_deriv (k - i) (by omega) _) (norm_nonneg _) (norm_nonneg w)
    have hsum_le : ‖iteratedFDeriv ℝ (k - i) (fun y ↦ gp y + gm y) z‖ ≤
        2 * ‖w‖ * M_d (k - i) := by
      change ‖iteratedFDeriv ℝ (k - i) (gp + gm) z‖ ≤ _
      rw [hadd_eq]; exact (norm_add_le _ _).trans (by linarith [hg_bd t, hg_bd (-t)])
    gcongr
  have hint_term : ∀ m : ℕ, Integrable (fun p : CoordinateSpace (n + n) × ℝ ↦
      (‖p.1‖ ^ m * ‖𝓕 Θ p.1‖) * (1 : ℝ)) μ := fun m ↦
    (integrable_norm_pow_mul_fourier Θ m).mul_prod (integrable_const (1 : ℝ))
  have hbnd_eq : ∀ k, bnd k = fun p ↦ ∑ i ∈ Finset.range (k + 1),
      (2 * (k.choose i : ℝ) * (2 * π) ^ i * M_d (k - i)) *
        ((‖p.1‖ ^ (i + 1) * ‖𝓕 Θ p.1‖) * (1 : ℝ)) := fun k ↦ by
    funext ⟨w, t⟩; dsimp only [bnd]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hbnd_int : ∀ k ≤ N, Integrable (bnd k) μ := fun k _ ↦ by
    rw [hbnd_eq]; exact integrable_finsetSum _ fun i _ ↦ (hint_term (i + 1)).const_mul _
  refine contDiff_and_norm_iteratedFDeriv_integral_le (R := R) hR_eq hU_joint hbnd_int hU_pt
    fun k hk ↦ le_of_eq ?_
  rw [hbnd_eq, integral_finsetSum _ fun i _ ↦ (hint_term (i + 1)).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [μ]
  rw [integral_const_mul, integral_prod_Icc_const_one (fun w ↦ ‖w‖ ^ (i + 1) * ‖𝓕 Θ w‖)]; ring

/-- **Global `S⁰₀,₀` Weyl commutator bound.**
For `Θ = (ρ₀ : ℂ) • schwartzRescaleBump z₀ hρ φ` (`ρ₀ ≥ 1`) and `q ∈ C^{N+1}` with
`‖D^{j+1} q‖ ≤ M_q` (`0 ≤ j ≤ N`), `R z = weylProdRight q Θ z - weylProdLeft Θ q z` is
globally `C^N` with `‖D^k R z‖ ≤ C * M_q * B_φ` for all `k ≤ N` and all `z`. -/
public theorem exists_weylComm_bounds (n : ℕ) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (q : CoordinateSpace (n + n) → ℂ) (z₀ : CoordinateSpace (n + n))
        (ρ₀ M_q B_φ : ℝ) (hρ : 1 ≤ ρ₀) (φ : 𝓢(CoordinateSpace (n + n), ℂ)),
        0 ≤ M_q → 0 ≤ B_φ →
        ContDiff ℝ ((N + 1 : ℕ) : ℕ∞) q →
        (∃ (Cq : ℝ) (Mq : ℕ), ∀ y, ‖q y‖ ≤ Cq * (1 + ‖y‖) ^ Mq) →
        (∀ j ≤ N, ∀ y, ‖iteratedFDeriv ℝ (j + 1) q y‖ ≤ M_q) →
        (∀ z, c < ‖z‖ → φ z = 0) →
        (∀ k ≤ K, ∀ z, ‖iteratedFDeriv ℝ k φ z‖ ≤ B_φ) →
        let Θ : 𝓢(CoordinateSpace (n + n), ℂ) :=
          (ρ₀ : ℂ) • schwartzRescaleBump z₀ (by linarith : 0 < ρ₀) φ
        let R := fun z ↦ weylProdRight q Θ z - weylProdLeft Θ q z
        ContDiff ℝ N R ∧ ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k R z‖ ≤ C * M_q * B_φ := by
  obtain ⟨K, C_F, hCF0, hCF⟩ :=
    exists_integral_fourier_moment_of_support_subset n hc (N + 1)
  let C : ℝ := 2 * (2 : ℝ) ^ N * (2 * π + 1) ^ N * C_F
  refine ⟨K, C, by positivity,
    fun q z₀ ρ₀ M_q B_φ hρ φ hM hB hq hq_poly hq_hi hsupp hderiv ↦ ?_⟩
  have hρ_pos : 0 < ρ₀ := by linarith
  let Θ : 𝓢(CoordinateSpace (n + n), ℂ) := (ρ₀ : ℂ) • schwartzRescaleBump z₀ hρ_pos φ
  obtain ⟨hR_cd, hR_bd⟩ := weylComm_bounds Θ (M_d := fun _ ↦ M_q) hq hq_poly hq_hi
  refine ⟨hR_cd, fun k hk z ↦ (hR_bd k hk z).trans ?_⟩
  have hCF_φ := hCF φ B_φ hB hsupp hderiv
  have hterm_le : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (2 * π) ^ i * M_q *
          ∫ w : CoordinateSpace (n + n), ‖w‖ ^ (i + 1) * ‖𝓕 Θ w‖ ≤
        (k.choose i : ℝ) * ((2 * π + 1) ^ N * C_F * M_q * B_φ) := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hI := integral_norm_pow_mul_fourier_scaled z₀ hρ_pos φ hCF_φ (m := i + 1) (by omega)
    have hρ_inv : ρ₀ * ρ₀⁻¹ ^ (i + 1) ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      calc ρ₀ = ρ₀ ^ 1 := (pow_one ρ₀).symm
        _ ≤ ρ₀ ^ (i + 1) := pow_le_pow_right₀ hρ (by omega)
    have h2pi := two_pi_pow_le (i := i) (N := N) (by omega)
    calc (k.choose i : ℝ) * (2 * π) ^ i * M_q * ∫ w, ‖w‖ ^ (i + 1) * ‖𝓕 Θ w‖
        ≤ (k.choose i : ℝ) * (2 * π) ^ i * M_q * (ρ₀ * ρ₀⁻¹ ^ (i + 1) * (C_F * B_φ)) := by
          gcongr
      _ ≤ (k.choose i : ℝ) * (2 * π + 1) ^ N * M_q * (1 * (C_F * B_φ)) := by gcongr
      _ = (k.choose i : ℝ) * ((2 * π + 1) ^ N * C_F * M_q * B_φ) := by ring
  have hsum := sum_choose_mul_le_two_pow hk (by positivity) hterm_le
  calc 2 * ∑ i ∈ Finset.range (k + 1), _
      ≤ 2 * ((2 : ℝ) ^ N * ((2 * π + 1) ^ N * C_F * M_q * B_φ)) :=
        mul_le_mul_of_nonneg_left hsum zero_le_two
    _ = C * M_q * B_φ := by dsimp only [C]; ring

end WeylCommBounds

section WeylSandwichGlobalS00

/-- Joint integrability of `((‖w₁‖ + ‖w₂‖)^r * ‖w₁‖^a * ‖w₂‖^b) * (‖𝓕 Θ w₁‖ * ‖𝓕 Θ w₂‖)` on
`volume.prod volume`. -/
private lemma integrable_sum_pow_monom_fourier {n : ℕ}
    (Θ : 𝓢(CoordinateSpace (n + n), ℂ)) (r a b : ℕ) :
    Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      ((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a * ‖q.2‖ ^ b) * (‖𝓕 Θ q.1‖ * ‖𝓕 Θ q.2‖))
      (volume.prod volume) := by
  have hcont_m : Continuous fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      ((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a * ‖q.2‖ ^ b) * (‖𝓕 Θ q.1‖ * ‖𝓕 Θ q.2‖) :=
    ((((continuous_fst.norm.add continuous_snd.norm).pow r).mul
      (continuous_fst.norm.pow a)).mul (continuous_snd.norm.pow b)).mul
      ((((𝓕 Θ).continuous.comp continuous_fst).norm).mul
        (((𝓕 Θ).continuous.comp continuous_snd).norm))
  refine ((integrable_one_add_norm_pow_mul_schwartz (𝓕 Θ) (r + a + b)).mul_prod
    (integrable_one_add_norm_pow_mul_schwartz (𝓕 Θ) (r + a + b))).mono'
    hcont_m.aestronglyMeasurable (.of_forall fun ⟨w₁, w₂⟩ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hS : ‖w₁‖ + ‖w₂‖ ≤ (1 + ‖w₁‖) * (1 + ‖w₂‖) := by
    nlinarith [norm_nonneg w₁, norm_nonneg w₂]
  have h1_le : (‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a * ‖w₂‖ ^ b ≤
      (1 + ‖w₁‖) ^ (r + a + b) * (1 + ‖w₂‖) ^ (r + a + b) := by
    calc (‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a * ‖w₂‖ ^ b
        ≤ ((1 + ‖w₁‖) * (1 + ‖w₂‖)) ^ r * (1 + ‖w₁‖) ^ a * (1 + ‖w₂‖) ^ b := by
          gcongr <;> linarith [norm_nonneg w₁, norm_nonneg w₂]
      _ = (1 + ‖w₁‖) ^ (r + a) * (1 + ‖w₂‖) ^ (r + b) := by
          rw [mul_pow, pow_add, pow_add]; ring
      _ ≤ (1 + ‖w₁‖) ^ (r + a + b) * (1 + ‖w₂‖) ^ (r + a + b) :=
          mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg w₁]) (by omega))
            (pow_le_pow_right₀ (by linarith [norm_nonneg w₂]) (by omega))
            (by positivity) (by positivity)
  calc ((‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a * ‖w₂‖ ^ b) * (‖𝓕 Θ w₁‖ * ‖𝓕 Θ w₂‖)
      ≤ ((1 + ‖w₁‖) ^ (r + a + b) * (1 + ‖w₂‖) ^ (r + a + b)) *
          (‖𝓕 Θ w₁‖ * ‖𝓕 Θ w₂‖) := by gcongr
    _ = _ := by ring

/-- Factorization of a symmetric `(‖w₁‖ + ‖w₂‖)^r * ‖w₁‖^a * ‖w₂‖^a` Fourier moment into
one-variable Fourier moments on `volume.prod volume`. -/
private lemma integral_sum_pow_monom_fourier_sq_le {n : ℕ}
    (Θ : 𝓢(CoordinateSpace (n + n), ℂ)) (r a : ℕ) :
    ∫ q : CoordinateSpace (n + n) × CoordinateSpace (n + n),
      ((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a * ‖q.2‖ ^ a) * (‖𝓕 Θ q.1‖ * ‖𝓕 Θ q.2‖)
      ∂(volume.prod volume) ≤
      (2 : ℝ) ^ (r + 1) *
        (∫ w : CoordinateSpace (n + n), ‖w‖ ^ (r + a) * ‖𝓕 Θ w‖) *
        (∫ w : CoordinateSpace (n + n), ‖w‖ ^ a * ‖𝓕 Θ w‖) := by
  have hint_prod : ∀ p q : ℕ,
      Integrable (fun w : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
        (‖w.1‖ ^ p * ‖𝓕 Θ w.1‖) * (‖w.2‖ ^ q * ‖𝓕 Θ w.2‖)) (volume.prod volume) := fun p q ↦
    (integrable_norm_pow_mul_fourier Θ p).mul_prod (integrable_norm_pow_mul_fourier Θ q)
  have hdom : Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      (2 : ℝ) ^ r *
        ((‖q.1‖ ^ (r + a) * ‖𝓕 Θ q.1‖) * (‖q.2‖ ^ a * ‖𝓕 Θ q.2‖) +
         (‖q.1‖ ^ a * ‖𝓕 Θ q.1‖) * (‖q.2‖ ^ (r + a) * ‖𝓕 Θ q.2‖))) (volume.prod volume) :=
    ((hint_prod (r + a) a).add (hint_prod a (r + a))).const_mul _
  have hpt : ∀ q : CoordinateSpace (n + n) × CoordinateSpace (n + n),
      ((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a * ‖q.2‖ ^ a) * (‖𝓕 Θ q.1‖ * ‖𝓕 Θ q.2‖) ≤
        (2 : ℝ) ^ r *
          ((‖q.1‖ ^ (r + a) * ‖𝓕 Θ q.1‖) * (‖q.2‖ ^ a * ‖𝓕 Θ q.2‖) +
           (‖q.1‖ ^ a * ‖𝓕 Θ q.1‖) * (‖q.2‖ ^ (r + a) * ‖𝓕 Θ q.2‖)) := fun ⟨w₁, w₂⟩ ↦ by
    have hpow := add_pow_le_two_pow_mul (norm_nonneg w₁) (norm_nonneg w₂) r
    have h1 : ((‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a * ‖w₂‖ ^ a) ≤
        (2 : ℝ) ^ r * (‖w₁‖ ^ (r + a) * ‖w₂‖ ^ a + ‖w₁‖ ^ a * ‖w₂‖ ^ (r + a)) := by
      calc (‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a * ‖w₂‖ ^ a
          ≤ ((2 : ℝ) ^ r * (‖w₁‖ ^ r + ‖w₂‖ ^ r)) * ‖w₁‖ ^ a * ‖w₂‖ ^ a := by gcongr
        _ = (2 : ℝ) ^ r * (‖w₁‖ ^ (r + a) * ‖w₂‖ ^ a + ‖w₁‖ ^ a * ‖w₂‖ ^ (r + a)) := by
            rw [pow_add, pow_add]; ring
    calc ((‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a * ‖w₂‖ ^ a) * (‖𝓕 Θ w₁‖ * ‖𝓕 Θ w₂‖)
        ≤ ((2 : ℝ) ^ r * (‖w₁‖ ^ (r + a) * ‖w₂‖ ^ a + ‖w₁‖ ^ a * ‖w₂‖ ^ (r + a))) *
            (‖𝓕 Θ w₁‖ * ‖𝓕 Θ w₂‖) := by gcongr
      _ = _ := by ring
  calc ∫ q : CoordinateSpace (n + n) × CoordinateSpace (n + n),
          ((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a * ‖q.2‖ ^ a) * (‖𝓕 Θ q.1‖ * ‖𝓕 Θ q.2‖)
          ∂(volume.prod volume)
      ≤ ∫ q : CoordinateSpace (n + n) × CoordinateSpace (n + n),
          (2 : ℝ) ^ r *
            ((‖q.1‖ ^ (r + a) * ‖𝓕 Θ q.1‖) * (‖q.2‖ ^ a * ‖𝓕 Θ q.2‖) +
             (‖q.1‖ ^ a * ‖𝓕 Θ q.1‖) * (‖q.2‖ ^ (r + a) * ‖𝓕 Θ q.2‖))
          ∂(volume.prod volume) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) hdom (.of_forall hpt)
    _ = (2 : ℝ) ^ r *
          ((∫ w, ‖w‖ ^ (r + a) * ‖𝓕 Θ w‖) * (∫ w, ‖w‖ ^ a * ‖𝓕 Θ w‖) +
           (∫ w, ‖w‖ ^ a * ‖𝓕 Θ w‖) * (∫ w, ‖w‖ ^ (r + a) * ‖𝓕 Θ w‖)) := by
        rw [integral_const_mul, integral_add (hint_prod (r + a) a) (hint_prod a (r + a)),
          integral_prod_mul (f := fun w ↦ ‖w‖ ^ (r + a) * ‖𝓕 Θ w‖)
            (g := fun w ↦ ‖w‖ ^ a * ‖𝓕 Θ w‖),
          integral_prod_mul (f := fun w ↦ ‖w‖ ^ a * ‖𝓕 Θ w‖)
            (g := fun w ↦ ‖w‖ ^ (r + a) * ‖𝓕 Θ w‖)]
    _ = (2 : ℝ) ^ (r + 1) *
          (∫ w, ‖w‖ ^ (r + a) * ‖𝓕 Θ w‖) * (∫ w, ‖w‖ ^ a * ‖𝓕 Θ w‖) := by
        rw [pow_succ]; ring

/-- **Fourier-moment Weyl sandwich remainder bounds.**
For any Schwartz cutoff `Θ` and `e ∈ C^{N+2}` satisfying `‖D^m e y‖ ≤ M_d m` (`m ≤ N + 2`),
`R z = weylSandwich Θ e Θ z - Θ z * Θ z * e z` is globally `C^N` with derivatives bounded
by products of one-variable Fourier moments `∫ ‖w‖^p * ‖𝓕 Θ w‖`. -/
public theorem weylSandwich_sub_mul_sq_bounds {n N : ℕ}
    (Θ : 𝓢(CoordinateSpace (n + n), ℂ))
    {e : CoordinateSpace (n + n) → ℂ} {M_d : ℕ → ℝ}
    (he : ContDiff ℝ ((N + 2 : ℕ) : ℕ∞) e)
    (he_deriv : ∀ m ≤ N + 2, ∀ y, ‖iteratedFDeriv ℝ m e y‖ ≤ M_d m) :
    let R := fun z ↦ weylSandwich Θ e Θ z - Θ z * Θ z * e z
    let μ_Θ : ℕ → ℝ := fun p ↦ ∫ w : CoordinateSpace (n + n), ‖w‖ ^ p * ‖𝓕 Θ w‖
    ContDiff ℝ N R ∧ ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k R z‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * π) ^ i *
        (π ^ 2 * M_d (k - i) * ((2 : ℝ) ^ (i + 1) * μ_Θ (i + 2) * μ_Θ 2) +
          2 * π * M_d (k - i + 1) * ((2 : ℝ) ^ (i + 2) * μ_Θ (i + 2) * μ_Θ 1) +
          M_d (k - i + 2) * ((2 : ℝ) ^ (i + 3) * μ_Θ (i + 2) * μ_Θ 0)) := by
  let R := fun z ↦ weylSandwich Θ e Θ z - Θ z * Θ z * e z
  let μ_Θ : ℕ → ℝ := fun p ↦ ∫ w : CoordinateSpace (n + n), ‖w‖ ^ p * ‖𝓕 Θ w‖
  let μ : Measure ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) :=
    (volume.prod volume).prod (volume.restrict (Set.Icc (0 : ℝ) 1))
  let α : CoordinateSpace (n + n) → CoordinateSpace (n + n) → ℂ :=
    fun w₁ w₂ ↦ -(π : ℂ) * Complex.I * (⟪sympJ n w₁, w₂⟫ : ℂ)
  let v : CoordinateSpace (n + n) → CoordinateSpace (n + n) → CoordinateSpace (n + n) :=
    fun w₁ w₂ ↦ (1 / 2 : ℝ) • sympJ n (w₂ - w₁)
  let U : ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) →
      CoordinateSpace (n + n) → ℂ := fun p z ↦
    ((1 - p.2 : ℝ) : ℂ) *
      ((𝐞 (⟪z, p.1.1 + p.1.2⟫ - (p.2 / 2 : ℝ) * ⟪sympJ n p.1.1, p.1.2⟫) : ℂ) *
        𝓕 Θ p.1.1 * 𝓕 Θ p.1.2 *
        (α p.1.1 p.1.2 ^ 2 * e (z + p.2 • v p.1.1 p.1.2) +
          2 * α p.1.1 p.1.2 * fderiv ℝ e (z + p.2 • v p.1.1 p.1.2) (v p.1.1 p.1.2) +
          iteratedFDeriv ℝ 2 e (z + p.2 • v p.1.1 p.1.2) ![v p.1.1 p.1.2, v p.1.1 p.1.2]))
  have hR_eq : R = fun z ↦ ∫ p, U p z ∂μ := funext fun z ↦ by
    let C_e : ℝ := max (M_d 0) (max (M_d 1) (M_d 2))
    have he0' : ∀ y, ‖e y‖ ≤ C_e * (1 + ‖y‖) ^ 0 := fun y ↦ by
      simp only [pow_zero, mul_one]
      have h0 := he_deriv 0 (by omega) y
      rw [norm_iteratedFDeriv_zero] at h0; exact h0.trans (le_max_left _ _)
    have he1' : ∀ y, ‖fderiv ℝ e y‖ ≤ C_e * (1 + ‖y‖) ^ 0 := fun y ↦ by
      simp only [pow_zero, mul_one]
      have h1 := he_deriv 1 (by omega) y
      rw [norm_iteratedFDeriv_one] at h1
      exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
    have he2' : ∀ y, ‖iteratedFDeriv ℝ 2 e y‖ ≤ C_e * (1 + ‖y‖) ^ 0 := fun y ↦ by
      simp only [pow_zero, mul_one]
      exact (he_deriv 2 (by omega) y).trans ((le_max_right _ _).trans (le_max_right _ _))
    simpa [R, U, μ, α, v, smul_smul, ← div_eq_mul_inv] using
      weylSandwich_sub_mul_sq_eq_integral
        (he.of_le (m := ((2 : ℕ) : ℕ∞)) (by exact_mod_cast (by omega : 2 ≤ N + 2)))
        he0' he1' he2' Θ z
  have hU_joint : ContDiff ℝ N
      (fun q : ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) ×
        CoordinateSpace (n + n) ↦ U q.1 q.2) := by
    dsimp only [U, α, v]
    have hph : ContDiff ℝ N
        (fun q : ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) ×
          CoordinateSpace (n + n) ↦
          (𝐞 (⟪q.2, q.1.1.1 + q.1.1.2⟫ -
            (q.1.2 / 2 : ℝ) * ⟪sympJ n q.1.1.1, q.1.1.2⟫) : ℂ)) :=
      (contDiff_fourierChar ((contDiff_snd.inner ℝ
        (contDiff_fst.fst.fst.add contDiff_fst.fst.snd)).sub
          ((contDiff_fst.snd.div_const 2).mul
            (((sympJ n).toContinuousLinearMap.contDiff.comp contDiff_fst.fst.fst).inner ℝ
              contDiff_fst.fst.snd)))).of_le (mod_cast le_top)
    have hv_inf : ContDiff ℝ ∞
        (fun q : ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) ×
          CoordinateSpace (n + n) ↦
          (1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1)) :=
      ((sympJ n).toContinuousLinearMap.contDiff.comp
        (contDiff_fst.fst.snd.sub contDiff_fst.fst.fst)).const_smul (1 / 2 : ℝ)
    have harg_e : ContDiff ℝ ∞
        (fun q : ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) ×
          CoordinateSpace (n + n) ↦
          q.2 + q.1.2 • (1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1)) :=
      contDiff_snd.add (contDiff_fst.snd.smul hv_inf)
    have hde : ContDiff ℝ N
        (fun q : ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) ×
          CoordinateSpace (n + n) ↦
          fderiv ℝ e (q.2 + q.1.2 • (1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1))
            ((1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1))) :=
      ((he.fderiv_right (m := N) (by exact_mod_cast (by omega : N + 1 ≤ N + 2))).comp
        (harg_e.of_le (mod_cast le_top))).clm_apply (hv_inf.of_le (mod_cast le_top))
    have hd2e : ContDiff ℝ N
        (fun q : ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) ×
          CoordinateSpace (n + n) ↦
          iteratedFDeriv ℝ 2 e (q.2 + q.1.2 • (1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1))
            ![(1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1),
              (1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1)]) := by
      have hf2 : ContDiff ℝ N (fderiv ℝ (fderiv ℝ e)) :=
        (he.fderiv_right (m := ((N + 1 : ℕ) : ℕ∞))
          (by exact_mod_cast (by omega : N + 1 + 1 ≤ N + 2))).fderiv_right
          (m := N) (by exact_mod_cast le_rfl)
      have heq : (fun q : ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) ×
            CoordinateSpace (n + n) ↦
            iteratedFDeriv ℝ 2 e (q.2 + q.1.2 • (1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1))
              ![(1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1),
                (1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1)]) =
          fun q ↦ fderiv ℝ (fderiv ℝ e)
            (q.2 + q.1.2 • (1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1))
            ((1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1))
            ((1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1)) := by
        funext q; simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [heq]
      exact ((hf2.comp (harg_e.of_le (mod_cast le_top))).clm_apply
        (hv_inf.of_le (mod_cast le_top))).clm_apply (hv_inf.of_le (mod_cast le_top))
    have hα_cd : ContDiff ℝ ∞
        (fun q : ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) ×
          CoordinateSpace (n + n) ↦
          -(π : ℂ) * Complex.I * (⟪sympJ n q.1.1.1, q.1.1.2⟫ : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (((sympJ n).toContinuousLinearMap.contDiff.comp contDiff_fst.fst.fst).inner ℝ
          contDiff_fst.fst.snd))
    have hΘ1 : ContDiff ℝ ∞
        (fun q : ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) ×
          CoordinateSpace (n + n) ↦ 𝓕 Θ q.1.1.1) := (𝓕 Θ).smooth'.comp contDiff_fst.fst.fst
    have hΘ2 : ContDiff ℝ ∞
        (fun q : ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) ×
          CoordinateSpace (n + n) ↦ 𝓕 Θ q.1.1.2) := (𝓕 Θ).smooth'.comp contDiff_fst.fst.snd
    have h1t : ContDiff ℝ ∞
        (fun q : ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) ×
          CoordinateSpace (n + n) ↦ ((1 - q.1.2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst.snd)
    exact (h1t.of_le (mod_cast le_top)).mul
      (((hph.mul (hΘ1.of_le (mod_cast le_top))).mul (hΘ2.of_le (mod_cast le_top))).mul
        (((((hα_cd.pow 2).of_le (mod_cast le_top)).mul
          ((he.of_le (by exact_mod_cast (by omega : N ≤ N + 2))).comp
            (harg_e.of_le (mod_cast le_top)))).add
          (((contDiff_const.mul hα_cd).of_le (mod_cast le_top)).mul hde)).add hd2e))
  have hU_cd : ∀ p, ContDiff ℝ N (U p) := fun p ↦ contDiff_snd_of_joint hU_joint p
  let termB : ℕ → ℕ → (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ → ℝ :=
    fun k i p ↦
      (k.choose i : ℝ) * (2 * π) ^ i *
        (π ^ 2 * M_d (k - i) *
            (((‖p.1.1‖ + ‖p.1.2‖) ^ i * ‖p.1.1‖ ^ 2 * ‖p.1.2‖ ^ 2) *
              (‖𝓕 Θ p.1.1‖ * ‖𝓕 Θ p.1.2‖)) +
          2 * π * M_d (k - i + 1) *
            (((‖p.1.1‖ + ‖p.1.2‖) ^ (i + 1) * ‖p.1.1‖ ^ 1 * ‖p.1.2‖ ^ 1) *
              (‖𝓕 Θ p.1.1‖ * ‖𝓕 Θ p.1.2‖)) +
          M_d (k - i + 2) *
            (((‖p.1.1‖ + ‖p.1.2‖) ^ (i + 2) * ‖p.1.1‖ ^ 0 * ‖p.1.2‖ ^ 0) *
              (‖𝓕 Θ p.1.1‖ * ‖𝓕 Θ p.1.2‖))) * (1 : ℝ)
  let bnd : ℕ → ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) → ℝ :=
    fun k p ↦ ∑ i ∈ Finset.range (k + 1), termB k i p
  have hU_pt : ∀ k ≤ N, ∀ᵐ p ∂μ, ∀ z, ‖iteratedFDeriv ℝ k (U p) z‖ ≤ bnd k p := by
    intro k hk
    filter_upwards [ae_snd_mem_Icc (volume.prod volume)] with ⟨⟨w₁, w₂⟩, t⟩ ht z
    set c_p : ℂ := ((1 - t : ℝ) : ℂ) *
      (𝐞 (-(t / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) * 𝓕 Θ w₁ * 𝓕 Θ w₂
    let ph : CoordinateSpace (n + n) → ℂ := fun y ↦ (𝐞 (⟪y, w₁ + w₂⟫) : ℂ)
    let f₀ : CoordinateSpace (n + n) → ℂ :=
      fun y ↦ α w₁ w₂ ^ 2 * e (y + t • v w₁ w₂)
    let f₁ : CoordinateSpace (n + n) → ℂ := fun y ↦
      2 * α w₁ w₂ * iteratedFDeriv ℝ 1 e (y + t • v w₁ w₂) (fun _ ↦ v w₁ w₂)
    let f₂ : CoordinateSpace (n + n) → ℂ := fun y ↦
      iteratedFDeriv ℝ 2 e (y + t • v w₁ w₂) (fun _ ↦ v w₁ w₂)
    have hU_eq : U ((w₁, w₂), t) = fun y ↦ c_p • (ph y * (f₀ y + f₁ y + f₂ y)) := by
      funext y; dsimp only [U, c_p, ph, f₀, f₁, f₂]
      have h1 : (𝐞 (⟪y, w₁ + w₂⟫ - (t / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) =
          (𝐞 (⟪y, w₁ + w₂⟫) : ℂ) * (𝐞 (-(t / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) := by
        rw [sub_eq_add_neg, ← neg_mul, AddChar.map_add_eq_mul, Circle.coe_mul]
      have hf2 : iteratedFDeriv ℝ 2 e (y + t • v w₁ w₂) ![v w₁ w₂, v w₁ w₂] =
          iteratedFDeriv ℝ 2 e (y + t • v w₁ w₂) (fun _ ↦ v w₁ w₂) := by
        congr 1; ext idx; fin_cases idx <;> rfl
      rw [smul_eq_mul, h1, iteratedFDeriv_one_apply, hf2]; ring
    have hc_p : ‖c_p‖ ≤ ‖𝓕 Θ w₁‖ * ‖𝓕 Θ w₂‖ := by
      dsimp only [c_p]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.2]), Circle.norm_coe, mul_one]
      calc (1 - t) * ‖𝓕 Θ w₁‖ * ‖𝓕 Θ w₂‖
          ≤ 1 * ‖𝓕 Θ w₁‖ * ‖𝓕 Θ w₂‖ := by gcongr; linarith [ht.1]
        _ = ‖𝓕 Θ w₁‖ * ‖𝓕 Θ w₂‖ := by ring
    have heN1 : ContDiff ℝ ((N + 1 : ℕ) : ℕ∞) e :=
      he.of_le (by exact_mod_cast (by omega : N + 1 ≤ N + 2))
    have hph_cd : ContDiff ℝ N ph :=
      (contDiff_fourierChar_inner contDiff_id contDiff_const).of_le (mod_cast le_top)
    have hf0_cd : ContDiff ℝ N f₀ :=
      contDiff_const.mul ((he.of_le (by exact_mod_cast (by omega : N ≤ N + 2))).comp
        (contDiff_id.add contDiff_const))
    have hf1_cd : ContDiff ℝ N f₁ :=
      contDiff_const.mul (contDiff_iteratedFDeriv_apply_const_add heN1 (v w₁ w₂) (t • v w₁ w₂))
    have hf2_cd : ContDiff ℝ N f₂ :=
      contDiff_iteratedFDeriv_apply_const_add he (v w₁ w₂) (t • v w₁ w₂)
    rw [hU_eq, iteratedFDeriv_const_smul_apply'
      ((hph_cd.mul ((hf0_cd.add hf1_cd).add hf2_cd)).contDiffAt.of_le (by exact_mod_cast hk)),
      norm_smul]
    refine (mul_le_mul hc_p
      (norm_iteratedFDeriv_mul_le hph_cd ((hf0_cd.add hf1_cd).add hf2_cd) z
        (by exact_mod_cast hk)) (norm_nonneg _) (by positivity)).trans ?_
    dsimp only [bnd]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hph_i : ‖iteratedFDeriv ℝ i ph z‖ ≤ (2 * π * (‖w₁‖ + ‖w₂‖)) ^ i :=
      (norm_iteratedFDeriv_fourierChar_inner_le (w₁ + w₂) i z).trans
        (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (norm_add_le w₁ w₂) (by positivity)) i)
    have hα_bd : ‖α w₁ w₂‖ ≤ π * ‖w₁‖ * ‖w₂‖ := by
      dsimp only [α]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      calc π * |⟪sympJ n w₁, w₂⟫| ≤ π * (‖sympJ n w₁‖ * ‖w₂‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ = π * ‖w₁‖ * ‖w₂‖ := by rw [LinearIsometryEquiv.norm_map]; ring
    have hv_bd : ‖v w₁ w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
      have := norm_sub_le w₂ w₁; linarith [norm_nonneg w₁, norm_nonneg w₂]
    set j := k - i
    have hjN : j ≤ N := by omega
    have hadd_eq : iteratedFDeriv ℝ j (fun y ↦ f₀ y + f₁ y + f₂ y) z =
        iteratedFDeriv ℝ j f₀ z + iteratedFDeriv ℝ j f₁ z + iteratedFDeriv ℝ j f₂ z := by
      have h1 := iteratedFDeriv_add_apply (x := z)
        ((hf0_cd.add hf1_cd).contDiffAt.of_le (by exact_mod_cast hjN))
        (hf2_cd.contDiffAt.of_le (by exact_mod_cast hjN))
      have h2 := iteratedFDeriv_add_apply (x := z)
        (hf0_cd.contDiffAt.of_le (by exact_mod_cast hjN))
        (hf1_cd.contDiffAt.of_le (by exact_mod_cast hjN))
      exact h1.trans (congrArg (· + iteratedFDeriv ℝ j f₂ z) h2)
    have hf0_j : ‖iteratedFDeriv ℝ j f₀ z‖ ≤ (π * ‖w₁‖ * ‖w₂‖) ^ 2 * M_d j := by
      let g0 : CoordinateSpace (n + n) → ℂ := fun y ↦ e (y + t • v w₁ w₂)
      have hg0_cd : ContDiff ℝ N g0 :=
        (he.of_le (by exact_mod_cast (by omega : N ≤ N + 2))).comp (contDiff_id.add contDiff_const)
      change ‖iteratedFDeriv ℝ j (fun y ↦ (α w₁ w₂ ^ 2) • g0 y) z‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' (hg0_cd.contDiffAt.of_le (by exact_mod_cast hjN)),
        norm_smul, norm_pow, iteratedFDeriv_comp_add_right (f := e)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα_bd 2) (he_deriv j (by omega) _)
        (norm_nonneg _) (by positivity)
    have hf1_j : ‖iteratedFDeriv ℝ j f₁ z‖ ≤
        2 * (π * ‖w₁‖ * ‖w₂‖) * (‖w₁‖ + ‖w₂‖) * M_d (j + 1) := by
      let g1 : CoordinateSpace (n + n) → ℂ :=
        fun y ↦ iteratedFDeriv ℝ 1 e (y + t • v w₁ w₂) (fun _ ↦ v w₁ w₂)
      have hg1_cd : ContDiff ℝ N g1 :=
        contDiff_iteratedFDeriv_apply_const_add heN1 (v w₁ w₂) (t • v w₁ w₂)
      change ‖iteratedFDeriv ℝ j (fun y ↦ (2 * α w₁ w₂) • g1 y) z‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' (hg1_cd.contDiffAt.of_le (by exact_mod_cast hjN)),
        norm_smul, norm_mul, Complex.norm_ofNat]
      have hbd1 := norm_iteratedFDeriv_apply_const_le_normed (m := 1) (j := j)
        (he.of_le (by exact_mod_cast (by omega : j + 1 ≤ N + 2))) (v w₁ w₂) (t • v w₁ w₂) z
      rw [pow_one] at hbd1
      calc 2 * ‖α w₁ w₂‖ * ‖iteratedFDeriv ℝ j g1 z‖
          ≤ 2 * (π * ‖w₁‖ * ‖w₂‖) * ((‖w₁‖ + ‖w₂‖) * M_d (j + 1)) := by
            gcongr
            exact hbd1.trans (mul_le_mul hv_bd (he_deriv (j + 1) (by omega) _) (norm_nonneg _)
              (by positivity))
        _ = _ := by ring
    have hf2_j : ‖iteratedFDeriv ℝ j f₂ z‖ ≤ (‖w₁‖ + ‖w₂‖) ^ 2 * M_d (j + 2) :=
      (norm_iteratedFDeriv_apply_const_le_normed (m := 2) (j := j)
        (he.of_le (by exact_mod_cast (by omega : j + 2 ≤ N + 2))) (v w₁ w₂) (t • v w₁ w₂) z).trans
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv_bd 2)
          (he_deriv (j + 2) (by omega) _) (norm_nonneg _) (by positivity))
    have hsum_j : ‖iteratedFDeriv ℝ j (fun y ↦ f₀ y + f₁ y + f₂ y) z‖ ≤
        (π * ‖w₁‖ * ‖w₂‖) ^ 2 * M_d j +
          2 * (π * ‖w₁‖ * ‖w₂‖) * (‖w₁‖ + ‖w₂‖) * M_d (j + 1) +
          (‖w₁‖ + ‖w₂‖) ^ 2 * M_d (j + 2) := by
      rw [hadd_eq]
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add hf0_j hf1_j) hf2_j)
    calc ‖𝓕 Θ w₁‖ * ‖𝓕 Θ w₂‖ * ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ph z‖ *
            ‖iteratedFDeriv ℝ j (fun y ↦ f₀ y + f₁ y + f₂ y) z‖)
        ≤ ‖𝓕 Θ w₁‖ * ‖𝓕 Θ w₂‖ * ((k.choose i : ℝ) * (2 * π * (‖w₁‖ + ‖w₂‖)) ^ i *
            ((π * ‖w₁‖ * ‖w₂‖) ^ 2 * M_d j +
              2 * (π * ‖w₁‖ * ‖w₂‖) * (‖w₁‖ + ‖w₂‖) * M_d (j + 1) +
              (‖w₁‖ + ‖w₂‖) ^ 2 * M_d (j + 2))) := by gcongr
      _ = termB k i ((w₁, w₂), t) := by
          dsimp only [termB]
          rw [mul_pow, mul_pow, mul_pow, pow_succ, pow_add, pow_two, pow_one, pow_zero]; ring
  have hint_monom : ∀ (r a_e b_e : ℕ),
      Integrable (fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
        (((‖p.1.1‖ + ‖p.1.2‖) ^ r * ‖p.1.1‖ ^ a_e * ‖p.1.2‖ ^ b_e) *
          (‖𝓕 Θ p.1.1‖ * ‖𝓕 Θ p.1.2‖)) * (1 : ℝ)) μ := fun r a_e b_e ↦
    (integrable_sum_pow_monom_fourier Θ r a_e b_e).mul_prod (integrable_const (1 : ℝ))
  have htermB_eq : ∀ k i, termB k i = fun p ↦
      ((k.choose i : ℝ) * (2 * π) ^ i) *
        ((π ^ 2 * M_d (k - i)) *
            ((((‖p.1.1‖ + ‖p.1.2‖) ^ i * ‖p.1.1‖ ^ 2 * ‖p.1.2‖ ^ 2) *
              (‖𝓕 Θ p.1.1‖ * ‖𝓕 Θ p.1.2‖)) * (1 : ℝ)) +
          (2 * π * M_d (k - i + 1)) *
            ((((‖p.1.1‖ + ‖p.1.2‖) ^ (i + 1) * ‖p.1.1‖ ^ 1 * ‖p.1.2‖ ^ 1) *
              (‖𝓕 Θ p.1.1‖ * ‖𝓕 Θ p.1.2‖)) * (1 : ℝ)) +
          (M_d (k - i + 2)) *
            ((((‖p.1.1‖ + ‖p.1.2‖) ^ (i + 2) * ‖p.1.1‖ ^ 0 * ‖p.1.2‖ ^ 0) *
              (‖𝓕 Θ p.1.1‖ * ‖𝓕 Θ p.1.2‖)) * (1 : ℝ))) := fun k i ↦ by
    funext ⟨⟨w₁, w₂⟩, t⟩; dsimp only [termB]; ring
  have htermB_int : ∀ k i, Integrable (termB k i) μ := fun k i ↦ by
    rw [htermB_eq]
    exact ((((hint_monom i 2 2).const_mul _).add ((hint_monom (i + 1) 1 1).const_mul _)).add
      ((hint_monom (i + 2) 0 0).const_mul _)).const_mul _
  have hbnd_int : ∀ k ≤ N, Integrable (bnd k) μ := fun k _ ↦
    integrable_finsetSum _ fun i _ ↦ htermB_int k i
  refine contDiff_and_norm_iteratedFDeriv_integral_le (R := R) hR_eq hU_joint hbnd_int hU_pt
    fun k hk ↦ ?_
  dsimp only [bnd]; rw [integral_finsetSum _ fun i _ ↦ htermB_int k i]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hint01 : Integrable (fun p ↦
      (π ^ 2 * M_d (k - i)) *
          ((((‖p.1.1‖ + ‖p.1.2‖) ^ i * ‖p.1.1‖ ^ 2 * ‖p.1.2‖ ^ 2) *
            (‖𝓕 Θ p.1.1‖ * ‖𝓕 Θ p.1.2‖)) * (1 : ℝ)) +
        (2 * π * M_d (k - i + 1)) *
          ((((‖p.1.1‖ + ‖p.1.2‖) ^ (i + 1) * ‖p.1.1‖ ^ 1 * ‖p.1.2‖ ^ 1) *
            (‖𝓕 Θ p.1.1‖ * ‖𝓕 Θ p.1.2‖)) * (1 : ℝ))) μ :=
    ((hint_monom i 2 2).const_mul _).add ((hint_monom (i + 1) 1 1).const_mul _)
  rw [htermB_eq, integral_const_mul,
    integral_add hint01 ((hint_monom (i + 2) 0 0).const_mul _),
    integral_add ((hint_monom i 2 2).const_mul _) ((hint_monom (i + 1) 1 1).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hstrip : ∀ r a_e : ℕ,
      ∫ p, (((‖p.1.1‖ + ‖p.1.2‖) ^ r * ‖p.1.1‖ ^ a_e * ‖p.1.2‖ ^ a_e) *
          (‖𝓕 Θ p.1.1‖ * ‖𝓕 Θ p.1.2‖)) * (1 : ℝ) ∂μ =
        ∫ q : CoordinateSpace (n + n) × CoordinateSpace (n + n),
          ((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a_e * ‖q.2‖ ^ a_e) *
            (‖𝓕 Θ q.1‖ * ‖𝓕 Θ q.2‖) ∂(volume.prod volume) := fun r a_e ↦ by
    dsimp only [μ]
    exact integral_prod_Icc_const_one (μ := volume.prod volume)
      (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
        ((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a_e * ‖q.2‖ ^ a_e) * (‖𝓕 Θ q.1‖ * ‖𝓕 Θ q.2‖))
  rw [hstrip i 2, hstrip (i + 1) 1, hstrip (i + 2) 0]
  have hI0 := integral_sum_pow_monom_fourier_sq_le Θ i 2
  have hI1 := integral_sum_pow_monom_fourier_sq_le Θ (i + 1) 1
  have hI2 := integral_sum_pow_monom_fourier_sq_le Θ (i + 2) 0
  rw [show i + 1 + 1 = i + 2 by omega] at hI1
  rw [show i + 2 + 0 = i + 2 by omega] at hI2
  rw [show i + 2 + 1 = i + 3 by omega] at hI2
  have hMd0 : 0 ≤ M_d (k - i) := (norm_nonneg _).trans (he_deriv (k - i) (by omega) 0)
  have hMd1 : 0 ≤ M_d (k - i + 1) := (norm_nonneg _).trans (he_deriv (k - i + 1) (by omega) 0)
  have hMd2 : 0 ≤ M_d (k - i + 2) := (norm_nonneg _).trans (he_deriv (k - i + 2) (by omega) 0)
  gcongr

/-- **Global `S⁰₀,₀` Weyl sandwich remainder bound for scaled cutoffs.**
For `Θ = (ρ₀ : ℂ) • schwartzRescaleBump z₀ hρ φ` (`ρ₀ ≥ 1`) and `e ∈ C^{N+2}` with
`‖e‖ ≤ M_e ρ₀²`, `‖D¹ e‖ ≤ M_e ρ₀`, and `‖D^{j+2} e‖ ≤ M_e` (`0 ≤ j ≤ N`),
`R z = weylSandwich Θ e Θ z - Θ z * Θ z * e z` is globally `C^N` with
`‖D^k R z‖ ≤ C * M_e * B_φ²` for all `k ≤ N` and all `z`. -/
public theorem exists_weylSandwich_sub_mul_sq_global_S00 (n : ℕ) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (e : CoordinateSpace (n + n) → ℂ) (z₀ : CoordinateSpace (n + n))
        (ρ₀ M_e B_φ : ℝ) (hρ : 1 ≤ ρ₀) (φ : 𝓢(CoordinateSpace (n + n), ℂ)),
        0 ≤ M_e → 0 ≤ B_φ →
        ContDiff ℝ ((N + 2 : ℕ) : ℕ∞) e →
        (∀ y, ‖e y‖ ≤ M_e * ρ₀ ^ 2) →
        (∀ y, ‖fderiv ℝ e y‖ ≤ M_e * ρ₀) →
        (∀ j ≤ N, ∀ y, ‖iteratedFDeriv ℝ (j + 2) e y‖ ≤ M_e) →
        (∀ z, c < ‖z‖ → φ z = 0) →
        (∀ k ≤ K, ∀ z, ‖iteratedFDeriv ℝ k φ z‖ ≤ B_φ) →
        let Θ : 𝓢(CoordinateSpace (n + n), ℂ) :=
          (ρ₀ : ℂ) • schwartzRescaleBump z₀ (by linarith : 0 < ρ₀) φ
        let R := fun z ↦ weylSandwich Θ e Θ z - Θ z * Θ z * e z
        ContDiff ℝ N R ∧ ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k R z‖ ≤ C * M_e * B_φ ^ 2 := by
  obtain ⟨K, C_F, hCF0, hCF⟩ :=
    exists_integral_fourier_moment_of_support_subset n hc (N + 2)
  let C : ℝ := (2 : ℝ) ^ N * (2 * π + 1) ^ N * (π ^ 2 + 2 * π + 1) * (2 : ℝ) ^ (N + 3) * C_F ^ 2
  refine ⟨K, C, by positivity,
    fun e z₀ ρ₀ M_e B_φ hρ φ hM hB he he0 he1 he2 hsupp hderiv ↦ ?_⟩
  have hρ_pos : 0 < ρ₀ := by linarith
  let Θ : 𝓢(CoordinateSpace (n + n), ℂ) := (ρ₀ : ℂ) • schwartzRescaleBump z₀ hρ_pos φ
  let M_d : ℕ → ℝ := fun m ↦ M_e * ρ₀ ^ (2 - m)
  have he_m : ∀ m ≤ N + 2, ∀ y, ‖iteratedFDeriv ℝ m e y‖ ≤ M_d m := fun m hm y ↦ by
    dsimp only [M_d]
    match m with
    | 0 => simpa [norm_iteratedFDeriv_zero] using he0 y
    | 1 => simpa [norm_iteratedFDeriv_one] using he1 y
    | m' + 2 =>
      have h0 : 2 - (m' + 2) = 0 := by omega
      rw [h0, pow_zero, mul_one]; exact he2 m' (by omega) y
  obtain ⟨hR_cd, hR_bd⟩ := weylSandwich_sub_mul_sq_bounds Θ he he_m
  refine ⟨hR_cd, fun k hk z ↦ (hR_bd k hk z).trans ?_⟩
  have hCF_φ := hCF φ B_φ hB hsupp hderiv
  have hpiece : ∀ {i a d : ℕ}, i ≤ N → a ≤ 2 → d ≤ a →
      M_e * ρ₀ ^ d *
          ((2 : ℝ) ^ (i + 3 - a) *
            (∫ w : CoordinateSpace (n + n), ‖w‖ ^ (i + 2) * ‖𝓕 Θ w‖) *
            (∫ w : CoordinateSpace (n + n), ‖w‖ ^ a * ‖𝓕 Θ w‖)) ≤
        (2 : ℝ) ^ (N + 3) * C_F ^ 2 * M_e * B_φ ^ 2 := fun {i a d} hi ha hda ↦ by
    have hI1 := integral_norm_pow_mul_fourier_scaled z₀ hρ_pos φ hCF_φ (m := i + 2) (by omega)
    have hI2 := integral_norm_pow_mul_fourier_scaled z₀ hρ_pos φ hCF_φ (m := a) (by omega)
    have hnn1 : 0 ≤ ∫ w : CoordinateSpace (n + n), ‖w‖ ^ (i + 2) * ‖𝓕 Θ w‖ :=
      integral_nonneg fun _ ↦ by positivity
    have hnn2 : 0 ≤ ∫ w : CoordinateSpace (n + n), ‖w‖ ^ a * ‖𝓕 Θ w‖ :=
      integral_nonneg fun _ ↦ by positivity
    have hρ_le1 : ρ₀ ^ d * (ρ₀ * ρ₀⁻¹ ^ (i + 2)) * (ρ₀ * ρ₀⁻¹ ^ a) ≤ 1 := by
      rw [inv_pow, inv_pow, show ρ₀ ^ d * (ρ₀ * (ρ₀ ^ (i + 2))⁻¹) * (ρ₀ * (ρ₀ ^ a)⁻¹) =
          ρ₀ ^ (d + 2) / ρ₀ ^ (i + 2 + a) by
        rw [div_eq_mul_inv, pow_add, pow_add, mul_inv]; ring, div_le_one (by positivity)]
      exact pow_le_pow_right₀ hρ (by omega)
    have h2_le : (2 : ℝ) ^ (i + 3 - a) ≤ (2 : ℝ) ^ (N + 3) :=
      pow_le_pow_right₀ one_le_two (by omega)
    calc M_e * ρ₀ ^ d * ((2 : ℝ) ^ (i + 3 - a) *
            (∫ w, ‖w‖ ^ (i + 2) * ‖𝓕 Θ w‖) * (∫ w, ‖w‖ ^ a * ‖𝓕 Θ w‖))
        ≤ M_e * ρ₀ ^ d * ((2 : ℝ) ^ (i + 3 - a) *
            (ρ₀ * ρ₀⁻¹ ^ (i + 2) * (C_F * B_φ)) * (ρ₀ * ρ₀⁻¹ ^ a * (C_F * B_φ))) := by gcongr
      _ = (2 : ℝ) ^ (i + 3 - a) * (ρ₀ ^ d * (ρ₀ * ρ₀⁻¹ ^ (i + 2)) * (ρ₀ * ρ₀⁻¹ ^ a)) *
            C_F ^ 2 * M_e * B_φ ^ 2 := by ring
      _ ≤ (2 : ℝ) ^ (N + 3) * 1 * C_F ^ 2 * M_e * B_φ ^ 2 := by gcongr
      _ = (2 : ℝ) ^ (N + 3) * C_F ^ 2 * M_e * B_φ ^ 2 := by ring
  let B₀ : ℝ := (2 : ℝ) ^ (N + 3) * C_F ^ 2 * M_e * B_φ ^ 2
  have hterm_le : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (2 * π) ^ i *
        (π ^ 2 * M_d (k - i) * ((2 : ℝ) ^ (i + 1) *
            (∫ w : CoordinateSpace (n + n), ‖w‖ ^ (i + 2) * ‖𝓕 Θ w‖) *
            (∫ w : CoordinateSpace (n + n), ‖w‖ ^ 2 * ‖𝓕 Θ w‖)) +
          2 * π * M_d (k - i + 1) * ((2 : ℝ) ^ (i + 2) *
            (∫ w : CoordinateSpace (n + n), ‖w‖ ^ (i + 2) * ‖𝓕 Θ w‖) *
            (∫ w : CoordinateSpace (n + n), ‖w‖ ^ 1 * ‖𝓕 Θ w‖)) +
          M_d (k - i + 2) * ((2 : ℝ) ^ (i + 3) *
            (∫ w : CoordinateSpace (n + n), ‖w‖ ^ (i + 2) * ‖𝓕 Θ w‖) *
            (∫ w : CoordinateSpace (n + n), ‖w‖ ^ 0 * ‖𝓕 Θ w‖))) ≤
        (k.choose i : ℝ) * ((2 * π + 1) ^ N * (π ^ 2 + 2 * π + 1) * B₀) := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hp0 := hpiece (i := i) (a := 2) (d := 2 - (k - i)) (by omega) le_rfl (by omega)
    have hp1 := hpiece (i := i) (a := 1) (d := 2 - (k - i + 1)) (by omega) (by omega) (by omega)
    have hp2 := hpiece (i := i) (a := 0) (d := 2 - (k - i + 2)) (by omega) (by omega) (by omega)
    rw [show i + 3 - 2 = i + 1 by omega] at hp0
    rw [show i + 3 - 1 = i + 2 by omega] at hp1
    rw [show i + 3 - 0 = i + 3 by omega] at hp2
    have h2pi := two_pi_pow_le (i := i) (N := N) (by omega)
    dsimp only [M_d, B₀] at hp0 hp1 hp2 ⊢
    have hmul0 : π ^ 2 * (M_e * ρ₀ ^ (2 - (k - i))) * ((2 : ℝ) ^ (i + 1) *
        (∫ w, ‖w‖ ^ (i + 2) * ‖𝓕 Θ w‖) * (∫ w, ‖w‖ ^ 2 * ‖𝓕 Θ w‖)) ≤ π ^ 2 * B₀ := by
      simpa [B₀, mul_assoc] using mul_le_mul_of_nonneg_left hp0 (sq_nonneg π)
    have hmul1 : 2 * π * (M_e * ρ₀ ^ (2 - (k - i + 1))) * ((2 : ℝ) ^ (i + 2) *
        (∫ w, ‖w‖ ^ (i + 2) * ‖𝓕 Θ w‖) * (∫ w, ‖w‖ ^ 1 * ‖𝓕 Θ w‖)) ≤ 2 * π * B₀ := by
      simpa [B₀, mul_assoc] using mul_le_mul_of_nonneg_left hp1 (by positivity)
    calc (k.choose i : ℝ) * (2 * π) ^ i * _
        ≤ (k.choose i : ℝ) * (2 * π + 1) ^ N * (π ^ 2 * B₀ + 2 * π * B₀ + B₀) := by gcongr
      _ = (k.choose i : ℝ) * ((2 * π + 1) ^ N * (π ^ 2 + 2 * π + 1) * B₀) := by ring
  exact (sum_choose_mul_le_two_pow hk (by positivity) hterm_le).trans_eq (by
    dsimp only [C, B₀]; ring)

end WeylSandwichGlobalS00

end PaperLib.Analysis.Pseudodifferential
