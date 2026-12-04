/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.UnitarySpectralPVM
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Fourier L²-Convergence Criterion for Equivalence to Uniform Circle Measure

Fourier-analytic criteria characterizing mutual absolute continuity of Borel measures on the
complex unit circle `Metric.sphere (0 : ℂ) 1` with respect to
`TauCeti.Probability.uniformSphereMeasure ℂ`:

1. **Riesz–Fischer `L²` density (`exists_density_uniformSphereMeasure_of_summable_fourier_sq`)**:
   a finite Borel measure `ν` on `Metric.sphere (0 : ℂ) 1` with square-summable Fourier moments
   `∑_{k ∈ ℤ} ‖∫ z^k dν‖² < ∞` is absolutely continuous with respect to `uniformSphereMeasure ℂ`
   with a nonnegative real-valued `L²` density `g`, satisfying Parseval's identity
   `‖g - 1‖² = ∑_{k ≠ 0} ‖∫ z^k dν‖²` when `ν` is a probability measure.
2. **Sequential `L²`-convergence criterion (`equiv_uniformSphereMeasure_of_tendsto_fourier_sq`)**:
   if `ν₀` is mutually absolutely continuous with a sequence of probability measures `ν J` whose
   nonzero Fourier moments tend to `0` in `ℓ²`, then `ν₀` is mutually absolutely continuous with
   `uniformSphereMeasure ℂ`.
3. **Moments, non-vacuity, and sharpness**: `integral_zpow_uniformSphereMeasure`,
   `equiv_uniformSphereMeasure_self`, and `not_summable_fourier_sq_dirac`.

## References

* M. Queffélec, *Substitution Dynamical Systems — Spectral Analysis*, 2nd ed., LNM 1294,
  Springer (2010), Chapter 2.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987), Chapter 4.
-/

public section

noncomputable section

open Filter Function Set Topology TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace MeasureTheory

/-! ### Private Circle and Fourier Helpers -/

private local instance instFactTwoPiPosCFD : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma sphere_coe_ne_zero (z : Metric.sphere (0 : ℂ) 1) : (z : ℂ) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z.2]; exact one_ne_zero)

private lemma sphere_coe_norm (z : Metric.sphere (0 : ℂ) 1) : ‖(z : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp z.2

private lemma sphere_coe_inv_eq_star (z : Metric.sphere (0 : ℂ) 1) :
    (z : ℂ)⁻¹ = star (z : ℂ) := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, sphere_coe_norm z, one_pow, inv_one,
    Complex.ofReal_one, mul_one, Complex.star_def]

private def circleZPowCMap (k : ℤ) : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
  ⟨fun z ↦ (z : ℂ) ^ k, continuous_subtype_val.zpow₀ k fun z ↦ Or.inl (sphere_coe_ne_zero z)⟩

private lemma homeomorphCircle'_zpow_eq_fourier (k : ℤ) (x : AddCircle (2 * π)) :
    ((AddCircle.homeomorphCircle' x : Circle) : ℂ) ^ k = fourier (T := 2 * π) k x := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp, ← Complex.exp_int_mul,
      fourier_coe_apply]
    congr 1
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]

private lemma span_circleZPowCMap_closure_eq_top :
    (Submodule.span ℂ (Set.range circleZPowCMap)).topologicalClosure = ⊤ := by
  let h : AddCircle (2 * π) ≃ₜ Metric.sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  let Φ : C(Metric.sphere (0 : ℂ) 1, ℂ) ≃ₗᵢ[ℂ] C(AddCircle (2 * π), ℂ) :=
    { toFun := fun f ↦ f.comp ⟨h, h.continuous⟩
      invFun := fun g ↦ g.comp ⟨h.symm, h.symm.continuous⟩
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun f ↦ by
        rw [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.norm_eq_iSup_norm]
        exact h.surjective.iSup_comp fun z ↦ ‖f z‖ }
  rw [eq_top_iff]; intro f _
  have hmem :
      Φ f ∈ (Submodule.span ℂ (Set.range (fourier (T := 2 * π)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  have himg : Φ '' (Submodule.span ℂ (Set.range circleZPowCMap) : Set _) =
      (Submodule.span ℂ (Set.range (fourier (T := 2 * π))) : Set _) := by
    have hmap : (Submodule.span ℂ (Set.range circleZPowCMap)).map Φ.toLinearMap =
        Submodule.span ℂ (Set.range (fourier (T := 2 * π))) := by
      rw [Submodule.map_span]; congr 1; ext g
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ ContinuousMap.ext fun x ↦
          (homeomorphCircle'_zpow_eq_fourier k x).symm⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ ContinuousMap.ext fun x ↦ homeomorphCircle'_zpow_eq_fourier k x⟩⟩
    rw [← hmap]; rfl
  have hcl := Φ.toHomeomorph.image_closure (Submodule.span ℂ (Set.range circleZPowCMap) : Set _)
  change Φ '' closure _ = closure (Φ '' _) at hcl
  have hmem' : Φ f ∈ Φ '' closure (Submodule.span ℂ (Set.range circleZPowCMap) : Set _) := by
    rw [hcl, himg]; exact hmem
  rcases hmem' with ⟨f', hf', hff'⟩; rwa [← Φ.injective hff']

private def homeomorphCircleSphere : AddCircle (2 * π) ≃ₜ Metric.sphere (0 : ℂ) 1 :=
  AddCircle.homeomorphCircle'

private lemma map_homeomorphCircleSphere_haar :
    (AddCircle.haarAddCircle (T := 2 * π)).map homeomorphCircleSphere =
      TauCeti.Probability.uniformSphereMeasure ℂ :=
  TauCeti.Probability.map_homeomorphCircle'_haarAddCircle

private lemma measurePreserving_homeomorphCircleSphere :
    MeasurePreserving homeomorphCircleSphere (AddCircle.haarAddCircle (T := 2 * π))
      (TauCeti.Probability.uniformSphereMeasure ℂ) :=
  ⟨homeomorphCircleSphere.measurable, map_homeomorphCircleSphere_haar⟩

private lemma measurePreserving_homeomorphCircleSphere_symm :
    MeasurePreserving homeomorphCircleSphere.symm (TauCeti.Probability.uniformSphereMeasure ℂ)
      (AddCircle.haarAddCircle (T := 2 * π)) :=
  ⟨homeomorphCircleSphere.symm.measurable, by
    rw [← map_homeomorphCircleSphere_haar,
      Measure.map_map homeomorphCircleSphere.symm.measurable homeomorphCircleSphere.measurable,
      show (homeomorphCircleSphere.symm : Metric.sphere (0 : ℂ) 1 → AddCircle (2 * π)) ∘
        homeomorphCircleSphere = id from funext homeomorphCircleSphere.symm_apply_apply,
      Measure.map_id]⟩

private def circleUniformToAddCircleEquiv :
    Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure ℂ) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * π)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_homeomorphCircleSphere
    measurePreserving_homeomorphCircleSphere_symm
    (EventuallyEq.of_eq (funext homeomorphCircleSphere.apply_symm_apply))

private lemma coeFn_circleUniformToAddCircleEquiv
    (f : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure ℂ)) :
    ⇑(circleUniformToAddCircleEquiv f) =ᵐ[AddCircle.haarAddCircle (T := 2 * π)]
      ⇑f ∘ homeomorphCircleSphere :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_homeomorphCircleSphere
    measurePreserving_homeomorphCircleSphere_symm _ f

private lemma integrable_mul_continuousMap_circle {μ : Measure (Metric.sphere (0 : ℂ) 1)}
    {g : Metric.sphere (0 : ℂ) 1 → ℂ} (hg : Integrable g μ)
    (f : C(Metric.sphere (0 : ℂ) 1, ℂ)) :
    Integrable (fun z ↦ f z * g z) μ :=
  (hg.norm.const_mul ‖f‖).mono' (f.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm z) (norm_nonneg _))

private lemma continuous_integral_mul_circle
    {μ : Measure (Metric.sphere (0 : ℂ) 1)} (g : Metric.sphere (0 : ℂ) 1 → ℂ)
    (hg : Integrable g μ) :
    Continuous (fun f : C(Metric.sphere (0 : ℂ) 1, ℂ) ↦ ∫ z, f z * g z ∂μ) := by
  let C : ℝ := (∫ z, ‖g z‖ ∂μ) + 1
  have hC : 0 < C := by
    have h0 : (0 : ℝ) ≤ ∫ z, ‖g z‖ ∂μ := integral_nonneg fun z ↦ norm_nonneg (g z)
    linarith
  refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε / C, div_pos hε hC, fun f' hf' ↦ ?_⟩
  rw [dist_eq_norm] at hf' ⊢
  rw [← integral_sub (integrable_mul_continuousMap_circle hg f')
    (integrable_mul_continuousMap_circle hg f),
    show (fun z ↦ f' z * g z - f z * g z) = fun z ↦ (f' - f) z * g z from
      funext fun z ↦ by simp [sub_mul]]
  calc ‖∫ z, (f' - f) z * g z ∂μ‖
      ≤ ∫ z, ‖(f' - f) z * g z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖f' - f‖ * ‖g z‖ ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hg.norm.const_mul _) (Eventually.of_forall fun z ↦ by
            dsimp only; rw [norm_mul]
            exact mul_le_mul_of_nonneg_right ((f' - f).norm_coe_le_norm z) (norm_nonneg _))
    _ = ‖f' - f‖ * ∫ z, ‖g z‖ ∂μ := integral_const_mul _ _
    _ ≤ ‖f' - f‖ * C := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hf' hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

private lemma integral_circle_eq_of_integral_zpow_eq
    {μ ν : Measure (Metric.sphere (0 : ℂ) 1)} [IsFiniteMeasure ν]
    {g : Metric.sphere (0 : ℂ) 1 → ℂ} (hg : Integrable g μ)
    (hzpow : ∀ k : ℤ, ∫ z, (z : ℂ) ^ k * g z ∂μ = ∫ z, (z : ℂ) ^ k ∂ν) :
    ∀ f : C(Metric.sphere (0 : ℂ) 1, ℂ), ∫ z, f z * g z ∂μ = ∫ z, f z ∂ν := by
  have hcontR : Continuous (fun f : C(Metric.sphere (0 : ℂ) 1, ℂ) ↦ ∫ z, f z ∂ν) := by
    simpa only [mul_one] using
      continuous_integral_mul_circle (fun _ ↦ (1 : ℂ)) (integrable_const 1)
  let W : Submodule ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) :=
    { carrier := {f | ∫ z, f z * g z ∂μ = ∫ z, f z ∂ν}
      add_mem' := fun {f₁ f₂} h₁ h₂ ↦ by
        change ∫ z, (f₁ z + f₂ z) * g z ∂μ = ∫ z, (f₁ z + f₂ z) ∂ν; simp_rw [add_mul]
        rw [integral_add (integrable_mul_continuousMap_circle hg f₁)
            (integrable_mul_continuousMap_circle hg f₂),
          integral_add
            (f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          h₁, h₂]
      zero_mem' := by simp
      smul_mem' := fun c {f} hf ↦ by
        change ∫ z, (c * f z) * g z ∂μ = ∫ z, (c * f z) ∂ν
        simp_rw [mul_assoc]; rw [integral_const_mul, integral_const_mul, hf] }
  have htop : W = ⊤ := by
    rw [eq_top_iff, ← span_circleZPowCMap_closure_eq_top]
    exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ hzpow k)
      (isClosed_eq (continuous_integral_mul_circle g hg) hcontR)
  intro f; have hf : f ∈ W := by rw [htop]; trivial
  exact hf

/-! ### 1. Riesz–Fischer Density and Fourier `L²`-Convergence Criterion on `S¹` -/

section FourierEquivalence

/-- **Single-measure Riesz–Fischer theorem on `S¹`**: if a finite Borel measure `ν` on
`Metric.sphere (0 : ℂ) 1` has square-summable Fourier moments `∫ z^k dν`, then `ν` is absolutely
continuous with respect to `uniformSphereMeasure ℂ` with a nonnegative real-valued `L²` density
`g`, and when `ν` is a probability measure, `‖g - 1‖² = ∑'_{k ≠ 0} ‖∫ z^k dν‖²`. -/
theorem exists_density_uniformSphereMeasure_of_summable_fourier_sq
    (ν : Measure (Metric.sphere (0 : ℂ) 1)) [IsFiniteMeasure ν]
    (hsum : Summable fun k : ℤ ↦ ‖∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂ν‖ ^ 2) :
    ∃ g : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure ℂ),
      (∀ᵐ z ∂TauCeti.Probability.uniformSphereMeasure ℂ, 0 ≤ (g z).re ∧ (g z).im = 0) ∧
        ν = (TauCeti.Probability.uniformSphereMeasure ℂ).withDensity
          (fun z ↦ ENNReal.ofReal (g z).re) ∧
        (ν Set.univ = 1 →
          ‖g - Lp.const 2 (TauCeti.Probability.uniformSphereMeasure ℂ) (1 : ℂ)‖ ^ 2 =
            ∑' k : {k : ℤ // k ≠ 0},
              ‖∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k.1 ∂ν‖ ^ 2) := by
  set μS := TauCeti.Probability.uniformSphereMeasure ℂ
  let c : ℤ → ℂ := fun k ↦ ∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂ν
  have hc_neg : ∀ k : ℤ, c (-k) = star (c k) := fun k ↦ by
    dsimp only [c]; rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [zpow_neg, ← inv_zpow, sphere_coe_inv_eq_star, map_zpow₀, Complex.star_def]
  have ha_mem : Memℓp (fun k : ℤ ↦ c (-k)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hc_neg, norm_star] using hsum
  let a : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨fun k ↦ c (-k), ha_mem⟩
  let f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * π)) :=
    (fourierBasis (T := 2 * π)).repr.symm a
  let g : Lp ℂ 2 μS := circleUniformToAddCircleEquiv.symm f
  have hgf_eq : circleUniformToAddCircleEquiv g = f :=
    circleUniformToAddCircleEquiv.apply_symm_apply f
  have hcoeff : ∀ k : ℤ, ∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k * g z ∂μS = c k := fun k ↦ by
    rw [(measurePreserving_homeomorphCircleSphere.integral_comp
      homeomorphCircleSphere.toMeasurableEquiv.measurableEmbedding
      (fun z : Metric.sphere (0 : ℂ) 1 ↦ (z : ℂ) ^ k * g z)).symm]
    have hae_f : (fun x : AddCircle (2 * π) ↦
          (homeomorphCircleSphere x : ℂ) ^ k * g (homeomorphCircleSphere x)) =ᵐ[
          AddCircle.haarAddCircle (T := 2 * π)]
        fun x ↦ fourier (-(-k)) x • (f : AddCircle (2 * π) → ℂ) x := by
      have hcomp := coeFn_circleUniformToAddCircleEquiv g
      rw [hgf_eq] at hcomp
      filter_upwards [hcomp] with x hx
      rw [neg_neg, hx, Function.comp_apply, smul_eq_mul]
      exact congrArg (· * g (homeomorphCircleSphere x)) (homeomorphCircle'_zpow_eq_fourier k x)
    rw [integral_congr_ae hae_f]
    change fourierCoeff (f : AddCircle (2 * π) → ℂ) (-k) = c k
    rw [← fourierBasis_repr (T := 2 * π) f (-k)]; simp [f, a]
  have hC : ∀ φ : C(Metric.sphere (0 : ℂ) 1, ℂ), ∫ z, φ z * g z ∂μS = ∫ z, φ z ∂ν :=
    integral_circle_eq_of_integral_zpow_eq ((Lp.memLp g).integrable one_le_two) hcoeff
  have hCreal : ∀ φ : C(Metric.sphere (0 : ℂ) 1, ℝ),
      (∫ z, φ z * (g z).re ∂μS = ∫ z, φ z ∂ν) ∧ (∫ z, φ z * (g z).im ∂μS = 0) := fun φ ↦ by
    let φC : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
      ⟨fun z ↦ (φ z : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
    have hL_int : Integrable (fun z ↦ (φ z : ℂ) * g z) μS :=
      integrable_mul_continuousMap_circle ((Lp.memLp g).integrable one_le_two) φC
    have hR : ∫ z, (φ z : ℂ) ∂ν = ((∫ z, φ z ∂ν : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm
        (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hre := congrArg Complex.re ((hC φC).trans hR)
    have him := congrArg Complex.im ((hC φC).trans hR)
    simp only [φC, ContinuousMap.coe_mk] at hre him
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hL_int] at hre
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hL_int] at him
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero] at hre him
    exact ⟨hre, him⟩
  have hg_re_mem : MemLp (fun z ↦ (g z).re) 2 μS := Complex.reCLM.comp_memLp g
  have hg_im_mem : MemLp (fun z ↦ (g z).im) 2 μS := Complex.imCLM.comp_memLp g
  let gRe : Lp ℝ 2 μS := hg_re_mem.toLp (fun z ↦ (g z).re)
  let gIm : Lp ℝ 2 μS := hg_im_mem.toLp (fun z ↦ (g z).im)
  have him_zero : ∀ᵐ z ∂μS, (g z).im = 0 := by
    have hinner : ∀ u : Lp ℝ 2 μS, ⟪u, gIm⟫_ℝ = 0 := fun u ↦
      (ContinuousMap.toLp_denseRange (α := Metric.sphere (0 : ℂ) 1) (E := ℝ) (𝕜 := ℝ)
        (μ := μS) (p := 2) (by norm_num)).induction_on u
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) fun φ ↦ by
          rw [L2.inner_def, integral_congr_ae (by
            filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μS φ,
              hg_im_mem.coeFn_toLp] with z h1 h2
            rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
              RCLike.re_to_real, mul_comm])]
          exact (hCreal φ).2
    filter_upwards [hg_im_mem.coeFn_toLp, Lp.ext_iff.mp (inner_self_eq_zero.mp (hinner gIm)),
      Lp.coeFn_zero ℝ 2 μS] with z h1 h2 h3
    exact h1.symm.trans (h2.trans h3)
  have hre_nonneg : ∀ᵐ z ∂μS, 0 ≤ (g z).re := by
    have hneg_mem : MemLp (fun z ↦ max (-(g z).re) 0) 2 μS :=
      hg_re_mem.norm.mono' ((hg_re_mem.aestronglyMeasurable.neg).sup aestronglyMeasurable_const)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (neg_le_abs _) (abs_nonneg _))
    let gNeg : Lp ℝ 2 μS := hneg_mem.toLp (fun z ↦ max (-(g z).re) 0)
    have hpos_inner : 0 ≤ ⟪gNeg, gRe⟫_ℝ := by
      have hmem_cl := ContinuousMap.toLp_denseRange (α := Metric.sphere (0 : ℂ) 1)
        (E := ℝ) (𝕜 := ℝ) (μ := μS) (p := 2) (by norm_num) gNeg
      rw [Metric.mem_closure_iff] at hmem_cl
      have hge : ∀ ε > 0, -ε ≤ ⟪gNeg, gRe⟫_ℝ := fun ε hε ↦ by
        let δ : ℝ := ε / (‖gRe‖ + 1)
        have hδ : 0 < δ := div_pos hε (by linarith [norm_nonneg gRe])
        obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ := hmem_cl δ hδ
        let φ : C(Metric.sphere (0 : ℂ) 1, ℝ) :=
          ⟨fun z ↦ max (ψ z) 0, ψ.continuous.max continuous_const⟩
        have hφ_inner : 0 ≤ ⟪ContinuousMap.toLp 2 μS ℝ φ, gRe⟫_ℝ := by
          rw [L2.inner_def, integral_congr_ae (by
            filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μS φ,
              hg_re_mem.coeFn_toLp] with z h1 h2
            rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
              RCLike.re_to_real, mul_comm]), (hCreal φ).1]
          exact integral_nonneg fun z ↦ le_max_right _ _
        have hnorm_le : ‖ContinuousMap.toLp 2 μS ℝ φ - gNeg‖ ≤
            ‖ContinuousMap.toLp 2 μS ℝ ψ - gNeg‖ := by
          rw [Lp.norm_def, Lp.norm_def]
          refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
            (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
          filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 μS ℝ φ) gNeg,
            Lp.coeFn_sub (ContinuousMap.toLp 2 μS ℝ ψ) gNeg,
            ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μS φ,
            ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μS ψ, hneg_mem.coeFn_toLp]
            with z h1 h2 h3 h4 h5
          rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5]
          change |max (ψ z) 0 - max (-(g z).re) 0| ≤ |ψ z - max (-(g z).re) 0|
          have hnn : 0 ≤ max (-(g z).re) 0 := le_max_right _ _
          rcases le_total (ψ z) 0 with hψ | hψ
          · rw [max_eq_right hψ, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            linarith
          · rw [max_eq_left hψ]
        have hdiff : ‖ContinuousMap.toLp 2 μS ℝ φ - gNeg‖ < δ := by
          rw [dist_comm, dist_eq_norm] at hdist; exact hnorm_le.trans_lt hdist
        have hstep : ⟪ContinuousMap.toLp 2 μS ℝ φ, gRe⟫_ℝ - ⟪gNeg, gRe⟫_ℝ ≤ ε := by
          rw [← inner_sub_left]
          calc ⟪ContinuousMap.toLp 2 μS ℝ φ - gNeg, gRe⟫_ℝ
              ≤ |⟪ContinuousMap.toLp 2 μS ℝ φ - gNeg, gRe⟫_ℝ| := le_abs_self _
            _ ≤ ‖ContinuousMap.toLp 2 μS ℝ φ - gNeg‖ * ‖gRe‖ := abs_real_inner_le_norm _ _
            _ ≤ δ * (‖gRe‖ + 1) := mul_le_mul hdiff.le (by linarith) (norm_nonneg _) hδ.le
            _ = ε := div_mul_cancel₀ ε (by linarith [norm_nonneg gRe])
        linarith
      by_contra hlt; push Not at hlt
      have := hge (-⟪gNeg, gRe⟫_ℝ / 2) (by linarith); linarith
    have hneg_inner : ⟪gNeg, gRe⟫_ℝ = -‖gNeg‖ ^ 2 := by
      rw [L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hneg_mem.coeFn_toLp, hg_re_mem.coeFn_toLp] with z h1 h2
      rw [h1, h2, real_inner_eq_re_inner, real_inner_eq_re_inner, RCLike.inner_apply,
        RCLike.inner_apply, conj_trivial, RCLike.re_to_real, RCLike.re_to_real]
      rcases le_total ((g z).re) 0 with hle | hge
      · rw [max_eq_left (by linarith)]; ring
      · rw [max_eq_right (by linarith)]; ring
    have hgNeg0 : gNeg = 0 :=
      norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm (by linarith) (sq_nonneg _)))
    filter_upwards [hneg_mem.coeFn_toLp, Lp.ext_iff.mp hgNeg0, Lp.coeFn_zero ℝ 2 μS]
      with z h1 h2 h3
    have hle : -(g z).re ≤ 0 := (le_max_left _ _).trans_eq (h1.symm.trans (h2.trans h3))
    linarith
  let ρ : Measure (Metric.sphere (0 : ℂ) 1) := μS.withDensity fun z ↦ ENNReal.ofReal (g z).re
  have hρ_fin : IsFiniteMeasure ρ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun z ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (Complex.re_le_norm (g z))).trans_lt
      ((Lp.memLp g).integrable one_le_two).2⟩
  have hν_eq : ν = ρ := ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ by
    have hφ_eq : ∫ z, φ z ∂ν = ∫ z, φ z * (g z).re ∂μS := (hCreal ⟨φ, φ.continuous⟩).1.symm
    rw [hφ_eq, integral_withDensity_eq_integral_toReal_smul₀
      (hg_re_mem.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) φ]
    exact integral_congr_ae (hre_nonneg.mono fun z hz ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal hz, mul_comm])
  refine ⟨g, hre_nonneg.and him_zero, hν_eq, fun hprob ↦ ?_⟩
  let oneLp : Lp ℂ 2 μS := Lp.const 2 μS (1 : ℂ)
  have hW_one : (fourierBasis (T := 2 * π)).repr (circleUniformToAddCircleEquiv oneLp) =
      lp.single 2 (0 : ℤ) (1 : ℂ) := by
    ext k; rw [fourierBasis_repr]
    have hae_one :
        ⇑(circleUniformToAddCircleEquiv oneLp) =ᵐ[AddCircle.haarAddCircle (T := 2 * π)]
          ⇑(fourierLp (T := 2 * π) 2 0) := by
      filter_upwards [coeFn_circleUniformToAddCircleEquiv oneLp,
        measurePreserving_homeomorphCircleSphere.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_const 2 μS (1 : ℂ)),
        coeFn_fourierLp (T := 2 * π) 2 0] with x h1 h2 h3
      rw [h1, h2, Function.comp_apply, Function.const_apply, h3, fourier_zero]
    rw [fourierCoeff_congr_ae hae_one, TauCeti.fourierCoeff_fourierLp]
    by_cases hk : k = 0 <;> simp [hk]
  have hc0 : c 0 = 1 := by
    simp only [c, zpow_zero, integral_const, Measure.real, hprob, ENNReal.toReal_one, one_smul]
  let e0 : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) (1 : ℂ)
  let b : lp (fun _ : ℤ ↦ ℂ) 2 := a - e0
  have hnorm_eq : ‖g - oneLp‖ ^ 2 = ‖b‖ ^ 2 := by
    have h1 : ‖g - oneLp‖ = ‖(fourierBasis (T := 2 * π)).repr
        (circleUniformToAddCircleEquiv (g - oneLp))‖ := by
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    rw [h1, map_sub, map_sub, hgf_eq, (fourierBasis (T := 2 * π)).repr.apply_symm_apply, hW_one]
  have hb_norm : ‖b‖ ^ 2 = ∑' k : ℤ, ‖b k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) b
  rw [hnorm_eq, hb_norm]
  have hterm : ∀ k : ℤ, ‖b k‖ ^ 2 = if k = 0 then 0 else ‖c (-k)‖ ^ 2 := fun k ↦ by
    have hsub : b k = a k - e0 k := rfl
    rw [hsub]
    by_cases hk : k = 0
    · subst hk; simp [a, e0, hc0]
    · simp [a, e0, hk]
  simp_rw [hterm]
  exact tsum_eq_tsum_of_ne_zero_bij
    (f := fun k : ℤ ↦ if k = 0 then (0 : ℝ) else ‖c (-k)‖ ^ 2)
    (g := fun k : {k : ℤ // k ≠ 0} ↦
      ‖∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k.1 ∂ν‖ ^ 2)
    (fun k ↦ (-k.1.1 : ℤ))
    (fun ⟨⟨k₁, _⟩, _⟩ ⟨⟨k₂, _⟩, _⟩ heq ↦ Subtype.ext (Subtype.ext (neg_injective heq)))
    (fun k hk ↦ by
      have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hk
      refine ⟨⟨⟨-k, neg_ne_zero.mpr hk0⟩, ?_⟩, by simp⟩
      simp only [Function.mem_support] at hk ⊢; simpa [hk0, c] using hk)
    (fun ⟨⟨k, hk⟩, _⟩ ↦ by simp [neg_ne_zero.mpr hk, c])

/-- **Fourier `L²`-convergence criterion for equivalence to uniform circle measure**:
if `ν₀` is mutually absolutely continuous with a sequence of Borel probability measures `ν J` on
`Metric.sphere (0 : ℂ) 1` whose Fourier moments are eventually `ℓ²`-summable and satisfy
`∑'_{k ≠ 0} ‖∫ z^k d(ν J)‖² → 0`, then `ν₀` is mutually absolutely continuous with
`TauCeti.Probability.uniformSphereMeasure ℂ`. -/
theorem equiv_uniformSphereMeasure_of_tendsto_fourier_sq
    {ν₀ : Measure (Metric.sphere (0 : ℂ) 1)}
    {ν : ℕ → Measure (Metric.sphere (0 : ℂ) 1)} [∀ J, IsFiniteMeasure (ν J)]
    (hmut : ∀ J, ν₀ ≪ ν J ∧ ν J ≪ ν₀)
    (hprob : ∀ J, ν J Set.univ = 1)
    (hsum : ∀ᶠ J in Filter.atTop,
      Summable fun k : ℤ ↦ ‖∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂(ν J)‖ ^ 2)
    (htend : Filter.Tendsto
      (fun J ↦ ∑' k : {k : ℤ // k ≠ 0},
        ‖∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k.1 ∂(ν J)‖ ^ 2)
      Filter.atTop (𝓝 0)) :
    ν₀ ≪ TauCeti.Probability.uniformSphereMeasure ℂ ∧
      TauCeti.Probability.uniformSphereMeasure ℂ ≪ ν₀ := by
  set μS := TauCeti.Probability.uniformSphereMeasure ℂ
  constructor
  · obtain ⟨J₀, hJ₀⟩ := hsum.exists
    obtain ⟨_, _, hνJ₀, _⟩ :=
      exists_density_uniformSphereMeasure_of_summable_fourier_sq (ν J₀) hJ₀
    exact (hmut J₀).1.trans (hνJ₀ ▸ withDensity_absolutelyContinuous _ _)
  · refine Measure.AbsolutelyContinuous.mk fun B hB_meas hB0 ↦ ?_
    have hle_ev : ∀ᶠ J in Filter.atTop,
        μS.real B ≤ ∑' k : {k : ℤ // k ≠ 0},
          ‖∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k.1 ∂(ν J)‖ ^ 2 := by
      filter_upwards [hsum] with J hJ
      obtain ⟨g, hg_real, hνJ, hnorm⟩ :=
        exists_density_uniformSphereMeasure_of_summable_fourier_sq (ν J) hJ
      have hlint0 : ∫⁻ z in B, ENNReal.ofReal (g z).re ∂μS = 0 := by
        rw [← withDensity_apply _ hB_meas, ← hνJ]; exact (hmut J).2 hB0
      have hre_aem : AEMeasurable (fun z ↦ ENNReal.ofReal (g z).re) (μS.restrict B) :=
        ((Complex.reCLM.comp_memLp g).aestronglyMeasurable.aemeasurable.ennreal_ofReal).restrict
      have hre_zero : ∀ᵐ z ∂μS.restrict B, ENNReal.ofReal (g z).re = 0 :=
        (lintegral_eq_zero_iff' hre_aem).mp hlint0
      have hg_zero_on : ∀ᵐ z ∂μS, z ∈ B → (g : Metric.sphere (0 : ℂ) 1 → ℂ) z = 0 := by
        filter_upwards [(ae_restrict_iff' hB_meas).mp hre_zero, hg_real]
          with z hz ⟨hre_nn, him0⟩ hzB
        exact Complex.ext ((ENNReal.ofReal_eq_zero.mp (hz hzB)).antisymm hre_nn) him0
      let oneLp : Lp ℂ 2 μS := Lp.const 2 μS (1 : ℂ)
      let d : Lp ℂ 2 μS := g - oneLp
      have hnorm_int : ‖d‖ ^ 2 = ∫ z, ‖(d : Metric.sphere (0 : ℂ) 1 → ℂ) z‖ ^ 2 ∂μS := by
        apply Complex.ofReal_injective; rw [← integral_complex_ofReal]
        calc ((‖d‖ ^ 2 : ℝ) : ℂ) = ⟪d, d⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
          _ = ∫ z, ⟪(d : Metric.sphere (0 : ℂ) 1 → ℂ) z,
                (d : Metric.sphere (0 : ℂ) 1 → ℂ) z⟫_ℂ ∂μS := L2.inner_def d d
          _ = ∫ z, ((‖(d : Metric.sphere (0 : ℂ) 1 → ℂ) z‖ ^ 2 : ℝ) : ℂ) ∂μS := by
              congr 1; ext z; simp [inner_self_eq_norm_sq_to_K]
      rw [← hnorm (hprob J)]; change μS.real B ≤ ‖d‖ ^ 2; rw [hnorm_int]
      have hsub_on : ∀ᵐ z ∂μS.restrict B,
          (1 : ℝ) = ‖(d : Metric.sphere (0 : ℂ) 1 → ℂ) z‖ ^ 2 := by
        filter_upwards [(ae_restrict_iff' hB_meas).mpr hg_zero_on,
          ae_restrict_of_ae (Lp.coeFn_sub g oneLp),
          ae_restrict_of_ae (Lp.coeFn_const 2 μS (1 : ℂ))] with z hz hsub h1
        change (1 : ℝ) = ‖(g - oneLp : Lp ℂ 2 μS) z‖ ^ 2
        rw [hsub, Pi.sub_apply, hz, h1, Function.const_apply,
          zero_sub, norm_neg, norm_one, one_pow]
      calc μS.real B
          = ∫ _ in B, (1 : ℝ) ∂μS := by simp [Measure.real]
        _ = ∫ z in B, ‖(d : Metric.sphere (0 : ℂ) 1 → ℂ) z‖ ^ 2 ∂μS := integral_congr_ae hsub_on
        _ ≤ ∫ z, ‖(d : Metric.sphere (0 : ℂ) 1 → ℂ) z‖ ^ 2 ∂μS :=
            setIntegral_le_integral (Lp.memLp d).norm.integrable_sq
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hreal0 : μS.real B = 0 :=
      le_antisymm
        (le_of_tendsto_of_tendsto tendsto_const_nhds htend hle_ev) measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)

end FourierEquivalence

/-! ### 2. Moments, Non-Vacuity, and Sharpness Witnesses -/

section Witnesses

/-- Fourier moments of `TauCeti.Probability.uniformSphereMeasure ℂ`:
`∫ z^k d(uniformSphereMeasure ℂ) = 1` for `k = 0` and `0` otherwise. -/
theorem integral_zpow_uniformSphereMeasure (k : ℤ) :
    ∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂(TauCeti.Probability.uniformSphereMeasure ℂ) =
      if k = 0 then 1 else 0 := by
  rw [(measurePreserving_homeomorphCircleSphere.integral_comp
    homeomorphCircleSphere.toMeasurableEquiv.measurableEmbedding
    (fun z : Metric.sphere (0 : ℂ) 1 ↦ (z : ℂ) ^ k)).symm]
  have hcongr :
      (fun x : AddCircle (2 * π) ↦ (homeomorphCircleSphere x : ℂ) ^ k) =
        fun x : AddCircle (2 * π) ↦ fourier (T := 2 * π) (-(-k)) x • (1 : ℂ) := by
    ext x; rw [neg_neg, smul_eq_mul, mul_one]; exact homeomorphCircle'_zpow_eq_fourier k x
  rw [hcongr]
  have hfc :
      ∫ x : AddCircle (2 * π), fourier (T := 2 * π) (-(-k)) x • (1 : ℂ)
        ∂(AddCircle.haarAddCircle (T := 2 * π)) =
      fourierCoeff (fun _ : AddCircle (2 * π) ↦ (1 : ℂ)) (-k) := rfl
  rw [hfc, fourierCoeff_const]
  by_cases hk : k = 0 <;> simp [hk]

/-- Non-vacuity witness: `TauCeti.Probability.uniformSphereMeasure ℂ` is mutually absolutely
continuous with itself, verified via `equiv_uniformSphereMeasure_of_tendsto_fourier_sq`. -/
theorem equiv_uniformSphereMeasure_self :
    TauCeti.Probability.uniformSphereMeasure ℂ ≪ TauCeti.Probability.uniformSphereMeasure ℂ ∧
      TauCeti.Probability.uniformSphereMeasure ℂ ≪
        TauCeti.Probability.uniformSphereMeasure ℂ := by
  set μS := TauCeti.Probability.uniformSphereMeasure ℂ
  have hprob : μS Set.univ = 1 := by
    dsimp only [μS]
    rw [← map_homeomorphCircleSphere_haar,
      Measure.map_apply homeomorphCircleSphere.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hsum : Summable fun k : ℤ ↦ ‖∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂μS‖ ^ 2 := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [integral_zpow_uniformSphereMeasure,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hk), norm_zero, zero_pow two_ne_zero]
  have htend : Filter.Tendsto
      (fun _ : ℕ ↦ ∑' k : {k : ℤ // k ≠ 0},
        ‖∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k.1 ∂μS‖ ^ 2)
      Filter.atTop (𝓝 0) := by
    have hzero : ∀ k : {k : ℤ // k ≠ 0},
        ‖∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k.1 ∂μS‖ ^ 2 = 0 := fun k ↦ by
      rw [integral_zpow_uniformSphereMeasure,
        ite_eq_right_iff.mpr fun h ↦ absurd h k.2, norm_zero, zero_pow two_ne_zero]
    simp_rw [hzero, tsum_zero]
    exact tendsto_const_nhds
  exact equiv_uniformSphereMeasure_of_tendsto_fourier_sq (ν := fun _ ↦ μS)
    (fun _ ↦ ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩)
    (fun _ ↦ hprob) (Eventually.of_forall fun _ ↦ hsum) htend

/-- Sharpness witness: the Dirac point mass at `z₀ : Metric.sphere (0 : ℂ) 1` has Fourier
moments of modulus `1` at every frequency `k : ℤ`, hence does not satisfy the `ℓ²`-summability
hypothesis of `exists_density_uniformSphereMeasure_of_summable_fourier_sq`. -/
theorem not_summable_fourier_sq_dirac (z₀ : Metric.sphere (0 : ℂ) 1) :
    ¬ Summable fun k : ℤ ↦
      ‖∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂(Measure.dirac z₀)‖ ^ 2 := by
  intro hsum
  have hconst : (fun k : ℤ ↦
      ‖∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂(Measure.dirac z₀)‖ ^ 2) =
      fun _ ↦ (1 : ℝ) := by
    ext k
    rw [integral_dirac' _ z₀ (continuous_subtype_val.zpow₀ k fun z ↦
      Or.inl (sphere_coe_ne_zero z)).stronglyMeasurable, norm_zpow, sphere_coe_norm z₀,
      one_zpow, one_pow]
  rw [hconst] at hsum
  have htend := hsum.tendsto_cofinite_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

end Witnesses

end MeasureTheory

end
