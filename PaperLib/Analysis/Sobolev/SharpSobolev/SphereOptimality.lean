/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.Sphere

import TauCeti.Analysis.PDE.Yamabe.Bubble.Cutoff
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Antipodal Two-Bubble Optimality for the Spherical Sharp Sobolev Inequality

For an `(n + 1)`-dimensional real inner product space `E` with `n > 2`, let
`S = Metric.sphere (0 : E) 1` carry the unit round metric (`TauCeti.sphereRoundMetric`) and
normalized probability measure `TauCeti.sphereProbMeasure n E`.

A single concentrating Yamabe bubble on `Sⁿ` saturates the classical sharp Sobolev inequality
`((∫ |u| ^ pₙ dμ) ^ (1 / pₙ)) ^ 2 ≤ ∫ u² dμ + (4 / (n (n - 2))) ∫ ‖∇u‖² dμ`.
When `u` is restricted to antipodally even functions (`∀ x, u (-x) = u x`), placing two
disjointly supported concentrating bubbles at antipodal poles `±v` doubles `∫ |u| ^ pₙ`, `∫ u²`,
and `∫ ‖∇u‖²` while multiplying `((∫ |u| ^ pₙ dμ) ^ (1 / pₙ)) ^ 2` by
`2 ^ (2 / pₙ) = 2 * 2 ^ (-2 / n)`. Hence the asymptotic gradient-term constant for antipodally
even functions cannot be improved below `2 ^ (-2 / n)`: for every `c < 2 ^ (-2 / n)`, there exists
a smooth nonnegative antipodally even function `u` with positive `L^{pₙ}` norm strictly violating
the `c`-scaled inequality.

## Main declarations

* `TauCeti.Yamabe.exists_even_smooth_strict_sharpSobolev_sphere_prob`: for every `n > 2`, every
  pole `v ∈ Sⁿ`, and every `c < 2 ^ (-2 / n)`, existence of a smooth nonnegative antipodally even
  function with `0 < ∫ |u| ^ pₙ dμ` and
  `∫ u² dμ + (4 c / (n (n - 2))) ∫ ‖∇u‖² dμ < ((∫ |u| ^ pₙ dμ) ^ (1 / pₙ)) ^ 2`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti.Yamabe

section GeometryHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- Points in the equatorial stereographic image of `ball 0 1` lie in the strict open hemisphere
`⟪x, v⟫ < 0`. -/
private theorem inner_equatorialStereoInv_neg_of_norm_lt_one (v : sphere (0 : E) 1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1) :
    ⟪(equatorialStereoInv v y : E), (v : E)⟫_ℝ < 0 := by
  have hv1 : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)).repr
  set w : E := ((U.symm ((2 : ℝ) • y) : (ℝ ∙ (v : E))ᗮ) : E)
  have hcoe : (equatorialStereoInv v y : E) = stereoInvFunAux (v : E) w := by
    have hfun := congr_fun (coe_comp_stereographic'_symm (n := n) v) ((2 : ℝ) • y)
    simpa only [equatorialStereoInv_apply, Function.comp_apply, w, U] using hfun
  have hw_orth : ⟪w, (v : E)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (U.symm ((2 : ℝ) • y)).2
  have hw_norm : ‖w‖ = 2 * ‖y‖ := by
    dsimp only [w]
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map, norm_smul,
      Real.norm_of_nonneg zero_le_two]
  rw [hcoe, stereoInvFunAux]
  simp only [real_inner_smul_left, inner_add_left, hw_orth, mul_zero,
    zero_add, real_inner_self_eq_norm_sq, hv1, one_pow, mul_one]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (by positivity))
    (by rw [hw_norm]; nlinarith [norm_nonneg y])

/-- The antipodal map `x ↦ -x` on `sphere (0 : E) 1` as a `RiemannianIsometry`. -/
private def antipodalIsometry :
    RiemannianIsometry (𝓡 n) (𝓡 n) (sphere (0 : E) 1) (sphere (0 : E) 1) :=
  (LinearIsometryEquiv.neg ℝ (E := E)).unitSphereRiemannianIsometry (n := n) (k := n)

private theorem antipodalIsometry_apply (x : sphere (0 : E) 1) :
    antipodalIsometry (n := n) x = -x := by
  apply Subtype.ext
  change ((LinearIsometryEquiv.neg ℝ (E := E)).unitSphereRiemannianIsometry x : E) = -(x : E)
  rw [LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply]; rfl

end GeometryHelpers

section AntipodalTwoBubble

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- If `f` is smooth on `Sⁿ` and vanishes on the closed hemisphere `{x | 0 ≤ ⟪x, v⟫}`, then
`u(x) = f(x) + f(-x)` is smooth, antipodally even, and its `L^p`, `L^2`, and Dirichlet integrals
are exact doubles of those of `f`. -/
private theorem antipodal_sum_integrals (v : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f)
    (hf_nn : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x : sphere (0 : E) 1, 0 ≤ ⟪(x : E), (v : E)⟫_ℝ → f x = 0) :
    let u : sphere (0 : E) 1 → ℝ := fun x ↦ f x + f (-x)
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u ∧
    (∀ x, u (-x) = u x) ∧
    (∀ x, 0 ≤ u x) ∧
    (∀ p : ℝ, 0 < p →
      ∫ x, |u x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
        2 * ∫ x, |f x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ∧
    (∫ x, u x ^ 2 ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      2 * ∫ x, f x ^ 2 ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ∧
    (∫ x, ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      2 * ∫ x, ‖Manifold.mgradient (𝓡 n) f x‖ ^ 2
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  let τ := antipodalIsometry (n := n) (E := E)
  have hτ_eq : ∀ x, τ x = -x := antipodalIsometry_apply
  have hτ_sm : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun x : sphere (0 : E) 1 ↦ -x) := by
    have : (fun x : sphere (0 : E) 1 ↦ -x) = τ := funext fun x ↦ (hτ_eq x).symm
    rw [this]; exact τ.toDiffeomorph.contMDiff
  have hf_neg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun x : sphere (0 : E) 1 ↦ f (-x)) :=
    hf.comp hτ_sm
  set μ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have hmp_int (g : sphere (0 : E) 1 → ℝ) : ∫ x, g (-x) ∂μ = ∫ x, g x ∂μ := by
    have hmp : MeasurePreserving τ μ μ := τ.measurePreserving_riemannianVolume
    have hme : MeasurableEmbedding (τ : sphere (0 : E) 1 → sphere (0 : E) 1) :=
      τ.toDiffeomorph.toHomeomorph.measurableEmbedding
    have h1 := hmp.integral_comp hme g
    simpa only [hτ_eq] using h1
  have hdisj (x : sphere (0 : E) 1) : f x = 0 ∨ f (-x) = 0 := by
    rcases le_or_gt 0 ⟪(x : E), (v : E)⟫_ℝ with h | h
    · exact Or.inl (hf_supp x h)
    · refine Or.inr (hf_supp (-x) ?_)
      change 0 ≤ ⟪-(x : E), (v : E)⟫_ℝ; rw [inner_neg_left]; linarith
  have hgrad_neg (x : sphere (0 : E) 1) :
      ‖Manifold.mgradient (𝓡 n) (fun y ↦ f (-y)) x‖ =
        ‖Manifold.mgradient (𝓡 n) f (-x)‖ := by
    have hcomp : (fun y : sphere (0 : E) 1 ↦ f (-y)) = f ∘ ⇑τ :=
      funext fun y ↦ by dsimp only [Function.comp_apply]; rw [hτ_eq y]
    rw [hcomp]
    have h1 := τ.isLocalRiemannianIsometry.mfderiv_mgradient_comp
      ((hf.of_le (by simp)).mdifferentiable one_ne_zero (τ x))
    have hnorm := congrArg norm h1
    have hiso : ‖mfderiv (𝓡 n) (𝓡 n) τ x (Manifold.mgradient (𝓡 n) (f ∘ τ) x)‖ =
        ‖Manifold.mgradient (𝓡 n) (f ∘ τ) x‖ := by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, τ.inner_mfderiv]
    rw [hiso, hτ_eq] at hnorm
    exact hnorm
  have hgrad_zero_of_pos (x : sphere (0 : E) 1) (hx : 0 < ⟪(x : E), (v : E)⟫_ℝ) :
      Manifold.mgradient (𝓡 n) f x = 0 := by
    have hopen : IsOpen ((fun z : sphere (0 : E) 1 ↦ ⟪(z : E), (v : E)⟫_ℝ) ⁻¹' Ioi 0) :=
      isOpen_Ioi.preimage (continuous_subtype_val.inner continuous_const)
    have hloc : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with z hz
      exact hf_supp z (le_of_lt hz)
    rw [Manifold.mgradient_eq_zero_iff, hloc.mvfderiv_eq, mvfderiv_const]
  have hgrad_orth (x : sphere (0 : E) 1) :
      ⟪Manifold.mgradient (𝓡 n) f x,
        Manifold.mgradient (𝓡 n) (fun y ↦ f (-y)) x⟫_ℝ = 0 := by
    rcases lt_trichotomy 0 ⟪(x : E), (v : E)⟫_ℝ with hpos | heq | hneg
    · rw [hgrad_zero_of_pos x hpos, inner_zero_left]
    · have hfx0 : f x = 0 := hf_supp x heq.le
      have hgf0 : Manifold.mgradient (𝓡 n) f x = 0 := by
        have hvx : x ≠ -x := fun h ↦ by
          have h1 : (x : E) = -(x : E) := congrArg Subtype.val h
          have h2 : (x : E) = 0 := by
            have h2x : (2 : ℝ) • (x : E) = 0 := by
              rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h1
            exact (smul_eq_zero.mp h2x).resolve_left two_ne_zero
          have hnorm := norm_eq_of_mem_sphere x
          rw [h2, norm_zero] at hnorm; norm_num at hnorm
        have h0 : equatorialStereoInv (n := n) (-x) 0 = x := by
          rw [equatorialStereoInv_apply, smul_zero, ← stereographic'_apply_neg (-x),
            (stereographic' n (-x)).left_inv (by simp [stereographic'_source, hvx]), neg_neg]
        have hloc_min : IsLocalMin (f ∘ equatorialStereoInv (n := n) (-x)) 0 :=
          Filter.Eventually.of_forall fun y ↦ by
            simp only [Function.comp_apply, h0, hfx0]; exact hf_nn _
        have hsq := norm_mgradient_equatorialStereoInv_sq (n := n) (-x) (y := 0)
          (by rw [h0]; exact (hf.of_le (by simp)).mdifferentiable one_ne_zero x)
        rw [h0, hloc_min.fderiv_eq_zero] at hsq
        simp only [norm_zero, zero_pow two_ne_zero, mul_zero] at hsq
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [hgf0, inner_zero_left]
    · have hpos' : 0 < ⟪((-x : sphere (0 : E) 1) : E), (v : E)⟫_ℝ := by
        change 0 < ⟪-(x : E), (v : E)⟫_ℝ; rw [inner_neg_left]; linarith
      have hg0 : Manifold.mgradient (𝓡 n) (fun y ↦ f (-y)) x = 0 := by
        rw [← norm_eq_zero, hgrad_neg x, hgrad_zero_of_pos (-x) hpos', norm_zero]
      rw [hg0, inner_zero_right]
  refine ⟨hf.add hf_neg, fun x ↦ by simp [add_comm],
    fun x ↦ add_nonneg (hf_nn x) (hf_nn (-x)), ?_, ?_, ?_⟩
  · intro p hp
    have hpt (x : sphere (0 : E) 1) : |f x + f (-x)| ^ p = |f x| ^ p + |f (-x)| ^ p := by
      rcases hdisj x with h | h <;> simp [h, Real.zero_rpow hp.ne']
    have hint : Integrable (fun x ↦ |f x| ^ p) μ :=
      (hf.continuous.abs.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_compactSpace
    have hint_neg : Integrable (fun x ↦ |f (-x)| ^ p) μ :=
      (hf_neg.continuous.abs.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_compactSpace
    simp_rw [hpt]
    rw [integral_add hint hint_neg, hmp_int (fun x ↦ |f x| ^ p), two_mul]
  · have hpt (x : sphere (0 : E) 1) : (f x + f (-x)) ^ 2 = f x ^ 2 + f (-x) ^ 2 := by
      rcases hdisj x with h | h <;> simp [h]
    have hint : Integrable (fun x ↦ f x ^ 2) μ :=
      (hf.continuous.pow 2).integrable_of_compactSpace
    have hint_neg : Integrable (fun x ↦ f (-x) ^ 2) μ :=
      (hf_neg.continuous.pow 2).integrable_of_compactSpace
    simp_rw [hpt]
    rw [integral_add hint hint_neg, hmp_int (fun x ↦ f x ^ 2), two_mul]
  · have hpt (x : sphere (0 : E) 1) :
        ‖Manifold.mgradient (𝓡 n) (fun y ↦ f y + f (-y)) x‖ ^ 2 =
          ‖Manifold.mgradient (𝓡 n) f x‖ ^ 2 +
            ‖Manifold.mgradient (𝓡 n) f (-x)‖ ^ 2 := by
      let g1 : sphere (0 : E) 1 → ℝ := fun y ↦ f (-y)
      have hadd := Manifold.mgradient_add (f := f) (g := g1)
        ((hf.of_le (by simp)).mdifferentiable one_ne_zero)
        ((hf_neg.of_le (by simp)).mdifferentiable one_ne_zero)
      have hadd_x := congr_fun hadd x
      have horth1 :
          ⟪Manifold.mgradient (𝓡 n) f x, Manifold.mgradient (𝓡 n) g1 x⟫_ℝ = 0 :=
        hgrad_orth x
      have horth2 :
          ⟪Manifold.mgradient (𝓡 n) g1 x, Manifold.mgradient (𝓡 n) f x⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact horth1
      change ‖Manifold.mgradient (𝓡 n) (f + g1) x‖ ^ 2 = _
      rw [hadd_x, Pi.add_apply, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_add_right, horth1, horth2, add_zero, zero_add, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hgrad_neg x]
    have hint : Integrable (fun x ↦ ‖Manifold.mgradient (𝓡 n) f x‖ ^ 2) μ :=
      (Manifold.continuous_norm_sq_mgradient (hf.of_le (by simp))).integrable_of_compactSpace
    have hint_neg : Integrable (fun x ↦ ‖Manifold.mgradient (𝓡 n) f (-x)‖ ^ 2) μ :=
      ((Manifold.continuous_norm_sq_mgradient (hf.of_le (by simp))).comp
        hτ_sm.continuous).integrable_of_compactSpace
    simp_rw [hpt]
    rw [integral_add hint hint_neg,
      hmp_int (fun x ↦ ‖Manifold.mgradient (𝓡 n) f x‖ ^ 2), two_mul]

/-- The spherical `L²` integral of the stereographic pullback
`stereoPullbackDivBubble v (χ · U_t)` tends to `0` as the bubble scale `t → 0⁺`. -/
private theorem tendsto_integral_sq_stereoPullbackDivBubble_cutoff_bubble (hn : 2 < n)
    (v : sphere (0 : E) 1) (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    Tendsto (fun t : ℝ ↦
        ∫ x, stereoPullbackDivBubble v (fun y ↦ χ y * bubble t 0 y) x ^ 2
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))
      (𝓝[>] 0) (𝓝 0) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have heq (t : ℝ) :
      ∫ x, stereoPullbackDivBubble v (fun y ↦ χ y * bubble t 0 y) x ^ 2
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
        ∫ y : EuclideanSpace ℝ (Fin n),
          (2 / (1 + ‖y‖ ^ 2)) ^ 2 * χ y ^ 2 * bubble t 0 y ^ 2 := by
    rw [integral_comp_equatorialStereoInv (by omega) v]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [stereoPullbackDivBubble_equatorialStereoInv]
    have hU1_sq : bubble (E := EuclideanSpace ℝ (Fin n)) 1 0 y ^ 2 =
        (2 / (1 + ‖y‖ ^ 2)) ^ (n - 2) := by
      have h := bubble_sq (E := EuclideanSpace ℝ (Fin n))
        (by rw [finrank_euclideanSpace_fin]; omega) zero_le_one (0 : EuclideanSpace ℝ (Fin n)) y
      simpa [finrank_euclideanSpace_fin] using h
    have hlam_pos : 0 < 2 / (1 + ‖y‖ ^ 2) := by positivity
    have hpow_split : (2 / (1 + ‖y‖ ^ 2)) ^ n =
        (2 / (1 + ‖y‖ ^ 2)) ^ 2 * (2 / (1 + ‖y‖ ^ 2)) ^ (n - 2) := by
      rw [← pow_add, show 2 + (n - 2) = n by omega]
    rw [hpow_split, div_pow (χ y * bubble t 0 y), mul_pow, hU1_sq]
    have hne : (2 / (1 + ‖y‖ ^ 2)) ^ (n - 2) ≠ 0 := pow_ne_zero _ hlam_pos.ne'
    field_simp
  simp_rw [heq]
  set R := χ.rOut
  have hdom_on : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      (4 : ℝ) * ‖y‖ ^ (-((n : ℝ) - 2))) (ball (0 : EuclideanSpace ℝ (Fin n)) R) volume :=
    (integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin n)) (mu := volume)
      (s := -((n : ℝ) - 2)) (by rw [finrank_euclideanSpace_fin]; linarith) (R := R)).const_mul 4
  have hdom_int : Integrable ((ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
      (fun y ↦ (4 : ℝ) * ‖y‖ ^ (-((n : ℝ) - 2)))) volume :=
    hdom_on.integrable_indicator measurableSet_ball
  have hae_ne0 : ∀ᵐ y : EuclideanSpace ℝ (Fin n), y ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (F := fun t (y : EuclideanSpace ℝ (Fin n)) ↦
      (2 / (1 + ‖y‖ ^ 2)) ^ 2 * χ y ^ 2 * bubble t 0 y ^ 2)
    (f := fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
    (bound := (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
      (fun y ↦ (4 : ℝ) * ‖y‖ ^ (-((n : ℝ) - 2))))
    (l := 𝓝[>] (0 : ℝ))
    (.of_forall fun t ↦
      ((((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        fun y ↦ (by positivity : 0 < 1 + ‖y‖ ^ 2).ne').pow 2).mul (χ.continuous.pow 2)).mul
        ((contDiff_bubble (m := 0) t 0).continuous.pow 2)).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      filter_upwards [hae_ne0] with y hy0
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
      · rw [indicator_of_mem hy]
        have hfac1 : (2 / (1 + ‖y‖ ^ 2)) ^ 2 ≤ 4 := by
          have h1 : 2 / (1 + ‖y‖ ^ 2) ≤ 2 :=
            div_le_self zero_le_two (by linarith [sq_nonneg ‖y‖])
          nlinarith [div_nonneg zero_le_two (by positivity : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2)]
        have hfac2 : χ y ^ 2 ≤ 1 := by
          have := χ.nonneg (x := y); have := χ.le_one (x := y); nlinarith
        have hfac3 : bubble t 0 y ^ 2 ≤ ‖y‖ ^ (-((n : ℝ) - 2)) := by
          rw [bubble_sq (by rw [finrank_euclideanSpace_fin]; omega) ht0.le,
            finrank_euclideanSpace_fin, sub_zero, Real.rpow_neg hyn.le,
            show ((n : ℝ) - 2) = ((n - 2 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; norm_num,
            Real.rpow_natCast, ← inv_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ (n - 2)
          rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hyn]
          nlinarith [sq_nonneg (t - ‖y‖)]
        calc (2 / (1 + ‖y‖ ^ 2)) ^ 2 * χ y ^ 2 * bubble t 0 y ^ 2
            ≤ 4 * 1 * ‖y‖ ^ (-((n : ℝ) - 2)) := by gcongr
          _ = 4 * ‖y‖ ^ (-((n : ℝ) - 2)) := by ring
      · rw [indicator_of_notMem hy,
          χ.zero_of_le_dist (by simpa [mem_ball, not_lt] using hy), zero_pow two_ne_zero, mul_zero,
          zero_mul])
    hdom_int
    (by
      filter_upwards [hae_ne0] with y hy0
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hbt : Tendsto (fun t : ℝ ↦ bubble t 0 y ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hcongr : (fun t : ℝ ↦ bubble t 0 y ^ 2) =ᶠ[𝓝[>] 0]
            fun t ↦ (2 * t / (t ^ 2 + ‖y‖ ^ 2)) ^ (n - 2) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [bubble_sq (by rw [finrank_euclideanSpace_fin]; omega) (mem_Ioi.mp ht).le,
            finrank_euclideanSpace_fin, sub_zero]
        refine Tendsto.congr' hcongr.symm ?_
        have hc : ContinuousAt (fun t : ℝ ↦ (2 * t / (t ^ 2 + ‖y‖ ^ 2)) ^ (n - 2)) 0 :=
          ((continuousAt_const.mul continuousAt_id).div
            ((continuousAt_id.pow 2).add continuousAt_const)
            (by positivity : (0 : ℝ) ^ 2 + ‖y‖ ^ 2 ≠ 0)).pow (n - 2)
        simpa [zero_pow (by omega : n - 2 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using hbt.const_mul ((2 / (1 + ‖y‖ ^ 2)) ^ 2 * χ y ^ 2))
  simpa only [integral_zero] using hlim

/-- Asymptotic limits of the critical `L^{pₙ}`, `L²`, and gradient energies for the stereographic
cutoff bubble `f_t = stereoPullbackDivBubble v (χ · U_{t,0})` as `t → 0⁺`. -/
private theorem tendsto_cutoff_bubble_sphere_energies (hn : 2 < n) (v : sphere (0 : E) 1)
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    let f : ℝ → sphere (0 : E) 1 → ℝ :=
      fun t ↦ stereoPullbackDivBubble v (fun y ↦ χ y * bubble t 0 y)
    let μ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
    Tendsto (fun t : ℝ ↦ ∫ x, |f t x| ^ criticalExponent n ∂μ)
        (𝓝[>] 0) (𝓝 (roundSphereVolume n)) ∧
    Tendsto (fun t : ℝ ↦ ∫ x, f t x ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ ∫ x, ‖Manifold.mgradient (𝓡 n) (f t) x‖ ^ 2 ∂μ)
        (𝓝[>] 0) (𝓝 (((n : ℝ) * (n - 2) / 4) * roundSphereVolume n)) := by
  set p := criticalExponent n
  set V := roundSphereVolume n
  set μ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  let f : ℝ → sphere (0 : E) 1 → ℝ :=
    fun t ↦ stereoPullbackDivBubble v (fun y ↦ χ y * bubble t 0 y)
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < conformalCoefficient n := conformalCoefficient_pos hn
  have hχ_c1 : ContDiff ℝ 1 (χ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (χ.contDiff : ContDiff ℝ ∞ χ).of_le (by simp)
  have hχ_le : ∀ y : EuclideanSpace ℝ (Fin n), |χ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
  have hχ_one : (χ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 0] fun _ ↦ 1 :=
    χ.eventuallyEq_one_of_mem_ball (mem_ball_self χ.rIn_pos)
  have hf_sm {t : ℝ} (_ : 0 < t) : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f t) :=
    contMDiff_stereoPullbackDivBubble v ((χ.contDiff : ContDiff ℝ ∞ χ).mul
      (contDiff_bubble t 0)) χ.hasCompactSupport.mul_right
  have hIp_eq {t : ℝ} (ht : 0 < t) :
      ∫ x, |f t x| ^ p ∂μ = ∫ y : EuclideanSpace ℝ (Fin n), |χ y * bubble t 0 y| ^ p := by
    rw [integral_comp_equatorialStereoInv (by omega) v]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [f]; rw [stereoPullbackDivBubble_equatorialStereoInv]
    have hU1_pos := bubble_pos (E := EuclideanSpace ℝ (Fin n)) one_pos 0 y
    have hU1_p :
        bubble (E := EuclideanSpace ℝ (Fin n)) 1 0 y ^ p = (2 / (1 + ‖y‖ ^ 2)) ^ n := by
      simpa [finrank_euclideanSpace_fin, p] using
        bubble_rpow_criticalExponent (E := EuclideanSpace ℝ (Fin n))
          (by rw [finrank_euclideanSpace_fin]; omega) one_pos (0 : EuclideanSpace ℝ (Fin n)) y
    rw [abs_div, abs_of_pos hU1_pos, Real.div_rpow (abs_nonneg _) hU1_pos.le, hU1_p,
      mul_div_cancel₀ _ (by positivity)]
  have hE_eq {t : ℝ} (ht : 0 < t) :
      ∫ x, ‖Manifold.mgradient (𝓡 n) (f t) x‖ ^ 2 ∂μ +
        ((n : ℝ) * (n - 2) / 4) * ∫ x, f t x ^ 2 ∂μ =
        ∫ y : EuclideanSpace ℝ (Fin n),
          ‖fderiv ℝ (fun z ↦ χ z * bubble t 0 z) y‖ ^ 2 := by
    have hconf := integral_norm_fderiv_bubble_mul_sq_eq hn v ((hf_sm ht).of_le (by simp))
    have hcomp : (fun z : EuclideanSpace ℝ (Fin n) ↦
        bubble 1 0 z * f t (equatorialStereoInv v z)) = fun z ↦ χ z * bubble t 0 z :=
      funext fun z ↦ by
        simp only [f, stereoPullbackDivBubble_equatorialStereoInv]
        exact mul_div_cancel₀ _ (bubble_pos one_pos 0 z).ne'
    rw [hcomp] at hconf
    have hint1 : Integrable (fun x ↦ ‖Manifold.mgradient (𝓡 n) (f t) x‖ ^ 2) μ :=
      (Manifold.continuous_norm_sq_mgradient
        ((hf_sm ht).of_le (by simp))).integrable_of_compactSpace
    have hint2 : Integrable (fun x ↦ ((n : ℝ) * (n - 2) / 4) * f t x ^ 2) μ :=
      (continuous_const.mul ((hf_sm ht).continuous.pow 2)).integrable_of_compactSpace
    rw [integral_add hint1 hint2, integral_const_mul] at hconf
    exact hconf.symm
  have hIp_lim : Tendsto (fun t : ℝ ↦ ∫ x, |f t x| ^ p ∂μ) (𝓝[>] 0) (𝓝 V) := by
    have h1 := tendsto_integral_cutoff_bubble_rpow_criticalExponent
      (E := EuclideanSpace ℝ (Fin n)) (by rw [finrank_euclideanSpace_fin]; exact hn)
      χ.continuous.measurable hχ_le 0 hχ_one
    rw [finrank_euclideanSpace_fin] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hIp_eq (mem_Ioi.mp ht)).symm
  have hI2_lim : Tendsto (fun t : ℝ ↦ ∫ x, f t x ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_sq_stereoPullbackDivBubble_cutoff_bubble hn v χ
  have hE_lim : Tendsto (fun t : ℝ ↦
      ∫ x, ‖Manifold.mgradient (𝓡 n) (f t) x‖ ^ 2 ∂μ +
        ((n : ℝ) * (n - 2) / 4) * ∫ x, f t x ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 (((n : ℝ) * (n - 2) / 4) * V)) := by
    have h1 := tendsto_conformalCoefficient_mul_integral_norm_fderiv_cutoff_bubble_sq
      (E := EuclideanSpace ℝ (Fin n)) (by rw [finrank_euclideanSpace_fin]; exact hn)
      hχ_c1 χ.hasCompactSupport hχ_le 0 hχ_one
    rw [finrank_euclideanSpace_fin] at h1
    have h2 : Tendsto (fun t : ℝ ↦
        ∫ y : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fun z ↦ χ z * bubble t 0 z) y‖ ^ 2)
        (𝓝[>] 0) (𝓝 (((n : ℝ) * (n - 2) / 4) * V)) := by
      have hdiv := h1.const_mul (conformalCoefficient n)⁻¹
      have hval : (conformalCoefficient n)⁻¹ * ((n : ℝ) * (n - 1) * V) =
          ((n : ℝ) * (n - 2) / 4) * V := by
        rw [conformalCoefficient_def]
        have h1' : (n : ℝ) - 1 ≠ 0 := by linarith
        have h2' : (n : ℝ) - 2 ≠ 0 := by linarith
        field_simp
      rw [hval] at hdiv
      refine hdiv.congr fun t ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hE_eq (mem_Ioi.mp ht)).symm
  have hIg_lim :
      Tendsto (fun t : ℝ ↦ ∫ x, ‖Manifold.mgradient (𝓡 n) (f t) x‖ ^ 2 ∂μ)
        (𝓝[>] 0) (𝓝 (((n : ℝ) * (n - 2) / 4) * V)) := by
    simpa only [mul_zero, sub_zero, add_sub_cancel_right] using
      hE_lim.sub (hI2_lim.const_mul ((n : ℝ) * (n - 2) / 4))
  exact ⟨hIp_lim, hI2_lim, hIg_lim⟩

/-- **Antipodal two-bubble optimality witness on the unit round sphere.**
For any dimension `n > 2`, any pole `v ∈ Sⁿ`, and any `c < 2 ^ (-2 / n)`, there exists a smooth,
nonnegative, antipodally even `u : C^∞⟮𝓡 n, Sⁿ; ℝ⟯` with `0 < ∫ |u| ^ pₙ dμ` strictly violating
the `c`-scaled sharp Sobolev inequality:
`∫ u² dμ + (4 c / (n (n - 2))) * ∫ ‖∇u‖² dμ < ((∫ |u| ^ pₙ dμ) ^ (1 / pₙ)) ^ 2`. -/
theorem exists_even_smooth_strict_sharpSobolev_sphere_prob (hn : 2 < n)
    (v : sphere (0 : E) 1) {c : ℝ} (hc : c < (2 : ℝ) ^ (-(2 : ℝ) / n)) :
    ∃ u : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯,
      (∀ x, u (-x) = u x) ∧
      (∀ x, 0 ≤ u x) ∧
      (0 < ∫ x, |u x| ^ criticalExponent n ∂sphereProbMeasure n E) ∧
      ∫ x, u x ^ 2 ∂sphereProbMeasure n E +
          (4 * c / ((n : ℝ) * ((n : ℝ) - 2))) *
            ∫ x, ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂sphereProbMeasure n E <
        ((∫ x, |u x| ^ criticalExponent n ∂sphereProbMeasure n E) ^
          (1 / criticalExponent n)) ^ 2 := by
  set p := criticalExponent n
  set V := roundSphereVolume n
  set μ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hV : 0 < V := roundSphereVolume_pos n
  have hp : 0 < p := criticalExponent_pos hn
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : ℝ → sphere (0 : E) 1 → ℝ :=
    fun t ↦ stereoPullbackDivBubble v (fun y ↦ χ y * bubble t 0 y)
  have hf_sm {t : ℝ} (_ : 0 < t) : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f t) :=
    contMDiff_stereoPullbackDivBubble v ((χ.contDiff : ContDiff ℝ ∞ χ).mul
      (contDiff_bubble t 0)) χ.hasCompactSupport.mul_right
  have hf_nn {t : ℝ} (ht : 0 < t) (x : sphere (0 : E) 1) : 0 ≤ f t x := by
    rcases eq_or_ne x v with rfl | hxv
    · simp only [f, stereoPullbackDivBubble_self, le_rfl]
    · rw [← equatorialStereoInv_half_smul_stereographic' (n := n) hxv]
      simp only [f, stereoPullbackDivBubble_equatorialStereoInv]
      exact div_nonneg (mul_nonneg χ.nonneg (bubble_pos ht 0 _).le) (bubble_pos one_pos 0 _).le
  have hf_supp {t : ℝ} (x : sphere (0 : E) 1) (hx : 0 ≤ ⟪(x : E), (v : E)⟫_ℝ) :
      f t x = 0 := by
    rcases eq_or_ne x v with rfl | hxv
    · simp only [f, stereoPullbackDivBubble_self]
    · set y := (2 : ℝ)⁻¹ • stereographic' n v x
      have hy_ge : 1 / 2 ≤ ‖y‖ := by
        by_contra hlt
        have hneg := inner_equatorialStereoInv_neg_of_norm_lt_one v
          ((not_le.mp hlt).trans (by norm_num))
        rw [equatorialStereoInv_half_smul_stereographic' (n := n) hxv] at hneg
        linarith
      rw [← equatorialStereoInv_half_smul_stereographic' (n := n) hxv]
      simp only [f, stereoPullbackDivBubble_equatorialStereoInv]
      rw [χ.zero_of_le_dist (by simpa [χ, dist_zero_right] using hy_ge), zero_mul, zero_div]
  obtain ⟨hIp_lim, hI2_lim, hIg_lim⟩ := tendsto_cutoff_bubble_sphere_energies hn v χ
  have hLHS_lim : Tendsto (fun t : ℝ ↦
      V⁻¹ * (2 * ∫ x, f t x ^ 2 ∂μ) +
        (4 * c / ((n : ℝ) * ((n : ℝ) - 2))) *
          (V⁻¹ * (2 * ∫ x, ‖Manifold.mgradient (𝓡 n) (f t) x‖ ^ 2 ∂μ)))
      (𝓝[>] 0) (𝓝 (2 * c)) := by
    have h1 :
        Tendsto (fun t : ℝ ↦ V⁻¹ * (2 * ∫ x, f t x ^ 2 ∂μ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hI2_lim.const_mul 2).const_mul V⁻¹
    have h2 : Tendsto (fun t : ℝ ↦ (4 * c / ((n : ℝ) * ((n : ℝ) - 2))) *
        (V⁻¹ * (2 * ∫ x, ‖Manifold.mgradient (𝓡 n) (f t) x‖ ^ 2 ∂μ)))
        (𝓝[>] 0) (𝓝 (2 * c)) := by
      have hlim := ((hIg_lim.const_mul 2).const_mul V⁻¹).const_mul
        (4 * c / ((n : ℝ) * ((n : ℝ) - 2)))
      have hval : (4 * c / ((n : ℝ) * ((n : ℝ) - 2))) *
          (V⁻¹ * (2 * (((n : ℝ) * (n - 2) / 4) * V))) = 2 * c := by
        have h1' : (n : ℝ) ≠ 0 := by linarith
        have h2' : (n : ℝ) - 2 ≠ 0 := by linarith
        field_simp [hV.ne']
      rwa [hval] at hlim
    simpa only [zero_add] using h1.add h2
  have hRHS_lim : Tendsto (fun t : ℝ ↦
      ((V⁻¹ * (2 * ∫ x, |f t x| ^ p ∂μ)) ^ (1 / p)) ^ 2)
      (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ (2 / p))) := by
    have h1 :
        Tendsto (fun t : ℝ ↦ V⁻¹ * (2 * ∫ x, |f t x| ^ p ∂μ)) (𝓝[>] 0) (𝓝 2) := by
      have h := (hIp_lim.const_mul 2).const_mul V⁻¹
      rwa [show V⁻¹ * (2 * V) = 2 by field_simp [hV.ne']] at h
    have h2 := (h1.rpow_const (p := 1 / p) (Or.inl two_ne_zero)).pow 2
    have hval : ((2 : ℝ) ^ (1 / p)) ^ 2 = (2 : ℝ) ^ (2 / p) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
        show (1 / p) * (2 : ℕ) = 2 / p by push_cast; ring]
    rwa [hval] at h2
  have hlt_lim : 2 * c < (2 : ℝ) ^ (2 / p) := by
    have hpow2 : (2 : ℝ) ^ (2 / p) = 2 * (2 : ℝ) ^ (-(2 : ℝ) / n) := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      rw [two_div_criticalExponent, ← Real.rpow_one_add' zero_le_two (by
        have : 1 + -(2 : ℝ) / n = ((n : ℝ) - 2) / n := by field_simp; ring
        rw [this]; exact (div_pos (by linarith) (by linarith)).ne')]
      congr 1; field_simp; ring
    rw [hpow2]; exact mul_lt_mul_of_pos_left hc two_pos
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ 0 < ∫ x, |f t x| ^ p ∂μ ∧
      V⁻¹ * (2 * ∫ x, f t x ^ 2 ∂μ) +
          (4 * c / ((n : ℝ) * ((n : ℝ) - 2))) *
            (V⁻¹ * (2 * ∫ x, ‖Manifold.mgradient (𝓡 n) (f t) x‖ ^ 2 ∂μ)) <
        ((V⁻¹ * (2 * ∫ x, |f t x| ^ p ∂μ)) ^ (1 / p)) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, hIp_lim.eventually_const_lt hV,
      hLHS_lim.eventually_lt hRHS_lim hlt_lim] with t ht hIp hstrict
    exact ⟨ht, hIp, hstrict⟩
  obtain ⟨t, ht, hIp_pos, hstrict⟩ := hev.exists
  obtain ⟨hu_sm, hu_even, hu_nn, hu_Lp, hu_L2, hu_grad⟩ :=
    antipodal_sum_integrals v (hf_sm ht) (hf_nn ht) hf_supp
  refine ⟨⟨fun x ↦ f t x + f t (-x), hu_sm⟩, hu_even, hu_nn, ?_, ?_⟩
  · change 0 < ∫ x, |f t x + f t (-x)| ^ p ∂sphereProbMeasure n E
    rw [integral_sphereProbMeasure_eq_div_roundSphereVolume n E (by omega), hu_Lp p hp]
    positivity
  · change ∫ x, (f t x + f t (-x)) ^ 2 ∂sphereProbMeasure n E +
        (4 * c / ((n : ℝ) * ((n : ℝ) - 2))) *
          ∫ x, ‖Manifold.mgradient (𝓡 n) (fun y ↦ f t y + f t (-y)) x‖ ^ 2
            ∂sphereProbMeasure n E <
      ((∫ x, |f t x + f t (-x)| ^ p ∂sphereProbMeasure n E) ^ (1 / p)) ^ 2
    rw [integral_sphereProbMeasure_eq_div_roundSphereVolume n E (by omega),
      integral_sphereProbMeasure_eq_div_roundSphereVolume n E (by omega),
      integral_sphereProbMeasure_eq_div_roundSphereVolume n E (by omega),
      hu_L2, hu_grad, hu_Lp p hp]
    exact hstrict

end AntipodalTwoBubble

end TauCeti.Yamabe
