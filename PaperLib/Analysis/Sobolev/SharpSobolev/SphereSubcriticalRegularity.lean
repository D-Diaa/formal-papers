/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.Sphere

import PaperLib.Analysis.Sobolev.SharpSobolev.SphereRegularity
import PaperLib.Analysis.Sobolev.SharpSobolev.SphereSubcriticalVariational
import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Smooth Positive Regularity for Subcritical Spherical Yamabe PDE (`2 ≤ m`)

Establishes `C^∞` elliptic regularity and strict positivity for nonzero nonnegative weak solutions
`u ∈ H¹(Sᵐ)` of `D(u, φ) + s ∫ u φ dV = λ₀ ∫ u^p φ dV` (`2 ≤ m`, `1 < p`, `(m - 2) * p < m + 2`,
`0 < λ₀`) on the unit round sphere `Sᵐ`.

## Main declarations

* `TauCeti.Yamabe.exists_smooth_pos_of_subcritical_weak_pde_sphere`
-/

public section

noncomputable section

open Bundle Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set
open TopologicalSpace TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal Topology

namespace TauCeti.Yamabe

section SubcriticalRegularity

private instance instIsManifoldOneSphere' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} [Fact (finrank ℝ E = m + 1)] :
    IsManifold (𝓡 m) 1 (sphere (0 : E) 1) := IsManifold.of_le (n := ω) (by simp)

private instance instIsManifoldTopSphere' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} [Fact (finrank ℝ E = m + 1)] :
    IsManifold (𝓡 m) ∞ (sphere (0 : E) 1) := IsManifold.of_le (n := ω) (by simp)

/-- Conformal stereographic chart weight unifying `m = 2` (`1`) and `m > 2` (`bubble 1 0`). -/
private def stereoChartWeight (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if m = 2 then 1 else bubble 1 0 y

private theorem stereoChartWeight_pos {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    0 < stereoChartWeight m y := by
  unfold stereoChartWeight; split_ifs; exacts [one_pos, bubble_pos one_pos 0 y]

private theorem contDiff_stereoChartWeight (m : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (stereoChartWeight m) := by
  unfold stereoChartWeight; split_ifs; exacts [contDiff_const, contDiff_bubble 1 0]

private theorem stereoChartWeight_sq_mul {m : ℕ} (hm : 2 ≤ m) (y : EuclideanSpace ℝ (Fin m)) :
    (stereoChartWeight m y) ^ 2 * (2 / (1 + ‖y‖ ^ 2)) ^ 2 = (2 / (1 + ‖y‖ ^ 2)) ^ m := by
  unfold stereoChartWeight; rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · rw [ite_eq_right (by omega)]
    have hsq := bubble_sq (E := EuclideanSpace ℝ (Fin m))
      (by rw [finrank_euclideanSpace_fin]; omega) zero_le_one (0 : EuclideanSpace ℝ (Fin m)) y
    rw [finrank_euclideanSpace_fin] at hsq; simp only [mul_one, one_pow, sub_zero] at hsq
    rw [hsq, ← pow_add, Nat.sub_add_cancel (by omega)]

/-- Pullback of a test function `ψ : ℝᵐ → ℝ` divided by `stereoChartWeight m`, extended by `0` at
the pole `v`. -/
private def stereoPullbackWeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (v : sphere (0 : E) 1)
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (x : sphere (0 : E) 1) : ℝ := by
  classical
  exact if x = v then 0 else ψ ((2 : ℝ)⁻¹ • stereographic' m v x) /
    stereoChartWeight m ((2 : ℝ)⁻¹ • stereographic' m v x)

private theorem stereoPullbackWeight_equatorialStereoInv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} [Fact (finrank ℝ E = m + 1)] (v : sphere (0 : E) 1)
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    stereoPullbackWeight v ψ (equatorialStereoInv v y) = ψ y / stereoChartWeight m y := by
  classical
  rw [stereoPullbackWeight, ite_eq_right (equatorialStereoInv_ne v y),
    half_smul_stereographic'_equatorialStereoInv]

private theorem stereoPullbackWeight_eq_divBubble {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm2 : m ≠ 2)
    (v : sphere (0 : E) 1) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) :
    stereoPullbackWeight v ψ = stereoPullbackDivBubble v ψ := by
  ext x; rcases eq_or_ne x v with rfl | hx
  · classical simp [stereoPullbackWeight, stereoPullbackDivBubble_self]
  · rw [← equatorialStereoInv_half_smul_stereographic' (n := m) hx,
      stereoPullbackWeight_equatorialStereoInv, stereoPullbackDivBubble_equatorialStereoInv,
      stereoChartWeight, ite_eq_right hm2]

private theorem contMDiff_stereoPullbackWeight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} [Fact (finrank ℝ E = m + 1)] (v : sphere (0 : E) 1)
    {k : WithTop ℕ∞} {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : ContDiff ℝ k ψ)
    (hψc : HasCompactSupport ψ) : ContMDiff (𝓡 m) 𝓘(ℝ) k (stereoPullbackWeight v ψ) := by
  classical
  by_cases hm2 : m = 2
  · subst hm2; intro x; rcases eq_or_ne x v with rfl | hx
    · have hK : IsCompact (equatorialStereoInv (n := 2) x '' tsupport ψ) :=
        hψc.image (contMDiff_equatorialStereoInv (m := 0) x).continuous
      have hv_not : x ∉ equatorialStereoInv (n := 2) x '' tsupport ψ :=
        fun ⟨y, _, hy⟩ ↦ equatorialStereoInv_ne x y hy
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hv_not] with z hz
      by_cases hzv : z = x
      · simp [stereoPullbackWeight, hzv]
      · rw [stereoPullbackWeight, ite_eq_right hzv, image_eq_zero_of_notMem_tsupport
          (fun hy ↦ hz ⟨_, hy, equatorialStereoInv_half_smul_stereographic' hzv⟩), zero_div]
    · have hopen : ({v}ᶜ : Set (sphere (0 : E) 1)) ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
      have hchart : ContMDiffOn (𝓡 2) (𝓡 2) k (stereographic' 2 v) {v}ᶜ := by
        have hm := contMDiffOn_chart (I := 𝓡 2) (n := ω) (x := -v)
        rw [TauCeti.chartAt_sphere, neg_neg] at hm; exact (hm.of_le le_top).mono (by simp)
      have hhalf : ContMDiffOn (𝓡 2) (𝓡 2) k
          (fun z : sphere (0 : E) 1 ↦ (2 : ℝ)⁻¹ • stereographic' 2 v z) {v}ᶜ :=
        (contDiff_const_smul (2 : ℝ)⁻¹).contMDiff.comp_contMDiffOn hchart
      have hdiv : ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin 2) ↦ ψ y / stereoChartWeight 2 y) :=
        hψ.div (contDiff_stereoChartWeight 2) fun y ↦ (stereoChartWeight_pos y).ne'
      refine (hdiv.contMDiff.contMDiffAt.comp x (hhalf.contMDiffAt hopen)).congr_of_eventuallyEq ?_
      filter_upwards [hopen] with z hz
      rw [stereoPullbackWeight, ite_eq_right (mem_compl_singleton_iff.mp hz)]; rfl
  · rw [stereoPullbackWeight_eq_divBubble hm2]; exact contMDiff_stereoPullbackDivBubble v hψ hψc

private theorem exists_w1p_stereoSmooth_ball_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fact (finrank ℝ E = 2 + 1)] (v : sphere (0 : E) 1) (R : ℝ)
    (u : C^∞⟮𝓡 2, sphere (0 : E) 1; ℝ⟯) :
    ∃ W : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⟨ball 0 R, isOpen_ball⟩ 2,
      W1p.value W =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) R)]
          (fun y ↦ u (equatorialStereoInv v y)) ∧
        W1p.gradient W =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) R)]
          ∇ (fun y ↦ u (equatorialStereoInv v y)) ∧
        ‖W1p.gradient W‖ ≤ ‖SobolevH1.ofSmooth u‖ := by
  have hu_mdiff : ContMDiff (𝓡 2) 𝓘(ℝ) 1 u := u.contMDiff.of_le (by simp)
  have hw_c1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ u (equatorialStereoInv v y)) :=
    (hu_mdiff.comp (contMDiff_equatorialStereoInv v)).contDiff
  obtain ⟨W, hWv, hWg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (Omega := (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2)))) (p := 2)
    isOpen_univ hw_c1.contDiffOn (isCompact_closedBall 0 R) ball_subset_closedBall (subset_univ _)
  refine ⟨W, hWv, hWg, ?_⟩
  have hnorm_sq : ‖W1p.gradient W‖ ^ 2 =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        ‖fderiv ℝ (u ∘ equatorialStereoInv v) y‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hWg.mono fun y hy ↦ by
      dsimp only; rw [hy, norm_gradient_eq_norm_fderiv]; rfl)
  have hint_grad : Integrable (fun x ↦ ‖Manifold.mgradient (𝓡 2) u x‖ ^ 2)
      (riemannianVolume (𝓡 2) (sphere (0 : E) 1)) :=
    (Manifold.continuous_norm_sq_mgradient hu_mdiff).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt_id (y : EuclideanSpace ℝ (Fin 2)) :
      (2 / (1 + ‖y‖ ^ 2)) ^ 2 * ‖Manifold.mgradient (𝓡 2) u (equatorialStereoInv v y)‖ ^ 2 =
        ‖fderiv ℝ (u ∘ equatorialStereoInv v) y‖ ^ 2 := by
    have hlam : 2 / (1 + ‖y‖ ^ 2) ≠ 0 := by positivity
    rw [norm_mgradient_equatorialStereoInv_sq v (hu_mdiff.mdifferentiable one_ne_zero _),
      ← mul_assoc, zpow_neg, zpow_two, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hlam), one_mul]
  have hint_eucl : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ‖fderiv ℝ (u ∘ equatorialStereoInv v) y‖ ^ 2) := by
    rw [← map_withDensity_equatorialStereoInv (by omega) v] at hint_grad
    refine ((integrable_withDensity_iff
      (ENNReal.continuous_ofReal.measurable.comp
        ((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
          fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow 2).measurable)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp
        ((measurableEmbedding_equatorialStereoInv (n := 2) v).integrable_map_iff.mp
          hint_grad)).congr (.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply, Pi.pow_apply, Pi.div_apply, Pi.add_apply]
    rw [ENNReal.toReal_ofReal (by positivity), mul_comm, hpt_id y]
  have hsq_le : ‖W1p.gradient W‖ ^ 2 ≤ ‖SobolevH1.ofSmooth u‖ ^ 2 := by
    calc ‖W1p.gradient W‖ ^ 2
        ≤ ∫ y, ‖fderiv ℝ (u ∘ equatorialStereoInv v) y‖ ^ 2 :=
          hnorm_sq ▸ setIntegral_le_integral hint_eucl (.of_forall fun _ ↦ sq_nonneg _)
      _ = ∫ x, ‖Manifold.mgradient (𝓡 2) u x‖ ^ 2
            ∂riemannianVolume (𝓡 2) (sphere (0 : E) 1) := by
          rw [integral_comp_equatorialStereoInv (by omega) v]
          exact integral_congr_ae (.of_forall fun y ↦ (hpt_id y).symm)
      _ ≤ ‖SobolevH1.ofSmooth u‖ ^ 2 := by
          rw [SobolevH1.norm_ofSmooth_sq]
          exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
  exact le_of_sq_le_sq hsq_le (norm_nonneg _)

private theorem exists_stereoChartCLM_ball_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fact (finrank ℝ E = 2 + 1)] (v : sphere (0 : E) 1) (R : ℝ) :
    ∃ T : SobolevH1 (𝓡 2) (sphere (0 : E) 1) →L[ℝ]
        W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⟨ball 0 R, isOpen_ball⟩ 2,
      (∀ u : C^∞⟮𝓡 2, sphere (0 : E) 1; ℝ⟯,
        W1p.value (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict
            (ball (0 : EuclideanSpace ℝ (Fin 2)) R)]
            (fun y ↦ u (equatorialStereoInv v y)) ∧
          W1p.gradient (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict
            (ball (0 : EuclideanSpace ℝ (Fin 2)) R)]
            ∇ (fun y ↦ u (equatorialStereoInv v y))) ∧
      (∀ u : SobolevH1 (𝓡 2) (sphere (0 : E) 1),
        W1p.value (T u) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) R)]
          fun y ↦ SobolevH1.toLp u (equatorialStereoInv v y)) := by
  have hΦ : Measurable (equatorialStereoInv (n := 2) v) :=
    (contMDiff_equatorialStereoInv (m := 0) v).continuous.measurable
  have hmap := map_restrict_ball_equatorialStereoInv_le (m := 2) (by omega) v R
  let P : Lp ℝ 2 (riemannianVolume (𝓡 2) (sphere (0 : E) 1)) →L[ℝ]
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (ball 0 R)) :=
    Lp.compOfMapLeSmul ℝ hΦ ENNReal.ofReal_ne_top hmap (p := 2)
  have hP {g : Lp ℝ 2 (riemannianVolume (𝓡 2) (sphere (0 : E) 1))} {G : sphere (0 : E) 1 → ℝ}
      (hg : g =ᵐ[riemannianVolume (𝓡 2) (sphere (0 : E) 1)] G) :
      P g =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) R)]
        fun y ↦ G (equatorialStereoInv v y) := by
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hΦ ENNReal.ofReal_ne_top hmap g,
      (QuasiMeasurePreserving.of_map_le_smul hΦ hmap).ae_eq_comp hg] with y h1 h2
    dsimp only [P, Function.comp_apply] at h1 h2 ⊢; rw [h1, h2]
  choose T₀ hT₀v hT₀g hT₀_grad using exists_w1p_stereoSmooth_ball_two v R
  have hval (u : C^∞⟮𝓡 2, sphere (0 : E) 1; ℝ⟯) :
      W1p.value (T₀ u) = P (SobolevH1.toLp (SobolevH1.ofSmooth u)) :=
    Lp.ext ((hT₀v u).trans (hP (SobolevH1.toLp_ofSmooth_ae_eq u)).symm)
  have hbound (u : C^∞⟮𝓡 2, sphere (0 : E) 1; ℝ⟯) :
      ‖T₀ u‖ ≤ (‖P‖ + 1) * ‖SobolevH1.ofSmooth u‖ := by
    calc ‖T₀ u‖ ≤ ‖W1p.value (T₀ u)‖ + ‖W1p.gradient (T₀ u)‖ :=
          W1p.norm_le_norm_value_add_norm_gradient _
      _ ≤ ‖P‖ * ‖SobolevH1.ofSmooth u‖ + 1 * ‖SobolevH1.ofSmooth u‖ := by
          rw [hval, one_mul]; refine add_le_add ?_ (hT₀_grad u)
          exact (P.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (SobolevH1.norm_toLp_le _) (norm_nonneg P))
      _ = (‖P‖ + 1) * ‖SobolevH1.ofSmooth u‖ := by ring
  let T₁ : PreSobolevH1 (𝓡 2) (sphere (0 : E) 1) →ₗ[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⟨ball 0 R, isOpen_ball⟩ 2 :=
    { toFun s := T₀ (PreSobolevH1.ofPreSobolevH1 s)
      map_add' s₁ s₂ := W1p.ext_value <| by
        simp only [← W1p.valueL_apply, map_add]; simp only [W1p.valueL_apply, hval, map_add]
      map_smul' c s := W1p.ext_value <| by
        simp only [← W1p.valueL_apply, map_smul]
        simp only [W1p.valueL_apply, hval, map_smul, RingHom.id_apply] }
  have hT₁u (u : C^∞⟮𝓡 2, sphere (0 : E) 1; ℝ⟯) :
      T₁ (PreSobolevH1.toPreSobolevH1 u) = T₀ u := by
    simp only [T₁, LinearMap.coe_mk, AddHom.coe_mk, PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]
  have hT₁ (s : PreSobolevH1 (𝓡 2) (sphere (0 : E) 1)) : ‖T₁ s‖ ≤ (‖P‖ + 1) * ‖s‖ := by
    obtain ⟨u, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective s
    have h := hbound u
    rwa [SobolevH1.ofSmooth_apply, UniformSpace.Completion.norm_coe, ← hT₁u] at h
  let T := (T₁.mkContinuous (‖P‖ + 1) hT₁).fromCompletion
  have hTu (u : C^∞⟮𝓡 2, sphere (0 : E) 1; ℝ⟯) : T (SobolevH1.ofSmooth u) = T₀ u := by
    rw [SobolevH1.ofSmooth_apply, ContinuousLinearMap.fromCompletion_apply_coe,
      LinearMap.mkContinuous_apply, hT₁u]
  have hTP : W1p.valueL.comp T = P.comp SobolevH1.toLp := by
    ext1 w
    induction w using SobolevH1.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h u =>
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, W1p.valueL_apply,
        hTu, hval]
  refine ⟨T, fun u ↦ ?_, fun w ↦ ?_⟩
  · rw [hTu]; exact ⟨hT₀v u, hT₀g u⟩
  · have h : W1p.value (T w) = P (SobolevH1.toLp w) := by
      simpa only [ContinuousLinearMap.comp_apply, W1p.valueL_apply] using DFunLike.congr_fun hTP w
    rw [h]; exact hP (Filter.EventuallyEq.refl _ _)

/-- Conformal `H¹` chart map `u ↦ stereoChartWeight m · (u ∘ equatorialStereoInv v)` on `ball 0 R`
for ALL `2 ≤ m` (conformal invariance of Dirichlet energy when `m = 2`, Yamabe bubble pullback when
`2 < m`). -/
private theorem exists_stereoChartCLM_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) (v : sphere (0 : E) 1) (R : ℝ) :
    ∃ T : SobolevH1 (𝓡 m) (sphere (0 : E) 1) →L[ℝ]
        W1p (volume : Measure (EuclideanSpace ℝ (Fin m))) ⟨ball 0 R, isOpen_ball⟩ 2,
      (∀ u : C^∞⟮𝓡 m, sphere (0 : E) 1; ℝ⟯,
        W1p.value (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict
            (ball (0 : EuclideanSpace ℝ (Fin m)) R)]
            (fun y ↦ stereoChartWeight m y * u (equatorialStereoInv v y)) ∧
          W1p.gradient (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict
            (ball (0 : EuclideanSpace ℝ (Fin m)) R)]
            ∇ (fun y ↦ stereoChartWeight m y * u (equatorialStereoInv v y))) ∧
      (∀ u : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
        W1p.value (T u) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin m)) R)]
          fun y ↦ stereoChartWeight m y * SobolevH1.toLp u (equatorialStereoInv v y)) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [stereoChartWeight, ↓reduceIte, one_mul]
    exact exists_stereoChartCLM_ball_two v R
  · simp only [stereoChartWeight, ite_eq_right (by omega : m ≠ 2)]
    exact SobolevH1.exists_conformalChartCLM_ball hm2 v R

/-- Conformal Euclidean Poisson right-hand side on `ℝᵐ` (`2 ≤ m`) for `w = W_m · (u ∘ Φ_v)` solving
`D(u, φ) + s ∫ u φ dV = λ₀ ∫ u^p φ dV`:
`subcriticalForcing m p s lam w y = lam * (2/(1+‖y‖²))^m * W_m(y)^(-(p+1)) * (max(w y, 0))^p +
(((m : ℝ) * (m - 2) / 4) - s) * (2/(1+‖y‖²))^2 * w y`. -/
private def subcriticalForcing (m : ℕ) (p s lam : ℝ)
    (w_fn : EuclideanSpace ℝ (Fin m) → ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  lam * (2 / (1 + ‖y‖ ^ 2)) ^ m * (stereoChartWeight m y) ^ (-(p + 1)) * (max (w_fn y) 0) ^ p +
    (((m : ℝ) * (m - 2) / 4) - s) * (2 / (1 + ‖y‖ ^ 2)) ^ 2 * w_fn y

private theorem subcriticalForcing_mul_eq {m : ℕ} (hm : 2 ≤ m) {p s lam u_val : ℝ}
    (hu0 : 0 ≤ u_val) (y : EuclideanSpace ℝ (Fin m)) (ψ_y : ℝ) :
    let W_y := stereoChartWeight m y
    subcriticalForcing m p s lam (fun _ ↦ W_y * u_val) y * ψ_y =
      (2 / (1 + ‖y‖ ^ 2)) ^ m *
        (lam * u_val ^ p + (((m : ℝ) * (m - 2) / 4) - s) * u_val) * (ψ_y / W_y) := by
  intro W_y
  have hWpos : 0 < W_y := stereoChartWeight_pos y
  have hWne : W_y ≠ 0 := hWpos.ne'
  have hw0 : 0 ≤ W_y * u_val := mul_nonneg hWpos.le hu0
  have hWp : W_y ^ (-(p + 1)) * W_y ^ p = W_y⁻¹ := by
    rw [← Real.rpow_add hWpos, show -(p + 1) + p = -1 by ring, Real.rpow_neg_one]
  have hW2 : (2 / (1 + ‖y‖ ^ 2)) ^ 2 * W_y = (2 / (1 + ‖y‖ ^ 2)) ^ m / W_y :=
    eq_div_of_mul_eq hWne (by
      calc (2 / (1 + ‖y‖ ^ 2)) ^ 2 * W_y * W_y
          = W_y ^ 2 * (2 / (1 + ‖y‖ ^ 2)) ^ 2 := by ring
        _ = (2 / (1 + ‖y‖ ^ 2)) ^ m := stereoChartWeight_sq_mul hm y)
  unfold subcriticalForcing
  change (lam * (2 / (1 + ‖y‖ ^ 2)) ^ m * W_y ^ (-(p + 1)) * (max (W_y * u_val) 0) ^ p +
      (((m : ℝ) * (m - 2) / 4) - s) * (2 / (1 + ‖y‖ ^ 2)) ^ 2 * (W_y * u_val)) * ψ_y = _
  rw [max_eq_left hw0, Real.mul_rpow hWpos.le hu0,
    show lam * (2 / (1 + ‖y‖ ^ 2)) ^ m * W_y ^ (-(p + 1)) * (W_y ^ p * u_val ^ p) =
      lam * (2 / (1 + ‖y‖ ^ 2)) ^ m * (W_y ^ (-(p + 1)) * W_y ^ p) * u_val ^ p by ring, hWp,
    show (((m : ℝ) * (m - 2) / 4) - s) * (2 / (1 + ‖y‖ ^ 2)) ^ 2 * (W_y * u_val) =
      (((m : ℝ) * (m - 2) / 4) - s) * ((2 / (1 + ‖y‖ ^ 2)) ^ 2 * W_y) * u_val by ring, hW2,
    div_eq_mul_inv]
  ring

/-- Smooth conformal weak-Laplacian identity on `Sᵐ` (`2 ≤ m`) for `stereoChartWeight m`:
`∫_{ℝᵐ} ⟪∇(W_m · (u ∘ Φ_v)), ∇ψ⟫ dy = ∫_{Sᵐ} (⟪∇u, ∇φ⟫ + (m(m-2)/4) u φ) dV`. -/
private theorem integral_inner_gradient_stereoChartWeight_mul_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) (v : sphere (0 : E) 1)
    {u : sphere (0 : E) 1 → ℝ} (hu : ContMDiff (𝓡 m) 𝓘(ℝ) 1 u)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ y, ⟪∇ (fun z ↦ stereoChartWeight m z * u (equatorialStereoInv v z)) y, ∇ ψ y⟫_ℝ =
      ∫ x, (⟪Manifold.mgradient (𝓡 m) u x,
          Manifold.mgradient (𝓡 m) (stereoPullbackWeight v ψ) x⟫_ℝ +
        ((m : ℝ) * (m - 2) / 4) * u x * stereoPullbackWeight v ψ x)
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [stereoChartWeight, ↓reduceIte, one_mul, Nat.cast_ofNat, sub_self, mul_zero,
      zero_div, zero_mul, add_zero]
    let φ := stereoPullbackWeight v ψ
    have hφ_c1 : ContMDiff (𝓡 2) 𝓘(ℝ) 1 φ := contMDiff_stereoPullbackWeight v hψ hψc
    have hψ_eq : (φ ∘ equatorialStereoInv v) = ψ := funext fun y ↦ by
      simp [φ, stereoPullbackWeight_equatorialStereoInv, stereoChartWeight]
    rw [integral_comp_equatorialStereoInv (by omega) v]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hlam : 2 / (1 + ‖y‖ ^ 2) ≠ 0 := by positivity
    rw [inner_mgradient_equatorialStereoInv v (hu.mdifferentiable one_ne_zero _)
      (hφ_c1.mdifferentiable one_ne_zero _), hψ_eq, ← mul_assoc, zpow_neg, zpow_two, ← sq,
      mul_inv_cancel₀ (pow_ne_zero 2 hlam), one_mul]
    rfl
  · have heqW : stereoChartWeight m = bubble 1 0 := funext fun y ↦ ite_eq_right (by omega)
    have heqP : stereoPullbackWeight v ψ = stereoPullbackDivBubble v ψ :=
      stereoPullbackWeight_eq_divBubble (by omega) v ψ
    simp_rw [heqW, heqP]
    exact integral_inner_gradient_bubble_mul_eq hm2 v hu hψ hψc

/-- Extension of `integral_inner_gradient_stereoChartWeight_mul_eq` to `u ∈ H¹(Sᵐ)` (`2 ≤ m`)
tested against `ψ ∈ 𝓓(⟨ball 0 R, isOpen_ball⟩, ℝ)`. -/
private theorem energyFormH1_stereoChart_ofTestFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) (v : sphere (0 : E) 1) (R : ℝ)
    (T : SobolevH1 (𝓡 m) (sphere (0 : E) 1) →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin m))) ⟨ball 0 R, isOpen_ball⟩ 2)
    (hTsmooth : ∀ u : C^∞⟮𝓡 m, sphere (0 : E) 1; ℝ⟯,
      W1p.value (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict
          (ball (0 : EuclideanSpace ℝ (Fin m)) R)]
          (fun y ↦ stereoChartWeight m y * u (equatorialStereoInv v y)) ∧
        W1p.gradient (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict
          (ball (0 : EuclideanSpace ℝ (Fin m)) R)]
          ∇ (fun y ↦ stereoChartWeight m y * u (equatorialStereoInv v y)))
    (u : SobolevH1 (𝓡 m) (sphere (0 : E) 1))
    (ψ : 𝓓((⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :
    let φ_sm : C^∞⟮𝓡 m, sphere (0 : E) 1; ℝ⟯ :=
      ⟨stereoPullbackWeight v ψ, contMDiff_stereoPullbackWeight v ψ.contDiff ψ.hasCompactSupport⟩
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0 (T u)
        (W1p.ofTestFunctionₗ volume ⟨ball 0 R, isOpen_ball⟩ 2 ψ) =
      SobolevH1.dirichletForm u (SobolevH1.ofSmooth φ_sm) +
        ((m : ℝ) * (m - 2) / 4) *
          ∫ x, SobolevH1.toLp u x * φ_sm x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
  intro φ_sm
  let B_R : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 R, isOpen_ball⟩
  have hclosed : IsClosed {w : SobolevH1 (𝓡 m) (sphere (0 : E) 1) |
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0 (T w)
          (W1p.ofTestFunctionₗ volume B_R 2 ψ) =
        SobolevH1.dirichletForm w (SobolevH1.ofSmooth φ_sm) +
          ((m : ℝ) * (m - 2) / 4) *
            ⟪SobolevH1.toLp w, SobolevH1.toLp (SobolevH1.ofSmooth φ_sm)⟫_ℝ} := by
    have hc1 : Continuous (fun w : SobolevH1 (𝓡 m) (sphere (0 : E) 1) ↦
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0 (T w)
          (W1p.ofTestFunctionₗ volume B_R 2 ψ)) := by
      simp_rw [energyFormH1_one_zero_zero_eq_inner (ι := Fin m), ← W1p.gradientL_apply]; fun_prop
    exact isClosed_eq hc1 (by fun_prop)
  rw [← SobolevH1.inner_toLp_ofSmooth_right u φ_sm]
  refine SobolevH1.induction_on u hclosed fun u_sm ↦ ?_
  change energyFormH1 (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0 (T (SobolevH1.ofSmooth u_sm))
      (W1p.ofTestFunctionₗ volume B_R 2 ψ) =
    SobolevH1.dirichletForm (SobolevH1.ofSmooth u_sm) (SobolevH1.ofSmooth φ_sm) +
      ((m : ℝ) * (m - 2) / 4) *
        ⟪SobolevH1.toLp (SobolevH1.ofSmooth u_sm), SobolevH1.toLp (SobolevH1.ofSmooth φ_sm)⟫_ℝ
  rw [energyFormH1_one_zero_zero_eq_inner (ι := Fin m), L2.inner_def, W1p.gradient_ofTestFunctionₗ,
    SobolevH1.dirichletForm_ofSmooth, SobolevH1.inner_toLp_ofSmooth_right]
  have hLHS : (∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) R,
        ⟪W1p.gradient (T (SobolevH1.ofSmooth u_sm)) y,
          gradientTestFunctionLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin m)))) 2 ψ y⟫_ℝ) =
      ∫ y, ⟪∇ (fun z ↦ stereoChartWeight m z * u_sm (equatorialStereoInv v z)) y,
        ∇ (ψ : EuclideanSpace ℝ (Fin m) → ℝ) y⟫_ℝ := by
    have h1 : (∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) R,
          ⟪W1p.gradient (T (SobolevH1.ofSmooth u_sm)) y,
            gradientTestFunctionLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin m)))) 2 ψ y⟫_ℝ) =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) R,
          ⟪∇ (fun z ↦ stereoChartWeight m z * u_sm (equatorialStereoInv v z)) y,
            ∇ (ψ : EuclideanSpace ℝ (Fin m) → ℝ) y⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [(hTsmooth u_sm).2,
        gradientTestFunctionLp_apply_ae
          (mu := (volume : Measure (EuclideanSpace ℝ (Fin m)))) 2 ψ] with y hy1 hy2
      rw [hy1, hy2]
    rw [h1]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [gradient_of_notMem_tsupport (fun hmem ↦ hy (ψ.tsupport_subset hmem)), inner_zero_right]
  change (∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) R,
        ⟪W1p.gradient (T (SobolevH1.ofSmooth u_sm)) y,
          gradientTestFunctionLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin m)))) 2 ψ y⟫_ℝ) = _
  rw [hLHS, integral_inner_gradient_stereoChartWeight_mul_eq hm v (u_sm.contMDiff.of_le (by simp))
    (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport]
  have hi1 : Integrable (fun x ↦ ⟪Manifold.mgradient (𝓡 m) u_sm x,
      Manifold.mgradient (𝓡 m) φ_sm x⟫_ℝ) (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
    (Manifold.continuous_inner_mgradient (u_sm.contMDiff.of_le (by simp))
      (φ_sm.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x ↦ u_sm x * φ_sm x) (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
    ((map_continuous u_sm).mul (map_continuous φ_sm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRHS : ∫ x, SobolevH1.toLp (SobolevH1.ofSmooth u_sm) x * φ_sm x
      ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
      ∫ x, u_sm x * φ_sm x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
    integral_congr_ae ((SobolevH1.toLp_ofSmooth_ae_eq u_sm).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hRHS, ← integral_const_mul, ← integral_add hi1 (hi2.const_mul _)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    have hcoe : (φ_sm : sphere (0 : E) 1 → ℝ) = stereoPullbackWeight v ψ := rfl
    rw [hcoe]; ring)

/-- `L^r(ball 0 R)` integrability (`r ≥ 1`) of `subcriticalForcing` when `toLp u ∈ L^q(Sᵐ)` for all
finite `q ≠ ⊤`. -/
private theorem memLp_subcriticalForcing_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) {p s lam : ℝ} (hp1 : 1 < p)
    (v : sphere (0 : E) 1) (R : ℝ) {u : SobolevH1 (𝓡 m) (sphere (0 : E) 1)}
    (hu_lp : ∀ q : ℝ≥0∞, q ≠ ⊤ →
      MemLp (SobolevH1.toLp u) q (riemannianVolume (𝓡 m) (sphere (0 : E) 1)))
    {w_rep : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw_ae : w_rep =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin m)) R)]
      fun y ↦ stereoChartWeight m y * SobolevH1.toLp u (equatorialStereoInv v y))
    {r : ℝ} (hr : 1 ≤ r) :
    MemLp (subcriticalForcing m p s lam w_rep) (ENNReal.ofReal r)
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R)) := by
  have hp0 : 0 < p := by linarith
  have hrp : 1 ≤ r * p := by nlinarith
  have hK_c : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin m) ↦
      (2 / (1 + ‖y‖ ^ 2)) ^ m * (stereoChartWeight m y) ^ (-(p + 1))) :=
    (((contDiff_const (c := (2 : ℝ))).div (contDiff_const.add (contDiff_norm_sq ℝ))
      fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow m).mul
      ((contDiff_stereoChartWeight m).rpow_const_of_ne fun y ↦ (stereoChartWeight_pos y).ne')
  obtain ⟨MK, hMK⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).exists_bound_of_continuousOn
      hK_c.continuous.continuousOn
  obtain ⟨MW, hMW⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).exists_bound_of_continuousOn
      (contDiff_stereoChartWeight m (k := ∞)).continuous.continuousOn
  have hu_rp_ball := memLp_comp_equatorialStereoInv_ball (m := m) (by omega) v (R := R) hrp
    (hu_lp (ENNReal.ofReal (r * p)) ENNReal.ofReal_ne_top)
  have hu_r_ball := memLp_comp_equatorialStereoInv_ball (m := m) (by omega) v (R := R) hr
    (hu_lp (ENNReal.ofReal r) ENNReal.ofReal_ne_top)
  have hpow_mem : MemLp (fun y ↦ |SobolevH1.toLp u (equatorialStereoInv v y)| ^ p)
      (ENNReal.ofReal r) ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R)) := by
    rw [memLp_iff]
    have heq := eLpNorm_norm_rpow (fun y ↦ SobolevH1.toLp u (equatorialStereoInv v y))
      hu_rp_ball.aestronglyMeasurable hp0 (p := ENNReal.ofReal r)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R))
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ r)] at heq
    simpa only [Real.norm_eq_abs] using
      heq.trans_lt (ENNReal.rpow_lt_top_of_nonneg hp0.le hu_rp_ball.eLpNorm_ne_top)
  let C₁ : ℝ := |lam| * max MK 0 * (max MW 0) ^ p
  let C₂ : ℝ := |((m : ℝ) * (m - 2) / 4) - s| * 4 * max MW 0
  have hdom_mem : MemLp (fun y ↦ C₁ * |SobolevH1.toLp u (equatorialStereoInv v y)| ^ p +
      C₂ * |SobolevH1.toLp u (equatorialStereoInv v y)|) (ENNReal.ofReal r)
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R)) :=
    (hpow_mem.const_mul C₁).add (hu_r_ball.norm.const_mul C₂)
  have hw_meas : AEStronglyMeasurable w_rep
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R)) :=
    ((contDiff_stereoChartWeight m (k := ∞)).continuous.aestronglyMeasurable.mul
      hu_r_ball.aestronglyMeasurable).congr hw_ae.symm
  have hf_meas : AEStronglyMeasurable (subcriticalForcing m p s lam w_rep)
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R)) := by
    unfold subcriticalForcing
    have hm1 : AEStronglyMeasurable (fun y ↦ (max (w_rep y) 0) ^ p)
        ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R)) :=
      ((hw_meas.aemeasurable.max aemeasurable_const).pow_const p).aestronglyMeasurable
    have hmK : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin m) ↦
          lam * (2 / (1 + ‖y‖ ^ 2)) ^ m * (stereoChartWeight m y) ^ (-(p + 1)))
        ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R)) :=
      (hK_c.continuous.const_mul lam).aestronglyMeasurable.congr
        (.of_forall fun _ ↦ by dsimp only; ring)
    have hmW : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin m) ↦ (2 / (1 + ‖y‖ ^ 2)) ^ 2)
        ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R)) :=
      ((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow 2).aestronglyMeasurable
    exact (hmK.mul hm1).add ((hmW.const_mul _).mul hw_meas)
  refine hdom_mem.mono' hf_meas ?_
  filter_upwards [hw_ae, ae_restrict_mem isOpen_ball.measurableSet] with y hwy hy
  unfold subcriticalForcing
  have hKy : |(2 / (1 + ‖y‖ ^ 2)) ^ m * (stereoChartWeight m y) ^ (-(p + 1))| ≤ max MK 0 :=
    (Real.norm_eq_abs _ ▸ hMK y (ball_subset_closedBall hy)).trans (le_max_left MK 0)
  have hWy : stereoChartWeight m y ≤ max MW 0 :=
    (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ hMW y (ball_subset_closedBall hy)).trans (le_max_left MW 0))
  have hW0 : 0 ≤ stereoChartWeight m y := (stereoChartWeight_pos y).le
  have hmax_le : max (w_rep y) 0 ≤ max MW 0 * |SobolevH1.toLp u (equatorialStereoInv v y)| := by
    rw [hwy]
    refine max_le ?_ (mul_nonneg (le_max_right _ _) (abs_nonneg _))
    exact (le_abs_self _).trans
      (by rw [abs_mul, abs_of_nonneg hW0]; exact mul_le_mul_of_nonneg_right hWy (abs_nonneg _))
  have hrpow_le : (max (w_rep y) 0) ^ p ≤
      (max MW 0) ^ p * |SobolevH1.toLp u (equatorialStereoInv v y)| ^ p := by
    rw [← Real.mul_rpow (le_max_right _ _) (abs_nonneg _)]
    exact Real.rpow_le_rpow (le_max_right _ _) hmax_le hp0.le
  have hconf_le : (2 / (1 + ‖y‖ ^ 2)) ^ 2 ≤ 4 := by
    have h1 : 2 / (1 + ‖y‖ ^ 2) ≤ 2 :=
      div_le_self zero_le_two (le_add_of_nonneg_right (sq_nonneg _))
    calc (2 / (1 + ‖y‖ ^ 2)) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 := by norm_num
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [show lam * (2 / (1 + ‖y‖ ^ 2)) ^ m * (stereoChartWeight m y) ^ (-(p + 1)) =
        lam * ((2 / (1 + ‖y‖ ^ 2)) ^ m * (stereoChartWeight m y) ^ (-(p + 1))) by ring,
      abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    calc |lam| * |(2 / (1 + ‖y‖ ^ 2)) ^ m * (stereoChartWeight m y) ^ (-(p + 1))| *
          max (w_rep y) 0 ^ p
        ≤ |lam| * max MK 0 * ((max MW 0) ^ p * |SobolevH1.toLp u (equatorialStereoInv v y)| ^ p) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKy (abs_nonneg _)) hrpow_le
            (Real.rpow_nonneg (le_max_right _ _) _)
            (mul_nonneg (abs_nonneg _) (le_max_right _ _))
      _ = C₁ * |SobolevH1.toLp u (equatorialStereoInv v y)| ^ p := by dsimp only [C₁]; ring
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 / (1 + ‖y‖ ^ 2)) ^ 2), hwy,
      abs_mul, abs_of_nonneg hW0]
    calc |((m : ℝ) * (m - 2) / 4) - s| * (2 / (1 + ‖y‖ ^ 2)) ^ 2 *
          (stereoChartWeight m y * |SobolevH1.toLp u (equatorialStereoInv v y)|)
        ≤ |((m : ℝ) * (m - 2) / 4) - s| * 4 *
          (max MW 0 * |SobolevH1.toLp u (equatorialStereoInv v y)|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hconf_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hWy (abs_nonneg _)) (mul_nonneg hW0 (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (by norm_num))
      _ = C₂ * |SobolevH1.toLp u (equatorialStereoInv v y)| := by dsimp only [C₂]; ring

/-- Helper: weak Euclidean Poisson identity against `ψ ∈ 𝓓(ball 0 R, ℝ)` on `Sᵐ` (`2 ≤ m`). -/
private theorem energyFormH1_stereoChart_eq_setIntegral_test {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) {p s lam : ℝ} (hp1 : 1 < p)
    (v : sphere (0 : E) 1) (R : ℝ) {u : SobolevH1 (𝓡 m) (sphere (0 : E) 1)}
    (hu0 : ∀ᵐ x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1), 0 ≤ SobolevH1.toLp u x)
    (hu_lp : ∀ q : ℝ≥0∞, q ≠ ⊤ →
      MemLp (SobolevH1.toLp u) q (riemannianVolume (𝓡 m) (sphere (0 : E) 1)))
    (hPDE : ∀ φ : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
      SobolevH1.dirichletForm u φ +
          s * ∫ x, SobolevH1.toLp u x * SobolevH1.toLp φ x
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        lam * ∫ x, (SobolevH1.toLp u x) ^ p * SobolevH1.toLp φ x
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1))
    (T : SobolevH1 (𝓡 m) (sphere (0 : E) 1) →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin m))) ⟨ball 0 R, isOpen_ball⟩ 2)
    (hTsmooth : ∀ u_sm : C^∞⟮𝓡 m, sphere (0 : E) 1; ℝ⟯,
      W1p.value (T (SobolevH1.ofSmooth u_sm)) =ᵐ[volume.restrict
          (ball (0 : EuclideanSpace ℝ (Fin m)) R)]
          (fun y ↦ stereoChartWeight m y * u_sm (equatorialStereoInv v y)) ∧
        W1p.gradient (T (SobolevH1.ofSmooth u_sm)) =ᵐ[volume.restrict
          (ball (0 : EuclideanSpace ℝ (Fin m)) R)]
          ∇ (fun y ↦ stereoChartWeight m y * u_sm (equatorialStereoInv v y)))
    {w_rep : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw_ae : w_rep =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin m)) R)]
      fun y ↦ stereoChartWeight m y * SobolevH1.toLp u (equatorialStereoInv v y))
    (hf_mem2 : MemLp (subcriticalForcing m p s lam w_rep) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict
        (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin m)))))
    (ψ : 𝓓((⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0 (T u)
        (W1p.ofTestFunctionₗ volume ⟨ball 0 R, isOpen_ball⟩ 2 ψ) =
      ∫ y in (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin m))),
        (hf_mem2.toLp _) y * (ψ : EuclideanSpace ℝ (Fin m) → ℝ) y := by
  have hp0 : 0 < p := by linarith
  let φ_sm : C^∞⟮𝓡 m, sphere (0 : E) 1; ℝ⟯ :=
    ⟨stereoPullbackWeight v ψ, contMDiff_stereoPullbackWeight v ψ.contDiff ψ.hasCompactSupport⟩
  rw [energyFormH1_stereoChart_ofTestFunction hm v R T hTsmooth u ψ]
  have h_pde := hPDE (SobolevH1.ofSmooth φ_sm)
  have hφ_ae := SobolevH1.toLp_ofSmooth_ae_eq φ_sm
  have hc1 : ∫ x, SobolevH1.toLp u x * SobolevH1.toLp (SobolevH1.ofSmooth φ_sm) x
      ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
      ∫ x, SobolevH1.toLp u x * φ_sm x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
    integral_congr_ae (hφ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hc2 : ∫ x, (SobolevH1.toLp u x) ^ p * SobolevH1.toLp (SobolevH1.ofSmooth φ_sm) x
      ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
      ∫ x, (SobolevH1.toLp u x) ^ p * φ_sm x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
    integral_congr_ae (hφ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hc1, hc2] at h_pde
  have hD_eq : SobolevH1.dirichletForm u (SobolevH1.ofSmooth φ_sm) =
      lam * ∫ x, (SobolevH1.toLp u x) ^ p * φ_sm x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) -
        s * ∫ x, SobolevH1.toLp u x * φ_sm x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
    linarith
  obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn (map_continuous φ_sm).continuousOn
  have hint_uφ : Integrable (fun x ↦ SobolevH1.toLp u x * φ_sm x)
      (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
    (((Lp.memLp (SobolevH1.toLp u)).integrable one_le_two).norm.const_mul (max Mφ 0)).mono'
      ((Lp.aestronglyMeasurable (SobolevH1.toLp u)).mul (map_continuous φ_sm).aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [norm_mul, mul_comm (max Mφ 0)]
        exact mul_le_mul_of_nonneg_left ((hMφ x (mem_univ x)).trans (le_max_left Mφ 0))
          (norm_nonneg _))
  have hint_upφ : Integrable (fun x ↦ (SobolevH1.toLp u x) ^ p * φ_sm x)
      (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) := by
    have hup_lp := hu_lp (ENNReal.ofReal p) ENNReal.ofReal_ne_top
    have hm_up : AEStronglyMeasurable (fun x ↦ ‖SobolevH1.toLp u x‖ ^ p)
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
      ((Lp.aestronglyMeasurable
        (SobolevH1.toLp u)).norm.aemeasurable.pow_const p).aestronglyMeasurable
    have h1 : eLpNorm (fun x ↦ ‖SobolevH1.toLp u x‖ ^ p) 1
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) < ⊤ := by
      rw [eLpNorm_norm_rpow (SobolevH1.toLp u) (Lp.aestronglyMeasurable (SobolevH1.toLp u)) hp0,
        one_mul]
      exact ENNReal.rpow_lt_top_of_nonneg hp0.le hup_lp.eLpNorm_ne_top
    have hint_up : Integrable (fun x ↦ ‖SobolevH1.toLp u x‖ ^ p)
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
      ⟨hm_up, by rwa [hasFiniteIntegral_iff_eNorm, ← eLpNorm_one_eq_lintegral_eNorm hm_up]⟩
    refine (hint_up.const_mul (max Mφ 0)).mono'
      ((((Lp.aestronglyMeasurable (SobolevH1.toLp u)).aemeasurable.pow_const
        p).aestronglyMeasurable).mul (map_continuous φ_sm).aestronglyMeasurable) ?_
    filter_upwards [hu0] with x hux
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hux _), Real.norm_of_nonneg hux,
      mul_comm _ ‖φ_sm x‖]
    exact mul_le_mul_of_nonneg_right ((hMφ x (mem_univ x)).trans (le_max_left Mφ 0))
      (Real.rpow_nonneg hux _)
  have hcomb : SobolevH1.dirichletForm u (SobolevH1.ofSmooth φ_sm) +
        ((m : ℝ) * (m - 2) / 4) *
          ∫ x, SobolevH1.toLp u x * φ_sm x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
      ∫ x, (lam * (SobolevH1.toLp u x) ^ p + (((m : ℝ) * (m - 2) / 4) - s) * SobolevH1.toLp u x) *
        φ_sm x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
    have hadd := integral_add (hint_upφ.const_mul lam)
      (hint_uφ.const_mul (((m : ℝ) * (m - 2) / 4) - s))
    have hm1 := integral_const_mul lam (fun x ↦ (SobolevH1.toLp u x) ^ p * φ_sm x)
      (μ := riemannianVolume (𝓡 m) (sphere (0 : E) 1))
    have hm2 := integral_const_mul (((m : ℝ) * (m - 2) / 4) - s)
      (fun x ↦ SobolevH1.toLp u x * φ_sm x) (μ := riemannianVolume (𝓡 m) (sphere (0 : E) 1))
    have hrhs : ∫ x, (lam * (SobolevH1.toLp u x) ^ p +
            (((m : ℝ) * (m - 2) / 4) - s) * SobolevH1.toLp u x) * φ_sm x
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        ∫ x, (lam * ((SobolevH1.toLp u x) ^ p * φ_sm x) +
            (((m : ℝ) * (m - 2) / 4) - s) * (SobolevH1.toLp u x * φ_sm x))
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
      integral_congr_ae (.of_forall fun _ ↦ by ring)
    linarith [hD_eq, hadd, hm1, hm2, hrhs]
  rw [hcomb, integral_comp_equatorialStereoInv (by omega) v]
  have hu0_eucl : ∀ᵐ y : EuclideanSpace ℝ (Fin m),
      0 ≤ SobolevH1.toLp u (equatorialStereoInv v y) := by
    have hmeas_w : Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦
        ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ m)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
          fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow m).measurable
    have hmp : MeasurePreserving (equatorialStereoInv (n := m) v)
        ((volume : Measure (EuclideanSpace ℝ (Fin m))).withDensity
          (fun y ↦ ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ m)))
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
      ⟨(contMDiff_equatorialStereoInv (m := 0) v).continuous.measurable,
        map_withDensity_equatorialStereoInv (by omega) v⟩
    exact ((ae_withDensity_iff hmeas_w).1 (hmp.quasiMeasurePreserving.ae hu0)).mono fun y hy ↦
      hy (ne_of_gt (ENNReal.ofReal_pos.2 (by positivity)))
  have hsupp : ∫ y : EuclideanSpace ℝ (Fin m),
        (2 / (1 + ‖y‖ ^ 2)) ^ m *
          ((lam * (SobolevH1.toLp u (equatorialStereoInv v y)) ^ p +
              (((m : ℝ) * (m - 2) / 4) - s) * SobolevH1.toLp u (equatorialStereoInv v y)) *
            φ_sm (equatorialStereoInv v y)) =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) R,
        (2 / (1 + ‖y‖ ^ 2)) ^ m *
          ((lam * (SobolevH1.toLp u (equatorialStereoInv v y)) ^ p +
              (((m : ℝ) * (m - 2) / 4) - s) * SobolevH1.toLp u (equatorialStereoInv v y)) *
            φ_sm (equatorialStereoInv v y)) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hφ0 : φ_sm (equatorialStereoInv v y) = 0 := by
        change stereoPullbackWeight v ψ (equatorialStereoInv v y) = 0
        rw [stereoPullbackWeight_equatorialStereoInv, ψ.zero_on_compl hy, Pi.zero_apply, zero_div]
      rw [hφ0, mul_zero, mul_zero]).symm
  rw [hsupp]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hu0_eucl, hw_ae, hf_mem2.coeFn_toLp] with y huy hwy hfy
  have hφ_eq : φ_sm (equatorialStereoInv v y) = ψ y / stereoChartWeight m y :=
    stereoPullbackWeight_equatorialStereoInv v ψ y
  have hfor_eq : subcriticalForcing m p s lam w_rep y =
      subcriticalForcing m p s lam
        (fun _ ↦ stereoChartWeight m y * SobolevH1.toLp u (equatorialStereoInv v y)) y := by
    simp only [subcriticalForcing, hwy]
  change _ = (hf_mem2.toLp _) y * ψ y
  rw [hfy, hfor_eq, subcriticalForcing_mul_eq hm huy y (ψ y), hφ_eq]; ring

/-- Weak Euclidean Poisson equation `-Δ(T u) = subcriticalForcing ...` against `W1p0` on `ball 0 R`
for `2 ≤ m`. -/
private theorem energyFormH1_stereoChart_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) {p s lam : ℝ} (hp1 : 1 < p)
    (v : sphere (0 : E) 1) (R : ℝ) {u : SobolevH1 (𝓡 m) (sphere (0 : E) 1)}
    (hu0 : ∀ᵐ x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1), 0 ≤ SobolevH1.toLp u x)
    (hu_lp : ∀ q : ℝ≥0∞, q ≠ ⊤ →
      MemLp (SobolevH1.toLp u) q (riemannianVolume (𝓡 m) (sphere (0 : E) 1)))
    (hPDE : ∀ φ : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
      SobolevH1.dirichletForm u φ +
          s * ∫ x, SobolevH1.toLp u x * SobolevH1.toLp φ x
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        lam * ∫ x, (SobolevH1.toLp u x) ^ p * SobolevH1.toLp φ x
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1))
    (T : SobolevH1 (𝓡 m) (sphere (0 : E) 1) →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin m))) ⟨ball 0 R, isOpen_ball⟩ 2)
    (hTsmooth : ∀ u_sm : C^∞⟮𝓡 m, sphere (0 : E) 1; ℝ⟯,
      W1p.value (T (SobolevH1.ofSmooth u_sm)) =ᵐ[volume.restrict
          (ball (0 : EuclideanSpace ℝ (Fin m)) R)]
          (fun y ↦ stereoChartWeight m y * u_sm (equatorialStereoInv v y)) ∧
        W1p.gradient (T (SobolevH1.ofSmooth u_sm)) =ᵐ[volume.restrict
          (ball (0 : EuclideanSpace ℝ (Fin m)) R)]
          ∇ (fun y ↦ stereoChartWeight m y * u_sm (equatorialStereoInv v y)))
    {w_rep : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw_ae : w_rep =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin m)) R)]
      fun y ↦ stereoChartWeight m y * SobolevH1.toLp u (equatorialStereoInv v y)) :
    ∀ v₀ : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0 (T u)
          (v₀ : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 2) =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) R,
          subcriticalForcing m p s lam w_rep y *
            W1p.value (v₀ : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 2)
              y := by
  have hf_mem2 : MemLp (subcriticalForcing m p s lam w_rep) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict
        (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin m)))) := by
    change MemLp (subcriticalForcing m p s lam w_rep) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (ball 0 R))
    simpa only [ENNReal.ofReal_ofNat] using
      memLp_subcriticalForcing_ball hm (s := s) (lam := lam) hp1 v R hu_lp hw_ae one_le_two
  have h1_ell := uniformlyEllipticOn_const_one_one (n := Fin m)
    (ball (0 : EuclideanSpace ℝ (Fin m)) R)
  have hcoeff : MemLp (fun x ↦ energyIntegrand
      ((fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) x)
      ((0 : EuclideanSpace ℝ (Fin m) → ℝ) x)) ⊤
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict
        (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin m)))) :=
    memLp_energyIntegrand_of_bounds (mu := volume)
      (Omega := (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin m))))
      (b := 0) (c := 0) (beta := 0) (gamma := 0) h1_ell.upper_nonneg aestronglyMeasurable_const
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _x hx eta xi ↦ h1_ell.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  intro v₀
  refine ((forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff
    (hf_mem2.toLp _) (T u)).2
      (energyFormH1_stereoChart_eq_setIntegral_test hm hp1 v R hu0 hu_lp hPDE T hTsmooth
        hw_ae hf_mem2) v₀).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [hf_mem2.coeFn_toLp] with y hy
  rw [hy]

/-- If `w_rep ≥ 0` is `α_dg`-Hölder on `ball 0 1` and `1 < p`, then `subcriticalForcing` is
`β`-Hölder on `ball 0 1` for some `0 < β < 1`. -/
private theorem exists_holderOnWith_subcriticalForcing_ball {m : ℕ} {p s lam : ℝ} (hp1 : 1 < p)
    {α_dg K_dg : ℝ≥0} (hα_dg : 0 < α_dg)
    {w_rep : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw_nonneg : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, 0 ≤ w_rep y)
    (hw_hold_dg : HolderOnWith K_dg α_dg w_rep (ball 0 1)) :
    ∃ (β K_f : ℝ≥0), 0 < β ∧ β < 1 ∧
      HolderOnWith K_f β (subcriticalForcing m p s lam w_rep) (ball 0 1) := by
  set Mw : ℝ≥0 := ⟨|w_rep 0| + K_dg, add_nonneg (abs_nonneg _) K_dg.coe_nonneg⟩
  have hMw : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, w_rep y ≤ Mw := fun y hy ↦ by
    have hd := hw_hold_dg.dist_le hy (mem_ball_self one_pos)
    rw [Real.dist_eq, dist_zero_right] at hd
    have hy1 : ‖y‖ ^ (α_dg : ℝ) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg y) (mem_ball_zero_iff.1 hy).le hα_dg.le
    have hle1 : |w_rep y - w_rep 0| ≤ K_dg :=
      hd.trans (mul_le_of_le_one_right K_dg.coe_nonneg hy1)
    change w_rep y ≤ |w_rep 0| + K_dg
    linarith [abs_sub_abs_le_abs_sub (w_rep y) (w_rep 0), le_abs_self (w_rep y)]
  set L_p : ℝ≥0 := ⟨p * (Mw : ℝ) ^ (p - 1), by positivity⟩
  have hlip_p : ∀ a ∈ Icc (0 : ℝ) (Mw : ℝ), ∀ b ∈ Icc (0 : ℝ) (Mw : ℝ),
      |a ^ p - b ^ p| ≤ (L_p : ℝ) * |a - b| := by
    have hdiff : ∀ t ∈ Icc (0 : ℝ) (Mw : ℝ),
        HasDerivWithinAt (fun r : ℝ ↦ r ^ p) (p * t ^ (p - 1)) (Icc (0 : ℝ) (Mw : ℝ)) t :=
      fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hp1.le)).hasDerivWithinAt
    have hbound : ∀ t ∈ Icc (0 : ℝ) (Mw : ℝ), ‖p * t ^ (p - 1)‖₊ ≤ L_p := fun t ht ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg
        (mul_nonneg (by linarith) (Real.rpow_nonneg ht.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) (by linarith)
    have hL :=
      (convex_Icc (0 : ℝ) (Mw : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hdiff hbound
    intro a ha b hb; simpa only [Real.dist_eq] using hL.dist_le_mul a ha b hb
  set β : ℝ≥0 := min α_dg (1 / 2)
  have hβ_pos : 0 < β := lt_min hα_dg (by norm_num)
  have hβ_lt1 : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨Kw', hwH_β⟩ := HolderOnWith.exists_holderOnWith_of_le (s := β) ⟨K_dg, hw_hold_dg⟩
    (min_le_left _ _) isBounded_ball
  have hrpow_H : HolderOnWith (L_p * Kw') β (fun y ↦ (max (w_rep y) 0) ^ p) (ball 0 1) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq, max_eq_left (hw_nonneg x hx), max_eq_left (hw_nonneg y hy), NNReal.coe_mul]
    calc |(w_rep x) ^ p - (w_rep y) ^ p|
        ≤ (L_p : ℝ) * |w_rep x - w_rep y| :=
          hlip_p _ ⟨hw_nonneg x hx, hMw x hx⟩ _ ⟨hw_nonneg y hy, hMw y hy⟩
      _ ≤ (L_p : ℝ) * ((Kw' : ℝ) * dist x y ^ (β : ℝ)) :=
          mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hwH_β.dist_le hx hy)
            L_p.coe_nonneg
      _ = (L_p : ℝ) * (Kw' : ℝ) * dist x y ^ (β : ℝ) := by ring
  have hc1_to_hold {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 1 f) :
      ∃ Kf Mf : ℝ≥0, HolderOnWith Kf β f (ball 0 1) ∧ ∀ y ∈ ball 0 1, |f y| ≤ Mf := by
    obtain ⟨M₀, hM₀⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).exists_bound_of_continuousOn
        hf.continuous.continuousOn
    obtain ⟨M₁, hM₁⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).exists_bound_of_continuousOn
        (hf.continuous_fderiv one_ne_zero).continuousOn
    set N₀ : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩
    set N₁ : ℝ≥0 := ⟨max M₁ 0, le_max_right _ _⟩
    have hfb : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, |f x| ≤ N₀ := fun x hx ↦
      (Real.norm_eq_abs _ ▸ hM₀ x hx).trans (le_max_left M₀ 0)
    have hdb : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, ‖fderiv ℝ f x‖₊ ≤ N₁ :=
      fun x hx ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hM₁ x hx).trans (le_max_left M₁ 0)
    have hlip :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x _ ↦ (hf.differentiable one_ne_zero) x) hdb
    have hhold : HolderOnWith (N₁ + 2 * N₀) β f (closedBall 0 1) :=
      hlip.holderOnWith_of_norm_le (fun x hx ↦ by simpa [Real.norm_eq_abs] using hfb x hx) hβ_lt1.le
    exact ⟨N₁ + 2 * N₀, N₀, hhold.mono ball_subset_closedBall,
      fun y hy ↦ hfb y (ball_subset_closedBall hy)⟩
  have hA1_c1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin m) ↦
      lam * (2 / (1 + ‖y‖ ^ 2)) ^ m * (stereoChartWeight m y) ^ (-(p + 1))) :=
    ((contDiff_const.mul (((contDiff_const (c := (2 : ℝ))).div
      (contDiff_const.add (contDiff_norm_sq ℝ))
      fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow m)).mul
      ((contDiff_stereoChartWeight m).rpow_const_of_ne fun y ↦ (stereoChartWeight_pos y).ne'))
  have hA2_c1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin m) ↦
      (((m : ℝ) * (m - 2) / 4) - s) * (2 / (1 + ‖y‖ ^ 2)) ^ 2) :=
    contDiff_const.mul (((contDiff_const (c := (2 : ℝ))).div
      (contDiff_const.add (contDiff_norm_sq ℝ))
      fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow 2)
  obtain ⟨KA1, MA1, hA1_H, hA1_b⟩ := hc1_to_hold hA1_c1
  obtain ⟨KA2, MA2, hA2_H, hA2_b⟩ := hc1_to_hold hA2_c1
  set Mp : ℝ≥0 := ⟨(Mw : ℝ) ^ p, by positivity⟩
  have hprod1 := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderOnWith_comp₂
    (Mf := MA1) (Mg := Mp) hA1_H hrpow_H (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hA1_b y hy)
    (fun y hy ↦ by
      rw [Real.norm_eq_abs, max_eq_left (hw_nonneg y hy),
        abs_of_nonneg (Real.rpow_nonneg (hw_nonneg y hy) _)]
      exact Real.rpow_le_rpow (hw_nonneg y hy) (hMw y hy) (by linarith))
  have hprod2 := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderOnWith_comp₂
    (Mf := MA2) (Mg := Mw) hA2_H hwH_β (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hA2_b y hy)
    (fun y hy ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg y hy)]; exact hMw y hy)
  have hsum := hprod1.add hprod2
  have hfn : (fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ)
        (lam * (2 / (1 + ‖x‖ ^ 2)) ^ m * stereoChartWeight m x ^ (-(p + 1)))
        (max (w_rep x) 0 ^ p)) +
      (fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ)
        (((m : ℝ) * (m - 2) / 4 - s) * (2 / (1 + ‖x‖ ^ 2)) ^ 2) (w_rep x)) =
      subcriticalForcing m p s lam w_rep := funext fun x ↦ by
    simp only [Pi.add_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, subcriticalForcing]
  rw [hfn] at hsum
  exact ⟨β, _, hβ_pos, hβ_lt1, hsum⟩

/-- Local `C²` regularity on `ball 0 1 ⊆ ℝᵐ` for `2 ≤ m` via De Giorgi `C^{0, α}` and interior
Schauder regularity. -/
private theorem exists_contDiffOn_two_stereoChart_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) {p s lam : ℝ} (hp1 : 1 < p)
    (v : sphere (0 : E) 1) {u : SobolevH1 (𝓡 m) (sphere (0 : E) 1)}
    (hu0 : ∀ᵐ x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1), 0 ≤ SobolevH1.toLp u x)
    (hu_lp : ∀ q : ℝ≥0∞, q ≠ ⊤ →
      MemLp (SobolevH1.toLp u) q (riemannianVolume (𝓡 m) (sphere (0 : E) 1)))
    (hPDE : ∀ φ : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
      SobolevH1.dirichletForm u φ +
          s * ∫ x, SobolevH1.toLp u x * SobolevH1.toLp φ x
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        lam * ∫ x, (SobolevH1.toLp u x) ^ p * SobolevH1.toLp φ x
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :
    ∃ g : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiffOn ℝ 2 g (ball 0 1) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, 0 ≤ g y) ∧
      (g =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin m)) 1)]
        fun y ↦ stereoChartWeight m y * SobolevH1.toLp u (equatorialStereoInv v y)) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        -Δ g y = subcriticalForcing m p s lam g y) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  obtain ⟨T, hTsmooth, hTval⟩ := exists_stereoChartCLM_ball hm v 2
  let Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball 0 2, isOpen_ball⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball 0 1, isOpen_ball⟩
  have hB₁Ω : B₁ ≤ Ω := ball_subset_ball one_le_two
  let w_rep : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    MeasureTheory.preciseRepresentative volume (W1p.value (T u))
  have hw_u2 : w_rep =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 2)]
      fun y ↦ stereoChartWeight (d + 1) y * SobolevH1.toLp u (equatorialStereoInv v y) :=
    (W1p.ae_eq_preciseRepresentative (T u)).symm.trans (hTval u)
  have hweak : ∀ φ : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (T u) (φ : W1p volume Ω 2) =
        ∫ y in Ω, subcriticalForcing (d + 1) p s lam w_rep y * W1p.value (φ : W1p volume Ω 2) y :=
    energyFormH1_stereoChart_eq_setIntegral hm hp1 v 2 hu0 hu_lp hPDE T hTsmooth hw_u2
  have hf_r : MemLp (subcriticalForcing (d + 1) p s lam w_rep) (d + 1 : ℝ≥0)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
    have h1 := memLp_subcriticalForcing_ball hm (s := s) (lam := lam) hp1 v 2 hu_lp hw_u2
      (r := ((d + 1 : ℕ) : ℝ)) (by exact_mod_cast (show 1 ≤ d + 1 by omega))
    have heq_r : ENNReal.ofReal ((d + 1 : ℕ) : ℝ) = ((d + 1 : ℝ≥0) : ℝ≥0∞) := by
      rw [← NNReal.coe_natCast (d + 1), ENNReal.ofReal_coe_nnreal]; push_cast; rfl
    rwa [heq_r] at h1
  have hf_2 : MemLp (subcriticalForcing (d + 1) p s lam w_rep) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
    change MemLp (subcriticalForcing (d + 1) p s lam w_rep) 2 (volume.restrict (ball 0 2))
    simpa only [ENNReal.ofReal_ofNat] using
      memLp_subcriticalForcing_ball hm (s := s) (lam := lam) hp1 v 2 hu_lp hw_u2 one_le_two
  obtain ⟨α_dg, _, hα_dg, hα_dg1, -, hDG⟩ :=
    exists_holderOnWith_preciseRepresentative_of_memLp
      (ι := Fin (d + 1)) (mu := volume) (lam := 1) (Lam := 1) (r := (d + 1 : ℝ≥0))
      (by exact_mod_cast (show 1 < d + 1 by omega))
      (by simp only [Fintype.card_fin]; push_cast; linarith)
  have hthick : cthickening (1 / 2) (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [cthickening_ball (by norm_num) one_pos]; exact closedBall_subset_ball (by norm_num)
  have hw_hold_dg := hDG (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const
    hf_r hweak (by norm_num : (0 : ℝ) < 1 / 2) hthick
  have hw_cont : ContinuousOn w_rep (ball 0 1) := hw_hold_dg.continuousOn hα_dg
  have hw_u1 : w_rep =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)]
      fun y ↦ stereoChartWeight (d + 1) y * SobolevH1.toLp u (equatorialStereoInv v y) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball one_le_two) hw_u2
  have hw_nonneg : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, 0 ≤ w_rep y := by
    have hu0_eucl : ∀ᵐ y : EuclideanSpace ℝ (Fin (d + 1)),
        0 ≤ SobolevH1.toLp u (equatorialStereoInv v y) := by
      have hmeas_w : Measurable (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
          ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ (d + 1))) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
            fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow (d + 1)).measurable
      have hmp : MeasurePreserving (equatorialStereoInv (n := d + 1) v)
          ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).withDensity
            (fun y ↦ ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ (d + 1))))
          (riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1)) :=
        ⟨(contMDiff_equatorialStereoInv (m := 0) v).continuous.measurable,
          map_withDensity_equatorialStereoInv (by omega) v⟩
      exact ((ae_withDensity_iff hmeas_w).1 (hmp.quasiMeasurePreserving.ae hu0)).mono fun y hy ↦
        hy (ne_of_gt (ENNReal.ofReal_pos.2 (by positivity)))
    have hae_min : (fun y ↦ min (w_rep y) 0) =ᵐ[volume.restrict (ball 0 1)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hw_u1, ae_restrict_of_ae hu0_eucl] with y hwy huy
      exact min_eq_right (hwy.symm ▸ mul_nonneg (stereoChartWeight_pos y).le huy)
    intro y hy
    exact min_eq_right_iff.1 (Measure.eqOn_open_of_ae_eq hae_min isOpen_ball
      (hw_cont.inf continuousOn_const) continuousOn_const hy)
  have hw_hold_rep : HolderOnWith _ α_dg w_rep (ball 0 1) := hw_hold_dg
  obtain ⟨β, K_f, hβ_pos, hβ_lt1, hforcing_hold⟩ :=
    exists_holderOnWith_subcriticalForcing_ball hp1 hα_dg hw_nonneg hw_hold_rep
  obtain ⟨hw_c2, hΔw⟩ := contDiffOn_preciseRepresentative_and_neg_laplacian_eq
    (n := d) hβ_pos hβ_lt1 hf_2 hweak hB₁Ω
    (fun y hy ↦ ⟨ball 0 1, isOpen_ball.mem_nhds hy, K_f, hforcing_hold⟩)
  exact ⟨w_rep, hw_c2, hw_nonneg, hw_u1, hΔw⟩

/-- Classical Laplace–Beltrami PDE `-Δ u_rep + s u_rep = lam u_rep^p` on `Sᵐ` (`2 ≤ m`) from the
weak `H¹` equation for any `C²` representative `u_rep`. -/
private theorem classical_subcritical_pde_of_weak_pde_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] {p s lam : ℝ} (hp1 : 1 < p)
    {u : SobolevH1 (𝓡 m) (sphere (0 : E) 1)}
    (hPDE : ∀ φ : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
      SobolevH1.dirichletForm u φ +
          s * ∫ x, SobolevH1.toLp u x * SobolevH1.toLp φ x
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        lam * ∫ x, (SobolevH1.toLp u x) ^ p * SobolevH1.toLp φ x
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1))
    {u_rep : sphere (0 : E) 1 → ℝ} (hu_rep_c2 : ContMDiff (𝓡 m) 𝓘(ℝ) 2 u_rep)
    (hu_rep_ae : SobolevH1.toLp u =ᵐ[riemannianVolume (𝓡 m) (sphere (0 : E) 1)] u_rep)
    (x : sphere (0 : E) 1) :
    -Manifold.laplaceBeltrami (𝓡 m) u_rep x + s * u_rep x = lam * (u_rep x) ^ p := by
  let R_err : sphere (0 : E) 1 → ℝ :=
    fun z ↦ -Manifold.laplaceBeltrami (𝓡 m) u_rep z + s * u_rep z - lam * (u_rep z) ^ p
  have hpow_c : Continuous (fun z ↦ (u_rep z) ^ p) :=
    Continuous.rpow_const hu_rep_c2.continuous fun _ ↦ Or.inr (by linarith)
  have hR_cont : Continuous R_err :=
    ((Manifold.continuous_laplaceBeltrami hu_rep_c2).neg.add
      (continuous_const.mul hu_rep_c2.continuous)).sub (continuous_const.mul hpow_c)
  have hR_int_zero : ∀ g_test : sphere (0 : E) 1 → ℝ,
      ContMDiff (𝓡 m) 𝓘(ℝ) ∞ g_test → HasCompactSupport g_test →
      ∫ z, g_test z • R_err z ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) = 0 := by
    intro g_test hg_smooth _
    let φ_sm : C^∞⟮𝓡 m, sphere (0 : E) 1; ℝ⟯ := ⟨g_test, hg_smooth⟩
    have hpde_φ := hPDE (SobolevH1.ofSmooth φ_sm)
    have hφ_ae := SobolevH1.toLp_ofSmooth_ae_eq φ_sm
    rw [SobolevH1.dirichletForm_ofSmooth_right] at hpde_φ
    have h_lap : ∫ z, SobolevH1.toLp u z * -Manifold.laplaceBeltrami (𝓡 m) φ_sm z
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        ∫ z, -Manifold.laplaceBeltrami (𝓡 m) u_rep z * g_test z
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
      have h1 : ∫ z, SobolevH1.toLp u z * -Manifold.laplaceBeltrami (𝓡 m) φ_sm z
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
          ∫ z, u_rep z * -Manifold.laplaceBeltrami (𝓡 m) g_test z
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
        integral_congr_ae (hu_rep_ae.mono fun z hz ↦ by dsimp only [φ_sm]; rw [hz]; rfl)
      have hgreen := Manifold.integral_mul_laplaceBeltrami_right_eq_left
        hu_rep_c2 (HasCompactSupport.of_compactSpace _) (hg_smooth.of_le (by simp))
      have h2 : ∫ z, u_rep z * -Manifold.laplaceBeltrami (𝓡 m) g_test z
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
          -(∫ z, u_rep z * Manifold.laplaceBeltrami (𝓡 m) g_test z
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) := by
        rw [← integral_neg]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
      have h3 : -(∫ z, Manifold.laplaceBeltrami (𝓡 m) u_rep z * g_test z
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) =
          ∫ z, -Manifold.laplaceBeltrami (𝓡 m) u_rep z * g_test z
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
        rw [← integral_neg]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
      rw [h1, h2, hgreen, h3]
    have hc1 : ∫ z, SobolevH1.toLp u z * SobolevH1.toLp (SobolevH1.ofSmooth φ_sm) z
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        ∫ z, u_rep z * g_test z ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_rep_ae, hφ_ae] with z huz hφz
      dsimp only [φ_sm] at hφz ⊢; rw [huz, hφz]; rfl
    have hc2 : ∫ z, (SobolevH1.toLp u z) ^ p * SobolevH1.toLp (SobolevH1.ofSmooth φ_sm) z
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        ∫ z, (u_rep z) ^ p * g_test z ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_rep_ae, hφ_ae] with z huz hφz
      dsimp only [φ_sm] at hφz ⊢; rw [huz, hφz]; rfl
    rw [h_lap, hc1, hc2, ← integral_const_mul s, ← integral_const_mul lam] at hpde_φ
    have hi1 : Integrable (fun z ↦ -Manifold.laplaceBeltrami (𝓡 m) u_rep z * g_test z)
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
      ((Manifold.continuous_laplaceBeltrami hu_rep_c2).neg.mul
        hg_smooth.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun z ↦ s * (u_rep z * g_test z))
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
      (continuous_const.mul (hu_rep_c2.continuous.mul
        hg_smooth.continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi3 : Integrable (fun z ↦ lam * ((u_rep z) ^ p * g_test z))
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
      (continuous_const.mul (hpow_c.mul hg_smooth.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi12 : Integrable (fun z ↦ -Manifold.laplaceBeltrami (𝓡 m) u_rep z * g_test z +
          s * (u_rep z * g_test z)) (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) := hi1.add hi2
    have hsub0 : ∫ z, ((-Manifold.laplaceBeltrami (𝓡 m) u_rep z * g_test z +
          s * (u_rep z * g_test z)) - lam * ((u_rep z) ^ p * g_test z))
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) = 0 := by
      rw [integral_sub hi12 hi3, integral_add hi1 hi2]; linarith
    rw [← hsub0]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only [R_err, smul_eq_mul]; ring)
  have hR_ae0 : R_err =ᵐ[riemannianVolume (𝓡 m) (sphere (0 : E) 1)] 0 :=
    ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 m)
      (hR_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).locallyIntegrable hR_int_zero
  have hx := congrFun (Measure.eq_of_ae_eq hR_ae0 hR_cont continuous_const) x
  dsimp only [R_err, Pi.zero_apply] at hx; linarith

/-- Classical Euclidean Poisson equation `-Δ w_v = subcriticalForcing ...` on all of `ℝᵐ` for any
nonnegative `C²` solution `u_rep` on `Sᵐ` (`2 ≤ m`). -/
private theorem neg_laplacian_stereoChartWeight_mul_comp_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) {p s lam : ℝ} (hp1 : 1 < p)
    {u_rep : sphere (0 : E) 1 → ℝ} (hu_rep_c2 : ContMDiff (𝓡 m) 𝓘(ℝ) 2 u_rep)
    (hu_rep_nonneg : ∀ x, 0 ≤ u_rep x)
    (hu_rep_pde : ∀ x : sphere (0 : E) 1,
      -Manifold.laplaceBeltrami (𝓡 m) u_rep x + s * u_rep x = lam * (u_rep x) ^ p)
    (v : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin m)) :
    -Δ (fun z ↦ stereoChartWeight m z * u_rep (equatorialStereoInv v z)) y =
      subcriticalForcing m p s lam
        (fun z ↦ stereoChartWeight m z * u_rep (equatorialStereoInv v z)) y := by
  let w_v : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun z ↦ stereoChartWeight m z * u_rep (equatorialStereoInv v z)
  have hw_v_c2 : ContDiff ℝ 2 w_v :=
    (contDiff_stereoChartWeight m (k := 2)).mul
      (hu_rep_c2.comp (contMDiff_equatorialStereoInv v)).contDiff
  let D_err : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun z ↦ -Δ w_v z - subcriticalForcing m p s lam w_v z
  have hfor_c : Continuous (subcriticalForcing m p s lam w_v) := by
    unfold subcriticalForcing
    have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
        lam * (2 / (1 + ‖z‖ ^ 2)) ^ m * (stereoChartWeight m z) ^ (-(p + 1))) :=
      (continuous_const.mul ((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        fun z ↦ ne_of_gt (by positivity : 0 < 1 + ‖z‖ ^ 2)).pow m)).mul
        (Continuous.rpow_const (contDiff_stereoChartWeight m (k := ∞)).continuous
          fun z ↦ Or.inl (stereoChartWeight_pos z).ne')
    have hc2 : Continuous (fun z ↦ (max (w_v z) 0) ^ p) :=
      Continuous.rpow_const (hw_v_c2.continuous.max continuous_const) fun _ ↦ Or.inr (by linarith)
    have hc3 : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ (2 / (1 + ‖z‖ ^ 2)) ^ 2) :=
      (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        fun z ↦ ne_of_gt (by positivity : 0 < 1 + ‖z‖ ^ 2)).pow 2
    exact (hc1.mul hc2).add ((continuous_const.mul hc3).mul hw_v_c2.continuous)
  have hD_cont : Continuous D_err := hw_v_c2.continuous_laplacian.neg.sub hfor_c
  have hD_int_zero : ∀ ψ : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ z, ψ z • D_err z = 0 := by
    intro ψ hψ_sm hψ_supp
    have hibp : ∫ z, ψ z * (-Δ w_v z) = ∫ z, ⟪∇ w_v z, ∇ ψ z⟫_ℝ := by
      rw [integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
        hw_v_c2 (hψ_sm.of_le (by simp)) hψ_supp, ← integral_neg]
      exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    let φ_S : sphere (0 : E) 1 → ℝ := stereoPullbackWeight v ψ
    have hφ_S_sm : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ φ_S :=
      contMDiff_stereoPullbackWeight v hψ_sm hψ_supp
    have hconf := integral_inner_gradient_stereoChartWeight_mul_eq hm v
      (hu_rep_c2.of_le (by simp)) (hψ_sm.of_le (by simp)) hψ_supp
    have hgreen_S : ∫ x, ⟪Manifold.mgradient (𝓡 m) u_rep x, Manifold.mgradient (𝓡 m) φ_S x⟫_ℝ
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        ∫ x, -Manifold.laplaceBeltrami (𝓡 m) u_rep x * φ_S x
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
      have hg1 := Manifold.integral_mul_laplaceBeltrami
        (hφ_S_sm.of_le (by simp)) (HasCompactSupport.of_compactSpace _) hu_rep_c2
      have hsymm : ∫ x, ⟪Manifold.mgradient (𝓡 m) u_rep x, Manifold.mgradient (𝓡 m) φ_S x⟫_ℝ
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
          ∫ x, ⟪Manifold.mgradient (𝓡 m) φ_S x, Manifold.mgradient (𝓡 m) u_rep x⟫_ℝ
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
        integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)
      rw [hsymm, ← neg_neg (∫ x, ⟪Manifold.mgradient (𝓡 m) φ_S x, _⟫_ℝ ∂_), ← hg1, ← integral_neg]
      exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    have hi_g1 : Integrable
        (fun x ↦ ⟪Manifold.mgradient (𝓡 m) u_rep x, Manifold.mgradient (𝓡 m) φ_S x⟫_ℝ)
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
      (Manifold.continuous_inner_mgradient (hu_rep_c2.of_le (by simp))
        (hφ_S_sm.of_le (by simp))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_g2 : Integrable (fun x ↦ ((m : ℝ) * (m - 2) / 4) * u_rep x * φ_S x)
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
      ((continuous_const.mul hu_rep_c2.continuous).mul
        hφ_S_sm.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_lap : Integrable (fun x ↦ -Manifold.laplaceBeltrami (𝓡 m) u_rep x * φ_S x)
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
      ((Manifold.continuous_laplaceBeltrami hu_rep_c2).neg.mul
        hφ_S_sm.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlhs_eq_for : ∫ z, ψ z * (-Δ w_v z) =
        ∫ z, ψ z * subcriticalForcing m p s lam w_v z := by
      rw [hibp]
      change (∫ z, ⟪∇ (fun y ↦ stereoChartWeight m y * u_rep (equatorialStereoInv v y)) z,
        ∇ ψ z⟫_ℝ) = _
      rw [hconf, integral_add hi_g1 hi_g2, hgreen_S, ← integral_add hi_lap hi_g2]
      have hpde_sub (x : sphere (0 : E) 1) :
          -Manifold.laplaceBeltrami (𝓡 m) u_rep x * φ_S x +
            ((m : ℝ) * (m - 2) / 4) * u_rep x * φ_S x =
          (lam * (u_rep x) ^ p + (((m : ℝ) * (m - 2) / 4) - s) * u_rep x) * φ_S x := by
        have hlap : -Manifold.laplaceBeltrami (𝓡 m) u_rep x = lam * (u_rep x) ^ p - s * u_rep x :=
          by linarith [hu_rep_pde x]
        rw [hlap]; ring
      simp_rw [hpde_sub]
      rw [integral_comp_equatorialStereoInv (by omega) v]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      have hφ_z : φ_S (equatorialStereoInv v z) = ψ z / stereoChartWeight m z :=
        stereoPullbackWeight_equatorialStereoInv v ψ z
      have hfor_z := subcriticalForcing_mul_eq hm (p := p) (s := s) (lam := lam)
        (hu_rep_nonneg (equatorialStereoInv v z)) z (ψ z)
      have hw_z : subcriticalForcing m p s lam w_v z =
          subcriticalForcing m p s lam
            (fun _ ↦ stereoChartWeight m z * u_rep (equatorialStereoInv v z)) z := by
        simp only [subcriticalForcing, w_v]
      rw [hw_z, mul_comm (ψ z), hfor_z, hφ_z]; ring
    have hi_z1 : Integrable (fun z ↦ ψ z * (-Δ w_v z)) :=
      (hψ_sm.continuous.mul hw_v_c2.continuous_laplacian.neg).integrable_of_hasCompactSupport
        hψ_supp.mul_right
    have hi_z2 : Integrable (fun z ↦ ψ z * subcriticalForcing m p s lam w_v z) :=
      (hψ_sm.continuous.mul hfor_c).integrable_of_hasCompactSupport hψ_supp.mul_right
    have hdiff : ∫ z, (ψ z * (-Δ w_v z) - ψ z * subcriticalForcing m p s lam w_v z) = 0 := by
      rw [integral_sub hi_z1 hi_z2, hlhs_eq_for, sub_self]
    rw [← hdiff]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only [D_err, smul_eq_mul]; ring)
  have hD_ae0 : D_err =ᵐ[volume] 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hD_cont.locallyIntegrable hD_int_zero
  have hy := congrFun (Measure.eq_of_ae_eq hD_ae0 hD_cont continuous_const) y
  dsimp only [D_err, Pi.zero_apply] at hy; linarith

/-- Hopf's strong minimum principle on `Sᵐ` (`2 ≤ m`) via conformal pullback across two poles. -/
private theorem eq_zero_or_forall_pos_of_subcritical_pde_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) {p s lam : ℝ}
    (hp1 : 1 < p) {u_rep : sphere (0 : E) 1 → ℝ} (hu_c2 : ContMDiff (𝓡 m) 𝓘(ℝ) 2 u_rep)
    (hu_nonneg : ∀ x, 0 ≤ u_rep x)
    (hΔ_chart : ∀ (v : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin m)),
      -Δ (fun z ↦ stereoChartWeight m z * u_rep (equatorialStereoInv v z)) y =
        subcriticalForcing m p s lam
          (fun z ↦ stereoChartWeight m z * u_rep (equatorialStereoInv v z)) y) :
    (∀ x, u_rep x = 0) ∨ (∀ x, 0 < u_rep x) := by
  by_cases hpos : ∀ x, 0 < u_rep x
  · exact Or.inr hpos
  · left; push Not at hpos; obtain ⟨x₀, hx₀_le⟩ := hpos
    have hx₀_eq : u_rep x₀ = 0 := le_antisymm hx₀_le (hu_nonneg x₀)
    have hzero_compl : ∀ (v x₁ : sphere (0 : E) 1), x₁ ≠ v → u_rep x₁ = 0 →
        ∀ x : sphere (0 : E) 1, x ≠ v → u_rep x = 0 := by
      intro v x₁ hx₁v hx₁0
      set w : EuclideanSpace ℝ (Fin m) → ℝ :=
        fun z ↦ stereoChartWeight m z * u_rep (equatorialStereoInv v z)
      have hw_c2 : ContDiff ℝ 2 w :=
        (contDiff_stereoChartWeight m (k := 2)).mul
          (hu_c2.comp (contMDiff_equatorialStereoInv v)).contDiff
      have hw_nonneg : ∀ z, 0 ≤ w z := fun z ↦ mul_nonneg (stereoChartWeight_pos z).le (hu_nonneg _)
      set y₁ : EuclideanSpace ℝ (Fin m) := (2⁻¹ : ℝ) • stereographic' m v x₁
      have hwy₁ : w y₁ = 0 := by
        dsimp only [w]; rw [equatorialStereoInv_half_smul_stereographic' hx₁v, hx₁0, mul_zero]
      set c_pos : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦
        |lam| * (2 / (1 + ‖z‖ ^ 2)) ^ m * (stereoChartWeight m z) ^ (-(p + 1)) * (w z) ^ (p - 1) +
          |((m : ℝ) * (m - 2) / 4) - s| * (2 / (1 + ‖z‖ ^ 2)) ^ 2
      have hc_cont : Continuous c_pos := by
        have hcK : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
            |lam| * (2 / (1 + ‖z‖ ^ 2)) ^ m * (stereoChartWeight m z) ^ (-(p + 1))) :=
          (continuous_const.mul ((continuous_const.div (continuous_const.add
            (continuous_norm.pow 2)) fun z ↦ ne_of_gt (by positivity : 0 < 1 + ‖z‖ ^ 2)).pow m)).mul
            (Continuous.rpow_const (contDiff_stereoChartWeight m (k := ∞)).continuous
              fun z ↦ Or.inl (stereoChartWeight_pos z).ne')
        have hcw_pow : Continuous (fun z ↦ (w z) ^ (p - 1)) :=
          Continuous.rpow_const hw_c2.continuous fun _ ↦ Or.inr (by linarith)
        have hcden : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ (2 / (1 + ‖z‖ ^ 2)) ^ 2) :=
          (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
            fun z ↦ ne_of_gt (by positivity : 0 < 1 + ‖z‖ ^ 2)).pow 2
        exact (hcK.mul hcw_pow).add (continuous_const.mul hcden)
      have hc_nonneg : ∀ z, 0 ≤ c_pos z := fun z ↦ add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity))
          (Real.rpow_nonneg (stereoChartWeight_pos z).le _)) (Real.rpow_nonneg (hw_nonneg z) _))
        (mul_nonneg (abs_nonneg _) (by positivity))
      have hsuper : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin m))),
          Δ w z + fderiv ℝ w z 0 ≤ c_pos z * w z := fun z _ ↦ by
        rw [ContinuousLinearMap.map_zero, add_zero]
        have hΔz := hΔ_chart v z
        have hfor : -subcriticalForcing m p s lam w z ≤ c_pos z * w z := by
          unfold subcriticalForcing; rw [max_eq_left (hw_nonneg z)]
          have hw_pow : (w z) ^ p = (w z) ^ (p - 1) * w z := by
            rcases eq_or_lt_of_le (hw_nonneg z) with hz0 | hz_pos
            · rw [← hz0, Real.zero_rpow (by linarith), mul_zero]
            · rw [← Real.rpow_add_one hz_pos.ne' (p - 1)]; congr 1; ring
          rw [hw_pow]
          have h1 : -(lam * (2 / (1 + ‖z‖ ^ 2)) ^ m * (stereoChartWeight m z) ^ (-(p + 1)) *
                ((w z) ^ (p - 1) * w z)) ≤
              |lam| * (2 / (1 + ‖z‖ ^ 2)) ^ m * (stereoChartWeight m z) ^ (-(p + 1)) *
                (w z) ^ (p - 1) * w z := by
            have hmul := mul_le_mul_of_nonneg_right (neg_le_abs lam)
              (mul_nonneg (mul_nonneg (by positivity : 0 ≤ (2 / (1 + ‖z‖ ^ 2)) ^ m)
                (Real.rpow_nonneg (stereoChartWeight_pos z).le (-(p + 1))))
                (mul_nonneg (Real.rpow_nonneg (hw_nonneg z) (p - 1)) (hw_nonneg z)))
            linarith
          have h2 : -((((m : ℝ) * (m - 2) / 4) - s) * (2 / (1 + ‖z‖ ^ 2)) ^ 2 * w z) ≤
              |((m : ℝ) * (m - 2) / 4) - s| * (2 / (1 + ‖z‖ ^ 2)) ^ 2 * w z := by
            have hmul := mul_le_mul_of_nonneg_right (neg_le_abs (((m : ℝ) * (m - 2) / 4) - s))
              (mul_nonneg (by positivity : 0 ≤ (2 / (1 + ‖z‖ ^ 2)) ^ 2) (hw_nonneg z))
            linarith
          dsimp only [c_pos]; linarith
        linarith
      have heq_const := TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
        isOpen_univ (mem_univ y₁) isPreconnected_univ (fun z _ ↦ hw_c2.contDiffAt)
        (fun z _ ↦ hc_nonneg z) (fun z _ ↦ (hc_cont.continuousAt).tendsto.isBoundedUnder_le)
        (fun _ _ ↦ isBoundedUnder_const) hsuper hwy₁.le (fun z _ ↦ hwy₁.symm ▸ hw_nonneg z)
      intro x hxv
      set y := (2⁻¹ : ℝ) • stereographic' m v x
      have hwy : w y = 0 := by simpa only [Function.const_apply, hwy₁] using heq_const (mem_univ y)
      dsimp only [w] at hwy; rw [equatorialStereoInv_half_smul_stereographic' hxv] at hwy
      exact (mul_eq_zero.1 hwy).resolve_left (stereoChartWeight_pos y).ne'
    have hx₀_neg : x₀ ≠ -x₀ := ne_neg_of_mem_unit_sphere ℝ x₀
    have hzero_not_neg := hzero_compl (-x₀) x₀ hx₀_neg hx₀_eq
    intro x
    by_cases hx : x ≠ -x₀
    · exact hzero_not_neg x hx
    · push Not at hx; subst hx
      let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, by omega⟩ 1
      let z := equatorialStereoInv (-x₀) e₀
      have hz0 : u_rep z = 0 := hzero_not_neg z (equatorialStereoInv_ne (-x₀) e₀)
      have hz_ne_x₀ : z ≠ x₀ := fun hzx₀ ↦ by
        have heq_Φ : equatorialStereoInv (n := m) (-x₀) e₀ =
            equatorialStereoInv (n := m) (-x₀) 0 := by
          change z = _; rw [hzx₀, equatorialStereoInv_apply, smul_zero]
          have hst : stereographic' m (-x₀) x₀ = 0 := by
            simpa only [neg_neg] using stereographic'_apply_neg (n := m) (-x₀)
          rw [← hst, (stereographic' m (-x₀)).left_inv (by simpa using hx₀_neg)]
        have hinj : e₀ = 0 := equatorialStereoInv_injective (-x₀) heq_Φ
        have hnorm1 : ‖e₀‖ = 1 := by simp [e₀]
        rw [hinj, norm_zero] at hnorm1; norm_num at hnorm1
      exact hzero_compl x₀ z hz_ne_x₀ hz0 (-x₀) hx₀_neg.symm

/-- **Full `C^∞` elliptic regularity and strict positivity (`2 ≤ m`)** for nonzero nonnegative weak
solutions of `D(u, φ) + s ∫ u φ dV = λ₀ ∫ u^p φ dV` with `1 < p`, `(m - 2) * p < m + 2`, and
`0 < λ₀`. -/
theorem exists_smooth_pos_of_subcritical_weak_pde_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) {p s lam : ℝ} (hp1 : 1 < p)
    (hp_sub : (m - 2 : ℝ) * p < m + 2) (hlam : 0 < lam)
    {u : SobolevH1 (𝓡 m) (sphere (0 : E) 1)} (hu_ne : u ≠ 0)
    (hu0 : ∀ᵐ x ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1), 0 ≤ SobolevH1.toLp u x)
    (hPDE : ∀ φ : SobolevH1 (𝓡 m) (sphere (0 : E) 1),
      SobolevH1.dirichletForm u φ +
          s * ∫ x, SobolevH1.toLp u x * SobolevH1.toLp φ x
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        lam * ∫ x, (SobolevH1.toLp u x) ^ p * SobolevH1.toLp φ x
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :
    ∃ u_rep : sphere (0 : E) 1 → ℝ,
      ContMDiff (𝓡 m) 𝓘(ℝ) ∞ u_rep ∧
      (SobolevH1.toLp u =ᵐ[riemannianVolume (𝓡 m) (sphere (0 : E) 1)] u_rep) ∧
      (∀ x : sphere (0 : E) 1, 0 < u_rep x) ∧
      (∀ x : sphere (0 : E) 1,
        -Manifold.laplaceBeltrami (𝓡 m) u_rep x + s * u_rep x = lam * (u_rep x) ^ p) := by
  have hu_lp := memLp_forall_of_subcritical_weak_pde_sphere hm hp1 hp_sub hlam hu0 hPDE
  choose g hg_c2 hg_nonneg hg_ae _ using
    fun v : sphere (0 : E) 1 ↦ exists_contDiffOn_two_stereoChart_ball hm hp1 v hu0 hu_lp hPDE
  let ψ_inv (v x : sphere (0 : E) 1) : EuclideanSpace ℝ (Fin m) := (2⁻¹ : ℝ) • stereographic' m v x
  let O_cap (v : sphere (0 : E) 1) : Set (sphere (0 : E) 1) :=
    {x : sphere (0 : E) 1 | x ≠ v ∧ ψ_inv v x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1}
  have hO_open (v : sphere (0 : E) 1) : IsOpen (O_cap v) :=
    (((stereographic' m v).continuousOn.const_smul (2⁻¹ : ℝ)).mono
      (by simp [stereographic'_source])).isOpen_inter_preimage isOpen_compl_singleton isOpen_ball
  have hneg_mem_O (q : sphere (0 : E) 1) : q ∈ O_cap (-q) := by
    refine ⟨ne_neg_of_mem_unit_sphere ℝ q, ?_⟩
    have hst : stereographic' m (-q) q = 0 := by
      simpa only [neg_neg] using stereographic'_apply_neg (n := m) (-q)
    dsimp only [ψ_inv]; rw [hst, smul_zero]; exact mem_ball_self one_pos
  let loc_u (v x : sphere (0 : E) 1) : ℝ := g v (ψ_inv v x) / stereoChartWeight m (ψ_inv v x)
  have hloc_c2 (v : sphere (0 : E) 1) : ContMDiffOn (𝓡 m) 𝓘(ℝ) 2 (loc_u v) (O_cap v) := by
    have hst_c2 : ContMDiffOn (𝓡 m) (𝓡 m) 2 (stereographic' m v) {v}ᶜ := by
      have hm_c := contMDiffOn_chart (I := 𝓡 m) (n := ∞) (x := -v)
      rw [TauCeti.chartAt_sphere, neg_neg] at hm_c
      exact (hm_c.of_le (by simp)).mono (by simp)
    have hψ_c2 : ContMDiffOn (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 2 (ψ_inv v) (O_cap v) :=
      ((ContinuousLinearMap.lsmul ℝ ℝ (2⁻¹ : ℝ)).contDiff.contMDiff).comp_contMDiffOn
        (hst_c2.mono fun _ hx ↦ hx.1)
    exact ((hg_c2 v).contMDiffOn.comp hψ_c2 fun _ hx ↦ hx.2).div₀
      (((contDiff_stereoChartWeight m (k := 2)).contMDiff).comp_contMDiffOn hψ_c2)
      fun _ _ ↦ (stereoChartWeight_pos _).ne'
  have hloc_ae (v : sphere (0 : E) 1) :
      SobolevH1.toLp u =ᵐ[(riemannianVolume (𝓡 m) (sphere (0 : E) 1)).restrict (O_cap v)]
        loc_u v := by
    have hmp : MeasurePreserving (equatorialStereoInv (n := m) v)
        ((volume : Measure (EuclideanSpace ℝ (Fin m))).withDensity
          (fun y ↦ ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ m)))
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) :=
      ⟨(contMDiff_equatorialStereoInv (n := m) (m := 0) v).continuous.measurable,
        map_withDensity_equatorialStereoInv (by omega) v⟩
    rw [EventuallyEq, ae_restrict_iff' (hO_open v).measurableSet, ae_iff]
    set S_bad := {x : sphere (0 : E) 1 | ¬(x ∈ O_cap v → SobolevH1.toLp u x = loc_u v x)}
    set E_bad := {y : EuclideanSpace ℝ (Fin m) |
        y ∈ ball 0 1 ∧ g v y ≠ stereoChartWeight m y * SobolevH1.toLp u (equatorialStereoInv v y)}
    have hE_null : volume E_bad = 0 := by
      have h1 := hg_ae v
      rw [EventuallyEq, ae_restrict_iff' isOpen_ball.measurableSet, ae_iff] at h1
      exact measure_mono_null (fun y ⟨hy1, hy2⟩ ↦ fun himp ↦ hy2 (himp hy1)) h1
    have hS_sub_img : S_bad ⊆ equatorialStereoInv v '' toMeasurable volume E_bad := by
      intro x hx
      simp only [S_bad, mem_ofPred_eq, Classical.not_imp] at hx
      obtain ⟨hxO, hne⟩ := hx
      refine ⟨ψ_inv v x, subset_toMeasurable volume E_bad ⟨hxO.2, ?_⟩,
        equatorialStereoInv_half_smul_stereographic' hxO.1⟩
      intro hgy; apply hne
      dsimp only [loc_u]
      rw [equatorialStereoInv_half_smul_stereographic' hxO.1] at hgy
      rw [hgy, mul_div_cancel_left₀ _ (stereoChartWeight_pos _).ne']
    refine measure_mono_null hS_sub_img ?_
    have hmeas_img := (measurableEmbedding_equatorialStereoInv v).measurableSet_image.2
      (measurableSet_toMeasurable volume E_bad)
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable hmeas_img,
      (measurableEmbedding_equatorialStereoInv v).injective.preimage_image,
      withDensity_apply _ (measurableSet_toMeasurable volume E_bad)]
    have htm_null : volume (toMeasurable volume E_bad) = 0 := by rw [measure_toMeasurable, hE_null]
    simp [Measure.restrict_eq_zero.2 htm_null]
  let u_rep (q : sphere (0 : E) 1) : ℝ := loc_u (-q) q
  have hu_rep_eq_loc (v : sphere (0 : E) 1) : EqOn u_rep (loc_u v) (O_cap v) := fun q hq ↦ by
    have h_inter_open : IsOpen (O_cap (-q) ∩ O_cap v) := (hO_open (-q)).inter (hO_open v)
    have hae_l := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left (s := O_cap (-q)) (t := O_cap v)) (hloc_ae (-q))
    have hae_r := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_right (s := O_cap (-q)) (t := O_cap v)) (hloc_ae v)
    have hae_eq : loc_u (-q) =ᵐ[(riemannianVolume (𝓡 m) (sphere (0 : E) 1)).restrict
        (O_cap (-q) ∩ O_cap v)] loc_u v := by
      filter_upwards [hae_l, hae_r] with x h1 h2; exact h1.symm.trans h2
    exact Measure.eqOn_open_of_ae_eq hae_eq h_inter_open
      ((hloc_c2 (-q)).continuousOn.mono inter_subset_left)
      ((hloc_c2 v).continuousOn.mono inter_subset_right) ⟨hneg_mem_O q, hq⟩
  have hu_rep_c2 : ContMDiff (𝓡 m) 𝓘(ℝ) 2 u_rep := fun q ↦
    ((hloc_c2 (-q)).congr (hu_rep_eq_loc (-q))).contMDiffAt ((hO_open (-q)).mem_nhds (hneg_mem_O q))
  have hu_rep_ae : SobolevH1.toLp u =ᵐ[riemannianVolume (𝓡 m) (sphere (0 : E) 1)] u_rep := by
    rw [EventuallyEq, ae_iff]
    refine measure_null_of_locally_null _ fun q _ ↦ ?_
    refine ⟨{x | ¬SobolevH1.toLp u x = u_rep x} ∩ O_cap (-q),
      inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((hO_open (-q)).mem_nhds (hneg_mem_O q))), ?_⟩
    have h1 := hloc_ae (-q)
    rw [EventuallyEq, ae_restrict_iff' (hO_open (-q)).measurableSet, ae_iff] at h1
    refine measure_mono_null (fun x hx_inter ↦ ?_) h1
    change ¬(x ∈ O_cap (-q) → SobolevH1.toLp u x = loc_u (-q) x)
    intro h_imp
    exact hx_inter.1 ((h_imp hx_inter.2).trans (hu_rep_eq_loc (-q) hx_inter.2).symm)
  have hu_rep_nonneg (q : sphere (0 : E) 1) : 0 ≤ u_rep q :=
    div_nonneg (hg_nonneg (-q) _ (hneg_mem_O q).2) (stereoChartWeight_pos _).le
  have hu_rep_pde : ∀ x : sphere (0 : E) 1,
      -Manifold.laplaceBeltrami (𝓡 m) u_rep x + s * u_rep x = lam * (u_rep x) ^ p :=
    classical_subcritical_pde_of_weak_pde_sphere hp1 hPDE hu_rep_c2 hu_rep_ae
  have hΔ_chart := neg_laplacian_stereoChartWeight_mul_comp_eq hm hp1 hu_rep_c2 hu_rep_nonneg
    hu_rep_pde
  have hu_pos : ∀ x : sphere (0 : E) 1, 0 < u_rep x := by
    rcases eq_zero_or_forall_pos_of_subcritical_pde_sphere hm hp1 hu_rep_c2 hu_rep_nonneg hΔ_chart
      with hzero | hpos
    · exfalso; apply hu_ne; refine SobolevH1.toLp_injective ?_
      rw [map_zero]; apply Lp.ext
      filter_upwards [hu_rep_ae, Lp.coeFn_zero ℝ 2 (riemannianVolume (𝓡 m) (sphere (0 : E) 1))]
        with x hx1 hx2
      rw [hx1, hzero x, hx2, Pi.zero_apply]
    · exact hpos
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hw_smooth : ∀ v : sphere (0 : E) 1,
      ContDiff ℝ ∞ (fun z ↦ stereoChartWeight (d + 1) z * u_rep (equatorialStereoInv v z)) := by
    intro v
    let w_v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
      fun z ↦ stereoChartWeight (d + 1) z * u_rep (equatorialStereoInv v z)
    have hw_pos : ∀ z, 0 < w_v z := fun z ↦ mul_pos (stereoChartWeight_pos z) (hu_pos _)
    have hK_sm : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦
        lam * (2 / (1 + ‖z‖ ^ 2)) ^ (d + 1) * (stereoChartWeight (d + 1) z) ^ (-(p + 1))) :=
      (contDiff_const.mul (((contDiff_const (c := (2 : ℝ))).div
        (contDiff_const.add (contDiff_norm_sq ℝ))
        fun z ↦ ne_of_gt (by positivity : 0 < 1 + ‖z‖ ^ 2)).pow (d + 1))).mul
        ((contDiff_stereoChartWeight (d + 1)).rpow_const_of_ne
          fun z ↦ (stereoChartWeight_pos z).ne')
    have hden_sm : ContDiff ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ (2 / (1 + ‖z‖ ^ 2)) ^ 2) :=
      ((contDiff_const (c := (2 : ℝ))).div (contDiff_const.add (contDiff_norm_sq ℝ))
        fun z ↦ ne_of_gt (by positivity : 0 < 1 + ‖z‖ ^ 2)).pow 2
    have hw_k : ∀ k : ℕ, ContDiff ℝ (k + 2 : ℕ) w_v := by
      intro k
      induction k with
      | zero =>
        exact (contDiff_stereoChartWeight (d + 1) (k := 2)).mul
          (hu_rep_c2.comp (contMDiff_equatorialStereoInv v)).contDiff
      | succ k ih =>
        have hrpow_sm : ContDiff ℝ (k + 2 : ℕ) (fun z ↦ (max (w_v z) 0) ^ p) := by
          have heq_fn : (fun z ↦ (max (w_v z) 0) ^ p) = fun z ↦ (w_v z) ^ p :=
            funext fun z ↦ by rw [max_eq_left (hw_pos z).le]
          rw [heq_fn]; exact ih.rpow_const_of_ne fun z ↦ (hw_pos z).ne'
        have hfor_sm : ContDiff ℝ (k + 2 : ℕ) (subcriticalForcing (d + 1) p s lam w_v) := by
          unfold subcriticalForcing
          exact ((hK_sm.of_le (by simp)).mul hrpow_sm).add
            ((contDiff_const.mul (hden_sm.of_le (by simp))).mul ih)
        rw [← contDiffOn_univ]
        exact SobolevH1.contDiffOn_add_two_of_neg_laplacian_eq (k + 1) isOpen_univ
          (ih.of_le (by exact_mod_cast Nat.le_add_left 2 k)).contDiffOn hfor_sm.contDiffOn
          fun z _ ↦ hΔ_chart v z
    exact contDiff_infty.2 fun k ↦ (hw_k k).of_le (by exact_mod_cast Nat.le_add_right k 2)
  have hu_top : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ u_rep := fun q ↦ by
    have hq_neg : q ≠ -q := ne_neg_of_mem_unit_sphere ℝ q
    have hst_sm : ContMDiffOn (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ (stereographic' (d + 1) (-q)) {-q}ᶜ := by
      have hm_c := contMDiffOn_chart (I := 𝓡 (d + 1)) (n := ∞) (x := -(-q))
      rw [TauCeti.chartAt_sphere, neg_neg] at hm_c; exact hm_c.mono (by simp)
    have hψ_sm : ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ (ψ_inv (-q))
        {-q}ᶜ :=
      ((ContinuousLinearMap.lsmul ℝ ℝ (2⁻¹ : ℝ)).contDiff.contMDiff).comp_contMDiffOn hst_sm
    have hquot_sm : ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ) ∞
        (fun x ↦ (stereoChartWeight (d + 1) (ψ_inv (-q) x) *
          u_rep (equatorialStereoInv (-q) (ψ_inv (-q) x))) /
            stereoChartWeight (d + 1) (ψ_inv (-q) x)) {-q}ᶜ :=
      ((hw_smooth (-q)).contMDiff.comp_contMDiffOn hψ_sm).div₀
        ((contDiff_stereoChartWeight (d + 1)).contMDiff.comp_contMDiffOn hψ_sm)
        fun _ _ ↦ (stereoChartWeight_pos _).ne'
    have heq : EqOn u_rep
        (fun x ↦ (stereoChartWeight (d + 1) (ψ_inv (-q) x) *
          u_rep (equatorialStereoInv (-q) (ψ_inv (-q) x))) /
            stereoChartWeight (d + 1) (ψ_inv (-q) x)) {-q}ᶜ := fun x hx ↦ by
      dsimp only [ψ_inv]
      rw [equatorialStereoInv_half_smul_stereographic' hx,
        mul_div_cancel_left₀ _ (stereoChartWeight_pos _).ne']
    exact (hquot_sm.congr heq).contMDiffAt (isOpen_compl_singleton.mem_nhds hq_neg)
  exact ⟨u_rep, hu_top, hu_rep_ae, hu_pos, hu_rep_pde⟩

end SubcriticalRegularity

end TauCeti.Yamabe

end
