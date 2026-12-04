module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.BoundaryLimits

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Riesz Factorization and `L¹(ℝ)` Boundary Convergence on `H¹(ℂ_{<a})`

This module establishes the classical Riesz square factorization and `L¹(ℝ)` horizontal boundary
convergence on `Complex.LeftHalfPlaneHardySpace a 1` (`H¹(ℂ_{<a})`), bridging the general `p > 0`
almost-everywhere boundary trace of `BoundaryLimits` to the `p ≥ 1` boundary Cauchy and Poisson
integral representations of `BoundaryRepresentations`:

1. **Riesz factorization on `H¹(ℂ_{<a})`** (`exists_hardyOne_square_factorization`):
   Every `Ψ : LeftHalfPlaneHardySpace a 1` decomposes on `leftHalfPlane a` as `Ψ s = F₁ s * F₂ s`
   with `F₁, F₂ : LeftHalfPlaneHardySpace a 2` satisfying
   `‖F₁‖ ^ 2 ≤ (leftHalfPlaneHardyENorm a 1 Ψ).toReal` and
   `‖F₂‖ ^ 2 ≤ (leftHalfPlaneHardyENorm a 1 Ψ).toReal`, obtained by shifting `Ψ` slightly into
   `ℂ_{<a}`, applying Blaschke–nonvanishing factorization on the unit disk via the Cayley
   transform, extracting holomorphic square roots on the simply connected half-plane `ℂ_{<a}`,
   and passing to locally uniformly convergent subsequences via Montel's theorem.
2. **`L¹(ℝ)` horizontal boundary convergence on `H¹(ℂ_{<a})`**
   (`tendsto_eLpNorm_vertical_sub_boundaryFunOne`):
   Writing `Ψ = F₁ * F₂` with `F₁, F₂ ∈ H²(ℂ_{<a})` and applying `H²(ℂ_{<a})` boundary `L²(ℝ)`
   convergence together with Cauchy–Schwarz yields
   `eLpNorm (fun y ↦ Ψ (σ + i y) - boundaryFun Ψ y) (ENNReal.ofReal 1) volume → 0` as `σ → a⁻`.

## Main declarations

* `Complex.LeftHalfPlaneHardySpace.exists_hardyOne_square_factorization`: Riesz decomposition of
  `Ψ ∈ H¹(ℂ_{<a})` as a product of two elements of `H²(ℂ_{<a})`.
* `Complex.LeftHalfPlaneHardySpace.tendsto_eLpNorm_vertical_sub_boundaryFunOne`: `L¹(ℝ)`
  convergence of vertical slices `Ψ (σ + i ·)` to `boundaryFun Ψ` as `σ → a⁻`.

## Source correspondence

Standalone reusable `H¹(ℂ_{<a})` Riesz factorization and `L¹(ℝ)` boundary convergence theory.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex
namespace LeftHalfPlaneHardySpace

private lemma nhdsLT_neBot'' (a : ℝ) : (𝓝[<] a).NeBot := nhdsWithin_Iio_neBot (le_refl a)

private lemma lintegral_enorm_rpow_le_of_eLpNorm_le' {f : ℝ → ℂ} {p : ℝ} {C : ℝ≥0∞}
    (hp : 0 < p) (hf : Continuous f) (hbd : eLpNorm f (ENNReal.ofReal p) volume ≤ C) :
    ∫⁻ y : ℝ, ‖f y‖ₑ ^ p ≤ C ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le] at hbd
  calc ∫⁻ y : ℝ, ‖f y‖ₑ ^ p
      = ((∫⁻ y : ℝ, ‖f y‖ₑ ^ p) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ C ^ p := ENNReal.rpow_le_rpow hbd hp.le

private lemma isInLeftHalfPlaneHardy_of_forall_vertical_le' {f : ℂ → ℂ} {a p M : ℝ}
    (hf : DifferentiableOn ℂ f (leftHalfPlane a))
    (hbd : ∀ {σ : ℝ}, σ < a →
      eLpNorm (fun y : ℝ ↦ f ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal M) : IsInLeftHalfPlaneHardy a p f :=
  ⟨hf, ne_of_lt ((iSup_le fun σ ↦ hbd σ.2).trans_lt ENNReal.ofReal_lt_top)⟩

private lemma eLpNorm_le_of_lintegral_enorm_rpow_le'' {f : ℝ → ℂ} {p M : ℝ} (hp : 0 < p)
    (hf : AEStronglyMeasurable f volume)
    (hbd : ∫⁻ y : ℝ, ‖f y‖ₑ ^ p ≤ ENNReal.ofReal M ^ p) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  calc (∫⁻ y : ℝ, ‖f y‖ₑ ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal M ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hbd (by positivity)
    _ = ENNReal.ofReal M := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

private lemma ae_comp_tan_div_two_iff' {P : ℝ → Prop} :
    (∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi), P (Real.tan (θ / 2))) ↔
      ∀ᵐ y : ℝ ∂volume, P y := by
  have htan_m : Measurable (fun θ : ℝ ↦ Real.tan (θ / 2)) := by
    have : Real.tan = fun x ↦ Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
    rw [this]
    exact (Real.measurable_sin.div Real.measurable_cos).comp (measurable_id.div_const 2)
  have hiff : ∀ S : Set ℝ, MeasurableSet S →
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi) ((fun θ : ℝ ↦ Real.tan (θ / 2)) ⁻¹' S) = 0 ↔
        volume S = 0) := fun S hS ↦ by
    let g : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
    have hg0 : ∀ t : ℝ, 0 ≤ g t := fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
    have hg1 : ∀ t : ℝ, g t ≤ 1 := fun t ↦ by dsimp [g]; by_cases ht : t ∈ S <;> simp [ht]
    have hint_R : Integrable (fun t : ℝ ↦ Real.poissonKernelRight 1 t * g t) volume := by
      refine (Real.integrable_poissonKernelRight zero_lt_one).mono'
        ((Real.continuous_poissonKernelRight one_ne_zero).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.indicator hS)) (.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.poissonKernelRight_nonneg zero_le_one t) (hg0 t))]
      exact mul_le_of_le_one_right (Real.poissonKernelRight_nonneg zero_le_one t) (hg1 t)
    have hint_Ioo : IntegrableOn (fun θ : ℝ ↦ g (Real.tan (θ / 2)))
        (Set.Ioo (-Real.pi) Real.pi) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioo])).mono'
        (aestronglyMeasurable_const.indicator (htan_m hS))
        (ae_of_all _ fun θ ↦ by rw [Real.norm_of_nonneg (hg0 _)]; exact hg1 _)
    have hcov : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (Real.tan (θ / 2)) =
        ∫ y : ℝ, Real.poissonKernelRight 1 y * g y := by
      have h1 : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (-1 * Real.tan (θ / 2)) =
          ∫ t : ℝ, Real.poissonKernelRight 1 t * g t := by
        simpa only [smul_eq_mul] using Real.integral_Ioo_neg_pi_pi_comp_tan zero_lt_one g
      have hneg_Ioo : ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (-1 * Real.tan (θ / 2)) =
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (Real.tan (θ / 2)) := by
        have hpre : (fun θ : ℝ ↦ -θ) ⁻¹' Set.Ioo (-Real.pi) Real.pi =
            Set.Ioo (-Real.pi) Real.pi := by
          ext θ; simp only [mem_preimage, mem_Ioo]
          constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding (fun θ : ℝ ↦ g (-1 * Real.tan (θ / 2)))
          (Set.Ioo (-Real.pi) Real.pi), hpre]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
        simp only [neg_div, Real.tan_neg]; ring_nf
      rwa [hneg_Ioo] at h1
    have hlhs : ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (Real.tan (θ / 2)) = 0 ↔
        volume.restrict (Set.Ioo (-Real.pi) Real.pi)
          ((fun θ : ℝ ↦ Real.tan (θ / 2)) ⁻¹' S) = 0 := by
      rw [integral_eq_zero_iff_of_nonneg (fun θ ↦ hg0 _) hint_Ioo, Filter.EventuallyEq, ae_iff]
      have heq_set : {θ : ℝ | ¬ g (Real.tan (θ / 2)) = 0} =
          (fun θ : ℝ ↦ Real.tan (θ / 2)) ⁻¹' S := by
        ext θ; dsimp [g]; by_cases hθ : Real.tan (θ / 2) ∈ S <;> simp [hθ]
      change volume.restrict (Set.Ioo (-Real.pi) Real.pi)
          {θ : ℝ | ¬ g (Real.tan (θ / 2)) = 0} = 0 ↔
        volume.restrict (Set.Ioo (-Real.pi) Real.pi) ((fun θ : ℝ ↦ Real.tan (θ / 2)) ⁻¹' S) = 0
      rw [heq_set]
    have hrhs : ∫ y : ℝ, Real.poissonKernelRight 1 y * g y = 0 ↔ volume S = 0 := by
      rw [integral_eq_zero_iff_of_nonneg
          (fun y ↦ mul_nonneg (Real.poissonKernelRight_nonneg zero_le_one y) (hg0 y)) hint_R,
        Filter.EventuallyEq, ae_iff]
      have heq_set : {y : ℝ | ¬ Real.poissonKernelRight 1 y * g y = 0} = S := by
        ext y; dsimp [g]
        have hp := (Real.poissonKernelRight_pos zero_lt_one y).ne'
        by_cases hy : y ∈ S <;> simp [hy, hp]
      change volume {y : ℝ | ¬ Real.poissonKernelRight 1 y * g y = 0} = 0 ↔ volume S = 0
      rw [heq_set]
    rw [← hlhs, ← hrhs, ← hcov, mul_eq_zero, inv_eq_zero, or_iff_right Real.two_pi_pos.ne']
  constructor
  · intro h
    rw [ae_iff] at h ⊢
    let μI : Measure ℝ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)
    let U : Set ℝ := toMeasurable μI {θ : ℝ | ¬ P (Real.tan (θ / 2))}
    have hU_meas : MeasurableSet U := measurableSet_toMeasurable μI _
    have hU0 : μI U = 0 := by dsimp [U]; rwa [measure_toMeasurable]
    let invTan : ℝ → ℝ := fun y ↦ 2 * Real.arctan y
    have hinvTan_meas : Measurable invTan :=
      (continuous_const.mul Real.continuous_arctan).measurable
    let T : Set ℝ := invTan ⁻¹' U
    have hT_meas : MeasurableSet T := hinvTan_meas hU_meas
    have hsub_T : {y : ℝ | ¬ P y} ⊆ T := by
      intro y hy
      change 2 * Real.arctan y ∈ U
      refine subset_toMeasurable μI _ ?_
      change ¬ P (Real.tan (2 * Real.arctan y / 2))
      rwa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.tan_arctan]
    have hT_pre : μI ((fun θ : ℝ ↦ Real.tan (θ / 2)) ⁻¹' T) = 0 := by
      dsimp [μI]; rw [Measure.restrict_apply (htan_m hT_meas)]
      have hsub_U : (fun θ : ℝ ↦ Real.tan (θ / 2)) ⁻¹' T ∩ Set.Ioo (-Real.pi) Real.pi ⊆
          U ∩ Set.Ioo (-Real.pi) Real.pi := by
        rintro θ ⟨hθT, hθ1, hθ2⟩
        refine ⟨?_, hθ1, hθ2⟩
        change 2 * Real.arctan (Real.tan (θ / 2)) ∈ U at hθT
        rwa [Real.arctan_tan (by linarith) (by linarith),
          mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hθT
      have hU_inter : volume (U ∩ Set.Ioo (-Real.pi) Real.pi) = 0 := by
        dsimp [μI] at hU0; rwa [← Measure.restrict_apply hU_meas]
      exact le_antisymm ((measure_mono hsub_U).trans hU_inter.le) zero_le
    have hT0 := (hiff T hT_meas).mp hT_pre
    exact le_antisymm ((measure_mono hsub_T).trans hT0.le) zero_le
  · intro h
    rw [ae_iff] at h ⊢
    let S := toMeasurable volume {y : ℝ | ¬ P y}
    have hS0 : volume S = 0 := by rwa [measure_toMeasurable]
    have hS_pre := (hiff S (measurableSet_toMeasurable volume _)).mpr hS0
    exact le_antisymm ((measure_mono (preimage_mono (subset_toMeasurable _ _))).trans hS_pre.le)
      zero_le

private lemma ae_Ioo_div_two_pi_of_haar' {P : UnitAddCircle → Prop}
    (h : ∀ᵐ u : UnitAddCircle ∂AddCircle.haarAddCircle (T := 1), P u) :
    ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      P (((θ / (2 * Real.pi) : ℝ)) : UnitAddCircle) := by
  have hvol_eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have h1_mp := AddCircle.measurePreserving_mk (T := (1 : ℝ)) (-(1 / 2 : ℝ))
  let fdiv : ℝ → ℝ := fun θ ↦ θ / (2 * Real.pi)
  have hfdiv_meas : Measurable fdiv := measurable_id.div_const (2 * Real.pi)
  have h2_mp : MeasurePreserving fdiv
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioo (-Real.pi) Real.pi))
      (volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1))) := by
    refine ⟨hfdiv_meas, ?_⟩
    rw [Measure.map_smul]
    swap
    · exact hfdiv_meas.aemeasurable
    ext s hs
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply hfdiv_meas hs,
      Measure.restrict_apply (hfdiv_meas hs),
      show Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) = Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) by
        congr 1; norm_num,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      Measure.restrict_apply hs]
    have hpre : fdiv ⁻¹' s ∩ Set.Ioo (-Real.pi) Real.pi =
        fdiv ⁻¹' (s ∩ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
      ext θ; simp only [fdiv, mem_inter_iff, mem_preimage, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, (lt_div_iff₀ Real.two_pi_pos).mpr (by linarith),
          (div_lt_iff₀ Real.two_pi_pos).mpr (by linarith)⟩
      · rintro ⟨h1, h2, h3⟩
        rw [lt_div_iff₀ Real.two_pi_pos] at h2; rw [div_lt_iff₀ Real.two_pi_pos] at h3
        exact ⟨h1, by linarith, by linarith⟩
    rw [hpre]
    have hvol_fdiv : volume (fdiv ⁻¹' (s ∩ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))) =
        ENNReal.ofReal (2 * Real.pi) * volume (s ∩ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
      change volume ((fun θ : ℝ ↦ θ * (2 * Real.pi)⁻¹) ⁻¹'
          (s ∩ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))) = _
      rw [Real.volume_preimage_mul_right (inv_ne_zero Real.two_pi_pos.ne'),
        inv_inv, abs_of_pos Real.two_pi_pos]
    rw [hvol_fdiv, ← mul_assoc, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  have hmp : MeasurePreserving (fun θ : ℝ ↦ ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle))
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioo (-Real.pi) Real.pi))
      AddCircle.haarAddCircle := by
    rw [← hvol_eq]
    exact h1_mp.comp h2_mp
  have hae_smul := hmp.quasiMeasurePreserving.ae h
  have hc0 : (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  rw [ae_iff] at hae_smul ⊢
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc0, false_or]
    at hae_smul
  exact hae_smul

private lemma ae_tendsto_norm_cayley_inner_one' (a : ℝ)
    {B_disk : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsInnerElement B_disk) :
    ∀ᵐ y : ℝ ∂volume,
      Tendsto (fun σ : ℝ ↦
        ‖bcfZeroExtend B_disk.1
          (rightHalfPlaneCayleyInv 0 1 ((a : ℂ) - ((σ : ℂ) + (y : ℂ) * I)))‖)
        (𝓝[<] a) (𝓝 1) := by
  let invC : ℂ → ℂ := fun s ↦ rightHalfPlaneCayleyInv 0 1 ((a : ℂ) - s)
  have hinvC_maps : ∀ s ∈ leftHalfPlane a, invC s ∈ ball (0 : ℂ) 1 := fun s hs ↦
    mem_ball_zero_iff.mpr (norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one
      (by simp; linarith [show s.re < a from hs]))
  have hinvC_diff : DifferentiableOn ℂ invC (leftHalfPlane a) :=
    (analyticOnNhd_rightHalfPlaneCayleyInv zero_lt_one).differentiableOn.comp
      ((differentiableOn_const _).sub differentiableOn_id)
      fun s hs ↦ by simp; linarith [show s.re < a from hs]
  let Bn : ℂ → ℂ := fun s ↦ bcfZeroExtend B_disk.1 (invC s)
  have hBn_diff : DifferentiableOn ℂ Bn (leftHalfPlane a) :=
    (isBoundedHolomorphicOn_bcfZeroExtend B_disk).1.comp hinvC_diff hinvC_maps
  have hBn_le1 : ∀ s ∈ leftHalfPlane a, ‖Bn s‖ ≤ 1 := fun s hs ↦
    (norm_bcfZeroExtend_le_norm B_disk (invC s)).trans hB.norm_le_one
  let b_R : ℝ → ℂ := fun y ↦ limUnder (𝓝[<] a) (fun σ : ℝ ↦ Bn ((σ : ℂ) + (y : ℂ) * I))
  have hae_b : ∀ᵐ y : ℝ ∂volume,
      Tendsto (fun σ : ℝ ↦ Bn ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a) (𝓝 (b_R y)) := by
    let ψ : ℂ → ℂ := fun s ↦ Bn s * (s - ((a + 1 : ℝ) : ℂ))⁻¹
    have hψ_diff : DifferentiableOn ℂ ψ (leftHalfPlane a) := by
      refine hBn_diff.mul ((differentiableOn_id.sub (differentiableOn_const _)).inv ?_)
      intro s hs h0
      have hre : s.re - (a + 1) = 0 := by simpa using congrArg Complex.re h0
      change s.re < a at hs; linarith
    have hhint : Integrable (fun y : ℝ ↦ (1 + y ^ 2) ^ (-1 : ℝ)) volume := by
      simpa using integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
        (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)
    let C2 : ℝ := (∫ y : ℝ, (1 + y ^ 2) ^ (-1 : ℝ)) ^ ((1 : ℝ) / 2)
    have hC2_nn : 0 ≤ C2 :=
      Real.rpow_nonneg (integral_nonneg fun (y : ℝ) ↦ Real.rpow_nonneg (by positivity) _) _
    let Ψ : LeftHalfPlaneHardySpace a 2 := mkOfDifferentiableOn ψ hψ_diff
      (isInLeftHalfPlaneHardy_of_forall_vertical_le' hψ_diff (M := C2)
        fun {σ} hσ ↦ by
          refine eLpNorm_le_of_lintegral_enorm_rpow_le'' (M := C2) zero_lt_two
            (hψ_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
              simpa using hσ).aestronglyMeasurable ?_
          dsimp [C2]
          rw [ENNReal.ofReal_rpow_of_nonneg hC2_nn zero_le_two,
            ← Real.rpow_mul (integral_nonneg fun (y : ℝ) ↦ Real.rpow_nonneg (by positivity) _),
            one_div_mul_cancel two_ne_zero, Real.rpow_one,
            ofReal_integral_eq_lintegral_ofReal hhint
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _)]
          refine lintegral_mono fun y ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq : 1 + y ^ 2 ≤ ‖(σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero, sub_im, add_im, mul_im, zero_add, sub_zero]
            nlinarith [show (1 : ℝ) ≤ a + 1 - σ by linarith]
          have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ
          dsimp [ψ]
          rw [Real.rpow_two, norm_mul, mul_pow, norm_inv, inv_pow]
          calc ‖Bn ((σ : ℂ) + (y : ℂ) * I)‖ ^ 2 *
                (‖(σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)‖ ^ 2)⁻¹
              ≤ 1 ^ 2 * (1 + y ^ 2)⁻¹ :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hBn_le1 _ hsa) 2)
                  (inv_anti₀ (by positivity) hsq) (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg 1)
            _ = (1 + y ^ 2) ^ (-1 : ℝ) := by rw [one_pow, one_mul, Real.rpow_neg_one]).2
    filter_upwards [Ψ.ae_tendsto_boundaryFunTwo] with y hy
    have hc_lin : ContinuousAt (fun σ : ℝ ↦ (σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)) a :=
      (Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub continuousAt_const
    have hlim_prod : Tendsto (fun σ : ℝ ↦ Bn ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a)
        (𝓝 (((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)) * boundaryFunTwo Ψ y)) := by
      have hm := (hc_lin.tendsto.mono_left nhdsWithin_le_nhds).mul hy
      refine hm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ
      have hne_σ : (σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
        have hre : σ - (a + 1) = 0 := by simpa using congrArg Complex.re h0
        linarith [show σ < a from hσ]
      rw [mkOfDifferentiableOn_apply_of_mem (Φ := ψ) hψ_diff _ hsa]
      dsimp [ψ]; field_simp [hne_σ]
    have : (𝓝[<] a).NeBot := nhdsLT_neBot'' a
    dsimp [b_R]
    rwa [hlim_prod.limUnder_eq]
  obtain ⟨C2, -, hC2_bound⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ}, σ < a →
      eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹)
        (ENNReal.ofReal 2) volume ≤ ENNReal.ofReal C := by
    have hhint : Integrable (fun y : ℝ ↦ (1 + y ^ 2) ^ (-1 : ℝ)) volume := by
      simpa using integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
        (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)
    let C : ℝ := (∫ y : ℝ, (1 + y ^ 2) ^ (-1 : ℝ)) ^ ((1 : ℝ) / 2)
    have hC_nn : 0 ≤ C :=
      Real.rpow_nonneg (integral_nonneg fun (y : ℝ) ↦ Real.rpow_nonneg (by positivity) _) _
    refine ⟨C, hC_nn, fun {σ} hσ ↦ ?_⟩
    refine eLpNorm_le_of_lintegral_enorm_rpow_le'' (M := C) zero_lt_two
      (((by fun_prop : Continuous fun y : ℝ ↦
          (σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)).inv₀ fun y h0 ↦ by
        have hre : σ - (a + 1) = 0 := by simpa using congrArg Complex.re h0
        linarith).aestronglyMeasurable) ?_
    dsimp [C]
    rw [ENNReal.ofReal_rpow_of_nonneg hC_nn zero_le_two,
      ← Real.rpow_mul (integral_nonneg fun (y : ℝ) ↦ Real.rpow_nonneg (by positivity) _),
      one_div_mul_cancel two_ne_zero, Real.rpow_one,
      ofReal_integral_eq_lintegral_ofReal hhint
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _)]
    refine lintegral_mono fun y ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : 1 + y ^ 2 ≤ ‖(σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, sub_im, add_im, mul_im, zero_add, sub_zero]
      nlinarith [show (1 : ℝ) ≤ a + 1 - σ by linarith]
    calc ‖((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹‖ ^ (2 : ℝ)
        = (‖(σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)‖ ^ 2) ^ (-1 : ℝ) := by
          rw [norm_inv, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; norm_num
      _ ≤ (1 + y ^ 2) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)
  let g : ℂ → ℂ := fun s ↦ Bn s * (s - ((a + 1 : ℝ) : ℂ))⁻¹
  have hg_diff : DifferentiableOn ℂ g (leftHalfPlane a) := by
    refine hBn_diff.mul ((differentiableOn_id.sub (differentiableOn_const _)).inv ?_)
    intro s hs h0
    have hre : s.re - (a + 1) = 0 := by simpa using congrArg Complex.re h0
    change s.re < a at hs; linarith
  let Ψ : LeftHalfPlaneHardySpace a 2 := mkOfDifferentiableOn g hg_diff
    (isInLeftHalfPlaneHardy_of_forall_vertical_le' (M := C2) hg_diff
      fun {σ} hσ ↦ by
        have hg_meas : AEStronglyMeasurable
            (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * I)) volume :=
          (hg_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
            simpa using hσ).aestronglyMeasurable
        refine (eLpNorm_mono_eNorm hg_meas fun y ↦ ?_).trans (hC2_bound hσ)
        have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ
        dsimp [g]; rw [eNorm_mul, ← ofReal_norm]
        exact mul_le_of_le_one_left (by simp) (ENNReal.ofReal_le_one.mpr (hBn_le1 _ hsa))).2
  have hbΨ_ae : ∀ᵐ y : ℝ ∂volume,
      boundaryFunTwo Ψ y = b_R y * ((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹ := by
    filter_upwards [Ψ.ae_tendsto_boundaryFunTwo, hae_b] with y hyΨ hyb
    have hne : (a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
      have hre : a - (a + 1) = 0 := by simpa using congrArg Complex.re h0
      linarith
    have hc_inv : ContinuousAt (fun σ : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹) a :=
      ((Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub
        continuousAt_const).inv₀ hne
    have hlim : Tendsto (fun σ : ℝ ↦ Ψ ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a)
        (𝓝 (b_R y * ((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹)) := by
      refine (hyb.mul (hc_inv.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ
      exact (mkOfDifferentiableOn_apply_of_mem hg_diff _ hsa).symm
    have : (𝓝[<] a).NeBot := nhdsLT_neBot'' a
    exact tendsto_nhds_unique hyΨ hlim
  obtain ⟨hPull, hhPull_disk, hhPull_bdy⟩ := Ψ.exists_hardySpace_pullback_leftHalfPlane zero_lt_one
  have hvol_eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hB_rad : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      Tendsto (fun r : ℝ ↦
        ‖bcfZeroExtend B_disk.1 ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖)
        (𝓝[<] 1) (𝓝 1) := by
    have h1 : ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
        Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend B_disk.1 ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖)
          (𝓝[<] 1) (𝓝 1) := by
      rw [← hvol_eq]; exact hB.ae_tendsto_norm_radial_one
    refine (ae_Ioo_div_two_pi_of_haar' h1).mono fun θ hθ ↦ hθ.congr fun r ↦ ?_
    congr 3; rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]; congr 1
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    push_cast; field_simp [h2pi]
  obtain ⟨rs, hrs_mem, hrs_tend⟩ : ∃ rs : ℕ → ℝ,
      (∀ n, rs n ∈ Set.Ioo (0 : ℝ) 1) ∧ Tendsto rs atTop (𝓝[<] 1) := by
    refine ⟨fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2), fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
      linarith
    · exact sub_lt_self 1 (by positivity)
    · refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
        sub_lt_self 1 (by positivity)⟩
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) two_ne_zero
      (hPull.tendsto_eLpNorm_diskFunction_sub.comp hrs_tend)).exists_seq_tendsto_ae
  have hns_ae_Ioo : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      Tendsto (fun j : ℕ ↦
        hPull.diskFunction ((rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I)))
        atTop
        (𝓝 ((hPull : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
          (((θ / (2 * Real.pi) : ℝ)) : UnitAddCircle))) := by
    refine (ae_Ioo_div_two_pi_of_haar' hns_ae).mono fun θ hθ ↦ hθ.congr fun j ↦ ?_
    congr 3; rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]; congr 1
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    push_cast; field_simp [h2pi]
  have hbΨ_Ioo : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      boundaryFunTwo Ψ (1 * Real.tan (θ / 2)) =
        b_R (Real.tan (θ / 2)) *
          ((a : ℂ) + (Real.tan (θ / 2) : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹ := by
    have h := ae_comp_tan_div_two_iff'.mpr hbΨ_ae
    refine h.mono fun θ hθ ↦ by simpa only [one_mul] using hθ
  have hb_norm_Ioo : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      ‖b_R (Real.tan (θ / 2))‖ = 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hB_rad, hhPull_bdy, hns_ae_Ioo, hbΨ_Ioo]
      with θ ⟨hθ₁, hθ₂⟩ hBθ hPullθ hnsθ hbΨθ
    let cθ : ℂ := ((a : ℂ) + (Real.tan (θ / 2) : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹
    have hcθ_ne : cθ ≠ 0 := by
      dsimp [cθ]; apply inv_ne_zero; intro h0
      have hre := congrArg Complex.re h0
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, zero_re] at hre
      linarith
    have hlim_rhs : Tendsto (fun j : ℕ ↦
        ‖hPull.diskFunction ((rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I))‖)
        atTop (𝓝 (‖b_R (Real.tan (θ / 2))‖ * ‖cθ‖)) := by
      have h1 := hnsθ.norm; rw [hPullθ, hbΨθ, norm_mul] at h1; exact h1
    have hlim_lhs : Tendsto (fun j : ℕ ↦
        ‖hPull.diskFunction ((rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I))‖)
        atTop (𝓝 (1 * ‖cθ‖)) := by
      have hsub_t : Tendsto (fun j : ℕ ↦ rs (ns j)) atTop (𝓝[<] 1) :=
        (hrs_tend.comp hns_mono.tendsto_atTop)
      have hB_j : Tendsto (fun j : ℕ ↦
          ‖bcfZeroExtend B_disk.1 ((rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I))‖)
          atTop (𝓝 1) := hBθ.comp hsub_t
      have hC_lim : Tendsto (fun r : ℝ ↦
          ‖((a : ℂ) - rightHalfPlaneCayley 0 1 ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) -
            ((a + 1 : ℝ) : ℂ))⁻¹‖)
          (𝓝[<] 1) (𝓝 ‖cθ‖) := by
        obtain ⟨h1ne, hcay⟩ := rightHalfPlaneCayley_exp_mul_I 0 1 hθ₁ hθ₂
        have hc_r : ContinuousAt (fun r : ℝ ↦
            ((a : ℂ) - rightHalfPlaneCayley 0 1 ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) -
              ((a + 1 : ℝ) : ℂ))⁻¹) 1 := by
          refine ContinuousAt.inv₀ ?_ ?_
          · have h1z : ContinuousAt (fun r : ℝ ↦
                1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) 1 :=
              continuousAt_const.add
                ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const)
            have h1z_ne : 1 + ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 := by
              simpa using h1ne
            rw [rightHalfPlaneCayley_def]
            refine (continuousAt_const.sub (continuousAt_const.add
              ((continuousAt_const.mul (continuousAt_const.sub
                (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).div
                h1z h1z_ne))).sub continuousAt_const
          · have heq1 : (a : ℂ) - rightHalfPlaneCayley 0 1
                (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) - ((a + 1 : ℝ) : ℂ) =
                (a : ℂ) + (Real.tan (θ / 2) : ℂ) * I - ((a + 1 : ℝ) : ℂ) := by
              rw [Complex.ofReal_one, one_mul, hcay]; push_cast; ring
            rw [heq1]; intro h0
            have hre := congrArg Complex.re h0
            simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero, zero_re] at hre
            linarith
        have hval1 : ‖((a : ℂ) - rightHalfPlaneCayley 0 1
              (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) - ((a + 1 : ℝ) : ℂ))⁻¹‖ = ‖cθ‖ := by
          congr 2; rw [Complex.ofReal_one, one_mul, hcay]; push_cast; ring
        rw [← hval1]
        exact (hc_r.tendsto.mono_left nhdsWithin_le_nhds).norm
      have hm := hB_j.mul (hC_lim.comp hsub_t)
      refine hm.congr fun j ↦ ?_
      have hj_ball : (rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hrs_mem (ns j)).1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hrs_mem (ns j)).2
      have hsa : (a : ℂ) - rightHalfPlaneCayley 0 1
          ((rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I)) ∈ leftHalfPlane a := by
        change ((a : ℂ) - _).re < a
        simp only [sub_re, ofReal_re]
        linarith [re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hj_ball]
      rw [hhPull_disk _ hj_ball, mkOfDifferentiableOn_apply_of_mem hg_diff _ hsa]
      dsimp [g, invC]
      have hinv_eq : rightHalfPlaneCayleyInv 0 1
          ((a : ℂ) - ((a : ℂ) - rightHalfPlaneCayley 0 1
            ((rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I)))) =
          (rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I) := by
        rw [sub_sub_cancel]
        exact rightHalfPlaneCayleyInv_rightHalfPlaneCayley one_ne_zero
          (one_add_ne_zero_of_mem_ball hj_ball)
      dsimp [Bn, invC]
      rw [hinv_eq, norm_mul]
    have heq_norm := tendsto_nhds_unique hlim_lhs hlim_rhs
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hcθ_ne) heq_norm.symm
  have hb_norm_R : ∀ᵐ y : ℝ ∂volume, ‖b_R y‖ = 1 :=
    ae_comp_tan_div_two_iff'.mp hb_norm_Ioo
  filter_upwards [hae_b, hb_norm_R] with y hyb hbn
  simpa only [hbn] using hyb.norm

/-! ### Part 1: Riesz Square Factorization on `H¹(ℂ_{<a})` -/

section HardyOneConvergence

variable {a : ℝ}

/-- **Riesz square factorization on `H¹(ℂ_{<a})`**: every `Ψ : LeftHalfPlaneHardySpace a 1`
decomposes on `leftHalfPlane a` as `Ψ s = F₁ s * F₂ s` with `F₁, F₂ : LeftHalfPlaneHardySpace a 2`
satisfying `‖F₁‖ ^ 2 ≤ (leftHalfPlaneHardyENorm a 1 Ψ).toReal` and
`‖F₂‖ ^ 2 ≤ (leftHalfPlaneHardyENorm a 1 Ψ).toReal`. -/
theorem exists_hardyOne_square_factorization (Ψ : LeftHalfPlaneHardySpace a 1) :
    ∃ (F₁ F₂ : LeftHalfPlaneHardySpace a 2),
      ‖F₁‖ ^ 2 ≤ (leftHalfPlaneHardyENorm a 1 Ψ).toReal ∧
      ‖F₂‖ ^ 2 ≤ (leftHalfPlaneHardyENorm a 1 Ψ).toReal ∧
      ∀ s ∈ leftHalfPlane a, Ψ s = F₁ s * F₂ s := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let _ : Fact (0 < (2 : ℝ)) := ⟨zero_lt_two⟩
  by_cases hΨ : Ψ = 0
  · subst hΨ
    refine ⟨0, 0, ?_, ?_, fun s _ ↦ by simp⟩
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact ENNReal.toReal_nonneg
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact ENNReal.toReal_nonneg
  · obtain ⟨z₀, hz₀, hΨz₀⟩ : ∃ z₀ ∈ leftHalfPlane a, Ψ z₀ ≠ 0 := by
      by_contra! hall
      exact hΨ (ext fun z hz ↦ by rw [hall z hz, zero_apply])
    have ha_z₀ : 0 < a - z₀.re := sub_pos.mpr hz₀
    let δ : ℕ → ℝ := fun n ↦ (a - z₀.re) / ((n : ℝ) + 2)
    have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ div_pos ha_z₀ (by positivity)
    have hδ_lt : ∀ n : ℕ, δ n < a - z₀.re := fun n ↦
      div_lt_self ha_z₀ (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
    have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
      simpa [δ, div_eq_mul_inv] using h1.const_mul (a - z₀.re)
    have hsc : IsSimplyConnected (leftHalfPlane a) := by
      let instC : ContractibleSpace (leftHalfPlane a) :=
        (convex_leftHalfPlane a).contractibleSpace ⟨((a - 1 : ℝ) : ℂ), by simp⟩
      exact @SimplyConnectedSpace.ofContractible _ _ instC
    let M0 : ℝ := (leftHalfPlaneHardyENorm a 1 Ψ).toReal
    have hM0_nn : 0 ≤ M0 := ENNReal.toReal_nonneg
    have hstep : ∀ n : ℕ, ∃ (Bn : ℂ → ℂ) (Vn : LeftHalfPlaneHardySpace a 2),
        DifferentiableOn ℂ Bn (leftHalfPlane a) ∧
        (∀ s ∈ leftHalfPlane a, ‖Bn s‖ ≤ 1) ∧
        ‖Vn‖ ≤ Real.sqrt M0 ∧
        ∀ s ∈ leftHalfPlane a, Ψ (s - (δ n : ℂ)) = Bn s * Vn s ^ 2 := fun n ↦ by
      let Ψn : ℂ → ℂ := fun s ↦ Ψ (s - (δ n : ℂ))
      have hΨn_diff : DifferentiableOn ℂ Ψn {s : ℂ | s.re < a + δ n} := by
        refine Ψ.differentiableOn.comp (differentiableOn_id.sub (differentiableOn_const _))
          fun s hs ↦ ?_
        change (s - (δ n : ℂ)).re < a
        simp only [sub_re, ofReal_re]; linarith [show s.re < a + δ n from hs]
      let Mn : ℝ := (4 / (Real.pi * δ n)) ^ (1 / (1 : ℝ)) * M0
      have hMn_nn : 0 ≤ Mn := mul_nonneg (Real.rpow_nonneg (by positivity) _) hM0_nn
      have hΨn_bound : ∀ s : ℂ, s.re ≤ a → ‖Ψn s‖ ≤ Mn := fun s hs ↦ by
        have hmem : s - (δ n : ℂ) ∈ leftHalfPlane a := by
          change (s - (δ n : ℂ)).re < a; simp; linarith [hδ_pos n]
        have hle := Ψ.norm_apply_le_of_pos hmem
        have hre_eq : a - (s - (δ n : ℂ)).re = (a - s.re) + δ n := by simp; ring
        rw [hre_eq] at hle
        refine hle.trans (mul_le_mul_of_nonneg_right ?_ hM0_nn)
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left (by norm_num) (mul_pos Real.pi_pos (hδ_pos n))
            (by nlinarith [Real.pi_pos, show 0 ≤ a - s.re by linarith])) (by positivity)
      let hn_map : ℂ → ℂ := fun w ↦ Ψn ((a : ℂ) - rightHalfPlaneCayley 0 1 w)
      have hn_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) hn_map := by
        refine isBoundedHolomorphicOn_iff.mpr ⟨?_, Mn, hMn_nn, fun w hw ↦ hΨn_bound _ ?_⟩
        · refine hΨn_diff.comp
            ((differentiableOn_const _).sub
              (analyticOnNhd_rightHalfPlaneCayley 0 1).differentiableOn) fun w hw ↦ ?_
          change ((a : ℂ) - rightHalfPlaneCayley 0 1 w).re < a + δ n
          simp only [sub_re, ofReal_re]
          linarith [re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hw, hδ_pos n]
        · simp only [sub_re, ofReal_re]
          linarith [re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hw]
      let hn : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hn_bh
      have hn_ne : hn ≠ 0 := fun h0 ↦ by
        let s₁ : ℂ := z₀ + (δ n : ℂ)
        let w₁ : ℂ := rightHalfPlaneCayleyInv 0 1 ((a : ℂ) - s₁)
        have hw₁ : w₁ ∈ ball (0 : ℂ) 1 :=
          mem_ball_zero_iff.mpr (norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one
            (by simp [s₁]; linarith [hδ_lt n]))
        have hev : hn.1 ⟨w₁, hw₁⟩ = 0 := by rw [h0]; rfl
        rw [coe_toHInftyBanachAlg_apply] at hev
        dsimp [hn_map, w₁] at hev
        rw [rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero
          (add_sub_ne_zero_of_re_gt zero_lt_one (by simp [s₁]; linarith [hδ_lt n]))] at hev
        dsimp [Ψn, s₁] at hev
        rw [sub_sub_cancel, add_sub_cancel_right] at hev
        exact hΨz₀ hev
      obtain ⟨B_disk, G_disk, hB_bl, hn_eq, hG_nz, -, -⟩ :=
        exists_blaschke_mul_nonvanishing hn_ne
      let invC : ℂ → ℂ := fun s ↦ rightHalfPlaneCayleyInv 0 1 ((a : ℂ) - s)
      have hinvC_maps : ∀ s ∈ leftHalfPlane a, invC s ∈ ball (0 : ℂ) 1 := fun s hs ↦
        mem_ball_zero_iff.mpr (norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one
          (by simp; linarith [show s.re < a from hs]))
      have hinvC_diff : DifferentiableOn ℂ invC (leftHalfPlane a) :=
        (analyticOnNhd_rightHalfPlaneCayleyInv zero_lt_one).differentiableOn.comp
          ((differentiableOn_const _).sub differentiableOn_id)
          fun s hs ↦ by simp; linarith [show s.re < a from hs]
      let Bn : ℂ → ℂ := fun s ↦ bcfZeroExtend B_disk.1 (invC s)
      let Gn : ℂ → ℂ := fun s ↦ bcfZeroExtend G_disk.1 (invC s)
      have hBn_diff : DifferentiableOn ℂ Bn (leftHalfPlane a) :=
        (isBoundedHolomorphicOn_bcfZeroExtend B_disk).1.comp hinvC_diff hinvC_maps
      have hBn_le1 : ∀ s ∈ leftHalfPlane a, ‖Bn s‖ ≤ 1 := fun s hs ↦
        (norm_bcfZeroExtend_le_norm B_disk (invC s)).trans hB_bl.isInnerElement.norm_le_one
      have hGn_diff : DifferentiableOn ℂ Gn (leftHalfPlane a) :=
        (isBoundedHolomorphicOn_bcfZeroExtend G_disk).1.comp hinvC_diff hinvC_maps
      have hGn_nz : 0 ∉ Gn '' leftHalfPlane a := by
        rintro ⟨s, hs, hs0⟩
        dsimp [Gn] at hs0
        rw [bcfZeroExtend_of_mem G_disk.1 (hinvC_maps s hs)] at hs0
        exact hG_nz ⟨invC s, hinvC_maps s hs⟩ hs0
      have hΨn_prod : ∀ s ∈ leftHalfPlane a, Ψn s = Bn s * Gn s := fun s hs ↦ by
        have hw : invC s ∈ ball (0 : ℂ) 1 := hinvC_maps s hs
        have h1 : hn.1 ⟨invC s, hw⟩ = B_disk.1 ⟨invC s, hw⟩ * G_disk.1 ⟨invC s, hw⟩ := by
          rw [hn_eq]; rfl
        rw [coe_toHInftyBanachAlg_apply] at h1
        dsimp [hn_map, invC] at h1
        rw [rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero
          (add_sub_ne_zero_of_re_gt zero_lt_one (by simp; linarith [show s.re < a from hs])),
          sub_sub_cancel] at h1
        dsimp [Bn, Gn, invC]
        rw [bcfZeroExtend_of_mem B_disk.1 hw, bcfZeroExtend_of_mem G_disk.1 hw]
        exact h1
      obtain ⟨Vn_fun, hVn_diff, hVn_pow⟩ := TauCeti.exists_differentiableOn_pow_eq hsc
        (isOpen_leftHalfPlane a) hGn_diff hGn_nz two_ne_zero
      let MV : ℝ := max ‖G_disk‖ 1
      have hMV_pos : 0 < MV := zero_lt_one.trans_le (le_max_right _ _)
      have hVn_bound : ∀ s ∈ leftHalfPlane a, ‖Vn_fun s‖ ≤ MV := fun s hs ↦ by
        have hpow_le : ‖Vn_fun s‖ ^ 2 ≤ MV := by
          have hpow_eq := hVn_pow hs; dsimp only at hpow_eq
          rw [← norm_pow, hpow_eq]
          exact (norm_bcfZeroExtend_le_norm G_disk (invC s)).trans (le_max_left _ _)
        by_cases hV1 : ‖Vn_fun s‖ ≤ 1
        · exact hV1.trans (le_max_right _ _)
        · exact (le_self_pow₀ (not_le.mp hV1).le two_ne_zero).trans hpow_le
      let v_R : ℝ → ℂ := fun y ↦
        limUnder (𝓝[<] a) (fun σ : ℝ ↦ Vn_fun ((σ : ℂ) + (y : ℂ) * I))
      have hae_v : ∀ᵐ y : ℝ ∂volume,
          Tendsto (fun σ : ℝ ↦ Vn_fun ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a) (𝓝 (v_R y)) := by
        let ψ : ℂ → ℂ := fun s ↦ Vn_fun s * (s - ((a + 1 : ℝ) : ℂ))⁻¹
        have hψ_diff : DifferentiableOn ℂ ψ (leftHalfPlane a) := by
          refine hVn_diff.mul ((differentiableOn_id.sub (differentiableOn_const _)).inv ?_)
          intro s hs h0
          have hre : s.re - (a + 1) = 0 := by simpa using congrArg Complex.re h0
          change s.re < a at hs; linarith
        have hhint : Integrable (fun y : ℝ ↦ (1 + y ^ 2) ^ (-1 : ℝ)) volume := by
          simpa using integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
            (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)
        let C2 : ℝ := (∫ y : ℝ, (1 + y ^ 2) ^ (-1 : ℝ)) ^ ((1 : ℝ) / 2)
        have hC2_nn : 0 ≤ C2 :=
          Real.rpow_nonneg (integral_nonneg fun (y : ℝ) ↦ Real.rpow_nonneg (by positivity) _) _
        let Ψv : LeftHalfPlaneHardySpace a 2 := mkOfDifferentiableOn ψ hψ_diff
          (isInLeftHalfPlaneHardy_of_forall_vertical_le' hψ_diff
            (M := MV * C2)
            fun {σ} hσ ↦ by
              refine eLpNorm_le_of_lintegral_enorm_rpow_le'' (M := MV * C2) zero_lt_two
                (hψ_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
                  simpa using hσ).aestronglyMeasurable ?_
              rw [ENNReal.ofReal_mul hMV_pos.le, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
                ENNReal.ofReal_rpow_of_nonneg hMV_pos.le zero_le_two, Real.rpow_two]
              dsimp [C2]
              rw [ENNReal.ofReal_rpow_of_nonneg hC2_nn zero_le_two,
                ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _),
                one_div_mul_cancel two_ne_zero, Real.rpow_one,
                ofReal_integral_eq_lintegral_ofReal hhint
                  (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _),
                ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_mono fun y ↦ ?_
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
                Real.rpow_two]
              refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_mul (by positivity))
              have hsq : 1 + y ^ 2 ≤ ‖(σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)‖ ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
                simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
                  mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add, sub_zero]
                nlinarith [show (1 : ℝ) ≤ a + 1 - σ by linarith]
              have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ
              dsimp [ψ]
              rw [norm_mul, mul_pow, norm_inv, inv_pow]
              calc ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I)‖ ^ 2 *
                    (‖(σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)‖ ^ 2)⁻¹
                  ≤ MV ^ 2 * (1 + y ^ 2)⁻¹ :=
                    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hVn_bound _ hsa) 2)
                      (inv_anti₀ (by positivity) hsq) (inv_nonneg.mpr (sq_nonneg _))
                      (sq_nonneg _)
                _ = MV ^ 2 * (1 + y ^ 2) ^ (-1 : ℝ) := by rw [← Real.rpow_neg_one]).2
        filter_upwards [Ψv.ae_tendsto_boundaryFunTwo] with y hy
        have hc_lin : ContinuousAt (fun σ : ℝ ↦ (σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)) a :=
          (Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub continuousAt_const
        have hlim_prod : Tendsto (fun σ : ℝ ↦ Vn_fun ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a)
            (𝓝 (((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)) * boundaryFunTwo Ψv y)) := by
          have hm := (hc_lin.tendsto.mono_left nhdsWithin_le_nhds).mul hy
          refine hm.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with σ hσ
          have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ
          have hne_σ : (σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
            have hre : σ - (a + 1) = 0 := by simpa using congrArg Complex.re h0
            linarith [show σ < a from hσ]
          rw [mkOfDifferentiableOn_apply_of_mem (Φ := ψ) hψ_diff _ hsa]
          dsimp [ψ]; field_simp [hne_σ]
        have : (𝓝[<] a).NeBot := nhdsLT_neBot'' a
        dsimp [v_R]
        rwa [hlim_prod.limUnder_eq]
      have hv_norm_ae : ∀ᵐ y : ℝ ∂volume,
          ‖v_R y‖ ^ (2 : ℝ) = ‖Ψ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ (1 : ℝ) := by
        filter_upwards [hae_v, ae_tendsto_norm_cayley_inner_one' a hB_bl.isInnerElement]
          with y hyv hyB
        have hc_Ψn : ContinuousAt (fun σ : ℝ ↦ Ψn ((σ : ℂ) + (y : ℂ) * I)) a := by
          have hc1 : ContinuousAt Ψn ((a : ℂ) + (y : ℂ) * I) :=
            (hΨn_diff.analyticAt ((isOpen_lt continuous_re continuous_const).mem_nhds
              (by simp [hδ_pos n]))).continuousAt
          exact ContinuousAt.comp (f := fun σ : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) (g := Ψn) hc1
            ((Complex.continuous_ofReal.continuousAt (x := a)).add continuousAt_const)
        have hlim_prod : Tendsto (fun σ : ℝ ↦
            ‖Bn ((σ : ℂ) + (y : ℂ) * I)‖ * ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I)‖ ^ 2)
            (𝓝[<] a) (𝓝 (1 * ‖v_R y‖ ^ 2)) := hyB.mul ((hyv.norm).pow 2)
        have hlim_lhs : Tendsto (fun σ : ℝ ↦
            ‖Bn ((σ : ℂ) + (y : ℂ) * I)‖ * ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I)‖ ^ 2)
            (𝓝[<] a) (𝓝 ‖Ψn ((a : ℂ) + (y : ℂ) * I)‖) := by
          refine (hc_Ψn.tendsto.mono_left nhdsWithin_le_nhds).norm.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with σ hσ
          have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ
          have hpow_eq := hVn_pow hsa; dsimp only at hpow_eq
          rw [hΨn_prod _ hsa, ← hpow_eq, norm_mul, norm_pow]
        have heq_m : ‖v_R y‖ ^ 2 = ‖Ψn ((a : ℂ) + (y : ℂ) * I)‖ := by
          simpa only [one_mul] using tendsto_nhds_unique hlim_prod hlim_lhs
        rw [show Ψn ((a : ℂ) + (y : ℂ) * I) = Ψ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I) by
          dsimp [Ψn]; congr 1; push_cast; ring] at heq_m
        simpa [Real.rpow_natCast, Real.rpow_one] using heq_m
      have hslice_bound : ∀ {σ : ℝ}, σ < a →
          ∫⁻ y : ℝ, ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal M0 ^ (1 : ℝ) := by
        intro σ hσ
        have hε_bound : ∀ ε : ℝ, 0 < ε →
            ∫⁻ y : ℝ,
              ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I) *
                (1 + (ε : ℂ) * ((a : ℂ) - ((σ : ℂ) + (y : ℂ) * I)))⁻¹‖ₑ ^ (2 : ℝ) ≤
              ENNReal.ofReal M0 ^ (1 : ℝ) := by
          intro ε hε
          let D_ε : ℂ → ℂ := fun s ↦ (1 + (ε : ℂ) * ((a : ℂ) - s))⁻¹
          have hD_ne : ∀ s : ℂ, s.re ≤ a → 1 + (ε : ℂ) * ((a : ℂ) - s) ≠ 0 := fun s hs h0 ↦ by
            have hre := congrArg Complex.re h0
            simp only [add_re, one_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, zero_mul,
              sub_zero, zero_re] at hre
            nlinarith
          have hD_le1 : ∀ s : ℂ, s.re ≤ a → ‖D_ε s‖ ≤ 1 := fun s hs ↦ by
            dsimp [D_ε]; rw [norm_inv]
            refine inv_le_one_of_one_le₀ ?_
            have hre1 : 1 ≤ (1 + (ε : ℂ) * ((a : ℂ) - s)).re := by
              simp only [add_re, one_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, zero_mul,
                sub_zero]
              nlinarith
            exact hre1.trans ((le_abs_self _).trans (abs_re_le_norm _))
          have hD_decay : ∀ {x y : ℝ}, x ≤ a →
              ‖D_ε ((x : ℂ) + (y : ℂ) * I)‖ ≤
                (1 + (ε * y) ^ 2) ^ (-(1 / 2 : ℝ)) := fun {x} y hx ↦ by
            dsimp [D_ε]; rw [norm_inv, ← Real.rpow_neg_one]
            have hsq : 1 + (ε * y) ^ 2 ≤
                ‖1 + (ε : ℂ) * ((a : ℂ) - ((x : ℂ) + (y : ℂ) * I))‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simp only [add_re, one_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, mul_im,
                I_re, mul_zero, I_im, mul_one, zero_add, zero_sub, zero_mul, sub_zero, one_im,
                add_im, sub_im]
              nlinarith [show 0 ≤ ε * (a - x) by positivity]
            calc ‖1 + (ε : ℂ) * ((a : ℂ) - ((x : ℂ) + (y : ℂ) * I))‖ ^ (-1 : ℝ)
                = (‖1 + (ε : ℂ) * ((a : ℂ) - ((x : ℂ) + (y : ℂ) * I))‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
              _ ≤ (1 + (ε * y) ^ 2) ^ (-(1 / 2 : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)
          have hint_decay : Integrable (fun y : ℝ ↦ (1 + (ε * y) ^ 2) ^ (-(2 : ℝ) / 2)) volume := by
            have h1 := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
              (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)
            exact (h1.comp_mul_left' hε.ne').congr
              (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs, mul_pow, sq_abs])
          let Cε : ℝ := (∫ y : ℝ, (1 + (ε * y) ^ 2) ^ (-(2 : ℝ) / 2)) ^ ((1 : ℝ) / 2)
          have hCε_nn : 0 ≤ Cε :=
            Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _) _
          have hW_diff : DifferentiableOn ℂ (fun s ↦ Vn_fun s * D_ε s) (leftHalfPlane a) :=
            hVn_diff.mul ((differentiableOn_const 1 |>.add ((differentiableOn_const _).mul
              ((differentiableOn_const _).sub differentiableOn_id))).inv fun s hs ↦
              hD_ne s (le_of_lt hs))
          let Wε : LeftHalfPlaneHardySpace a 2 :=
            mkOfDifferentiableOn (fun s ↦ Vn_fun s * D_ε s) hW_diff
              (isInLeftHalfPlaneHardy_of_forall_vertical_le' (M := MV * Cε) hW_diff
                fun {x} hx ↦ by
                  have hcont_x : Continuous (fun y : ℝ ↦
                      Vn_fun ((x : ℂ) + (y : ℂ) * I) * D_ε ((x : ℂ) + (y : ℂ) * I)) :=
                    (hVn_diff.continuousOn.comp_continuous (by fun_prop)
                      fun y ↦ by simpa using hx).mul
                      (((by fun_prop : Continuous fun y : ℝ ↦
                        1 + (ε : ℂ) * ((a : ℂ) - ((x : ℂ) + (y : ℂ) * I))).inv₀ fun y ↦
                        hD_ne _ (by
                          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
                            mul_one, sub_self, add_zero]
                          exact hx.le)))
                  refine eLpNorm_le_of_lintegral_enorm_rpow_le'' (M := MV * Cε) zero_lt_two
                    hcont_x.aestronglyMeasurable ?_
                  rw [ENNReal.ofReal_mul hMV_pos.le, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
                    ENNReal.ofReal_rpow_of_nonneg hCε_nn zero_le_two]
                  dsimp [Cε]
                  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _),
                    one_div_mul_cancel two_ne_zero, Real.rpow_one,
                    ofReal_integral_eq_lintegral_ofReal hint_decay
                      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _),
                    ← lintegral_const_mul' _ _
                      (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top)]
                  refine lintegral_mono fun y ↦ ?_
                  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
                  refine mul_le_mul' ?_ ?_
                  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
                      ENNReal.ofReal_rpow_of_nonneg hMV_pos.le zero_le_two]
                    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
                      (hVn_bound ((x : ℂ) + (y : ℂ) * I) (by simpa using hx)) zero_le_two)
                  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
                    refine ENNReal.ofReal_le_ofReal ?_
                    calc ‖D_ε ((x : ℂ) + (y : ℂ) * I)‖ ^ (2 : ℝ)
                        ≤ ((1 + (ε * y) ^ 2) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) :=
                          Real.rpow_le_rpow (norm_nonneg _) (hD_decay hx.le) zero_le_two
                      _ = (1 + (ε * y) ^ 2) ^ (-(2 : ℝ) / 2) := by
                          rw [← Real.rpow_mul (by positivity)]; congr 1; ring).2
          let d : ℕ → ℝ := fun j ↦ (a - σ) / ((j : ℝ) + 2)
          have hd_pos : ∀ j : ℕ, 0 < d j := fun j ↦ div_pos (sub_pos.mpr hσ) (by positivity)
          have hd_lt : ∀ j : ℕ, d j < a - σ := fun j ↦
            div_lt_self (sub_pos.mpr hσ) (by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity])
          have hd_tend : Tendsto d atTop (𝓝 0) := by
            have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp
                (tendsto_add_atTop_nat 1)).congr fun j ↦ by
                simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
            simpa [d, div_eq_mul_inv] using h1.const_mul (a - σ)
          have hsub_tend : Tendsto (fun j : ℕ ↦ a - d j) atTop (𝓝[<] a) :=
            tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_const_nhds (x := a)).sub hd_tend,
              Eventually.of_forall fun j ↦ sub_lt_self a (hd_pos j)⟩
          have hW_dct : Tendsto (fun j : ℕ ↦
              ∫ y : ℝ, ‖Wε (((a - d j : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ (2 : ℝ))
              atTop (𝓝 (∫ y : ℝ, ‖v_R y * D_ε ((a : ℂ) + (y : ℂ) * I)‖ ^ (2 : ℝ))) := by
            refine tendsto_integral_of_dominated_convergence
              (fun y : ℝ ↦ MV ^ (2 : ℝ) * (1 + (ε * y) ^ 2) ^ (-(2 : ℝ) / 2))
              (fun j ↦ ((Wε.continuous_vertical (sub_lt_self a (hd_pos j))).norm.rpow_const
                fun _ ↦ Or.inr zero_le_two).aestronglyMeasurable)
              (hint_decay.const_mul (MV ^ (2 : ℝ)))
              (fun j ↦ Eventually.of_forall fun y ↦ ?_) ?_
            · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
              have hsa : ((a - d j : ℝ) : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by
                simpa using sub_lt_self a (hd_pos j)
              rw [mkOfDifferentiableOn_apply_of_mem _ _ hsa, norm_mul,
                Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
              refine mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hVn_bound _ hsa) zero_le_two) ?_
                (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hMV_pos.le _)
              calc ‖D_ε (((a - d j : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ (2 : ℝ)
                  ≤ ((1 + (ε * y) ^ 2) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) :=
                    Real.rpow_le_rpow (norm_nonneg _)
                      (hD_decay (sub_le_self a (hd_pos j).le)) zero_le_two
                _ = (1 + (ε * y) ^ 2) ^ (-(2 : ℝ) / 2) := by
                    rw [← Real.rpow_mul (by positivity)]; congr 1; ring
            · filter_upwards [hae_v] with y hyv
              have hcD : ContinuousAt (fun x : ℝ ↦ D_ε ((x : ℂ) + (y : ℂ) * I)) a := by
                dsimp [D_ε]
                exact (continuousAt_const.add (continuousAt_const.mul (continuousAt_const.sub
                  (Complex.continuous_ofReal.continuousAt.add continuousAt_const)))).inv₀
                  (hD_ne _ (by simp))
              have hlim_j := ((hyv.comp hsub_tend).mul
                ((hcD.tendsto.mono_left nhdsWithin_le_nhds).comp hsub_tend)).norm.rpow_const
                (Or.inr zero_le_two)
              refine hlim_j.congr fun j ↦ ?_
              have hsa : ((a - d j : ℝ) : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by
                simpa using sub_lt_self a (hd_pos j)
              dsimp only [Function.comp_def]
              rw [mkOfDifferentiableOn_apply_of_mem _ _ hsa]
          have hW_mono_j : ∀ j : ℕ,
              ∫ y : ℝ, ‖Wε ((σ : ℂ) + (y : ℂ) * I)‖ ^ (2 : ℝ) ≤
                ∫ y : ℝ, ‖Wε (((a - d j : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ (2 : ℝ) := fun j ↦ by
            have hm := Wε.eLpNorm_vertical_mono (show σ ≤ a - d j by linarith [hd_lt j])
              (sub_lt_self a (hd_pos j))
            have hlint := lintegral_enorm_rpow_le_of_eLpNorm_le' zero_lt_two
              (Wε.continuous_vertical hσ) hm
            rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr zero_lt_two)
                ENNReal.ofReal_ne_top
                (Wε.continuous_vertical (sub_lt_self a (hd_pos j))).aestronglyMeasurable,
              eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal zero_le_two,
              ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one] at hlint
            have hint1 :
                Integrable (fun y : ℝ ↦ ‖Wε ((σ : ℂ) + (y : ℂ) * I)‖ ^ (2 : ℝ)) volume := by
              simpa [ENNReal.toReal_ofReal zero_le_two] using
                (Wε.memLp_vertical hσ).integrable_norm_rpow
                  (ENNReal.ofReal_ne_zero_iff.mpr zero_lt_two) ENNReal.ofReal_ne_top
            have hint2 : Integrable
                (fun y : ℝ ↦ ‖Wε (((a - d j : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ (2 : ℝ)) volume := by
              simpa [ENNReal.toReal_ofReal zero_le_two] using
                (Wε.memLp_vertical (sub_lt_self a (hd_pos j))).integrable_norm_rpow
                  (ENNReal.ofReal_ne_zero_iff.mpr zero_lt_two) ENNReal.ofReal_ne_top
            have hrew : ∀ (ψ : ℝ → ℂ),
                (∫⁻ y : ℝ, ENNReal.ofReal (‖ψ y‖ ^ (2 : ℝ))) = ∫⁻ y : ℝ, ‖ψ y‖ₑ ^ (2 : ℝ) := fun ψ ↦
              lintegral_congr fun y ↦ by
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
            rw [← hrew, ← hrew,
              ← ofReal_integral_eq_lintegral_ofReal hint1
                (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
              ← ofReal_integral_eq_lintegral_ofReal hint2
                (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hlint
            exact (ENNReal.ofReal_le_ofReal_iff
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp hlint
          have hlim_le := ge_of_tendsto hW_dct (Eventually.of_forall hW_mono_j)
          have hΦ_slice_int : Integrable
              (fun y : ℝ ↦ ‖Ψ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ (1 : ℝ)) volume := by
            simpa [ENNReal.toReal_ofReal zero_le_one] using
              (Ψ.memLp_vertical (sub_lt_self a (hδ_pos n))).integrable_norm_rpow
                (ENNReal.ofReal_ne_zero_iff.mpr zero_lt_one) ENNReal.ofReal_ne_top
          have hbdy_le : ∫ y : ℝ, ‖v_R y * D_ε ((a : ℂ) + (y : ℂ) * I)‖ ^ (2 : ℝ) ≤
              M0 ^ (1 : ℝ) := by
            have hpt_le : (fun y : ℝ ↦ ‖v_R y * D_ε ((a : ℂ) + (y : ℂ) * I)‖ ^ (2 : ℝ)) ≤ᵐ[volume]
                fun y : ℝ ↦ ‖Ψ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ (1 : ℝ) := by
              filter_upwards [hv_norm_ae] with y hy
              rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hy]
              exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _)
                (Real.rpow_le_one (norm_nonneg _) (hD_le1 _ (by simp)) zero_le_two)
            have hv_meas : AEStronglyMeasurable v_R volume := by
              let η : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
              have hη_pos : ∀ j : ℕ, 0 < η j := fun j ↦ inv_pos.mpr (by positivity)
              have hη_tend : Tendsto η atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              have hη_sub : Tendsto (fun j : ℕ ↦ a - η j) atTop (𝓝[<] a) :=
                tendsto_nhdsWithin_iff.mpr
                  ⟨by simpa using (tendsto_const_nhds (x := a)).sub hη_tend,
                    Eventually.of_forall fun j ↦ sub_lt_self a (hη_pos j)⟩
              exact aestronglyMeasurable_of_tendsto_ae atTop
                (fun j ↦ (hVn_diff.continuousOn.comp_continuous
                  (by fun_prop : Continuous fun y : ℝ ↦ ((a - η j : ℝ) : ℂ) + (y : ℂ) * I)
                  fun y ↦ by simpa using sub_lt_self a (hη_pos j)).aestronglyMeasurable)
                (by filter_upwards [hae_v] with y hy using hy.comp hη_sub)
            have hint_vD : Integrable
                (fun y : ℝ ↦ ‖v_R y * D_ε ((a : ℂ) + (y : ℂ) * I)‖ ^ (2 : ℝ)) volume :=
              hΦ_slice_int.mono'
                (((Continuous.rpow_const continuous_id
                  fun _ ↦ Or.inr zero_le_two).comp_aestronglyMeasurable
                  (hv_meas.mul (((by fun_prop : Continuous fun y : ℝ ↦
                    1 + (ε : ℂ) * ((a : ℂ) - ((a : ℂ) + (y : ℂ) * I))).inv₀ fun y ↦
                    hD_ne _ (by simp)).aestronglyMeasurable)).norm))
                (hpt_le.mono fun y hy ↦ by
                  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
            refine (integral_mono_ae hint_vD hΦ_slice_int hpt_le).trans ?_
            have hlint_Φ := lintegral_enorm_rpow_le_of_eLpNorm_le' zero_lt_one
              (Ψ.continuous_vertical (sub_lt_self a (hδ_pos n)))
              (Ψ.eLpNorm_vertical_le_ofReal_toReal (sub_lt_self a (hδ_pos n)))
            have hrew_Φ :
                (∫⁻ y : ℝ, ENNReal.ofReal (‖Ψ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ (1 : ℝ))) =
                ∫⁻ y : ℝ, ‖Ψ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I)‖ₑ ^ (1 : ℝ) :=
              lintegral_congr fun y ↦ by
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_one]
            rw [← hrew_Φ, ← ofReal_integral_eq_lintegral_ofReal hΦ_slice_int
                (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hlint_Φ
            have hfin_Φ : ENNReal.ofReal M0 ^ (1 : ℝ) ≠ ⊤ :=
              ENNReal.rpow_ne_top_of_nonneg zero_le_one ENNReal.ofReal_ne_top
            have h2 := ENNReal.toReal_mono hfin_Φ hlint_Φ
            rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
              ENNReal.ofReal_rpow_of_nonneg hM0_nn zero_le_one,
              ENNReal.toReal_ofReal (Real.rpow_nonneg hM0_nn _)] at h2
            exact h2
          have hint_σ : Integrable (fun y : ℝ ↦ ‖Wε ((σ : ℂ) + (y : ℂ) * I)‖ ^ (2 : ℝ)) volume := by
            simpa [ENNReal.toReal_ofReal zero_le_two] using
              (Wε.memLp_vertical hσ).integrable_norm_rpow
                (ENNReal.ofReal_ne_zero_iff.mpr zero_lt_two) ENNReal.ofReal_ne_top
          have htot_real := hlim_le.trans hbdy_le
          rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hM0_nn _),
            ofReal_integral_eq_lintegral_ofReal hint_σ
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            ← ENNReal.ofReal_rpow_of_nonneg hM0_nn zero_le_one] at htot_real
          refine (lintegral_mono fun y ↦ ?_).trans htot_real
          have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ
          rw [mkOfDifferentiableOn_apply_of_mem _ _ hsa, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
        let εs : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
        have hεs_pos : ∀ j : ℕ, 0 < εs j := fun j ↦ inv_pos.mpr (by positivity)
        have hεs_tend : Tendsto εs atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hfat_pt : ∀ y : ℝ,
            ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ (2 : ℝ) ≤
              liminf (fun j : ℕ ↦
                ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I) *
                  (1 + (εs j : ℂ) * ((a : ℂ) - ((σ : ℂ) + (y : ℂ) * I)))⁻¹‖ₑ ^ (2 : ℝ)) atTop := by
          intro y
          have hc0 : ContinuousAt (fun e : ℝ ↦
              ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I) *
                (1 + (e : ℂ) * ((a : ℂ) - ((σ : ℂ) + (y : ℂ) * I)))⁻¹‖ₑ ^ (2 : ℝ)) 0 :=
            (ENNReal.continuous_rpow_const (y := 2)).continuousAt.comp
              (continuous_eNorm.continuousAt.comp (continuousAt_const.mul ((continuousAt_const.add
                (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).inv₀ (by simp))))
          have hlim_y := (hc0.tendsto.comp hεs_tend).liminf_eq
          simp only [Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero, inv_one,
            mul_one] at hlim_y
          exact hlim_y.ge
        refine (lintegral_mono hfat_pt).trans ?_
        refine (lintegral_liminf_le fun j ↦ ?_).trans
          (liminf_le_of_frequently_le'
            (Eventually.of_forall fun j ↦ hε_bound (εs j) (hεs_pos j)).frequently)
        have hcont_j : Continuous (fun y : ℝ ↦
            Vn_fun ((σ : ℂ) + (y : ℂ) * I) *
              (1 + (εs j : ℂ) * ((a : ℂ) - ((σ : ℂ) + (y : ℂ) * I)))⁻¹) := by
          refine (hVn_diff.continuousOn.comp_continuous (by fun_prop)
            fun y ↦ by simpa using hσ).mul ?_
          refine ((by fun_prop : Continuous fun y : ℝ ↦
              1 + (εs j : ℂ) * ((a : ℂ) - ((σ : ℂ) + (y : ℂ) * I))).inv₀ fun y h0 ↦ ?_)
          have hre := congrArg Complex.re h0
          simp only [add_re, one_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, zero_mul,
            sub_zero, zero_re, I_re, add_zero, mul_zero] at hre
          nlinarith [hεs_pos j]
        exact (ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp hcont_j)).measurable
      have hM0_eq : ENNReal.ofReal (Real.sqrt M0) ^ (2 : ℝ) = ENNReal.ofReal M0 ^ (1 : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg M0) zero_le_two,
          Real.rpow_two, Real.sq_sqrt hM0_nn, ENNReal.rpow_one]
      let Vn : LeftHalfPlaneHardySpace a 2 := mkOfDifferentiableOn Vn_fun hVn_diff
        (isInLeftHalfPlaneHardy_of_forall_vertical_le' (M := Real.sqrt M0) hVn_diff
          fun {σ} hσ ↦ by
            have hcont_σ : Continuous (fun y : ℝ ↦ Vn_fun ((σ : ℂ) + (y : ℂ) * I)) :=
              hVn_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by simpa using hσ
            refine eLpNorm_le_of_lintegral_enorm_rpow_le'' (M := Real.sqrt M0) zero_lt_two
              hcont_σ.aestronglyMeasurable ?_
            rw [hM0_eq]
            exact hslice_bound hσ).2
      have hVn_norm_le : ‖Vn‖ ≤ Real.sqrt M0 := by
        have hle_e : leftHalfPlaneHardyENorm a 2 Vn ≤ ENNReal.ofReal (Real.sqrt M0) := by
          refine iSup_le fun σ ↦ ?_
          have hσ_lt : (σ : ℝ) < a := σ.2
          refine eLpNorm_le_of_lintegral_enorm_rpow_le'' (M := Real.sqrt M0) zero_lt_two
            (Vn.continuous_vertical hσ_lt).aestronglyMeasurable ?_
          rw [hM0_eq]
          refine (lintegral_mono fun y ↦ ?_).trans (hslice_bound hσ_lt)
          have hsa : ((σ : ℝ) : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ_lt
          rw [mkOfDifferentiableOn_apply_of_mem _ _ hsa]
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e
        rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg M0)] at h1
      refine ⟨Bn, Vn, hBn_diff, hBn_le1, hVn_norm_le, fun s hs ↦ ?_⟩
      dsimp [Ψn] at hΨn_prod
      rw [hΨn_prod s hs, ← hVn_pow hs, mkOfDifferentiableOn_apply_of_mem _ _ hs]
    choose Bn Vn hBn_diff hBn_le1 hVn_norm_le hΨ_step using hstep
    have hlb_B : TauCeti.IsLocallyBoundedOn (fun n s ↦ Bn n s) (leftHalfPlane a) := by
      rw [TauCeti.isLocallyBoundedOn_def]
      intro K hK _
      exact ⟨1, fun n s hs ↦ hBn_le1 n s (hK hs)⟩
    have hlb_V : TauCeti.IsLocallyBoundedOn (fun n s ↦ Vn n s) (leftHalfPlane a) := by
      rw [TauCeti.isLocallyBoundedOn_def]
      intro K hK hKc
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨0, fun _ _ h ↦ h.elim⟩
      · obtain ⟨s₀, hs₀, hmin⟩ :=
          hKc.exists_isMinOn hKne (continuous_const.sub Complex.continuous_re).continuousOn
        have hs₀_pos : 0 < a - s₀.re := sub_pos.mpr (hK hs₀)
        let C_K : ℝ := (4 / (Real.pi * (a - s₀.re))) ^ ((1 : ℝ) / 2) * Real.sqrt M0
        refine ⟨C_K, fun n s hs ↦ ?_⟩
        have hs_pos : 0 < a - s.re := sub_pos.mpr (hK hs)
        have hre_le : a - s₀.re ≤ a - s.re := by simpa using hmin hs
        have h1 := (Vn n).norm_apply_le_of_pos (hK hs)
        refine h1.trans (mul_le_mul ?_ (hVn_norm_le n) (norm_nonneg (Vn n))
          (Real.rpow_nonneg (by positivity) _))
        exact Real.rpow_le_rpow (div_nonneg zero_le_four (mul_pos Real.pi_pos hs_pos).le)
          (div_le_div_of_nonneg_left (by norm_num) (mul_pos Real.pi_pos hs₀_pos)
            (mul_le_mul_of_nonneg_left hre_le Real.pi_pos.le)) (by positivity)
    obtain ⟨φ₁, B, hφ₁, hB_diff, hB_lim⟩ :=
      TauCeti.montel (isOpen_leftHalfPlane a) hBn_diff hlb_B
    obtain ⟨φ₂, V_fun, hφ₂, hV_diff, hV_lim⟩ :=
      TauCeti.montel (isOpen_leftHalfPlane a) (fun n ↦ (Vn (φ₁ n)).differentiableOn)
        (hlb_V.comp φ₁)
    have hB_lim' : TendstoLocallyUniformlyOn (fun n ↦ Bn (φ₁ (φ₂ n))) B atTop
        (leftHalfPlane a) := fun u hu x hx ↦
      let ⟨t, ht, hev⟩ := hB_lim u hu x hx; ⟨t, ht, hφ₂.tendsto_atTop.eventually hev⟩
    have hB_le1 : ∀ s ∈ leftHalfPlane a, ‖B s‖ ≤ 1 := fun s hs ↦
      le_of_tendsto (hB_lim'.tendsto_at hs).norm (Eventually.of_forall fun n ↦ hBn_le1 _ s hs)
    let F₂ : LeftHalfPlaneHardySpace a 2 := mkOfDifferentiableOn V_fun hV_diff
      (isInLeftHalfPlaneHardy_of_forall_vertical_le' (M := Real.sqrt M0) hV_diff
        fun {σ} hσ ↦ by
          have hcont_σ : Continuous (fun y : ℝ ↦ V_fun ((σ : ℂ) + (y : ℂ) * I)) :=
            hV_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by simpa using hσ
          refine eLpNorm_le_of_lintegral_enorm_rpow_le'' (M := Real.sqrt M0) zero_lt_two
            hcont_σ.aestronglyMeasurable ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg M0) zero_le_two,
            Real.rpow_two, Real.sq_sqrt hM0_nn]
          have hfat_y : ∀ y : ℝ,
              ‖V_fun ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ (2 : ℝ) ≤
                liminf (fun n : ℕ ↦ ‖Vn (φ₁ (φ₂ n)) ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ (2 : ℝ))
                  atTop := fun y ↦ by
            have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ
            exact (((ENNReal.continuous_rpow_const (y := 2)).comp continuous_eNorm).tendsto
              (V_fun ((σ : ℂ) + (y : ℂ) * I)) |>.comp (hV_lim.tendsto_at hsa)).liminf_eq.ge
          refine (lintegral_mono hfat_y).trans ?_
          refine (lintegral_liminf_le fun n ↦ (ENNReal.continuous_rpow_const.comp
            (continuous_eNorm.comp ((Vn (φ₁ (φ₂ n))).continuous_vertical hσ))).measurable).trans ?_
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
          refine (lintegral_enorm_rpow_le_of_eLpNorm_le' zero_lt_two
            ((Vn (φ₁ (φ₂ n))).continuous_vertical hσ)
            ((Vn (φ₁ (φ₂ n))).eLpNorm_vertical_le_ofReal_toReal hσ)).trans ?_
          rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg zero_le_two]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖Vn (φ₁ (φ₂ n))‖ ^ (2 : ℝ)
              ≤ (Real.sqrt M0) ^ (2 : ℝ) :=
                Real.rpow_le_rpow (norm_nonneg _) (hVn_norm_le _) zero_le_two
            _ = M0 := by rw [Real.rpow_two, Real.sq_sqrt hM0_nn]).2
    have hF₂_norm : ‖F₂‖ ≤ Real.sqrt M0 := by
      have hle_e : leftHalfPlaneHardyENorm a 2 F₂ ≤ ENNReal.ofReal (Real.sqrt M0) := by
        refine iSup_le fun σ ↦ ?_
        have hσ_lt : (σ : ℝ) < a := σ.2
        have h1 : eLpNorm (fun y : ℝ ↦ V_fun (((σ : ℝ) : ℂ) + (y : ℂ) * I))
            (ENNReal.ofReal 2) volume ≤ ENNReal.ofReal (Real.sqrt M0) := by
          have hcont_σ : Continuous (fun y : ℝ ↦ V_fun (((σ : ℝ) : ℂ) + (y : ℂ) * I)) :=
            hV_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by simpa using hσ_lt
          refine eLpNorm_le_of_lintegral_enorm_rpow_le'' (M := Real.sqrt M0) zero_lt_two
            hcont_σ.aestronglyMeasurable ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg M0) zero_le_two,
            Real.rpow_two, Real.sq_sqrt hM0_nn]
          have hfat_y : ∀ y : ℝ,
              ‖V_fun (((σ : ℝ) : ℂ) + (y : ℂ) * I)‖ₑ ^ (2 : ℝ) ≤
                liminf (fun n : ℕ ↦ ‖Vn (φ₁ (φ₂ n)) (((σ : ℝ) : ℂ) + (y : ℂ) * I)‖ₑ ^ (2 : ℝ))
                  atTop := fun y ↦ by
            have hsa : ((σ : ℝ) : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ_lt
            exact (((ENNReal.continuous_rpow_const (y := 2)).comp continuous_eNorm).tendsto
              (V_fun (((σ : ℝ) : ℂ) + (y : ℂ) * I)) |>.comp (hV_lim.tendsto_at hsa)).liminf_eq.ge
          refine (lintegral_mono hfat_y).trans ?_
          refine (lintegral_liminf_le fun n ↦
            (ENNReal.continuous_rpow_const.comp
              (continuous_eNorm.comp
                ((Vn (φ₁ (φ₂ n))).continuous_vertical hσ_lt))).measurable).trans ?_
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
          refine (lintegral_enorm_rpow_le_of_eLpNorm_le' zero_lt_two
            ((Vn (φ₁ (φ₂ n))).continuous_vertical hσ_lt)
            ((Vn (φ₁ (φ₂ n))).eLpNorm_vertical_le_ofReal_toReal hσ_lt)).trans ?_
          rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg zero_le_two]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖Vn (φ₁ (φ₂ n))‖ ^ (2 : ℝ)
              ≤ (Real.sqrt M0) ^ (2 : ℝ) :=
                Real.rpow_le_rpow (norm_nonneg _) (hVn_norm_le _) zero_le_two
            _ = M0 := by rw [Real.rpow_two, Real.sq_sqrt hM0_nn]
        refine (le_of_eq (eLpNorm_congr_ae (ae_of_all _ fun y ↦ ?_))).trans h1
        exact mkOfDifferentiableOn_apply_of_mem _ _ (by simpa using hσ_lt)
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e
      rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg M0)] at h1
    let F₁ : LeftHalfPlaneHardySpace a 2 := mkOfDifferentiableOn (fun s ↦ B s * F₂ s)
      (hB_diff.mul F₂.differentiableOn)
      (isInLeftHalfPlaneHardy_of_forall_vertical_le'
        (M := (leftHalfPlaneHardyENorm a 2 F₂).toReal) (hB_diff.mul F₂.differentiableOn)
        fun {σ} hσ ↦ by
          change eLpNorm (fun y : ℝ ↦ (B * ⇑F₂) ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal 2) volume ≤
            ENNReal.ofReal (leftHalfPlaneHardyENorm a 2 F₂).toReal
          rw [ENNReal.ofReal_toReal F₂.enorm_ne_top]
          refine (eLpNorm_mono_eNorm
            (((hB_diff.mul F₂.differentiableOn).continuousOn.comp_continuous (by fun_prop)
              fun y ↦ by simpa using hσ).aestronglyMeasurable) fun y ↦ ?_).trans
            (eLpNorm_vertical_le_leftHalfPlaneHardyENorm hσ)
          dsimp only [Function.comp_apply, Pi.mul_apply]
          rw [eNorm_mul]
          refine mul_le_of_le_one_left' ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.mpr (hB_le1 _ (by simpa using hσ))).2
    have hF₁_norm : ‖F₁‖ ≤ Real.sqrt M0 := by
      refine le_trans ?_ hF₂_norm
      have hle_e : leftHalfPlaneHardyENorm a 2 F₁ ≤ leftHalfPlaneHardyENorm a 2 F₂ := by
        refine iSup_le fun σ ↦ ?_
        have hσ_lt : (σ : ℝ) < a := σ.2
        refine (eLpNorm_mono_eNorm (F₁.continuous_vertical hσ_lt).aestronglyMeasurable
          fun y ↦ ?_).trans (eLpNorm_vertical_le_leftHalfPlaneHardyENorm hσ_lt)
        have hsa : ((σ : ℝ) : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ_lt
        rw [mkOfDifferentiableOn_apply_of_mem _ _ hsa, eNorm_mul]
        refine mul_le_of_le_one_left' ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.mpr (hB_le1 _ hsa)
      exact ENNReal.toReal_mono F₂.enorm_ne_top hle_e
    refine ⟨F₁, F₂, ?_, ?_, fun s hs ↦ ?_⟩
    · calc ‖F₁‖ ^ 2 ≤ (Real.sqrt M0) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hF₁_norm 2
        _ = M0 := Real.sq_sqrt hM0_nn
    · calc ‖F₂‖ ^ 2 ≤ (Real.sqrt M0) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hF₂_norm 2
        _ = M0 := Real.sq_sqrt hM0_nn
    · rw [mkOfDifferentiableOn_apply_of_mem _ _ hs, mkOfDifferentiableOn_apply_of_mem _ _ hs,
        mul_assoc, ← sq]
      have hc_s : ContinuousAt (fun t : ℝ ↦ Ψ (s - (t : ℂ))) 0 :=
        (Ψ.analyticAt hs).continuousAt.comp_of_eq
          (continuousAt_const.sub Complex.continuous_ofReal.continuousAt) (sub_zero s)
      have hlim_lhs : Tendsto (fun n : ℕ ↦ Ψ (s - (δ (φ₁ (φ₂ n)) : ℂ))) atTop (𝓝 (Ψ s)) := by
        simpa [Function.comp_def] using hc_s.tendsto.comp
          (hδ_tend.comp (hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop))
      exact tendsto_nhds_unique (hlim_lhs.congr fun n ↦ hΨ_step _ s hs)
        ((hB_lim'.tendsto_at hs).mul ((hV_lim.tendsto_at hs).pow 2))

/-- **`L¹(ℝ)` vertical convergence on `H¹(ℂ_{<a})`**: for every `Ψ : LeftHalfPlaneHardySpace a 1`,
`Ψ (σ + i ·)` converges in `L¹(ℝ)` to `boundaryFun Ψ` as `σ → a⁻`. -/
theorem tendsto_eLpNorm_vertical_sub_boundaryFunOne (Ψ : LeftHalfPlaneHardySpace a 1) :
    Tendsto (fun σ : ℝ ↦
        eLpNorm (fun y : ℝ ↦ Ψ ((σ : ℂ) + (y : ℂ) * I) - boundaryFun Ψ y)
          (ENNReal.ofReal 1) volume)
      (𝓝[<] a) (𝓝 0) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨F₁, F₂, -, -, hprod⟩ := exists_hardyOne_square_factorization Ψ
  have hbΨ_ae : ∀ᵐ y : ℝ ∂volume,
      boundaryFun Ψ y = boundaryFunTwo F₁ y * boundaryFunTwo F₂ y := by
    filter_upwards [ae_tendsto_boundaryFun Ψ, F₁.ae_tendsto_boundaryFunTwo,
      F₂.ae_tendsto_boundaryFunTwo] with y hyΨ hy1 hy2
    have hlim : Tendsto (fun σ : ℝ ↦ Ψ ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a)
        (𝓝 (boundaryFunTwo F₁ y * boundaryFunTwo F₂ y)) := by
      refine (hy1.mul hy2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact (hprod _ (by simpa using hσ)).symm
    have : (𝓝[<] a).NeBot := nhdsLT_neBot'' a
    exact tendsto_nhds_unique hyΨ hlim
  have hT1 : Tendsto (fun σ : ℝ ↦
      eLpNorm (fun y : ℝ ↦
        (F₁ ((σ : ℂ) + (y : ℂ) * I) - boundaryFunTwo F₁ y) * F₂ ((σ : ℂ) + (y : ℂ) * I))
        (ENNReal.ofReal 1) volume) (𝓝[<] a) (𝓝 0) := by
    have hprod_lim : Tendsto (fun σ : ℝ ↦
        eLpNorm (fun y : ℝ ↦ F₁ ((σ : ℂ) + (y : ℂ) * I) - boundaryFunTwo F₁ y) 2 volume *
          ENNReal.ofReal ‖F₂‖) (𝓝[<] a) (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const
        F₁.tendsto_eLpNorm_vertical_sub_boundaryFunTwo (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_lim
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hF1σ_m : AEStronglyMeasurable (fun y : ℝ ↦ F₁ ((σ : ℂ) + (y : ℂ) * I)) volume :=
      (F₁.continuous_vertical hσ).aestronglyMeasurable
    have hF1b_m := aestronglyMeasurable_boundaryFunTwo F₁
    have hF2σ_m : AEStronglyMeasurable (fun y : ℝ ↦ F₂ ((σ : ℂ) + (y : ℂ) * I)) volume :=
      (F₂.continuous_vertical hσ).aestronglyMeasurable
    have hcs := MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (μ := volume) (p := 2) (q := 2) (r := 1)
      (fun x y : ℂ ↦ x * y) 1 continuous_mul (hF1σ_m.sub hF1b_m) hF2σ_m
      (.of_forall fun y ↦ by simp)
    rw [ENNReal.coe_one, one_mul] at hcs
    rw [ENNReal.ofReal_one]
    have h2 : eLpNorm (fun y : ℝ ↦ F₂ ((σ : ℂ) + (y : ℂ) * I)) 2 volume ≤ ENNReal.ofReal ‖F₂‖ := by
      change eLpNorm (fun y : ℝ ↦ F₂ ((σ : ℂ) + (y : ℂ) * I)) 2 volume ≤
        ENNReal.ofReal (leftHalfPlaneHardyENorm a 2 F₂).toReal
      simpa only [ENNReal.ofReal_ofNat] using F₂.eLpNorm_vertical_le_ofReal_toReal hσ
    exact hcs.trans (mul_le_mul_right h2 _)
  have hT2 : Tendsto (fun σ : ℝ ↦
      eLpNorm (fun y : ℝ ↦
        boundaryFunTwo F₁ y * (F₂ ((σ : ℂ) + (y : ℂ) * I) - boundaryFunTwo F₂ y))
        (ENNReal.ofReal 1) volume) (𝓝[<] a) (𝓝 0) := by
    have hprod_lim : Tendsto (fun σ : ℝ ↦
        ENNReal.ofReal ‖F₁‖ *
          eLpNorm (fun y : ℝ ↦ F₂ ((σ : ℂ) + (y : ℂ) * I) - boundaryFunTwo F₂ y) 2 volume)
        (𝓝[<] a) (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        F₂.tendsto_eLpNorm_vertical_sub_boundaryFunTwo (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_lim
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hF1b_m := aestronglyMeasurable_boundaryFunTwo F₁
    have hF2σ_m : AEStronglyMeasurable (fun y : ℝ ↦ F₂ ((σ : ℂ) + (y : ℂ) * I)) volume :=
      (F₂.continuous_vertical hσ).aestronglyMeasurable
    have hF2b_m := aestronglyMeasurable_boundaryFunTwo F₂
    have hcs := MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (μ := volume) (p := 2) (q := 2) (r := 1)
      (fun x y : ℂ ↦ x * y) 1 continuous_mul hF1b_m (hF2σ_m.sub hF2b_m)
      (.of_forall fun y ↦ by simp)
    rw [ENNReal.coe_one, one_mul] at hcs
    rw [ENNReal.ofReal_one]
    exact hcs.trans (mul_le_mul_left (eLpNorm_boundaryFunTwo_eq F₁).le _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hT1.add hT2)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have heq_ae : (fun y : ℝ ↦ Ψ ((σ : ℂ) + (y : ℂ) * I) - boundaryFun Ψ y) =ᵐ[volume]
      fun y : ℝ ↦
        (F₁ ((σ : ℂ) + (y : ℂ) * I) - boundaryFunTwo F₁ y) * F₂ ((σ : ℂ) + (y : ℂ) * I) +
          boundaryFunTwo F₁ y * (F₂ ((σ : ℂ) + (y : ℂ) * I) - boundaryFunTwo F₂ y) := by
    filter_upwards [hbΨ_ae] with y hy
    rw [hprod _ (by simpa using hσ), hy]; ring
  rw [eLpNorm_congr_ae heq_ae, ENNReal.ofReal_one]
  exact eLpNorm_add_le (hp1 := le_rfl)

end HardyOneConvergence

end LeftHalfPlaneHardySpace
end Complex
