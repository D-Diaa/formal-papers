/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.ReactionDiffusion
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletHeatSemigroup
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DampedMildVariation
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletDuhamelFubini
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pathwise Feedback Difference Bounds for Stochastic Reaction-Diffusion Systems

This module proves the exponentially damped variation-of-constants formula and uniform pathwise
difference bound in `RDStateSpace r` for feedback-coupled stochastic reaction-diffusion systems
driven by the 1D Dirichlet heat semigroup and space-time white noise.

## Main results

- `PaperLib.ProbabilityTheory.rd_feedback_difference_bound`: existence of a $\lambda$-damped
  mild stochastic convolution `Γ_diff` for the feedback diffusion difference and the uniform
  pathwise bound `‖Z t ω - Yn t ω‖ ≤ e^{-λ t} ‖x₀ - y₀‖ + √r B_f / λ + ‖Γ_diff t ω‖` up to any
  random horizon `T_ω`.

## References

- S. Cerrai, "Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
  reaction term", *Probability Theory and Related Fields* 125(2), 271-304 (2003),
  DOI `10.1007/s00440-002-0230-6`.
- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Chapter 7, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace PaperLib.ProbabilityTheory

section ReactionDiffusionFeedbackBounds

private lemma isNormalCylindricalBrownian_coord' {r : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ (fun p : Fin r × ℕ ↦ β p.1 p.2) P) (i : Fin r) :
    IsNormalCylindricalBrownian ℱ (β i) P :=
  ⟨hβ.isProbabilityMeasure,
    hβ.isCylindricalPreBrownian.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2,
    fun k ω ↦ hβ.continuous_path (i, k) ω, hβ.iIndepFun.precomp fun _ _ h ↦ (Prod.mk.inj h).2,
    fun _ h1 h2 ↦ hβ.measurableSet_zero_of_null h1 h2, hβ.isRightContinuous⟩

private lemma eqOn_Ioc_of_rat {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioc 0 T)) (hg : ContinuousOn g (Ioc 0 T))
    (hrat : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) ≤ T → f (q : ℝ) = g (q : ℝ)) :
    ∀ t ∈ Ioc 0 T, f t = g t := fun t ht ↦ by
  have hex : ∀ n : ℕ, ∃ q : ℚ, max 0 (t - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < t :=
    fun n ↦ exists_rat_btwn (max_lt ht.1 (sub_lt_self t (by positivity)))
  choose q hq1 hq2 using hex
  have hq_mem : ∀ n : ℕ, (q n : ℝ) ∈ Ioc 0 T := fun n ↦
    ⟨(le_max_left _ _).trans_lt (hq1 n), (hq2 n).le.trans ht.2⟩
  have hlo : Tendsto (fun n : ℕ ↦ t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa only [one_div, sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hq_nhds : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[Ioc 0 T] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
        (fun n ↦ (le_max_right _ _).trans (hq1 n).le) (fun n ↦ (hq2 n).le))
      (Eventually.of_forall hq_mem)
  exact tendsto_nhds_unique ((hf t ht).tendsto.comp hq_nhds)
    (((hg t ht).tendsto.comp hq_nhds).congr fun n ↦ (hrat (q n) (hq_mem n).1 (hq_mem n).2).symm)

private lemma integral_lam_exp_Ioo_eq' {lam a b : ℝ} (hab : a ≤ b) :
    ∫ r in Ioo a b, lam * Real.exp (-lam * (b - r)) = 1 - Real.exp (-lam * (b - a)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun r ↦ Real.exp (-lam * (b - r))) (lam * Real.exp (-lam * (b - x))) x :=
    fun x _ ↦ ((Real.hasDerivAt_exp _).comp x
      (by simpa using ((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul (-lam))).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun r : ℝ ↦ lam * Real.exp (-lam * (b - r))).intervalIntegrable a b)]
  simp

private lemma integrableOn_lam_exp_rdHeatSemigroup {r : ℕ} {lam t : ℝ} (hlam : 0 ≤ lam)
    {X : ℝ≥0 → RDStateSpace r} (hX : Continuous X) :
    IntegrableOn (fun r_t : ℝ ↦ (lam * Real.exp (-lam * (t - r_t))) •
      rdHeatSemigroupMap r (t - r_t) (X r_t.toNNReal)) (Ioo (0 : ℝ) t) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) := ⟨by simp⟩
  have hXc : Continuous (fun r_t : ℝ ↦ X r_t.toNNReal) := hX.comp continuous_real_toNNReal
  obtain ⟨C_X, hCX⟩ : ∃ C : ℝ, ∀ r_t ∈ Icc (0 : ℝ) t, ‖X r_t.toNNReal‖ ≤ C :=
    ⟨_, fun s hs ↦ le_csSup (isCompact_Icc.image hXc.norm).bddAbove ⟨s, hs, rfl⟩⟩
  have hcont : ContinuousOn (fun r_t : ℝ ↦ (lam * Real.exp (-lam * (t - r_t))) •
      rdHeatSemigroupMap r (t - r_t) (X r_t.toNNReal)) (Ioo (0 : ℝ) t) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn).smul
      ((continuousOn_rdHeatSemigroupMap_Ioi r).comp
        ((continuous_const.sub continuous_id).continuousOn.prodMk hXc.continuousOn)
        fun r_t hr ↦ ⟨sub_pos.mpr hr.2, mem_univ _⟩)
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := lam * C_X)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun r_t hr ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam (Real.exp_pos _).le)]
  have hexp : Real.exp (-lam * (t - r_t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.2])
  exact mul_le_mul (mul_le_of_le_one_right hlam hexp)
    ((norm_rdHeatSemigroupMap_apply_le r (t - r_t) _).trans (hCX r_t ⟨hr.1.le, hr.2.le⟩))
    (norm_nonneg _) hlam

private lemma integrableOn_projIcc_heatKernel_duhamel {v u C_H : ℝ} (hv : 0 < v) (hu : 0 ≤ u)
    (hCH : 0 ≤ C_H) (ξ : unitInterval) {H_f : ℝ → ℝ → ℝ}
    (hH_m : Measurable (Function.uncurry H_f))
    (hH_bd : ∀ s ∈ Ioo (0 : ℝ) u, ∀ η ∈ Ioo (0 : ℝ) 1, |H_f s η| ≤ C_H) :
    IntegrableOn (fun ζ : ℝ ↦
      dirichletHeatKernel v ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
        ∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (u - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
            (Set.projIcc (0 : ℝ) 1 zero_le_one η) * H_f s η)
      (Ioo (0 : ℝ) 1) volume := by
  let μ1 := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ1 := ⟨by simp⟩
  let Ψ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    if q.1.2 ∈ Ioo (0 : ℝ) u then
      (if 0 < u - q.1.2 then
        dirichletHeatKernel (u - q.1.2) (Set.projIcc (0 : ℝ) 1 zero_le_one q.1.1)
          (Set.projIcc (0 : ℝ) 1 zero_le_one q.2)
      else 0) * H_f q.1.2 q.2
    else 0
  have hΨ_m : Measurable Ψ := Measurable.ite
    ((measurableSet_lt measurable_const (measurable_snd.comp measurable_fst)).inter
      (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_const))
    ((measurable_dirichletHeatKernel_pos.comp ((measurable_const.sub
      (measurable_snd.comp measurable_fst)).prodMk
      (((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
        (measurable_fst.comp measurable_fst)).prodMk
        ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
          measurable_snd)))).mul
      (hH_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    measurable_const
  let φ : ℝ → ℝ := fun ζ ↦ ∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
    dirichletHeatKernel (u - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
      (Set.projIcc (0 : ℝ) 1 zero_le_one η) * H_f s η
  have hφ_eq : φ = fun ζ : ℝ ↦ ∫ s : ℝ, ∫ η in Ioo (0 : ℝ) 1, Ψ ((ζ, s), η) := by
    ext ζ; dsimp only [φ]; rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Ioo (0 : ℝ) u
    · rw [Set.indicator_of_mem hs]
      refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
      dsimp only [Ψ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (sub_pos.mpr hs.2) h)]
    · have h0 : ∀ η, Ψ ((ζ, s), η) = 0 := fun η ↦ by
        dsimp only [Ψ]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hs)
      simp only [Set.indicator_of_notMem hs, h0, integral_zero]
  have hφ_m : Measurable φ := by
    rw [hφ_eq]
    exact ((hΨ_m.stronglyMeasurable.integral_prod_right' (ν := μ1)).integral_prod_right'
      (ν := volume)).measurable
  have hφ_bd : ∀ ζ ∈ Ioo (0 : ℝ) 1, |φ ζ| ≤ C_H * u := fun ζ _ ↦ by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) u)) := ⟨by simp⟩
    have hint_C : IntegrableOn (fun _ : ℝ ↦ C_H) (Ioo (0 : ℝ) u) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    dsimp only [φ]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hint_C
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (integrableOn_projIcc_heatKernel_mul (sub_pos.mpr hs.2)
          (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
          (hH_m.comp (measurable_const.prodMk measurable_id)) hCH (hH_bd s hs)).2)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hu, mul_comm]
  exact (integrableOn_projIcc_heatKernel_mul hv ξ hφ_m (mul_nonneg hCH hu) hφ_bd).1

private lemma integrableOn_time_mul_heat_kernel {t C_α C_H : ℝ} (hCα : 0 ≤ C_α) (hCH : 0 ≤ C_H)
    (ξ : unitInterval) {α : ℝ → ℝ} (hα_m : Measurable α) (hα_bd : ∀ s ∈ Ioo (0 : ℝ) t, |α s| ≤ C_α)
    {H_f : ℝ → ℝ → ℝ} (hH_m : Measurable (Function.uncurry H_f))
    (hH_bd : ∀ s ∈ Ioo (0 : ℝ) t, ∀ η ∈ Ioo (0 : ℝ) 1, |H_f s η| ≤ C_H) :
    IntegrableOn (fun s : ℝ ↦ ∫ η in Ioo (0 : ℝ) 1,
      α s * dirichletHeatKernel (t - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * H_f s η)
      (Ioo (0 : ℝ) t) volume := by
  let μ1 := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) := ⟨by simp⟩
  have : IsFiniteMeasure μ1 := ⟨by simp⟩
  have hsm : StronglyMeasurable (fun s : ℝ ↦ ∫ η in Ioo (0 : ℝ) 1,
      α s * (if 0 < t - s then
        dirichletHeatKernel (t - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) else 0) * H_f s η) :=
    (((hα_m.comp measurable_fst).mul (measurable_dirichletHeatKernel_pos.comp
      ((measurable_const.sub measurable_fst).prodMk ((continuous_const.prodMk
        (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))).measurable.comp
        measurable_snd)))).mul hH_m).stronglyMeasurable.integral_prod_right' (ν := μ1)
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C_α * C_H)).mono'
    (hsm.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (sub_pos.mpr hs.2) h)]))
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs]
  have hrew : (∫ η in Ioo (0 : ℝ) 1,
      α s * dirichletHeatKernel (t - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * H_f s η) =
      α s * ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (t - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * H_f s η := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by ring
  rw [hrew, abs_mul]
  exact mul_le_mul (hα_bd s hs) (integrableOn_projIcc_heatKernel_mul (sub_pos.mpr hs.2) ξ
    (hH_m.comp (measurable_const.prodMk measurable_id)) hCH (hH_bd s hs)).2
    (abs_nonneg _) hCα

private lemma rd_feedback_conv_isMildConv {r : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hβ : IsNormalCylindricalBrownian ℱ (fun p : Fin r × ℕ ↦ β p.1 p.2) P)
    {G_diff Γ_sub : ℝ≥0 → Ω → RDStateSpace r}
    (hΓ_sub : IsReactionDiffusionMildConv ℱ P β 0 G_diff Γ_sub) :
    IsReactionDiffusionMildConv ℱ P β lam G_diff
      (fun t ω ↦ Γ_sub t ω -
        ∫ r_t in Ioo (0 : ℝ) (t : ℝ), (lam * Real.exp (-lam * ((t : ℝ) - r_t))) •
          rdHeatSemigroupMap r ((t : ℝ) - r_t) (Γ_sub r_t.toNNReal ω)) := by
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have _ : CompleteSpace (RDStateSpace r) := completeSpace_rdStateSpace r
  have _ : TopologicalSpace.SeparableSpace (RDStateSpace r) := separableSpace_rdStateSpace r
  have _ : SecondCountableTopology (RDStateSpace r) := secondCountableTopology_rdStateSpace r
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  obtain ⟨hΓs_a, hΓs_c, hΓs_0, hΓs_k⟩ := isReactionDiffusionMildConv_iff.mp hΓ_sub
  let Γ_diff : ℝ≥0 → Ω → RDStateSpace r := fun t ω ↦ Γ_sub t ω -
    ∫ r_t in Ioo (0 : ℝ) (t : ℝ), (lam * Real.exp (-lam * ((t : ℝ) - r_t))) •
      rdHeatSemigroupMap r ((t : ℝ) - r_t) (Γ_sub r_t.toNNReal ω)
  rw [isReactionDiffusionMildConv_iff]
  refine ⟨fun t ↦ (hΓs_a t).sub (stronglyAdapted_lam_exp_integral
      (continuousOn_rdHeatSemigroupMap_Ioi r) lam hΓs_a hΓs_c t),
    fun ω ↦ (hΓs_c ω).sub (continuous_lam_exp_integral (continuousOn_rdHeatSemigroupMap_Ioi r)
      (fun u _ ↦ norm_rdHeatSemigroupMap_le_one r u) hlam.le (hΓs_c ω)),
    fun ω ↦ by simpa [Γ_diff] using hΓs_0 ω, fun i t k ↦ ?_⟩
  let b_lp := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  let φ_k : RDStateSpace r →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ ξ in Ioo (0 : ℝ) 1, x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
        dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
      map_add' := fun x y ↦ by
        have hi₁ := integrableOn_projIcc_continuous (φ := fun z ↦
          x.ofLp i z * dirichletSineMode k z) ((x.ofLp i).continuous.mul
            (continuous_dirichletSineMode k))
        have hi₂ := integrableOn_projIcc_continuous (φ := fun z ↦
          y.ofLp i z * dirichletSineMode k z) ((y.ofLp i).continuous.mul
            (continuous_dirichletSineMode k))
        simpa [add_mul] using integral_add hi₁ hi₂
      map_smul' := fun c x ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        simpa [mul_assoc] using integral_const_mul c _ }
    (Real.sqrt 2) (fun x ↦ by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
      have h1 : ∀ ξ : ℝ, ‖x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
          dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)‖ ≤
          Real.sqrt 2 * ‖x‖ := fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hx_norm : ‖x.ofLp i‖ ≤ ‖x‖ := by
          refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x.ofLp j‖) (Finset.mem_univ i)
        exact (mul_le_mul ((ContinuousMap.norm_coe_le_norm (x.ofLp i) _).trans hx_norm)
          (abs_dirichletSineMode_le k _) (abs_nonneg _) (norm_nonneg x)).trans_eq
          (mul_comm _ _)
      have hint_b : Integrable (fun _ : ℝ ↦ Real.sqrt 2 * ‖x‖)
          (volume.restrict (Ioo (0 : ℝ) 1)) := integrable_const _
      exact (norm_integral_le_of_norm_le hint_b (Eventually.of_forall h1)).trans_eq (by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
          ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]))
  have hconv_u : ∀ u ≤ t, ∃ J : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P (β i) b_lp u
        (fun s ω ↦ Real.exp (-dirichletEigenvalue k * ((u : ℝ) - (s : ℝ))) •
          innerSL ℝ (rdSineCouplingVec (G_diff s ω) i k)) J ∧
      (∀ᵐ ω ∂P, φ_k (Γ_sub u ω) = J u ω) := fun u _ ↦ by
    obtain ⟨J, hae, hJ⟩ := hΓs_k i u k
    exact ⟨J, by simpa only [add_zero] using hJ, hae⟩
  obtain ⟨J_lam, hJ_lam, hae_lam⟩ := scalar_damped_wienerIntegral_shift
    (isNormalCylindricalBrownian_coord' hβ i) b_lp hlam
    (fun ω ↦ φ_k.continuous.comp (hΓs_c ω)) t hconv_u
  refine ⟨J_lam, ?_, by simpa [b_lp] using hJ_lam⟩
  filter_upwards [hae_lam] with ω hω
  rw [← hω]
  have hint : IntegrableOn (fun r_t : ℝ ↦ (lam * Real.exp (-lam * ((t : ℝ) - r_t))) •
      rdHeatSemigroupMap r ((t : ℝ) - r_t) (Γ_sub r_t.toNNReal ω)) (Ioo (0 : ℝ) (t : ℝ)) volume :=
    integrableOn_lam_exp_rdHeatSemigroup hlam.le (hΓs_c ω)
  change φ_k (Γ_diff t ω) = φ_k (Γ_sub t ω) - _
  dsimp only [Γ_diff]
  rw [map_sub, ← φ_k.integral_comp_comm hint]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun r_t hr ↦ ?_
  have htr : 0 < (t : ℝ) - r_t := sub_pos.mpr hr.2
  rw [map_smul, smul_eq_mul]
  let x := Γ_sub r_t.toNNReal ω
  have hproj_cont : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) :=
    continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
  let μ1 := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ1 := ⟨by simp⟩
  let G : ℝ → ℝ → ℝ := fun ξ η ↦
    (dirichletHeatKernel ((t : ℝ) - r_t) (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
      (Set.projIcc (0 : ℝ) 1 zero_le_one η) * x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)) *
      dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
  let C_u : ℝ := ∑' m : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * ((t : ℝ) - r_t)))) ^ m
  have hCu0 : 0 ≤ C_u := tsum_nonneg fun _ ↦ by positivity
  have hG_cont : Continuous (Function.uncurry G) :=
    (((continuous_dirichletHeatKernel_of_pos htr).comp ((hproj_cont.comp continuous_fst).prodMk
      (hproj_cont.comp continuous_snd))).mul ((x.ofLp i).continuous.comp
        (hproj_cont.comp continuous_snd))).mul
      ((continuous_dirichletSineMode k).comp (hproj_cont.comp continuous_fst))
  have hG_int : Integrable (Function.uncurry G) (μ1.prod μ1) :=
    (integrable_const (C_u * ‖x.ofLp i‖ * Real.sqrt 2)).mono' hG_cont.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (abs_dirichletHeatKernel_le_tsum htr _ _)
          (ContinuousMap.norm_coe_le_norm (x.ofLp i) _) (abs_nonneg _) hCu0)
          (abs_dirichletSineMode_le k _) (abs_nonneg _) (mul_nonneg hCu0 (norm_nonneg _)))
  have hφ_eval : φ_k (rdHeatSemigroupMap r ((t : ℝ) - r_t) x) =
      Real.exp (-dirichletEigenvalue k * ((t : ℝ) - r_t)) * φ_k x := by
    have hpush : φ_k (rdHeatSemigroupMap r ((t : ℝ) - r_t) x) =
        ∫ ξ in Ioo (0 : ℝ) 1, ∫ η in Ioo (0 : ℝ) 1, G ξ η := by
      dsimp only [φ_k, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      refine setIntegral_congr_fun measurableSet_Ioo fun ξ _ ↦ ?_
      rw [rdHeatSemigroupMap_apply, rdHeatSemigroup_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd htr h), ← integral_mul_const]
    rw [hpush, integral_integral_swap hG_int]
    have hrhs : (∫ η in Ioo (0 : ℝ) 1, ∫ ξ in Ioo (0 : ℝ) 1, G ξ η) =
        ∫ η in Ioo (0 : ℝ) 1, (Real.exp (-dirichletEigenvalue k * ((t : ℝ) - r_t)) *
          dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one η)) *
          x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
      have hrew : (fun ξ : ℝ ↦ G ξ η) = fun ξ ↦
          (dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
            dirichletHeatKernel ((t : ℝ) - r_t) (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
              (Set.projIcc (0 : ℝ) 1 zero_le_one η)) *
            x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η) := by ext ξ; dsimp [G]; ring
      rw [hrew, integral_mul_const, integral_dirichletSineMode_mul_heatKernel k htr]
    rw [hrhs]; dsimp only [φ_k, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by ring
  rw [hφ_eval, show -(dirichletEigenvalue k + lam) * ((t : ℝ) - r_t) =
      (-lam * ((t : ℝ) - r_t)) + (-dirichletEigenvalue k * ((t : ℝ) - r_t)) by ring, Real.exp_add]
  dsimp [x]; ring

private lemma rd_feedback_mild_Ioc {r : ℕ} {Ω : Type*}
    {f₀ f₁ : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {lam : ℝ} {x₀ y₀ : RDStateSpace r} {Z Yn Γ_Z Γ_Y : ℝ≥0 → Ω → RDStateSpace r}
    {ω : Ω} {T_ω : ℝ≥0} {M₀' M₁' C_X : ℝ} (hM₀' : 0 ≤ M₀') (hM₁' : 0 ≤ M₁') (hCX : 0 ≤ C_X)
    (hZ_c : ContinuousOn (fun s ↦ Z s ω) (Ioi 0))
    (hY_c : ContinuousOn (fun s ↦ Yn s ω) (Ioi 0))
    (hGZ_c : Continuous (fun s ↦ Γ_Z s ω)) (hGY_c : Continuous (fun s ↦ Γ_Y s ω))
    {F₀ F₁ X_sub : Fin r → ℝ → ℝ → ℝ}
    (hF₀_m : ∀ i, Measurable (Function.uncurry (F₀ i)))
    (hF₁_m : ∀ i, Measurable (Function.uncurry (F₁ i)))
    (hXsub_m : ∀ i, Measurable (Function.uncurry (X_sub i)))
    (hF₀_bd : ∀ i, ∀ s ∈ Ioo (0 : ℝ) (T_ω : ℝ), ∀ η ∈ Ioo (0 : ℝ) 1, |F₀ i s η| ≤ M₀')
    (hF₁_bd : ∀ i, ∀ s ∈ Ioo (0 : ℝ) (T_ω : ℝ), ∀ η ∈ Ioo (0 : ℝ) 1, |F₁ i s η| ≤ M₁')
    (hXsub_bd : ∀ i, ∀ s ∈ Ioo (0 : ℝ) (T_ω : ℝ), ∀ η ∈ Ioo (0 : ℝ) 1, |X_sub i s η| ≤ C_X)
    (hrat : ∀ q : ℚ, 0 ≤ (q : ℝ) →
      (∀ (i : Fin r) (ξ : unitInterval),
        (Z (q : ℝ).toNNReal ω).ofLp i ξ = rdHeatSemigroup r ((q : ℝ).toNNReal : ℝ) x₀ i ξ +
          (∫ s in Ioo (0 : ℝ) ((q : ℝ).toNNReal : ℝ), ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (((q : ℝ).toNNReal : ℝ) - s) ξ
              (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
              (rdNemytskiiEval f₀ s (Z s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η) +
                (0 : RDStateSpace r).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η))) +
          (Γ_Z (q : ℝ).toNNReal ω).ofLp i ξ) ∧
      (∀ (i : Fin r) (ξ : unitInterval),
        (Yn (q : ℝ).toNNReal ω).ofLp i ξ = rdHeatSemigroup r ((q : ℝ).toNNReal : ℝ) y₀ i ξ +
          (∫ s in Ioo (0 : ℝ) ((q : ℝ).toNNReal : ℝ), ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (((q : ℝ).toNNReal : ℝ) - s) ξ
              (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
              (rdNemytskiiEval f₁ s (Yn s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η) +
                (lam • (Z s.toNNReal ω - Yn s.toNNReal ω)).ofLp i
                  (Set.projIcc (0 : ℝ) 1 zero_le_one η))) +
          (Γ_Y (q : ℝ).toNNReal ω).ofLp i ξ))
    (hF₀_eq : ∀ i s η, 0 < s →
      F₀ i s η = rdNemytskiiEval f₀ s (Z s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η))
    (hF₁_eq : ∀ i s η, 0 < s →
      F₁ i s η = rdNemytskiiEval f₁ s (Yn s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η))
    (hXsub_eq : ∀ i s η,
      X_sub i s η = lam * (Z s.toNNReal ω - Yn s.toNNReal ω).ofLp i
        (Set.projIcc (0 : ℝ) 1 zero_le_one η)) :
    ∀ (u : ℝ), u ∈ Ioc 0 (T_ω : ℝ) → ∀ (i : Fin r) (ξ : unitInterval),
      (Z u.toNNReal ω - Yn u.toNNReal ω).ofLp i ξ =
        rdHeatSemigroup r u (x₀ - y₀) i ξ +
          (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
              (F₀ i s η - F₁ i s η)) -
          (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * X_sub i s η) +
          (Γ_Z u.toNNReal ω - Γ_Y u.toNNReal ω).ofLp i ξ := fun u hu i ξ ↦ by
  have hZ_cont_Ioc : ContinuousOn (fun v : ℝ ↦ (Z v.toNNReal ω).ofLp i ξ) (Ioc 0 (T_ω : ℝ)) :=
    (continuous_eval_const ξ |>.comp (PiLp.continuous_apply 2 _ i)).comp_continuousOn
      (hZ_c.comp continuous_real_toNNReal.continuousOn fun v hv ↦ NNReal.coe_pos.mp (by
        rw [Real.coe_toNNReal _ hv.1.le]; exact hv.1))
  have hY_cont_Ioc : ContinuousOn (fun v : ℝ ↦ (Yn v.toNNReal ω).ofLp i ξ) (Ioc 0 (T_ω : ℝ)) :=
    (continuous_eval_const ξ |>.comp (PiLp.continuous_apply 2 _ i)).comp_continuousOn
      (hY_c.comp continuous_real_toNNReal.continuousOn fun v hv ↦ NNReal.coe_pos.mp (by
        rw [Real.coe_toNNReal _ hv.1.le]; exact hv.1))
  have hsg_cont : ∀ z : RDStateSpace r,
      ContinuousOn (fun v : ℝ ↦ rdHeatSemigroup r v z i ξ) (Ioc 0 (T_ω : ℝ)) := fun z ↦
    ((continuous_eval_const ξ |>.comp (PiLp.continuous_apply 2 _ i)).comp_continuousOn
      ((continuousOn_rdHeatSemigroupMap_Ioi r).comp
        (continuousOn_id.prodMk (continuousOn_const (c := z)))
        fun v (hv : v ∈ Ioc 0 (T_ω : ℝ)) ↦ ⟨hv.1, mem_univ _⟩)).congr
      fun v _ ↦ by simp only [Function.comp_def, id_eq, rdHeatSemigroupMap_apply]
  have hGZ_cont : ContinuousOn (fun v : ℝ ↦ (Γ_Z v.toNNReal ω).ofLp i ξ) (Ioc 0 (T_ω : ℝ)) :=
    ((continuous_eval_const ξ |>.comp (PiLp.continuous_apply 2 _ i)).comp
      (hGZ_c.comp continuous_real_toNNReal)).continuousOn
  have hGY_cont : ContinuousOn (fun v : ℝ ↦ (Γ_Y v.toNNReal ω).ofLp i ξ) (Ioc 0 (T_ω : ℝ)) :=
    ((continuous_eval_const ξ |>.comp (PiLp.continuous_apply 2 _ i)).comp
      (hGY_c.comp continuous_real_toNNReal)).continuousOn
  have hD_Z : ContinuousOn (fun v : ℝ ↦ ∫ s in Ioo (0 : ℝ) v, ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel (v - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F₀ i s η)
      (Ioc 0 (T_ω : ℝ)) :=
    (continuousOn_rdDuhamel ξ (hF₀_m i) hM₀' (hF₀_bd i)).mono Ioc_subset_Icc_self
  have hD_Y : ContinuousOn (fun v : ℝ ↦ ∫ s in Ioo (0 : ℝ) v, ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel (v - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        (F₁ i s η + X_sub i s η)) (Ioc 0 (T_ω : ℝ)) :=
    (continuousOn_rdDuhamel ξ (F := fun s η ↦ F₁ i s η + X_sub i s η)
      ((hF₁_m i).add (hXsub_m i)) (add_nonneg hM₁' hCX)
      fun s hs η hη ↦ (abs_add_le _ _).trans (add_le_add (hF₁_bd i s hs η hη)
        (hXsub_bd i s hs η hη))).mono Ioc_subset_Icc_self
  have hZ_u : (Z u.toNNReal ω).ofLp i ξ = rdHeatSemigroup r u x₀ i ξ +
      (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F₀ i s η) +
      (Γ_Z u.toNNReal ω).ofLp i ξ :=
    eqOn_Ioc_of_rat hZ_cont_Ioc (((hsg_cont x₀).add hD_Z).add hGZ_cont) (fun q hq0 _ ↦ by
      have hq := (hrat q hq0.le).1 i ξ
      rw [Real.coe_toNNReal (q : ℝ) hq0.le] at hq
      refine hq.trans ?_; congr 2
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
      rw [hF₀_eq i s η hs.1]; simp) u hu
  have hY_u : (Yn u.toNNReal ω).ofLp i ξ = rdHeatSemigroup r u y₀ i ξ +
      (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          (F₁ i s η + X_sub i s η)) +
      (Γ_Y u.toNNReal ω).ofLp i ξ :=
    eqOn_Ioc_of_rat hY_cont_Ioc (((hsg_cont y₀).add hD_Y).add hGY_cont) (fun q hq0 _ ↦ by
      have hq := (hrat q hq0.le).2 i ξ
      rw [Real.coe_toNNReal (q : ℝ) hq0.le] at hq
      refine hq.trans ?_; congr 2
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
      rw [hF₁_eq i s η hs.1, hXsub_eq i s η]; simp [smul_eq_mul]) u hu
  have hsg_sub : rdHeatSemigroup r u x₀ i ξ - rdHeatSemigroup r u y₀ i ξ =
      rdHeatSemigroup r u (x₀ - y₀) i ξ := by
    rw [← rdHeatSemigroupMap_apply, ← rdHeatSemigroupMap_apply, ← rdHeatSemigroupMap_apply,
      map_sub, WithLp.ofLp_sub, Pi.sub_apply, ContinuousMap.sub_apply]
  have hi_split : (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F₀ i s η) -
      (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          (F₁ i s η + X_sub i s η)) =
      (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          (F₀ i s η - F₁ i s η)) -
      (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * X_sub i s η) := by
    have hbd₀ : ∀ s ∈ Ioo (0 : ℝ) u, ∀ η ∈ Ioo (0 : ℝ) 1, |F₀ i s η| ≤ M₀' :=
      fun s hs η hη ↦ hF₀_bd i s ⟨hs.1, hs.2.trans_le hu.2⟩ η hη
    have hbd₁ : ∀ s ∈ Ioo (0 : ℝ) u, ∀ η ∈ Ioo (0 : ℝ) 1, |F₁ i s η| ≤ M₁' :=
      fun s hs η hη ↦ hF₁_bd i s ⟨hs.1, hs.2.trans_le hu.2⟩ η hη
    have hbdX : ∀ s ∈ Ioo (0 : ℝ) u, ∀ η ∈ Ioo (0 : ℝ) 1, |X_sub i s η| ≤ C_X :=
      fun s hs η hη ↦ hXsub_bd i s ⟨hs.1, hs.2.trans_le hu.2⟩ η hη
    have hi₀ : IntegrableOn (fun s : ℝ ↦ ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F₀ i s η)
        (Ioo (0 : ℝ) u) volume :=
      IntegrableOn.congr_fun (integrableOn_time_mul_heat_kernel zero_le_one hM₀' ξ
        (α := fun _ : ℝ ↦ 1) measurable_const (fun _ _ ↦ by norm_num) (hF₀_m i) hbd₀)
        (fun s _ ↦ setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by rw [one_mul])
        measurableSet_Ioo
    have hi₁ : IntegrableOn (fun s : ℝ ↦ ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F₁ i s η)
        (Ioo (0 : ℝ) u) volume :=
      IntegrableOn.congr_fun (integrableOn_time_mul_heat_kernel zero_le_one hM₁' ξ
        (α := fun _ : ℝ ↦ 1) measurable_const (fun _ _ ↦ by norm_num) (hF₁_m i) hbd₁)
        (fun s _ ↦ setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by rw [one_mul])
        measurableSet_Ioo
    have hiX : IntegrableOn (fun s : ℝ ↦ ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * X_sub i s η)
        (Ioo (0 : ℝ) u) volume :=
      IntegrableOn.congr_fun (integrableOn_time_mul_heat_kernel zero_le_one hCX ξ
        (α := fun _ : ℝ ↦ 1) measurable_const (fun _ _ ↦ by norm_num) (hXsub_m i) hbdX)
        (fun s _ ↦ setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by rw [one_mul])
        measurableSet_Ioo
    have hadd_Y : (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          (F₁ i s η + X_sub i s η)) =
        (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F₁ i s η) +
        (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * X_sub i s η) := by
      rw [← integral_add hi₁ hiX]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have h1 := (integrableOn_projIcc_heatKernel_mul (sub_pos.mpr hs.2) ξ
        (φ := fun η ↦ F₁ i s η)
        ((hF₁_m i).comp (measurable_const.prodMk measurable_id)) hM₁' (hbd₁ s hs)).1
      have h2 := (integrableOn_projIcc_heatKernel_mul (sub_pos.mpr hs.2) ξ
        (φ := fun η ↦ X_sub i s η)
        ((hXsub_m i).comp (measurable_const.prodMk measurable_id)) hCX (hbdX s hs)).1
      rw [← integral_add h1 h2]
      exact setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by ring
    have hsub_Z : (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F₀ i s η) -
        (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F₁ i s η) =
        ∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
            (F₀ i s η - F₁ i s η) := by
      rw [← integral_sub hi₀ hi₁]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have h1 := (integrableOn_projIcc_heatKernel_mul (sub_pos.mpr hs.2) ξ
        (φ := fun η ↦ F₀ i s η)
        ((hF₀_m i).comp (measurable_const.prodMk measurable_id)) hM₀' (hbd₀ s hs)).1
      have h2 := (integrableOn_projIcc_heatKernel_mul (sub_pos.mpr hs.2) ξ
        (φ := fun η ↦ F₁ i s η)
        ((hF₁_m i).comp (measurable_const.prodMk measurable_id)) hM₁' (hbd₁ s hs)).1
      rw [← integral_sub h1 h2]
      exact setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by ring
    rw [hadd_Y, ← sub_sub, hsub_Z]
  rw [WithLp.ofLp_sub, Pi.sub_apply, ContinuousMap.sub_apply, hZ_u, hY_u]
  have hΓ_pt : (Γ_Z u.toNNReal ω).ofLp i ξ - (Γ_Y u.toNNReal ω).ofLp i ξ =
      (Γ_Z u.toNNReal ω - Γ_Y u.toNNReal ω).ofLp i ξ := rfl
  rw [← hΓ_pt]
  linarith [hsg_sub, hi_split]

private lemma rd_feedback_comp_bound {r : ℕ} {Ω : Type*}
    {f₀ f₁ : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {x₀ y₀ : RDStateSpace r}
    {Z Yn Γ_sub Γ_diff : ℝ≥0 → Ω → RDStateSpace r}
    {ω : Ω} {T_ω t : ℝ≥0} {B_f M₀' M₁' C_X : ℝ} (ht_pos : 0 < t) (htT : t ≤ T_ω)
    (hBf0 : 0 ≤ B_f) (hM₀' : 0 ≤ M₀') (hM₁' : 0 ≤ M₁') (hCX : 0 ≤ C_X)
    (hΓs_c : Continuous (fun s ↦ Γ_sub s ω))
    (hΓd_eq : Γ_diff t ω = Γ_sub t ω -
      ∫ r_t in Ioo (0 : ℝ) (t : ℝ), (lam * Real.exp (-lam * ((t : ℝ) - r_t))) •
        rdHeatSemigroupMap r ((t : ℝ) - r_t) (Γ_sub r_t.toNNReal ω))
    {F₀ F₁ X_sub : Fin r → ℝ → ℝ → ℝ}
    (hF₀_m : ∀ i, Measurable (Function.uncurry (F₀ i)))
    (hF₁_m : ∀ i, Measurable (Function.uncurry (F₁ i)))
    (hXsub_m : ∀ i, Measurable (Function.uncurry (X_sub i)))
    (hF₀_bd : ∀ i, ∀ s ∈ Ioo (0 : ℝ) (T_ω : ℝ), ∀ η ∈ Ioo (0 : ℝ) 1, |F₀ i s η| ≤ M₀')
    (hF₁_bd : ∀ i, ∀ s ∈ Ioo (0 : ℝ) (T_ω : ℝ), ∀ η ∈ Ioo (0 : ℝ) 1, |F₁ i s η| ≤ M₁')
    (hXsub_bd : ∀ i, ∀ s ∈ Ioo (0 : ℝ) (T_ω : ℝ), ∀ η ∈ Ioo (0 : ℝ) 1, |X_sub i s η| ≤ C_X)
    (hF₀_eq : ∀ i s η, 0 < s →
      F₀ i s η = rdNemytskiiEval f₀ s (Z s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η))
    (hF₁_eq : ∀ i s η, 0 < s →
      F₁ i s η = rdNemytskiiEval f₁ s (Yn s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η))
    (hXsub_eq : ∀ i s η,
      X_sub i s η = lam * (Z s.toNNReal ω - Yn s.toNNReal ω).ofLp i
        (Set.projIcc (0 : ℝ) 1 zero_le_one η))
    (hBf_bd : ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ T_ω → ∀ i ξ,
      |rdNemytskiiEval f₀ (s : ℝ) (Z s ω) i ξ -
        rdNemytskiiEval f₁ (s : ℝ) (Yn s ω) i ξ| ≤ B_f)
    (hmild_Ioc : ∀ (u : ℝ), u ∈ Ioc 0 (T_ω : ℝ) → ∀ (i : Fin r) (ξ : unitInterval),
      (Z u.toNNReal ω - Yn u.toNNReal ω).ofLp i ξ =
        rdHeatSemigroup r u (x₀ - y₀) i ξ +
          (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
              (F₀ i s η - F₁ i s η)) -
          (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * X_sub i s η) +
          (Γ_sub u.toNNReal ω).ofLp i ξ)
    (i : Fin r) (ξ : unitInterval) :
    |(Z t ω - Yn t ω).ofLp i ξ| ≤
      Real.exp (-lam * (t : ℝ)) * ‖(rdHeatSemigroupMap r (t : ℝ) (x₀ - y₀)).ofLp i‖ +
        B_f / lam + ‖(Γ_diff t ω).ofLp i‖ := by
  have ht_pos_r : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht_pos
  let w : ℝ → ℝ := fun r_t ↦ lam * Real.exp (-lam * ((t : ℝ) - r_t))
  let ev_fn : RDStateSpace r →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun z ↦ z.ofLp i ξ
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := (continuous_eval_const ξ).comp (PiLp.continuous_apply 2 _ i) }
  have hev_apply : ∀ z : RDStateSpace r, ev_fn z = z.ofLp i ξ := fun _ ↦ rfl
  have hint_Γ : IntegrableOn (fun r_t : ℝ ↦ w r_t •
      rdHeatSemigroupMap r ((t : ℝ) - r_t) (Γ_sub r_t.toNNReal ω)) (Ioo (0 : ℝ) (t : ℝ)) volume :=
    integrableOn_lam_exp_rdHeatSemigroup hlam.le hΓs_c
  have hbd_F01 : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), ∀ η ∈ Ioo (0 : ℝ) 1,
      |F₀ i s η - F₁ i s η| ≤ M₀' + M₁' := fun s hs η hη ↦ by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by
      rw [abs_neg]
      exact add_le_add (hF₀_bd i s ⟨hs.1, hs.2.trans_le (NNReal.coe_le_coe.mpr htT)⟩ η hη)
        (hF₁_bd i s ⟨hs.1, hs.2.trans_le (NNReal.coe_le_coe.mpr htT)⟩ η hη))
  have hbd_X : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), ∀ η ∈ Ioo (0 : ℝ) 1,
      |X_sub i s η| ≤ C_X := fun s hs η hη ↦
    hXsub_bd i s ⟨hs.1, hs.2.trans_le (NNReal.coe_le_coe.mpr htT)⟩ η hη
  have hint_1 : IntegrableOn (fun r_t : ℝ ↦ w r_t * rdHeatSemigroup r (t : ℝ) (x₀ - y₀) i ξ)
      (Ioo (0 : ℝ) (t : ℝ)) volume :=
    (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).mul
      continuous_const).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint_2 := integrableOn_w_mul_heat_duhamel ht_pos_r hlam (add_nonneg hM₀' hM₁') ξ
    (F := fun s η ↦ F₀ i s η - F₁ i s η) ((hF₀_m i).sub (hF₁_m i)) hbd_F01
  have hint_3 := integrableOn_w_mul_heat_duhamel ht_pos_r hlam hCX ξ (hXsub_m i) hbd_X
  have hint_4 : IntegrableOn (fun r_t : ℝ ↦ w r_t * (rdHeatSemigroupMap r ((t : ℝ) - r_t)
      (Γ_sub r_t.toNNReal ω)).ofLp i ξ) (Ioo (0 : ℝ) (t : ℝ)) volume :=
    IntegrableOn.congr_fun (ev_fn.integrable_comp hint_Γ)
      (fun r_t _ ↦ by
        rw [hev_apply, WithLp.ofLp_smul, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul])
      measurableSet_Ioo
  have hLHS_damp : (∫ r_t in Ioo (0 : ℝ) (t : ℝ), w r_t *
      rdHeatSemigroup r ((t : ℝ) - r_t) (Z r_t.toNNReal ω - Yn r_t.toNNReal ω) i ξ) =
      (1 - Real.exp (-lam * (t : ℝ))) * rdHeatSemigroup r (t : ℝ) (x₀ - y₀) i ξ +
      (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
        (1 - Real.exp (-lam * ((t : ℝ) - s))) *
          dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          (F₀ i s η - F₁ i s η)) -
      (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
        (1 - Real.exp (-lam * ((t : ℝ) - s))) *
          dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          X_sub i s η) +
      (Γ_sub t ω - Γ_diff t ω).ofLp i ξ := by
    have hcongr_r : (∫ r_t in Ioo (0 : ℝ) (t : ℝ), w r_t *
        rdHeatSemigroup r ((t : ℝ) - r_t) (Z r_t.toNNReal ω - Yn r_t.toNNReal ω) i ξ) =
        ∫ r_t in Ioo (0 : ℝ) (t : ℝ), ((w r_t * rdHeatSemigroup r (t : ℝ) (x₀ - y₀) i ξ +
          w r_t * ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel ((t : ℝ) - r_t) ξ
            (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
            ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
              dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
                (Set.projIcc (0 : ℝ) 1 zero_le_one η) * (F₀ i s η - F₁ i s η)) -
          w r_t * ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel ((t : ℝ) - r_t) ξ
            (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
            ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
              dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
                (Set.projIcc (0 : ℝ) 1 zero_le_one η) * X_sub i s η) +
          w r_t * (rdHeatSemigroupMap r ((t : ℝ) - r_t)
            (Γ_sub r_t.toNNReal ω)).ofLp i ξ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r_t hr ↦ ?_
      have htr : 0 < (t : ℝ) - r_t := sub_pos.mpr hr.2
      rw [rdHeatSemigroup_def, ite_eq_left_iff.mpr (fun h ↦ absurd htr h)]
      have hi_sg : IntegrableOn (fun ζ : ℝ ↦
          dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
            rdHeatSemigroup r r_t (x₀ - y₀) i (Set.projIcc (0 : ℝ) 1 zero_le_one ζ))
          (Ioo (0 : ℝ) 1) volume :=
        integrableOn_projIcc_continuous (φ := fun y ↦
          dirichletHeatKernel ((t : ℝ) - r_t) ξ y * rdHeatSemigroup r r_t (x₀ - y₀) i y)
          (((continuous_dirichletHeatKernel_of_pos htr).comp
            (continuous_const.prodMk continuous_id)).mul
            (continuous_rdHeatSemigroup r r_t (x₀ - y₀) i))
      have hi_F : IntegrableOn (fun ζ : ℝ ↦
          dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
            ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
              dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
                (Set.projIcc (0 : ℝ) 1 zero_le_one η) * (F₀ i s η - F₁ i s η))
          (Ioo (0 : ℝ) 1) volume :=
        integrableOn_projIcc_heatKernel_duhamel htr hr.1.le (add_nonneg hM₀' hM₁') ξ
          ((hF₀_m i).sub (hF₁_m i)) fun s hs η hη ↦ hbd_F01 s ⟨hs.1, hs.2.trans hr.2⟩ η hη
      have hi_X : IntegrableOn (fun ζ : ℝ ↦
          dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
            ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
              dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
                (Set.projIcc (0 : ℝ) 1 zero_le_one η) * X_sub i s η)
          (Ioo (0 : ℝ) 1) volume :=
        integrableOn_projIcc_heatKernel_duhamel htr hr.1.le hCX ξ
          (hXsub_m i) fun s hs η hη ↦ hbd_X s ⟨hs.1, hs.2.trans hr.2⟩ η hη
      have hi_G : IntegrableOn (fun ζ : ℝ ↦
          dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
            (Γ_sub r_t.toNNReal ω).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ζ))
          (Ioo (0 : ℝ) 1) volume :=
        integrableOn_projIcc_continuous (φ := fun y ↦
          dirichletHeatKernel ((t : ℝ) - r_t) ξ y * (Γ_sub r_t.toNNReal ω).ofLp i y)
          (((continuous_dirichletHeatKernel_of_pos htr).comp
            (continuous_const.prodMk continuous_id)).mul ((Γ_sub r_t.toNNReal ω).ofLp i).continuous)
      have hmild_ζ : ∀ ζ : ℝ,
          dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
            (Z r_t.toNNReal ω - Yn r_t.toNNReal ω).ofLp i
              (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) =
          ((dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
              rdHeatSemigroup r r_t (x₀ - y₀) i (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) +
            dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
              ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
                dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
                  (Set.projIcc (0 : ℝ) 1 zero_le_one η) * (F₀ i s η - F₁ i s η)) -
            dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
              ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
                dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
                  (Set.projIcc (0 : ℝ) 1 zero_le_one η) * X_sub i s η) +
            dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
              (Γ_sub r_t.toNNReal ω).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) := fun ζ ↦ by
        have hm := hmild_Ioc r_t ⟨hr.1, hr.2.le.trans (NNReal.coe_le_coe.mpr htT)⟩ i
          (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
        rw [hm]; ring
      have hsg_semigroup : (∫ ζ in Ioo (0 : ℝ) 1,
          dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
            rdHeatSemigroup r r_t (x₀ - y₀) i (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)) =
          rdHeatSemigroup r (t : ℝ) (x₀ - y₀) i ξ := by
        have hlhs : (∫ ζ in Ioo (0 : ℝ) 1,
            dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
              rdHeatSemigroup r r_t (x₀ - y₀) i (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)) =
            (rdHeatSemigroupMap r ((t : ℝ) - r_t) (rdHeatSemigroupMap r r_t (x₀ - y₀))).ofLp i
              ξ := by
          rw [rdHeatSemigroupMap_apply, rdHeatSemigroup_def,
            ite_eq_left_iff.mpr (fun h ↦ absurd htr h)]
          exact setIntegral_congr_fun measurableSet_Ioo fun ζ _ ↦ by
            rw [rdHeatSemigroupMap_apply]
        rw [hlhs, ← ContinuousLinearMap.comp_apply,
          rdHeatSemigroupMap_add r htr.le hr.1.le, sub_add_cancel, rdHeatSemigroupMap_apply]
      have hG_semigroup : (∫ ζ in Ioo (0 : ℝ) 1,
          dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
            (Γ_sub r_t.toNNReal ω).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)) =
          (rdHeatSemigroupMap r ((t : ℝ) - r_t) (Γ_sub r_t.toNNReal ω)).ofLp i ξ := by
        rw [rdHeatSemigroupMap_apply, rdHeatSemigroup_def,
          ite_eq_left_iff.mpr (fun h ↦ absurd htr h)]
      have hi_12 : IntegrableOn (fun ζ : ℝ ↦
          dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
            rdHeatSemigroup r r_t (x₀ - y₀) i (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) +
          dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
            ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
              dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
                (Set.projIcc (0 : ℝ) 1 zero_le_one η) * (F₀ i s η - F₁ i s η))
          (Ioo (0 : ℝ) 1) volume := hi_sg.add hi_F
      have hi_123 : IntegrableOn (fun ζ : ℝ ↦
          (dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
              rdHeatSemigroup r r_t (x₀ - y₀) i (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) +
            dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
              ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
                dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
                  (Set.projIcc (0 : ℝ) 1 zero_le_one η) * (F₀ i s η - F₁ i s η)) -
          dirichletHeatKernel ((t : ℝ) - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
            ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
              dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
                (Set.projIcc (0 : ℝ) 1 zero_le_one η) * X_sub i s η)
          (Ioo (0 : ℝ) 1) volume := hi_12.sub hi_X
      rw [integral_congr_ae (Eventually.of_forall hmild_ζ), integral_add hi_123 hi_G,
        integral_sub hi_12 hi_X, integral_add hi_sg hi_F, hsg_semigroup, hG_semigroup]
      ring
    have h_int_1 : (∫ r_t in Ioo (0 : ℝ) (t : ℝ), w r_t * rdHeatSemigroup r (t : ℝ) (x₀ - y₀) i ξ) =
        (1 - Real.exp (-lam * (t : ℝ))) * rdHeatSemigroup r (t : ℝ) (x₀ - y₀) i ξ := by
      rw [integral_mul_const, integral_lam_exp_Ioo_eq' t.coe_nonneg, sub_zero]
    have h_int_2 := sub_lam_exp_integral_duhamel hlam (add_nonneg hM₀' hM₁') ξ
      (F := fun s η ↦ F₀ i s η - F₁ i s η) ((hF₀_m i).sub (hF₁_m i)) hbd_F01
    have h_int_3 := sub_lam_exp_integral_duhamel hlam hCX ξ (hXsub_m i) hbd_X
    have h_int_4 : (∫ r_t in Ioo (0 : ℝ) (t : ℝ), w r_t * (rdHeatSemigroupMap r ((t : ℝ) - r_t)
        (Γ_sub r_t.toNNReal ω)).ofLp i ξ) = (Γ_sub t ω - Γ_diff t ω).ofLp i ξ := by
      have heq_ev : (fun r_t : ℝ ↦ w r_t * (rdHeatSemigroupMap r ((t : ℝ) - r_t)
          (Γ_sub r_t.toNNReal ω)).ofLp i ξ) = fun r_t ↦
          ev_fn (w r_t • rdHeatSemigroupMap r ((t : ℝ) - r_t) (Γ_sub r_t.toNNReal ω)) := by
        ext r_t
        rw [hev_apply, WithLp.ofLp_smul, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [heq_ev, ev_fn.integral_comp_comm hint_Γ, hev_apply]
      dsimp only [w]; rw [hΓd_eq, sub_sub_cancel]
    have hint_2' : IntegrableOn (fun r_t : ℝ ↦
        w r_t * ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel ((t : ℝ) - r_t) ξ
          (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
          ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
              (Set.projIcc (0 : ℝ) 1 zero_le_one η) * (F₀ i s η - F₁ i s η))
        (Ioo (0 : ℝ) (t : ℝ)) volume := hint_2
    have hint_3' : IntegrableOn (fun r_t : ℝ ↦
        w r_t * ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel ((t : ℝ) - r_t) ξ
          (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
          ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
              (Set.projIcc (0 : ℝ) 1 zero_le_one η) * X_sub i s η)
        (Ioo (0 : ℝ) (t : ℝ)) volume := hint_3
    have hint_12 : IntegrableOn (fun r_t : ℝ ↦
        w r_t * rdHeatSemigroup r (t : ℝ) (x₀ - y₀) i ξ +
        w r_t * ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel ((t : ℝ) - r_t) ξ
          (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
          ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
              (Set.projIcc (0 : ℝ) 1 zero_le_one η) * (F₀ i s η - F₁ i s η))
        (Ioo (0 : ℝ) (t : ℝ)) volume := hint_1.add hint_2'
    have hint_123 : IntegrableOn (fun r_t : ℝ ↦
        (w r_t * rdHeatSemigroup r (t : ℝ) (x₀ - y₀) i ξ +
          w r_t * ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel ((t : ℝ) - r_t) ξ
            (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
            ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
              dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
                (Set.projIcc (0 : ℝ) 1 zero_le_one η) * (F₀ i s η - F₁ i s η)) -
        w r_t * ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel ((t : ℝ) - r_t) ξ
          (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
          ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
              (Set.projIcc (0 : ℝ) 1 zero_le_one η) * X_sub i s η)
        (Ioo (0 : ℝ) (t : ℝ)) volume := hint_12.sub hint_3'
    rw [hcongr_r, integral_add hint_123 hint_4, integral_sub hint_12 hint_3',
      integral_add hint_1 hint_2', h_int_1, h_int_2, h_int_3, h_int_4]
  have hLHS_as_X : (∫ r_t in Ioo (0 : ℝ) (t : ℝ), w r_t *
      rdHeatSemigroup r ((t : ℝ) - r_t) (Z r_t.toNNReal ω - Yn r_t.toNNReal ω) i ξ) =
      ∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
        Real.exp (-lam * ((t : ℝ) - s)) *
          dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          X_sub i s η := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
    rw [rdHeatSemigroup_def, ite_eq_left_iff.mpr (fun h ↦ absurd hts h), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
    dsimp only [w]; rw [hXsub_eq i s η]; ring
  have hint_expX := integrableOn_time_mul_heat_kernel zero_le_one hCX ξ
    (by fun_prop : Measurable fun s : ℝ ↦ Real.exp (-lam * ((t : ℝ) - s)))
    (fun s hs ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hs.2]))
    (hXsub_m i) hbd_X
  have hint_1expX := integrableOn_time_mul_heat_kernel zero_le_one hCX ξ
    (by fun_prop : Measurable fun s : ℝ ↦ 1 - Real.exp (-lam * ((t : ℝ) - s)))
    (fun s hs ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])))]
      exact sub_le_self _ (Real.exp_pos _).le)
    (hXsub_m i) hbd_X
  have hX_split : (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * X_sub i s η) =
      (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
        Real.exp (-lam * ((t : ℝ) - s)) *
          dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          X_sub i s η) +
      (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
        (1 - Real.exp (-lam * ((t : ℝ) - s))) *
          dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          X_sub i s η) := by
    rw [← integral_add hint_expX hint_1expX]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
    have h1_base : IntegrableOn (fun η ↦ dirichletHeatKernel ((t : ℝ) - s) ξ
        (Set.projIcc (0 : ℝ) 1 zero_le_one η) * X_sub i s η) (Ioo (0 : ℝ) 1) volume :=
      (integrableOn_projIcc_heatKernel_mul hts ξ
        ((hXsub_m i).comp (measurable_const.prodMk measurable_id)) hCX (hbd_X s hs)).1
    have h1 : IntegrableOn (fun η ↦ Real.exp (-lam * ((t : ℝ) - s)) *
        dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        X_sub i s η) (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.congr_fun (h1_base.const_mul (Real.exp (-lam * ((t : ℝ) - s))))
        (fun η _ ↦ by ring) measurableSet_Ioo
    have h2 : IntegrableOn (fun η ↦ (1 - Real.exp (-lam * ((t : ℝ) - s))) *
        dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        X_sub i s η) (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.congr_fun (h1_base.const_mul (1 - Real.exp (-lam * ((t : ℝ) - s))))
        (fun η _ ↦ by ring) measurableSet_Ioo
    rw [← integral_add h1 h2]
    exact setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by ring
  have hint_F := integrableOn_time_mul_heat_kernel zero_le_one (add_nonneg hM₀' hM₁') ξ
    (α := fun _ : ℝ ↦ 1) measurable_const (fun _ _ ↦ by norm_num)
    (H_f := fun s η ↦ F₀ i s η - F₁ i s η) ((hF₀_m i).sub (hF₁_m i)) hbd_F01
  have hint_1expF := integrableOn_time_mul_heat_kernel zero_le_one (add_nonneg hM₀' hM₁') ξ
    (by fun_prop : Measurable fun s : ℝ ↦ 1 - Real.exp (-lam * ((t : ℝ) - s)))
    (fun s hs ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])))]
      exact sub_le_self _ (Real.exp_pos _).le)
    (H_f := fun s η ↦ F₀ i s η - F₁ i s η) ((hF₀_m i).sub (hF₁_m i)) hbd_F01
  have hF_diff_int : (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        (F₀ i s η - F₁ i s η)) -
      (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
        (1 - Real.exp (-lam * ((t : ℝ) - s))) *
          dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          (F₀ i s η - F₁ i s η)) =
      ∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
        Real.exp (-lam * ((t : ℝ) - s)) *
          dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          (F₀ i s η - F₁ i s η) := by
    have hint_F' : IntegrableOn (fun s ↦ ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          (F₀ i s η - F₁ i s η)) (Ioo (0 : ℝ) (t : ℝ)) volume :=
      hint_F.congr_fun (fun s _ ↦ setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by
        rw [one_mul]) measurableSet_Ioo
    rw [← integral_sub hint_F' hint_1expF]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
    have h1 : IntegrableOn (fun η ↦ dirichletHeatKernel ((t : ℝ) - s) ξ
        (Set.projIcc (0 : ℝ) 1 zero_le_one η) * (F₀ i s η - F₁ i s η)) (Ioo (0 : ℝ) 1) volume :=
      (integrableOn_projIcc_heatKernel_mul hts ξ
        (((hF₀_m i).sub (hF₁_m i)).comp (measurable_const.prodMk measurable_id))
        (add_nonneg hM₀' hM₁') (hbd_F01 s hs)).1
    have h2 : IntegrableOn (fun η ↦ (1 - Real.exp (-lam * ((t : ℝ) - s))) *
        dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        (F₀ i s η - F₁ i s η)) (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.congr_fun (h1.const_mul (1 - Real.exp (-lam * ((t : ℝ) - s))))
        (fun η _ ↦ by ring) measurableSet_Ioo
    rw [← integral_sub h1 h2]
    exact setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by ring
  have hmild_t := hmild_Ioc (t : ℝ) ⟨ht_pos_r, NNReal.coe_le_coe.mpr htT⟩ i ξ
  rw [Real.toNNReal_coe] at hmild_t
  have h_exact : (Z t ω - Yn t ω).ofLp i ξ =
      Real.exp (-lam * (t : ℝ)) * rdHeatSemigroup r (t : ℝ) (x₀ - y₀) i ξ +
      (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
        Real.exp (-lam * ((t : ℝ) - s)) *
          dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          (F₀ i s η - F₁ i s η)) +
      (Γ_diff t ω).ofLp i ξ := by
    have hG_pt : (Γ_sub t ω).ofLp i ξ - (Γ_sub t ω - Γ_diff t ω).ofLp i ξ =
        (Γ_diff t ω).ofLp i ξ := by
      rw [WithLp.ofLp_sub, Pi.sub_apply, ContinuousMap.sub_apply]; ring
    have hcanc := hLHS_as_X.symm.trans hLHS_damp
    rw [sub_mul, one_mul] at hcanc
    linarith [hmild_t, hX_split, hF_diff_int, hG_pt, hcanc]
  rw [h_exact]
  have h1_le : |Real.exp (-lam * (t : ℝ)) * rdHeatSemigroup r (t : ℝ) (x₀ - y₀) i ξ| ≤
      Real.exp (-lam * (t : ℝ)) * ‖(rdHeatSemigroupMap r (t : ℝ) (x₀ - y₀)).ofLp i‖ := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← rdHeatSemigroupMap_apply]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm ((rdHeatSemigroupMap r (t : ℝ) (x₀ - y₀)).ofLp i) ξ)
      (Real.exp_pos _).le
  have h2_le : |∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
      Real.exp (-lam * ((t : ℝ) - s)) *
        dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        (F₀ i s η - F₁ i s η)| ≤ B_f / lam := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (t : ℝ))) := ⟨by simp⟩
    have hbound_int : Integrable (fun s : ℝ ↦ Real.exp (-lam * ((t : ℝ) - s)) * B_f)
        (volume.restrict (Ioo (0 : ℝ) (t : ℝ))) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-lam * ((t : ℝ) - s)) *
        B_f).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hbound_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      have hrew : (∫ η in Ioo (0 : ℝ) 1,
          Real.exp (-lam * ((t : ℝ) - s)) *
            dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
            (F₀ i s η - F₁ i s η)) =
          Real.exp (-lam * ((t : ℝ) - s)) * ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
            (F₀ i s η - F₁ i s η) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by ring
      rw [hrew, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (integrableOn_projIcc_heatKernel_mul (sub_pos.mpr hs.2) ξ
        (φ := fun η ↦ F₀ i s η - F₁ i s η)
        (((hF₀_m i).sub (hF₁_m i)).comp (measurable_const.prodMk measurable_id)) hBf0
        fun η _ ↦ ?_).2 (Real.exp_pos _).le
      rw [hF₀_eq i s η hs.1, hF₁_eq i s η hs.1]
      simpa only [Real.coe_toNNReal s hs.1.le] using
        hBf_bd s.toNNReal (by rw [Real.coe_toNNReal s hs.1.le]; exact hs.1)
          (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans (NNReal.coe_le_coe.mpr htT))) i
          (Set.projIcc (0 : ℝ) 1 zero_le_one η)
    · rw [integral_mul_const]
      have hexp_int : (∫ s in Ioo (0 : ℝ) (t : ℝ), Real.exp (-lam * ((t : ℝ) - s))) =
          (1 - Real.exp (-lam * (t : ℝ))) / lam := by
        have heq := integral_lam_exp_Ioo_eq' (lam := lam) (a := 0) (b := (t : ℝ)) t.coe_nonneg
        rw [integral_const_mul, sub_zero] at heq
        exact eq_div_of_mul_eq hlam.ne' (by linarith)
      rw [hexp_int]
      have h1_le' : 1 - Real.exp (-lam * (t : ℝ)) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1_le' hlam.le) hBf0).trans_eq
        (by ring)
  have h3_le : |(Γ_diff t ω).ofLp i ξ| ≤ ‖(Γ_diff t ω).ofLp i‖ := by
    rw [← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm _ _
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1_le h2_le)) h3_le)

/-- **Uniform pathwise difference bound for feedback-coupled stochastic reaction–diffusion
systems**: given an unperturbed weak mild solution `Z` starting at `x₀` and a `lam`-feedback-coupled
mild solution `Yn` starting at `y₀` (`lam > 0`) with measurable locally bounded drift coefficients,
there exist a feedback diffusion difference `G_diff` and a `lam`-damped mild stochastic convolution
`Γ_diff` satisfying `IsReactionDiffusionMildConv ℱ P β lam G_diff Γ_diff` and the almost-sure
uniform pathwise bound `‖Z t ω - Yn t ω‖ ≤ e^{-lam t} ‖x₀ - y₀‖ + √r B_f / lam + ‖Γ_diff t ω‖`
up to any random horizon `T_ω` on which the drift difference is bounded by `B_f`. -/
theorem rd_feedback_difference_bound {r : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f₀ g₀ f₁ g₁ : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {x₀ y₀ : RDStateSpace r} {Z Yn : ℝ≥0 → Ω → RDStateSpace r}
    (hf₀_meas : ∀ i, Measurable fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦
      f₀ i p.1 p.2.1 p.2.2)
    (hf₁_meas : ∀ i, Measurable fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦
      f₁ i p.1 p.2.1 p.2.2)
    (hf₀_bd : ∀ T > 0, ∀ B ≥ 0, ∃ M : ℝ,
      ∀ (i : Fin r) (s : ℝ) (ξ : unitInterval) (v : EuclideanSpace ℝ (Fin r)),
        0 < s → s ≤ T → ‖v‖ ≤ B → |f₀ i s ξ v| ≤ M)
    (hf₁_bd : ∀ T > 0, ∀ B ≥ 0, ∃ M : ℝ,
      ∀ (i : Fin r) (s : ℝ) (ξ : unitInterval) (v : EuclideanSpace ℝ (Fin r)),
        0 < s → s ≤ T → ‖v‖ ≤ B → |f₁ i s ξ v| ≤ M)
    (hZ : IsReactionDiffusionFeedbackSolution ℱ P β f₀ g₀ 0 x₀ Z)
    (hY : IsReactionDiffusionFeedbackSolution ℱ P β f₁ g₁
      (fun s ω ↦ lam • (Z s ω - Yn s ω)) y₀ Yn) :
    ∃ (G_diff Γ_diff : ℝ≥0 → Ω → RDStateSpace r),
      (∀ (s : ℝ≥0) ω i ξ, 0 < (s : ℝ) →
        (G_diff s ω).ofLp i ξ =
          rdNemytskiiEval g₀ (s : ℝ) (Z s ω) i ξ -
            rdNemytskiiEval g₁ (s : ℝ) (Yn s ω) i ξ) ∧
      IsReactionDiffusionMildConv ℱ P β lam G_diff Γ_diff ∧
      ∀ᵐ ω ∂P, ∀ (T_ω : ℝ≥0) {B_f : ℝ}, 0 ≤ B_f →
        (∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ T_ω → ∀ i ξ,
          |rdNemytskiiEval f₀ (s : ℝ) (Z s ω) i ξ -
            rdNemytskiiEval f₁ (s : ℝ) (Yn s ω) i ξ| ≤ B_f) →
        ∀ t ≤ T_ω, ‖Z t ω - Yn t ω‖ ≤
          Real.exp (-lam * (t : ℝ)) * ‖x₀ - y₀‖ + Real.sqrt r * B_f / lam + ‖Γ_diff t ω‖ := by
  obtain ⟨hβ, _, _, hZ_c, _, hZ_bd, G_Z, Γ_Z, hGZ_eq, hΓZ_conv, hZ_eq⟩ :=
    isReactionDiffusionFeedbackSolution_iff.mp hZ
  obtain ⟨_, _, _, hY_c, _, hY_bd, G_Y, Γ_Y, hGY_eq, hΓY_conv, hY_eq⟩ :=
    isReactionDiffusionFeedbackSolution_iff.mp hY
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let G_diff : ℝ≥0 → Ω → RDStateSpace r := fun s ω ↦ G_Z s ω - G_Y s ω
  let Γ_sub : ℝ≥0 → Ω → RDStateSpace r := fun t ω ↦ Γ_Z t ω - Γ_Y t ω
  have hΓ_sub : IsReactionDiffusionMildConv ℱ P β 0 G_diff Γ_sub :=
    isReactionDiffusionMildConv_sub hβ hΓZ_conv hΓY_conv
  let Γ_diff : ℝ≥0 → Ω → RDStateSpace r := fun t ω ↦ Γ_sub t ω -
    ∫ r_t in Ioo (0 : ℝ) (t : ℝ), (lam * Real.exp (-lam * ((t : ℝ) - r_t))) •
      rdHeatSemigroupMap r ((t : ℝ) - r_t) (Γ_sub r_t.toNNReal ω)
  have hΓd_conv : IsReactionDiffusionMildConv ℱ P β lam G_diff Γ_diff :=
    rd_feedback_conv_isMildConv hlam hβ hΓ_sub
  refine ⟨G_diff, Γ_diff, fun s ω i ξ hs ↦ ?_, hΓd_conv, ?_⟩
  · simp [G_diff, hGZ_eq s ω i ξ hs, hGY_eq s ω i ξ hs]
  have hrat_all : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ (q : ℝ) →
      (∀ (i : Fin r) (ξ : unitInterval),
        (Z (q : ℝ).toNNReal ω).ofLp i ξ = rdHeatSemigroup r ((q : ℝ).toNNReal : ℝ) x₀ i ξ +
          (∫ s in Ioo (0 : ℝ) ((q : ℝ).toNNReal : ℝ), ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (((q : ℝ).toNNReal : ℝ) - s) ξ
              (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
              (rdNemytskiiEval f₀ s (Z s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η) +
                (0 : RDStateSpace r).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η))) +
          (Γ_Z (q : ℝ).toNNReal ω).ofLp i ξ) ∧
      (∀ (i : Fin r) (ξ : unitInterval),
        (Yn (q : ℝ).toNNReal ω).ofLp i ξ = rdHeatSemigroup r ((q : ℝ).toNNReal : ℝ) y₀ i ξ +
          (∫ s in Ioo (0 : ℝ) ((q : ℝ).toNNReal : ℝ), ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (((q : ℝ).toNNReal : ℝ) - s) ξ
              (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
              (rdNemytskiiEval f₁ s (Yn s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η) +
                (lam • (Z s.toNNReal ω - Yn s.toNNReal ω)).ofLp i
                  (Set.projIcc (0 : ℝ) 1 zero_le_one η))) +
          (Γ_Y (q : ℝ).toNNReal ω).ofLp i ξ) := by
    rw [ae_all_iff]; intro q
    filter_upwards [hZ_eq (q : ℝ).toNNReal, hY_eq (q : ℝ).toNNReal] with ω hZ_q hY_q _
    exact ⟨hZ_q, hY_q⟩
  filter_upwards [hrat_all] with ω hrat T_ω B_f hBf0 hBf_bd t htT
  have hZ0 : Z 0 ω = x₀ := by
    ext i ξ
    have h0 := (hrat 0 (by norm_num)).1 i ξ
    simpa [rdHeatSemigroup_def, (isReactionDiffusionMildConv_iff.mp hΓZ_conv).2.2.1 ω] using h0
  have hY0 : Yn 0 ω = y₀ := by
    ext i ξ
    have h0 := (hrat 0 (by norm_num)).2 i ξ
    simpa [rdHeatSemigroup_def, (isReactionDiffusionMildConv_iff.mp hΓY_conv).2.2.1 ω] using h0
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · rw [hZ0, hY0, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul]
    have h2 : 0 ≤ Real.sqrt r * B_f / lam := by positivity
    linarith [norm_nonneg (Γ_diff 0 ω)]
  have hT_pos : (0 : ℝ) < (T_ω : ℝ) := lt_of_lt_of_le (NNReal.coe_pos.mpr ht_pos) htT
  obtain ⟨B_Z, hBZ⟩ := hZ_bd ω T_ω
  obtain ⟨B_Y, hBY⟩ := hY_bd ω T_ω
  let B : ℝ := max (max B_Z B_Y) 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hZ_B : ∀ s : ℝ≥0, s ≤ T_ω → ‖Z s ω‖ ≤ B := fun s hs ↦
    (hBZ s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hY_B : ∀ s : ℝ≥0, s ≤ T_ω → ‖Yn s ω‖ ≤ B := fun s hs ↦
    (hBY s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨M₀, hM₀_bd⟩ := hf₀_bd (T_ω : ℝ) hT_pos B hB0
  obtain ⟨M₁, hM₁_bd⟩ := hf₁_bd (T_ω : ℝ) hT_pos B hB0
  let M₀' : ℝ := max M₀ 0
  let M₁' : ℝ := max M₁ 0
  have hM₀' : 0 ≤ M₀' := le_max_right _ _
  have hM₁' : 0 ≤ M₁' := le_max_right _ _
  let : MeasurableSpace (RDStateSpace r) := borel (RDStateSpace r)
  have : BorelSpace (RDStateSpace r) := ⟨rfl⟩
  let Zp : ℝ → RDStateSpace r := fun s ↦ if 0 < s then Z s.toNNReal ω else 0
  let Yp : ℝ → RDStateSpace r := fun s ↦ if 0 < s then Yn s.toNNReal ω else 0
  have hZp_m : Measurable Zp := measurable_pos_rdStateSpace (hZ_c ω)
  have hYp_m : Measurable Yp := measurable_pos_rdStateSpace (hY_c ω)
  let F₀ : Fin r → ℝ → ℝ → ℝ := fun i s η ↦
    if 0 < s then rdNemytskiiEval f₀ s (Z s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η)
    else 0
  let F₁ : Fin r → ℝ → ℝ → ℝ := fun i s η ↦
    if 0 < s then rdNemytskiiEval f₁ s (Yn s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η)
    else 0
  let X_sub : Fin r → ℝ → ℝ → ℝ := fun i s η ↦
    lam * (Z s.toNNReal ω - Yn s.toNNReal ω).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)
  have hF₀_m : ∀ i, Measurable (Function.uncurry (F₀ i)) := fun i ↦ by
    have heq : Function.uncurry (F₀ i) = fun q : ℝ × ℝ ↦ if 0 < q.1 then
        f₀ i q.1 (Set.projIcc (0 : ℝ) 1 zero_le_one q.2)
          (WithLp.toLp 2 fun j : Fin r ↦ (Zp q.1).ofLp j (Set.projIcc (0 : ℝ) 1 zero_le_one q.2))
      else 0 := by
      ext q; rcases q with ⟨s, η⟩
      by_cases hs : 0 < s <;> simp [F₀, Zp, hs, rdNemytskiiEval_apply]
    rw [heq]
    have hvec : Measurable (fun q : ℝ × ℝ ↦ (q.1, (Set.projIcc (0 : ℝ) 1 zero_le_one q.2,
        WithLp.toLp 2 fun j : Fin r ↦
          (Zp q.1).ofLp j (Set.projIcc (0 : ℝ) 1 zero_le_one q.2)))) := by
      have hproj : Measurable (fun q : ℝ × ℝ ↦ Set.projIcc (0 : ℝ) 1 zero_le_one q.2) :=
        ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable).comp
          measurable_snd
      have hcoord : ∀ j : Fin r, Measurable (fun q : ℝ × ℝ ↦
          (Zp q.1).ofLp j (Set.projIcc (0 : ℝ) 1 zero_le_one q.2)) := fun j ↦ by
        have hev : Continuous (fun p : RDStateSpace r × unitInterval ↦ p.1.ofLp j p.2) :=
          continuous_eval.comp (((PiLp.continuous_apply 2 _ j).comp continuous_fst).prodMk
            continuous_snd)
        exact hev.measurable.comp ((hZp_m.comp measurable_fst).prodMk hproj)
      exact measurable_fst.prodMk (hproj.prodMk ((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr hcoord)))
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((hf₀_meas i).comp hvec) measurable_const
  have hF₁_m : ∀ i, Measurable (Function.uncurry (F₁ i)) := fun i ↦ by
    have heq : Function.uncurry (F₁ i) = fun q : ℝ × ℝ ↦ if 0 < q.1 then
        f₁ i q.1 (Set.projIcc (0 : ℝ) 1 zero_le_one q.2)
          (WithLp.toLp 2 fun j : Fin r ↦ (Yp q.1).ofLp j (Set.projIcc (0 : ℝ) 1 zero_le_one q.2))
      else 0 := by
      ext q; rcases q with ⟨s, η⟩
      by_cases hs : 0 < s <;> simp [F₁, Yp, hs, rdNemytskiiEval_apply]
    rw [heq]
    have hvec : Measurable (fun q : ℝ × ℝ ↦ (q.1, (Set.projIcc (0 : ℝ) 1 zero_le_one q.2,
        WithLp.toLp 2 fun j : Fin r ↦
          (Yp q.1).ofLp j (Set.projIcc (0 : ℝ) 1 zero_le_one q.2)))) := by
      have hproj : Measurable (fun q : ℝ × ℝ ↦ Set.projIcc (0 : ℝ) 1 zero_le_one q.2) :=
        ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable).comp
          measurable_snd
      have hcoord : ∀ j : Fin r, Measurable (fun q : ℝ × ℝ ↦
          (Yp q.1).ofLp j (Set.projIcc (0 : ℝ) 1 zero_le_one q.2)) := fun j ↦ by
        have hev : Continuous (fun p : RDStateSpace r × unitInterval ↦ p.1.ofLp j p.2) :=
          continuous_eval.comp (((PiLp.continuous_apply 2 _ j).comp continuous_fst).prodMk
            continuous_snd)
        exact hev.measurable.comp ((hYp_m.comp measurable_fst).prodMk hproj)
      exact measurable_fst.prodMk (hproj.prodMk ((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr hcoord)))
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((hf₁_meas i).comp hvec) measurable_const
  have hsub_m : Measurable (fun s : ℝ ↦ Z s.toNNReal ω - Yn s.toNNReal ω) := by
    have heq : (fun s : ℝ ↦ Z s.toNNReal ω - Yn s.toNNReal ω) =
        fun s ↦ if 0 < s then Zp s - Yp s else x₀ - y₀ := by
      ext s; by_cases hs : 0 < s
      · simp [Zp, Yp, hs]
      · have hs0 : s.toNNReal = 0 := Real.toNNReal_of_nonpos (not_lt.mp hs)
        simp [hs, hs0, hZ0, hY0]
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (hZp_m.sub hYp_m) measurable_const
  have hXsub_m : ∀ i, Measurable (Function.uncurry (X_sub i)) := fun i ↦ by
    have hev : Continuous (fun p : RDStateSpace r × unitInterval ↦ p.1.ofLp i p.2) :=
      continuous_eval.comp (((PiLp.continuous_apply 2 _ i).comp continuous_fst).prodMk
        continuous_snd)
    have hproj : Measurable (fun q : ℝ × ℝ ↦ Set.projIcc (0 : ℝ) 1 zero_le_one q.2) :=
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable).comp
        measurable_snd
    dsimp only [Function.uncurry, X_sub]
    exact (hev.measurable.comp ((hsub_m.comp measurable_fst).prodMk hproj)).const_mul lam
  have hF₀_bd : ∀ i, ∀ s ∈ Ioo (0 : ℝ) (T_ω : ℝ), ∀ η ∈ Ioo (0 : ℝ) 1, |F₀ i s η| ≤ M₀' :=
    fun i s hs η _ ↦ by
      dsimp only [F₀]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs.1 h), rdNemytskiiEval_apply]
      refine (hM₀_bd i s (Set.projIcc 0 1 zero_le_one η) _ hs.1 hs.2.le ?_).trans
        (le_max_left _ _)
      exact (norm_rdEvalVec_le _ _).trans (hZ_B s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
        hs.2.le))
  have hF₁_bd : ∀ i, ∀ s ∈ Ioo (0 : ℝ) (T_ω : ℝ), ∀ η ∈ Ioo (0 : ℝ) 1, |F₁ i s η| ≤ M₁' :=
    fun i s hs η _ ↦ by
      dsimp only [F₁]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs.1 h), rdNemytskiiEval_apply]
      refine (hM₁_bd i s (Set.projIcc 0 1 zero_le_one η) _ hs.1 hs.2.le ?_).trans
        (le_max_left _ _)
      exact (norm_rdEvalVec_le _ _).trans (hY_B s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
        hs.2.le))
  have hXsub_bd : ∀ i, ∀ s ∈ Ioo (0 : ℝ) (T_ω : ℝ), ∀ η ∈ Ioo (0 : ℝ) 1,
      |X_sub i s η| ≤ lam * (2 * B) := fun i s hs η _ ↦ by
    dsimp only [X_sub]
    rw [abs_mul, abs_of_pos hlam]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    have hx_le : |(Z s.toNNReal ω - Yn s.toNNReal ω).ofLp i
        (Set.projIcc (0 : ℝ) 1 zero_le_one η)| ≤ ‖Z s.toNNReal ω - Yn s.toNNReal ω‖ := by
      rw [← Real.norm_eq_abs]
      have h1 := ContinuousMap.norm_coe_le_norm
        ((Z s.toNNReal ω - Yn s.toNNReal ω).ofLp i) (Set.projIcc 0 1 zero_le_one η)
      have h2 : ‖(Z s.toNNReal ω - Yn s.toNNReal ω).ofLp i‖ ≤
          ‖Z s.toNNReal ω - Yn s.toNNReal ω‖ := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum
          (fun j _ ↦ sq_nonneg ‖(Z s.toNNReal ω - Yn s.toNNReal ω).ofLp j‖) (Finset.mem_univ i)
      exact h1.trans h2
    have hsn : s.toNNReal ≤ T_ω := Real.toNNReal_le_iff_le_coe.mpr hs.2.le
    exact hx_le.trans ((norm_sub_le _ _).trans (by
      linarith [hZ_B s.toNNReal hsn, hY_B s.toNNReal hsn]))
  have hmild_Ioc := rd_feedback_mild_Ioc hM₀' hM₁' (mul_nonneg hlam.le (by positivity))
    (hZ_c ω) (hY_c ω) ((isReactionDiffusionMildConv_iff.mp hΓZ_conv).2.1 ω)
    ((isReactionDiffusionMildConv_iff.mp hΓY_conv).2.1 ω)
    hF₀_m hF₁_m hXsub_m hF₀_bd hF₁_bd hXsub_bd hrat
    (fun i s η hs ↦ by dsimp only [F₀]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h)])
    (fun i s η hs ↦ by dsimp only [F₁]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h)])
    (fun _ _ _ ↦ rfl)
  have hcomp_bound : ∀ (i : Fin r) (ξ : unitInterval),
      |(Z t ω - Yn t ω).ofLp i ξ| ≤
        Real.exp (-lam * (t : ℝ)) * ‖(rdHeatSemigroupMap r (t : ℝ) (x₀ - y₀)).ofLp i‖ +
          B_f / lam + ‖(Γ_diff t ω).ofLp i‖ :=
    rd_feedback_comp_bound hlam ht_pos htT hBf0 hM₀' hM₁'
      (mul_nonneg hlam.le (by positivity))
      ((isReactionDiffusionMildConv_iff.mp hΓ_sub).2.1 ω) rfl
      hF₀_m hF₁_m hXsub_m hF₀_bd hF₁_bd hXsub_bd
      (fun i s η hs ↦ by dsimp only [F₀]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h)])
      (fun i s η hs ↦ by dsimp only [F₁]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h)])
      (fun _ _ _ ↦ rfl) hBf_bd hmild_Ioc
  have hnorm_all := norm_rdStateSpace_le_of_component (Z t ω - Yn t ω) (fun i ↦ by positivity)
    hcomp_bound
  let v₁ : EuclideanSpace ℝ (Fin r) :=
    WithLp.toLp 2 fun i : Fin r ↦ Real.exp (-lam * (t : ℝ)) *
      ‖(rdHeatSemigroupMap r (t : ℝ) (x₀ - y₀)).ofLp i‖
  let v₂ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun _ : Fin r ↦ B_f / lam
  let v₃ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun i : Fin r ↦ ‖(Γ_diff t ω).ofLp i‖
  have hvec_eq : WithLp.toLp 2 (fun i : Fin r ↦
      Real.exp (-lam * (t : ℝ)) * ‖(rdHeatSemigroupMap r (t : ℝ) (x₀ - y₀)).ofLp i‖ +
        B_f / lam + ‖(Γ_diff t ω).ofLp i‖) = v₁ + v₂ + v₃ := by
    ext i; simp [v₁, v₂, v₃]
  have hv₁ : ‖v₁‖ = Real.exp (-lam * (t : ℝ)) * ‖rdHeatSemigroupMap r (t : ℝ) (x₀ - y₀)‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      two_ne_zero).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WithLp.ofLp_toLp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_norm,
      mul_pow]
  have hv₂ : ‖v₂‖ = Real.sqrt r * B_f / lam := by
    have hnonneg : 0 ≤ Real.sqrt r * B_f / lam := by positivity
    refine (pow_left_inj₀ (norm_nonneg _) hnonneg two_ne_zero).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [v₂, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    ring
  have hv₃ : ‖v₃‖ = ‖Γ_diff t ω‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [v₃]
  rw [hvec_eq] at hnorm_all
  refine hnorm_all.trans ((norm_add_le (v₁ + v₂) v₃).trans ?_)
  have h12 : ‖v₁ + v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_add_le v₁ v₂
  rw [hv₁, hv₂] at h12
  rw [hv₃]
  have hsg_x0 : ‖rdHeatSemigroupMap r (t : ℝ) (x₀ - y₀)‖ ≤ ‖x₀ - y₀‖ :=
    norm_rdHeatSemigroupMap_apply_le r (t : ℝ) (x₀ - y₀)
  nlinarith [Real.exp_pos (-lam * (t : ℝ))]

end ReactionDiffusionFeedbackBounds

section Witness

private theorem witness_reactionDiffusionFeedback_l2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : Fin 1 → ℕ → ℝ≥0 → Ω → ℝ)
      (x₀ : RDStateSpace 1) (Z Yn G_diff Γ_diff : ℝ≥0 → Ω → RDStateSpace 1),
      x₀ ≠ 0 ∧
      IsReactionDiffusionFeedbackSolution ℱ P β 0 0 0 x₀ Z ∧
      IsReactionDiffusionFeedbackSolution ℱ P β 0 0
        (fun s ω ↦ (1 : ℝ) • (Z s ω - Yn s ω)) 0 Yn ∧
      IsReactionDiffusionMildConv ℱ P β 1 G_diff Γ_diff ∧
      (∀ ω, Z 1 ω - Yn 1 ω ≠ 0) ∧
      (∀ᵐ ω ∂P, ‖Z 1 ω - Yn 1 ω‖ ≤ Real.exp (-1 * (1 : ℝ)) * ‖x₀ - 0‖ +
        Real.sqrt 1 * 0 / 1 + ‖Γ_diff 1 ω‖) := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β', hβ⟩ := exists_isNormalCylindricalBrownian.{0} (Fin 1 × ℕ)
  let β : Fin 1 → ℕ → ℝ≥0 → Ω → ℝ := fun i k t ω ↦ β' (i, k) t ω
  let x₀ : RDStateSpace 1 := WithLp.toLp 2 fun _ : Fin 1 ↦
    ⟨dirichletSineMode 0, continuous_dirichletSineMode 0⟩
  let ξ₀ : unitInterval := ⟨1 / 2, by norm_num⟩
  have hmode0 : dirichletSineMode 0 ξ₀ = Real.sqrt 2 := by
    rw [dirichletSineMode_apply,
      show ((↑(0 : ℕ) : ℝ) + 1) * Real.pi * (ξ₀ : ℝ) = Real.pi / 2 by simp [ξ₀]; ring,
      Real.sin_pi_div_two, mul_one]
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun z : RDStateSpace 1 ↦ (z.ofLp 0) ξ₀) h
    have hlhs : x₀.ofLp 0 ξ₀ = Real.sqrt 2 := by simpa [x₀] using hmode0
    have hrhs : (0 : RDStateSpace 1).ofLp 0 ξ₀ = 0 := rfl
    rw [hlhs, hrhs] at h0; exact (Real.sqrt_pos.mpr zero_lt_two).ne' h0
  have heig0 : 0 ≤ dirichletEigenvalue 0 := by rw [dirichletEigenvalue_apply]; positivity
  have hsg_x₀ : ∀ u : ℝ, 0 ≤ u →
      rdHeatSemigroupMap 1 u x₀ = Real.exp (-dirichletEigenvalue 0 * u) • x₀ := fun u hu ↦ by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp [rdHeatSemigroupMap_zero]
    · ext i ξ
      have hi : i = 0 := Fin.eq_zero i; subst hi
      rw [rdHeatSemigroupMap_apply, rdHeatSemigroup_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hu_pos h), WithLp.ofLp_smul, Pi.smul_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      have hcongr : (∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel u ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
            x₀.ofLp 0 (Set.projIcc (0 : ℝ) 1 zero_le_one η)) =
          ∫ η in Ioo (0 : ℝ) 1, dirichletSineMode 0 (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
            dirichletHeatKernel u (Set.projIcc (0 : ℝ) 1 zero_le_one η) ξ :=
        setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by
          rw [mul_comm, dirichletHeatKernel_symm]; rfl
      rw [hcongr, integral_dirichletSineMode_mul_heatKernel 0 hu_pos ξ]; rfl
  let Z : ℝ≥0 → Ω → RDStateSpace 1 := fun t _ ↦
    Real.exp (-dirichletEigenvalue 0 * (t : ℝ)) • x₀
  let Yn : ℝ≥0 → Ω → RDStateSpace 1 := fun t ω ↦ (1 - Real.exp (-(t : ℝ))) • Z t ω
  have hZ_c_all : Continuous (fun t : ℝ≥0 ↦ Z t (Classical.arbitrary Ω)) :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul continuous_const
  have hY_c_all : Continuous (fun t : ℝ≥0 ↦ Yn t (Classical.arbitrary Ω)) :=
    (continuous_const.sub (Real.continuous_exp.comp NNReal.continuous_coe.neg)).smul hZ_c_all
  have hZ_sol : IsReactionDiffusionFeedbackSolution ℱ P β 0 0 0 x₀ Z := by
    refine isReactionDiffusionFeedbackSolution_iff.mpr
      ⟨hβ, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ (rdEmbedL2 1).continuous.comp hZ_c_all,
      fun _ ↦ hZ_c_all.continuousOn,
      fun ω ↦ by
        have heq : (fun t : ℝ≥0 ↦ Z t ω - rdHeatSemigroupMap 1 (t : ℝ) x₀) = fun _ ↦ 0 := by
          ext t i ξ; simp [Z, hsg_x₀ (t : ℝ) t.coe_nonneg]
        rw [heq]; exact continuous_const,
      fun _ T ↦ ⟨‖x₀‖, fun t _ ↦ by
        dsimp only [Z]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr heig0)
            t.coe_nonneg))⟩,
      0, 0, fun _ _ _ _ _ ↦ by simp [rdNemytskiiEval_apply],
      isReactionDiffusionMildConv_zero hβ 0, fun t ↦ ae_of_all _ fun ω i ξ ↦ ?_⟩
    have h0 := congr_arg (fun z : RDStateSpace 1 ↦ z.ofLp i ξ) (hsg_x₀ (t : ℝ) t.coe_nonneg)
    rw [rdHeatSemigroupMap_apply] at h0
    simp only [Pi.zero_apply, rdNemytskiiEval_apply, add_zero, mul_zero, integral_zero,
      WithLp.ofLp_zero, Pi.zero_apply, ContinuousMap.zero_apply]
    dsimp only [Z]; rw [h0]
  have hY_sol : IsReactionDiffusionFeedbackSolution ℱ P β 0 0
      (fun s ω ↦ (1 : ℝ) • (Z s ω - Yn s ω)) 0 Yn := by
    refine isReactionDiffusionFeedbackSolution_iff.mpr
      ⟨hβ, fun _ ↦ by dsimp only [Yn, Z]; exact stronglyMeasurable_const,
      fun _ ↦ (rdEmbedL2 1).continuous.comp hY_c_all,
      fun _ ↦ hY_c_all.continuousOn,
      fun _ ↦ by simpa [map_zero, sub_zero] using hY_c_all,
      fun _ T ↦ ⟨‖x₀‖, fun t _ ↦ by
        dsimp only [Yn, Z]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [t.coe_nonneg]))),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
          (sub_le_self _ (Real.exp_pos _).le) |>.trans
          (mul_le_of_le_one_left (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr heig0)
              t.coe_nonneg)))⟩,
      0, 0, fun _ _ _ _ _ ↦ by simp [rdNemytskiiEval_apply],
      isReactionDiffusionMildConv_zero hβ 0, fun t ↦ ae_of_all _ fun ω i ξ ↦ ?_⟩
    have hi : i = 0 := Fin.eq_zero i; subst hi
    simp only [rdHeatSemigroup_def, WithLp.ofLp_zero, Pi.zero_apply,
      ContinuousMap.zero_apply, mul_zero, integral_zero, ite_self, zero_add, add_zero,
      rdNemytskiiEval_apply]
    have hdiff : ∀ s : ℝ≥0, (Z s ω - Yn s ω).ofLp 0 = fun η ↦
        Real.exp (-(s : ℝ)) * Real.exp (-dirichletEigenvalue 0 * (s : ℝ)) *
          dirichletSineMode 0 η := fun s ↦ by
      ext η
      dsimp only [Yn, Z]
      rw [sub_smul, one_smul, sub_sub_cancel]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, x₀,
        ContinuousMap.coe_mk]
      ring
    have hinner : (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          ((1 : ℝ) • (Z s.toNNReal ω - Yn s.toNNReal ω)).ofLp 0
            (Set.projIcc (0 : ℝ) 1 zero_le_one η)) =
        ∫ s in Ioo (0 : ℝ) (t : ℝ),
          Real.exp (-s) * (Real.exp (-dirichletEigenvalue 0 * (t : ℝ)) *
            dirichletSineMode 0 ξ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hts : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
      have hrew : (fun η : ℝ ↦ dirichletHeatKernel ((t : ℝ) - s) ξ
            (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
            ((1 : ℝ) • (Z s.toNNReal ω - Yn s.toNNReal ω)).ofLp 0
              (Set.projIcc (0 : ℝ) 1 zero_le_one η)) =
          fun η ↦ (Real.exp (-s) * Real.exp (-dirichletEigenvalue 0 * s)) *
            (dirichletSineMode 0 (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
              dirichletHeatKernel ((t : ℝ) - s) (Set.projIcc (0 : ℝ) 1 zero_le_one η) ξ) := by
        ext η
        rw [one_smul, hdiff s.toNNReal, Real.coe_toNNReal s hs.1.le, dirichletHeatKernel_symm]
        ring
      rw [hrew, integral_const_mul, integral_dirichletSineMode_mul_heatKernel 0 hts ξ,
        show -dirichletEigenvalue 0 * (t : ℝ) =
          (-dirichletEigenvalue 0 * s) + (-dirichletEigenvalue 0 * ((t : ℝ) - s)) by ring,
        Real.exp_add]
      ring
    have hint_exp : (∫ s in Ioo (0 : ℝ) (t : ℝ), Real.exp (-s)) = 1 - Real.exp (-(t : ℝ)) := by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) (t : ℝ),
          HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) * Real.exp (-s)) (Real.exp (-x)) x := fun x _ ↦
        (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul (-1)).congr_deriv
          (by ring)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le t.coe_nonneg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s)).intervalIntegrable 0 (t : ℝ))]
      simp [sub_eq_add_neg, add_comm]
    rw [hinner, integral_mul_const, hint_exp]
    dsimp only [Yn, Z]
    simp [x₀]
  obtain ⟨G_diff, Γ_diff, _, hΓ_conv, hbd⟩ := rd_feedback_difference_bound zero_lt_one
    (fun _ ↦ by simp only [Pi.zero_apply]; exact measurable_const)
    (fun _ ↦ by simp only [Pi.zero_apply]; exact measurable_const)
    (fun _ _ _ _ ↦ ⟨0, fun _ _ _ _ _ _ _ ↦ by simp only [Pi.zero_apply, abs_zero, le_refl]⟩)
    (fun _ _ _ _ ↦ ⟨0, fun _ _ _ _ _ _ _ ↦ by simp only [Pi.zero_apply, abs_zero, le_refl]⟩)
    hZ_sol hY_sol
  have hne : ∀ ω, Z 1 ω - Yn 1 ω ≠ 0 := fun ω h ↦ by
    have h0 := congr_arg (fun z : RDStateSpace 1 ↦ (z.ofLp 0) ξ₀) h
    have hlhs : (Z 1 ω - Yn 1 ω).ofLp 0 ξ₀ =
        Real.exp (-1) * Real.exp (-dirichletEigenvalue 0 * 1) * Real.sqrt 2 := by
      dsimp only [Yn, Z]
      rw [sub_smul, one_smul, sub_sub_cancel]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
        NNReal.coe_one, x₀, ContinuousMap.coe_mk, hmode0]
      ring
    rw [hlhs] at h0
    have hpos : 0 < Real.exp (-1) * Real.exp (-dirichletEigenvalue 0 * 1) * Real.sqrt 2 := by
      positivity
    exact hpos.ne' h0
  have hbd_ae : ∀ᵐ ω ∂P, ‖Z 1 ω - Yn 1 ω‖ ≤
      Real.exp (-1 * (1 : ℝ)) * ‖x₀ - 0‖ + Real.sqrt 1 * 0 / 1 + ‖Γ_diff 1 ω‖ :=
    hbd.mono fun ω hω ↦ by
      simpa using hω 1 le_rfl (fun _ _ _ _ _ ↦ by simp [rdNemytskiiEval_apply]) 1 le_rfl
  exact ⟨Ω, mΩ, hNontriv, ℱ, P, β, x₀, Z, Yn, G_diff, Γ_diff, hx₀, hZ_sol, hY_sol, hΓ_conv, hne,
    hbd_ae⟩

end Witness

end PaperLib.ProbabilityTheory

end
