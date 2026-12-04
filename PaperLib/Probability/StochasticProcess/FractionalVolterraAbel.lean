module

public import PaperLib.Probability.StochasticProcess.FractionalVolterraDrift
public import PaperLib.Probability.StochasticProcess.FractionalVolterra

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Fractional Volterra Abel Inversion, Scaling, and Integral Action

This module develops the deterministic operator-inversion, scaling, and indefinite-integral
identities for the pathwise Norros–Valkeila–Virtamo operators of
`PaperLib.Probability.StochasticProcess.FractionalVolterra`:

1. **Abel power-law inversion**: `ProbabilityTheory.yPathToFBM_fbmPathY` and
   `ProbabilityTheory.fbmPathY_yPathToFBM` invert `fbmPathY` and `yPathToFBM` on continuous
   power-law paths vanishing at `0`.
2. **Additivity and scaling homogeneity**: `ProbabilityTheory.fbmPathM_add`,
   `ProbabilityTheory.fbmPathBFromM_add`, `ProbabilityTheory.fbmPathB_add`,
   `ProbabilityTheory.bmPathToFBM_add`, and the `S_θ` scaling laws (`*_scale`).
3. **Action on indefinite integrals**: `ProbabilityTheory.fbmPathM_integral`,
   `ProbabilityTheory.fbmPathBFromM_integral`, `ProbabilityTheory.bmPathToY_integral`, and
   `ProbabilityTheory.bmPathToFBM_integral` recover `fbmWeightKernel`, `fbmVolterraKernel`, and the
   intermediate Abel representations.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Private Fubini, FTC, and Integral Helpers -/

section PrivateHelpers

private lemma integrableOn_Ioo_rpow_abel {α t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ s ^ α) (Ioo 0 t) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hα)

private lemma integrableOn_Ioo_sub_rpow_abel {α t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ α) (Ioo 0 t) := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ α) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' hα
  have h2 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ α) volume 0 t := by
    simpa only [sub_zero, sub_self] using (h1.comp_sub_left t).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp h2

private lemma integral_Ioo_rpow_interval_abel {α a b : ℝ} (hα : -1 < α) (_ha : 0 ≤ a)
    (hab : a ≤ b) :
    (∫ s in Ioo a b, s ^ α) = (b ^ (α + 1) - a ^ (α + 1)) / (α + 1) := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inl hα)]

private lemma integral_Ioo_scale_abel {a b θ : ℝ} (hθ : 0 < θ) (g : ℝ → ℝ) :
    (∫ s in Ioo (θ * a) (θ * b), g s) = θ * ∫ x in Ioo a b, g (θ * x) := by
  have himg : (fun x : ℝ ↦ θ * x) '' Ioo a b = Ioo (θ * a) (θ * b) := by
    ext s; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨h ▸ mul_lt_mul_of_pos_left hx.1 hθ,
        h ▸ mul_lt_mul_of_pos_left hx.2 hθ⟩,
      fun ⟨hs1, hs2⟩ ↦ ⟨s / θ, ⟨(lt_div_iff₀ hθ).mpr (by linarith),
        (div_lt_iff₀ hθ).mpr (by linarith)⟩, mul_div_cancel₀ s hθ.ne'⟩⟩
  have hinj : InjOn (fun x : ℝ ↦ θ * x) (Ioo a b) := fun _ _ _ _ h ↦ mul_left_cancel₀ hθ.ne' h
  have hd : ∀ x ∈ Ioo a b, HasDerivWithinAt (fun y : ℝ ↦ θ * y) θ (Ioo a b) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul θ).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
  simp_rw [smul_eq_mul, abs_of_pos hθ, integral_const_mul]

private lemma rpow_le_max_endpoints_abel {a x b p : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hxb : x ≤ b) : x ^ p ≤ max (a ^ p) (b ^ p) := by
  rcases le_or_gt 0 p with hp | hp
  · exact (Real.rpow_le_rpow (ha.le.trans hax) hxb hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hax hp.le).trans (le_max_left _ _)

private lemma triangle_fubini_Ioo_interval_abel {a b : ℝ} {K : ℝ → ℝ → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))))
    (B : ℝ → ℝ → ℝ) (hB_le : ∀ u ∈ Ioo a b, ∀ s ∈ Ioo a u, |K u s| ≤ B u s)
    (hB_int : ∀ u ∈ Ioo a b, IntegrableOn (B u) (Ioo a u))
    (hB_outer : IntegrableOn (fun u ↦ ∫ s in Ioo a u, B u s) (Ioo a b)) :
    IntegrableOn (fun s ↦ ∫ u in Ioo s b, K u s) (Ioo a b) ∧
      (∫ u in Ioo a b, ∫ s in Ioo a u, K u s) = ∫ s in Ioo a b, ∫ u in Ioo s b, K u s := by
  set μ : Measure ℝ := volume.restrict (Ioo a b)
  let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let G : ℝ → ℝ → ℝ := fun u s ↦ if s < u then K u s else 0
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) := by
    have heq : Function.uncurry G = S.indicator (Function.uncurry K) := by
      ext ⟨u, s⟩; simp [G, S, Set.indicator]
    exact heq ▸ hK_meas.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  have h_res_u : ∀ u ∈ Ioo a b, μ.restrict (Iio u) = volume.restrict (Ioo a u) := fun u hu ↦ by
    rw [Measure.restrict_restrict measurableSet_Iio]; congr 1; ext s
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun ⟨hsu, hsa, _⟩ ↦ ⟨hsa, hsu⟩, fun ⟨hsa, hsu⟩ ↦ ⟨hsu, hsa, lt_trans hsu hu.2⟩⟩
  have h_res_s : ∀ s ∈ Ioo a b, μ.restrict (Ioi s) = volume.restrict (Ioo s b) := fun s hs ↦ by
    rw [Measure.restrict_restrict measurableSet_Ioi]; congr 1; ext u
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨hsu, _, hub⟩ ↦ ⟨hsu, hub⟩, fun ⟨hsu, hub⟩ ↦ ⟨hsu, lt_trans hs.1 hsu, hub⟩⟩
  have h_slice_u : ∀ u ∈ Ioo a b, (∫ s, G u s ∂μ) = ∫ s in Ioo a u, K u s := fun u hu ↦ by
    rw [show G u = (Iio u).indicator (K u) from funext fun s ↦ by simp [G, Set.indicator],
      integral_indicator measurableSet_Iio, h_res_u u hu]
  have h_slice_s : ∀ s ∈ Ioo a b, (∫ u, G u s ∂μ) = ∫ u in Ioo s b, K u s := fun s hs ↦ by
    rw [show (fun u ↦ G u s) = (Ioi s).indicator (fun u ↦ K u s) from
        funext fun u ↦ by simp [G, Set.indicator],
      integral_indicator measurableSet_Ioi, h_res_s s hs]
  have hG_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    rw [integrable_prod_iff hG_meas]
    have h_ae : ∀ᵐ u ∂μ, Integrable (fun s ↦ G u s) μ ∧
        (∫ s, ‖G u s‖ ∂μ) ≤ ∫ s in Ioo a u, B u s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hG_meas.prodMk_left] with u hu hu_meas
      have hB_ind : Integrable ((Iio u).indicator (B u)) μ := by
        rw [integrable_indicator_iff measurableSet_Iio]
        change Integrable (B u) (μ.restrict (Iio u)); rw [h_res_u u hu]; exact hB_int u hu
      have hG_le : ∀ᵐ s ∂μ, ‖G u s‖ ≤ (Iio u).indicator (B u) s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        dsimp only [G]; split_ifs with hsu
        · rw [indicator_of_mem hsu, Real.norm_eq_abs]; exact hB_le u hu s ⟨hs.1, hsu⟩
        · simp [indicator_of_notMem (show s ∉ Iio u from hsu)]
      have hu_int := hB_ind.mono' hu_meas hG_le
      refine ⟨hu_int, ?_⟩
      rw [← (by rw [integral_indicator measurableSet_Iio, h_res_u u hu] :
        (∫ s, (Iio u).indicator (B u) s ∂μ) = ∫ s in Ioo a u, B u s)]
      exact integral_mono_ae hu_int.norm hB_ind hG_le
    refine ⟨h_ae.mono fun _ h ↦ h.1, hB_outer.mono' hG_meas.norm.integral_prod_right' ?_⟩
    filter_upwards [h_ae] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hu.2
  have h_swap : Integrable (fun s ↦ ∫ u, G u s ∂μ) μ :=
    hG_int.integral_norm_prod_right.mono' hG_int.swap.aestronglyMeasurable.integral_prod_right'
      (Filter.Eventually.of_forall fun _ ↦ norm_integral_le_integral_norm _)
  refine ⟨IntegrableOn.congr_fun h_swap h_slice_s measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo h_slice_u,
    ← setIntegral_congr_fun measurableSet_Ioo h_slice_s, integral_integral_swap hG_int]

private lemma upper_triangle_fubini_Ioo_interval_abel {a b : ℝ} {K : ℝ → ℝ → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))))
    (B : ℝ → ℝ → ℝ) (hB_le : ∀ s ∈ Ioo a b, ∀ r ∈ Ioo s b, |K s r| ≤ B s r)
    (hB_int : ∀ s ∈ Ioo a b, IntegrableOn (B s) (Ioo s b))
    (hB_outer : IntegrableOn (fun s ↦ ∫ r in Ioo s b, B s r) (Ioo a b)) :
    IntegrableOn (fun r ↦ ∫ s in Ioo a r, K s r) (Ioo a b) ∧
      (∫ s in Ioo a b, ∫ r in Ioo s b, K s r) = ∫ r in Ioo a b, ∫ s in Ioo a r, K s r := by
  set μ : Measure ℝ := volume.restrict (Ioo a b)
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let G : ℝ → ℝ → ℝ := fun s r ↦ if s < r then K s r else 0
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) := by
    have heq : Function.uncurry G = S.indicator (Function.uncurry K) := by
      ext ⟨s, r⟩; simp [G, S, Set.indicator]
    exact heq ▸ hK_meas.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
  have h_res_s : ∀ s ∈ Ioo a b, μ.restrict (Ioi s) = volume.restrict (Ioo s b) := fun s hs ↦ by
    rw [Measure.restrict_restrict measurableSet_Ioi]; congr 1; ext r
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨hsr, _, hrb⟩ ↦ ⟨hsr, hrb⟩, fun ⟨hsr, hrb⟩ ↦ ⟨hsr, lt_trans hs.1 hsr, hrb⟩⟩
  have h_res_r : ∀ r ∈ Ioo a b, μ.restrict (Iio r) = volume.restrict (Ioo a r) := fun r hr ↦ by
    rw [Measure.restrict_restrict measurableSet_Iio]; congr 1; ext s
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun ⟨hsr, hsa, _⟩ ↦ ⟨hsa, hsr⟩, fun ⟨hsa, hsr⟩ ↦ ⟨hsr, hsa, lt_trans hsr hr.2⟩⟩
  have h_slice_s : ∀ s ∈ Ioo a b, (∫ r, G s r ∂μ) = ∫ r in Ioo s b, K s r := fun s hs ↦ by
    rw [show G s = (Ioi s).indicator (K s) from funext fun r ↦ by simp [G, Set.indicator],
      integral_indicator measurableSet_Ioi, h_res_s s hs]
  have h_slice_r : ∀ r ∈ Ioo a b, (∫ s, G s r ∂μ) = ∫ s in Ioo a r, K s r := fun r hr ↦ by
    rw [show (fun s ↦ G s r) = (Iio r).indicator (fun s ↦ K s r) from
        funext fun s ↦ by simp [G, Set.indicator],
      integral_indicator measurableSet_Iio, h_res_r r hr]
  have hG_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    rw [integrable_prod_iff hG_meas]
    have h_ae : ∀ᵐ s ∂μ, Integrable (fun r ↦ G s r) μ ∧
        (∫ r, ‖G s r‖ ∂μ) ≤ ∫ r in Ioo s b, B s r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hG_meas.prodMk_left] with s hs hs_meas
      have hB_ind : Integrable ((Ioi s).indicator (B s)) μ := by
        rw [integrable_indicator_iff measurableSet_Ioi]
        change Integrable (B s) (μ.restrict (Ioi s)); rw [h_res_s s hs]; exact hB_int s hs
      have hG_le : ∀ᵐ r ∂μ, ‖G s r‖ ≤ (Ioi s).indicator (B s) r := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        dsimp only [G]; split_ifs with hsr
        · rw [indicator_of_mem hsr, Real.norm_eq_abs]; exact hB_le s hs r ⟨hsr, hr.2⟩
        · simp [indicator_of_notMem (show r ∉ Ioi s from hsr)]
      have hs_int := hB_ind.mono' hs_meas hG_le
      refine ⟨hs_int, ?_⟩
      rw [← (by rw [integral_indicator measurableSet_Ioi, h_res_s s hs] :
        (∫ r, (Ioi s).indicator (B s) r ∂μ) = ∫ r in Ioo s b, B s r)]
      exact integral_mono_ae hs_int.norm hB_ind hG_le
    refine ⟨h_ae.mono fun _ h ↦ h.1, hB_outer.mono' hG_meas.norm.integral_prod_right' ?_⟩
    filter_upwards [h_ae] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hs.2
  have h_swap : Integrable (fun r ↦ ∫ s, G s r ∂μ) μ :=
    hG_int.integral_norm_prod_right.mono' hG_int.swap.aestronglyMeasurable.integral_prod_right'
      (Filter.Eventually.of_forall fun _ ↦ norm_integral_le_integral_norm _)
  refine ⟨IntegrableOn.congr_fun h_swap h_slice_r measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo h_slice_s,
    ← setIntegral_congr_fun measurableSet_Ioo h_slice_r, integral_integral_swap hG_int]

private lemma abel_power_ibp_inv {T α C γ : ℝ} {f : ℝ → ℝ}
    (_hT : 0 ≤ T) (hf0 : f 0 = 0) (_hC : 0 ≤ C) (hγ : 0 < γ) (hαγ : 0 < α + γ)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_le : ∀ t ∈ Icc 0 T, |f t| ≤ C * t ^ γ) :
    let op : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun a g t ↦
      if t ≤ 0 then 0 else t ^ a * g t - a * ∫ s in Ioo 0 t, s ^ (a - 1) * g s
    ∀ t ∈ Icc 0 T, op (-α) (op α f) t = f t := by
  intro op t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [op, hf0]
  dsimp only [op]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_pos.not_ge]
  by_cases hα0 : α = 0
  · subst hα0
    simp [ite_eq_right_iff.mpr fun h ↦ absurd h ht_pos.not_ge]
  have hf_t_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 t)) :=
    (hf_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
      ).aestronglyMeasurable measurableSet_Ioo
  have hint_s_t : IntegrableOn (fun s ↦ s ^ (α - 1) * f s) (Ioo 0 t) := by
    refine ((integrableOn_Ioo_rpow_abel (α := α + γ - 1) (by linarith) ht_pos).const_mul C
      ).mono' (((by fun_prop : Measurable fun s : ℝ ↦ s ^ (α - 1)).aestronglyMeasurable).mul
        hf_t_meas) ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
    exact (mul_le_mul_of_nonneg_left (hf_le s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      (Real.rpow_nonneg hs.1.le _)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add hs.1, show α - 1 + γ = α + γ - 1 by ring])
  have hint_main1 : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ) * f u) (Ioo 0 t) := by
    refine ((integrableOn_Ioo_rpow_abel (α := γ - 1) (by linarith) ht_pos).const_mul C).mono'
      (((by fun_prop : Measurable fun u : ℝ ↦ u ^ (-1 : ℝ)).aestronglyMeasurable).mul
        hf_t_meas) ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun u hu ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
    exact (mul_le_mul_of_nonneg_left (hf_le u ⟨hu.1.le, hu.2.le.trans ht.2⟩)
      (Real.rpow_nonneg hu.1.le _)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add hu.1, show (-1 : ℝ) + γ = γ - 1 by ring])
  let K : ℝ → ℝ → ℝ := fun u s ↦ u ^ (-α - 1) * (s ^ (α - 1) * f s)
  have hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) :=
    ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 ^ (-α - 1) * p.2 ^ (α - 1)
      ).aestronglyMeasurable).mul hf_t_meas.comp_snd |>.congr (ae_of_all _ fun ⟨u, s⟩ ↦ by
        dsimp [K]; ring)
  have hB_outer : IntegrableOn (fun u ↦ ∫ s in Ioo 0 u,
      C * u ^ (-α - 1) * s ^ (α + γ - 1)) (Ioo 0 t) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_Ioo_rpow_abel (α := γ - 1) (by linarith) ht_pos).const_mul (C / (α + γ)))
      (fun u hu ↦ ?_) measurableSet_Ioo
    have hpull : (∫ s in Ioo 0 u, C * u ^ (-α - 1) * s ^ (α + γ - 1)) =
        (C * u ^ (-α - 1)) * ∫ s in Ioo 0 u, s ^ (α + γ - 1) :=
      integral_const_mul (C * u ^ (-α - 1)) _
    rw [hpull, integral_Ioo_rpow_interval_abel (α := α + γ - 1) (by linarith) le_rfl hu.1.le,
      Real.zero_rpow (by linarith), sub_zero, show α + γ - 1 + 1 = α + γ by ring]
    have hup : u ^ (-α - 1) * u ^ (α + γ) = u ^ (γ - 1) := by
      rw [← Real.rpow_add hu.1]; congr 1; ring
    rw [show C * u ^ (-α - 1) * (u ^ (α + γ) / (α + γ)) =
        C / (α + γ) * (u ^ (-α - 1) * u ^ (α + γ)) by ring, hup]
  have hfub := triangle_fubini_Ioo_interval_abel hK_meas
    (fun u s ↦ C * u ^ (-α - 1) * s ^ (α + γ - 1))
    (fun u hu s hs ↦ by
      dsimp only [K]
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
        abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
      have hbd := mul_le_mul_of_nonneg_left (hf_le s ⟨hs.1.le, (hs.2.trans hu.2).le.trans ht.2⟩)
        (mul_nonneg (Real.rpow_pos_of_pos hu.1 (-α - 1)).le
          (Real.rpow_pos_of_pos hs.1 (α - 1)).le)
      rw [mul_assoc (u ^ (-α - 1)) (s ^ (α - 1)) |f s|] at hbd
      refine hbd.trans_eq ?_
      rw [mul_assoc (u ^ (-α - 1)), mul_left_comm (s ^ (α - 1)),
        ← Real.rpow_add hs.1, show α - 1 + γ = α + γ - 1 by ring]; ring)
    (fun u hu ↦ (integrableOn_Ioo_rpow_abel (α := α + γ - 1) (by linarith) hu.1).const_mul _)
    hB_outer
  have hint_main2 : IntegrableOn
      (fun u : ℝ ↦ u ^ (-α - 1) * ∫ s in Ioo 0 u, s ^ (α - 1) * f s) (Ioo 0 t) := by
    have hint_outer_norm : IntegrableOn (fun u ↦ (C / (α + γ)) * u ^ (γ - 1)) (Ioo 0 t) :=
      (integrableOn_Ioo_rpow_abel (α := γ - 1) (by linarith) ht_pos).const_mul _
    refine hint_outer_norm.mono' ?_ ((ae_restrict_iff' measurableSet_Ioo).mpr
      (ae_of_all _ fun u hu ↦ ?_))
    · have hprim : ContinuousOn (fun u : ℝ ↦ ∫ s in Ioo 0 u, s ^ (α - 1) * f s) (Ioo 0 t) := by
        have hp := intervalIntegral.continuousOn_primitive_interval'
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mpr hint_s_t) left_mem_uIcc
        rw [uIcc_of_le ht_pos.le] at hp
        exact (hp.mono Ioo_subset_Icc_self).congr fun u hu ↦ by
          dsimp only; rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
      have hpow_c : ContinuousOn (fun u : ℝ ↦ u ^ (-α - 1)) (Ioo 0 t) :=
        ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl hu.1.ne'
      exact (hpow_c.mul hprim).aestronglyMeasurable measurableSet_Ioo
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
      have hint_u : IntegrableOn (fun s ↦ s ^ (α - 1) * f s) (Ioo 0 u) :=
        hint_s_t.mono_set (Ioo_subset_Ioo_right hu.2.le)
      have h2 : |∫ s in Ioo 0 u, s ^ (α - 1) * f s| ≤ C * u ^ (α + γ) / (α + γ) := by
        refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono_ae hint_u.norm
          ((integrableOn_Ioo_rpow_abel (α := α + γ - 1) (by linarith) hu.1).const_mul C)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ?_))).trans_eq ?_
        · dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
          exact (mul_le_mul_of_nonneg_left (hf_le s ⟨hs.1.le, (hs.2.trans hu.2).le.trans ht.2⟩)
            (Real.rpow_nonneg hs.1.le _)).trans_eq
            (by rw [mul_left_comm, ← Real.rpow_add hs.1, show α - 1 + γ = α + γ - 1 by ring])
        · rw [integral_const_mul,
            integral_Ioo_rpow_interval_abel (α := α + γ - 1) (by linarith) le_rfl hu.1.le,
            Real.zero_rpow (by linarith), sub_zero, show α + γ - 1 + 1 = α + γ by ring]; ring
      calc u ^ (-α - 1) * |∫ s in Ioo 0 u, s ^ (α - 1) * f s|
          ≤ u ^ (-α - 1) * (C * u ^ (α + γ) / (α + γ)) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hu.1.le _)
        _ = (C / (α + γ)) * u ^ (γ - 1) := by
            have hup : u ^ (-α - 1) * u ^ (α + γ) = u ^ (γ - 1) := by
              rw [← Real.rpow_add hu.1]; congr 1; ring
            rw [mul_div_assoc', mul_left_comm (u ^ (-α - 1)), hup]; ring
  have hfub_eq : (∫ u in Ioo 0 t, u ^ (-α - 1) * ∫ s in Ioo 0 u, s ^ (α - 1) * f s) =
      (-α)⁻¹ * (t ^ (-α) * (∫ s in Ioo 0 t, s ^ (α - 1) * f s) -
        ∫ s in Ioo 0 t, s ^ (-1 : ℝ) * f s) := by
    have hpull_l : (∫ u in Ioo 0 t, u ^ (-α - 1) * ∫ s in Ioo 0 u, s ^ (α - 1) * f s) =
        ∫ u in Ioo 0 t, ∫ s in Ioo 0 u, K u s :=
      setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ (integral_const_mul _ _).symm
    rw [hpull_l, hfub.2]
    have h_inner_s : EqOn (fun s ↦ ∫ u in Ioo s t, K u s)
        (fun s ↦ (-α)⁻¹ * (t ^ (-α) * (s ^ (α - 1) * f s) - s ^ (-1 : ℝ) * f s)) (Ioo 0 t) := by
      intro s hs; dsimp only [K]
      have hcomm : (∫ u in Ioo s t, u ^ (-α - 1) * (s ^ (α - 1) * f s)) =
          (s ^ (α - 1) * f s) * ∫ u in Ioo s t, u ^ (-α - 1) := by
        simp_rw [mul_comm _ (s ^ (α - 1) * f s)]; exact integral_const_mul _ _
      have hint_u : (∫ u in Ioo s t, u ^ (-α - 1)) = (t ^ (-α) - s ^ (-α)) / (-α) := by
        have hne : -α ≠ 0 := neg_ne_zero.mpr hα0
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
          integral_rpow (Or.inr ⟨fun h ↦ hne (by linarith), Set.notMem_uIcc_of_lt hs.1
            (lt_trans hs.1 hs.2)⟩), show (-α - 1) + 1 = -α by ring]
      rw [hcomm, hint_u, div_eq_mul_inv]
      have hs_pow : s ^ (α - 1) * s ^ (-α) = s ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hs.1]; congr 1; ring
      linear_combination -f s * (-α)⁻¹ * hs_pow
    rw [setIntegral_congr_fun measurableSet_Ioo h_inner_s, integral_const_mul,
      integral_sub (hint_s_t.const_mul _) hint_main1, integral_const_mul]
  have hcongr_out : EqOn (fun u ↦ u ^ (-α - 1) * op α f u)
      (fun u ↦ u ^ (-1 : ℝ) * f u -
        α * (u ^ (-α - 1) * ∫ s in Ioo 0 u, s ^ (α - 1) * f s)) (Ioo 0 t) := by
    intro u hu; dsimp only [op]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu.1.not_ge]
    have hpow : u ^ (-α - 1) * u ^ α = u ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hu.1]; congr 1; ring
    rw [mul_sub, ← mul_assoc _ (u ^ α), hpow]; ring
  have hpow_t : t ^ (-α) * t ^ α = 1 := by
    rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr_out,
    integral_sub hint_main1 (hint_main2.const_mul _), integral_const_mul, hfub_eq]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_pos.not_ge]
  have hα_cancel : (-α) * (-α)⁻¹ = 1 := mul_inv_cancel₀ (neg_ne_zero.mpr hα0)
  set I₁ := ∫ s in Ioo 0 t, s ^ (α - 1) * f s
  set I₂ := ∫ u in Ioo 0 t, u ^ (-1 : ℝ) * f u
  calc t ^ (-α) * (t ^ α * f t - α * I₁) -
        -α * (I₂ - α * ((-α)⁻¹ * (t ^ (-α) * I₁ - I₂)))
      = (t ^ (-α) * t ^ α) * f t - α * (t ^ (-α) * I₁) + α * I₂ +
          α * ((-α) * (-α)⁻¹) * (t ^ (-α) * I₁) - α * ((-α) * (-α)⁻¹) * I₂ := by ring
    _ = 1 * f t - α * (t ^ (-α) * I₁) + α * I₂ +
          α * 1 * (t ^ (-α) * I₁) - α * 1 * I₂ := by rw [hpow_t, hα_cancel]
    _ = f t := by ring

end PrivateHelpers

/-! ### Section 2: Deterministic Abel Inversion, Additivity, and Scaling Laws -/

section InversionAndAlgebra

/-- **Abel inversion of `fbmPathY` by `yPathToFBM`**: for any `H T C γ : ℝ` with `0 ≤ T`,
`0 ≤ C`, `0 < γ`, `H - 1 / 2 < γ`, if `f 0 = 0`, `ContinuousOn f (Icc 0 T)`, and
`∀ t ∈ Icc 0 T, |f t| ≤ C * t ^ γ`, then `yPathToFBM H (fbmPathY H f) t = f t` on `Icc 0 T`. -/
theorem yPathToFBM_fbmPathY {H T C γ : ℝ} {f : ℝ → ℝ}
    (hT : 0 ≤ T) (hf0 : f 0 = 0) (hC : 0 ≤ C) (hγ : 0 < γ) (hHγ : H - 1 / 2 < γ)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_le : ∀ t ∈ Icc 0 T, |f t| ≤ C * t ^ γ) :
    ∀ t ∈ Icc 0 T, yPathToFBM H (fbmPathY H f) t = f t := by
  have hinv := abel_power_ibp_inv (α := 1 / 2 - H) hT hf0 hC hγ (by linarith) hf_cont hf_le
  intro t ht
  have heq : yPathToFBM H (fbmPathY H f) t =
      (fun g s ↦ if s ≤ 0 then 0
        else s ^ (-(1 / 2 - H)) * g s - (-(1 / 2 - H)) * ∫ u in Ioo 0 s,
          u ^ (-(1 / 2 - H) - 1) * g u)
      (fun s ↦ if s ≤ 0 then 0
        else s ^ (1 / 2 - H) * f s - (1 / 2 - H) * ∫ r in Ioo 0 s, r ^ (1 / 2 - H - 1) * f r)
      t := by
    have hY_eq : fbmPathY H f = fun s ↦ if s ≤ 0 then 0
        else s ^ (1 / 2 - H) * f s - (1 / 2 - H) * ∫ r in Ioo 0 s, r ^ (1 / 2 - H - 1) * f r := by
      ext s; rw [fbmPathY_def, show (1 / 2 - H : ℝ) - 1 = -1 / 2 - H by ring]
    rw [yPathToFBM_def, hY_eq]
    dsimp only
    rw [show -(1 / 2 - H) = H - 1 / 2 by ring, show (H - 1 / 2 : ℝ) - 1 = H - 3 / 2 by ring]
  rw [heq]
  exact hinv t ht

/-- **Symmetric Abel inversion of `yPathToFBM` by `fbmPathY`**: if `y 0 = 0`,
`ContinuousOn y (Icc 0 T)`, and `∀ t ∈ Icc 0 T, |y t| ≤ C * t ^ β` with `0 < β` and
`1 / 2 - H < β`, then `fbmPathY H (yPathToFBM H y) t = y t` on `Icc 0 T`. -/
theorem fbmPathY_yPathToFBM {H T C β : ℝ} {y : ℝ → ℝ}
    (hT : 0 ≤ T) (hy0 : y 0 = 0) (hC : 0 ≤ C) (hβ : 0 < β) (hHβ : 1 / 2 - H < β)
    (hy_cont : ContinuousOn y (Icc 0 T)) (hy_le : ∀ t ∈ Icc 0 T, |y t| ≤ C * t ^ β) :
    ∀ t ∈ Icc 0 T, fbmPathY H (yPathToFBM H y) t = y t := by
  have hinv := abel_power_ibp_inv (α := H - 1 / 2) hT hy0 hC hβ (by linarith) hy_cont hy_le
  intro t ht
  have heq : fbmPathY H (yPathToFBM H y) t =
      (fun g s ↦ if s ≤ 0 then 0
        else s ^ (-(H - 1 / 2)) * g s - (-(H - 1 / 2)) * ∫ u in Ioo 0 s,
          u ^ (-(H - 1 / 2) - 1) * g u)
      (fun s ↦ if s ≤ 0 then 0
        else s ^ (H - 1 / 2) * y s - (H - 1 / 2) * ∫ r in Ioo 0 s, r ^ (H - 1 / 2 - 1) * y r)
      t := by
    have hX_eq : yPathToFBM H y = fun s ↦ if s ≤ 0 then 0
        else s ^ (H - 1 / 2) * y s - (H - 1 / 2) * ∫ r in Ioo 0 s, r ^ (H - 1 / 2 - 1) * y r := by
      ext s; rw [yPathToFBM_def, show (H - 1 / 2 : ℝ) - 1 = H - 3 / 2 by ring]
    rw [fbmPathY_def, hX_eq]
    dsimp only
    rw [show -(H - 1 / 2) = 1 / 2 - H by ring, show (1 / 2 - H : ℝ) - 1 = -1 / 2 - H by ring]
  rw [heq]
  exact hinv t ht

/-- Additivity of `fbmPathM H · t` whenever both split integrals exist. -/
theorem fbmPathM_add {H : ℝ} {f₁ f₂ : ℝ → ℝ} {t : ℝ}
    (h1a : t ≤ 0 ∨ IntegrableOn (fun s ↦ fbmPartialWeightDeriv H t s * f₁ s) (Ioo 0 (t / 2)))
    (h1b : t ≤ 0 ∨
      IntegrableOn (fun s ↦ fbmPartialWeightDeriv H t s * (f₁ s - f₁ t)) (Ioo (t / 2) t))
    (h2a : t ≤ 0 ∨ IntegrableOn (fun s ↦ fbmPartialWeightDeriv H t s * f₂ s) (Ioo 0 (t / 2)))
    (h2b : t ≤ 0 ∨
      IntegrableOn (fun s ↦ fbmPartialWeightDeriv H t s * (f₂ s - f₂ t)) (Ioo (t / 2) t)) :
    fbmPathM H (fun s ↦ f₁ s + f₂ s) t = fbmPathM H f₁ t + fbmPathM H f₂ t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [fbmPathM_of_le ht]
  · rw [fbmPathM_apply_of_pos ht, fbmPathM_apply_of_pos ht, fbmPathM_apply_of_pos ht,
      show (fun s ↦ fbmPartialWeightDeriv H t s * (f₁ s + f₂ s)) =
        fun s ↦ fbmPartialWeightDeriv H t s * f₁ s + fbmPartialWeightDeriv H t s * f₂ s
        from funext fun s ↦ by ring,
      show (fun s ↦ fbmPartialWeightDeriv H t s * (f₁ s + f₂ s - (f₁ t + f₂ t))) =
        fun s ↦ fbmPartialWeightDeriv H t s * (f₁ s - f₁ t) +
          fbmPartialWeightDeriv H t s * (f₂ s - f₂ t) from funext fun s ↦ by ring,
      integral_add (h1a.resolve_left ht.not_ge) (h2a.resolve_left ht.not_ge),
      integral_add (h1b.resolve_left ht.not_ge) (h2b.resolve_left ht.not_ge)]
    ring

/-- Additivity of `fbmPathBFromM H · t` whenever the integrals exist. -/
theorem fbmPathBFromM_add {H : ℝ} {m₁ m₂ : ℝ → ℝ} {t : ℝ}
    (hm₁ : t ≤ 0 ∨ IntegrableOn (fun s ↦ s ^ (H - 3 / 2) * m₁ s) (Ioo 0 t))
    (hm₂ : t ≤ 0 ∨ IntegrableOn (fun s ↦ s ^ (H - 3 / 2) * m₂ s) (Ioo 0 t)) :
    fbmPathBFromM H (fun s ↦ m₁ s + m₂ s) t =
      fbmPathBFromM H m₁ t + fbmPathBFromM H m₂ t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [fbmPathBFromM_of_le ht]
  · rw [fbmPathBFromM_apply_of_pos ht, fbmPathBFromM_apply_of_pos ht,
      fbmPathBFromM_apply_of_pos ht,
      show (fun s ↦ s ^ (H - 3 / 2) * (m₁ s + m₂ s)) =
        fun s ↦ s ^ (H - 3 / 2) * m₁ s + s ^ (H - 3 / 2) * m₂ s from funext fun s ↦ by ring,
      integral_add (hm₁.resolve_left ht.not_ge) (hm₂.resolve_left ht.not_ge)]
    ring

/-- Additivity of `fbmPathB H · t` whenever the forward split and outer integrals exist on
`[0, t]`. -/
theorem fbmPathB_add {H : ℝ} {f₁ f₂ : ℝ → ℝ} {t : ℝ}
    (h1a : ∀ u ∈ Ioc 0 t,
      IntegrableOn (fun s ↦ fbmPartialWeightDeriv H u s * f₁ s) (Ioo 0 (u / 2)))
    (h1b : ∀ u ∈ Ioc 0 t,
      IntegrableOn (fun s ↦ fbmPartialWeightDeriv H u s * (f₁ s - f₁ u)) (Ioo (u / 2) u))
    (h2a : ∀ u ∈ Ioc 0 t,
      IntegrableOn (fun s ↦ fbmPartialWeightDeriv H u s * f₂ s) (Ioo 0 (u / 2)))
    (h2b : ∀ u ∈ Ioc 0 t,
      IntegrableOn (fun s ↦ fbmPartialWeightDeriv H u s * (f₂ s - f₂ u)) (Ioo (u / 2) u))
    (hm₁ : t ≤ 0 ∨ IntegrableOn (fun s ↦ s ^ (H - 3 / 2) * fbmPathM H f₁ s) (Ioo 0 t))
    (hm₂ : t ≤ 0 ∨ IntegrableOn (fun s ↦ s ^ (H - 3 / 2) * fbmPathM H f₂ s) (Ioo 0 t)) :
    fbmPathB H (fun s ↦ f₁ s + f₂ s) t = fbmPathB H f₁ t + fbmPathB H f₂ t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [fbmPathB_apply, fbmPathBFromM_of_le ht]
  · have hM_congr : EqOn (fbmPathM H (fun s ↦ f₁ s + f₂ s))
        (fun s ↦ fbmPathM H f₁ s + fbmPathM H f₂ s) (Ioo 0 t) := fun u hu ↦
      fbmPathM_add (Or.inr (h1a u ⟨hu.1, hu.2.le⟩)) (Or.inr (h1b u ⟨hu.1, hu.2.le⟩))
        (Or.inr (h2a u ⟨hu.1, hu.2.le⟩)) (Or.inr (h2b u ⟨hu.1, hu.2.le⟩))
    have hM_t := fbmPathM_add (Or.inr (h1a t ⟨ht, le_rfl⟩)) (Or.inr (h1b t ⟨ht, le_rfl⟩))
      (Or.inr (h2a t ⟨ht, le_rfl⟩)) (Or.inr (h2b t ⟨ht, le_rfl⟩))
    have hI : (∫ x in Ioo 0 t, x ^ (H - 3 / 2) * fbmPathM H (fun s ↦ f₁ s + f₂ s) x) =
        ∫ x in Ioo 0 t, x ^ (H - 3 / 2) * (fbmPathM H f₁ x + fbmPathM H f₂ x) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hM_congr hs]
    rw [fbmPathB_apply, fbmPathB_apply, fbmPathB_apply,
      fbmPathBFromM_apply_of_pos ht, hM_t, hI,
      ← fbmPathBFromM_apply_of_pos ht (m := fun s ↦ fbmPathM H f₁ s + fbmPathM H f₂ s),
      fbmPathBFromM_add hm₁ hm₂]

/-- Additivity of `bmPathToFBM H · t` whenever the inverse split and outer integrals exist on
`[0, t]`. -/
theorem bmPathToFBM_add {H : ℝ} {b₁ b₂ : ℝ → ℝ} {t : ℝ}
    (h1a : ∀ u ∈ Ioc 0 t,
      IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b₁ s) (Ioo 0 (u / 2)))
    (h1b : ∀ u ∈ Ioc 0 t,
      IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b₁ s - b₁ u))
        (Ioo (u / 2) u))
    (h2a : ∀ u ∈ Ioc 0 t,
      IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b₂ s) (Ioo 0 (u / 2)))
    (h2b : ∀ u ∈ Ioc 0 t,
      IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b₂ s - b₂ u))
        (Ioo (u / 2) u))
    (hy₁ : t ≤ 0 ∨ IntegrableOn (fun u ↦ u ^ (H - 3 / 2) * bmPathToY H b₁ u) (Ioo 0 t))
    (hy₂ : t ≤ 0 ∨ IntegrableOn (fun u ↦ u ^ (H - 3 / 2) * bmPathToY H b₂ u) (Ioo 0 t)) :
    bmPathToFBM H (fun s ↦ b₁ s + b₂ s) t = bmPathToFBM H b₁ t + bmPathToFBM H b₂ t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [bmPathToFBM_apply, yPathToFBM_of_le ht]
  · have hY_congr : EqOn (bmPathToY H (fun s ↦ b₁ s + b₂ s))
        (fun s ↦ bmPathToY H b₁ s + bmPathToY H b₂ s) (Ioo 0 t) := fun u hu ↦
      bmPathToY_add (Or.inr (h1a u ⟨hu.1, hu.2.le⟩)) (Or.inr (h1b u ⟨hu.1, hu.2.le⟩))
        (Or.inr (h2a u ⟨hu.1, hu.2.le⟩)) (Or.inr (h2b u ⟨hu.1, hu.2.le⟩))
    have hY_t := bmPathToY_add (Or.inr (h1a t ⟨ht, le_rfl⟩)) (Or.inr (h1b t ⟨ht, le_rfl⟩))
      (Or.inr (h2a t ⟨ht, le_rfl⟩)) (Or.inr (h2b t ⟨ht, le_rfl⟩))
    have hI : (∫ x in Ioo 0 t, x ^ (H - 3 / 2) * bmPathToY H (fun s ↦ b₁ s + b₂ s) x) =
        ∫ x in Ioo 0 t, x ^ (H - 3 / 2) * (bmPathToY H b₁ x + bmPathToY H b₂ x) :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [hY_congr hu]
    rw [bmPathToFBM_apply, bmPathToFBM_apply, bmPathToFBM_apply,
      yPathToFBM_apply_of_pos ht, hY_t, hI,
      ← yPathToFBM_apply_of_pos ht (y := fun s ↦ bmPathToY H b₁ s + bmPathToY H b₂ s),
      yPathToFBM_add hy₁ hy₂]

/-- Scaling homogeneity of `fbmPathY` under time dilation `s ↦ θ * s` (`0 < θ`). -/
theorem fbmPathY_scale {H θ : ℝ} (hθ : 0 < θ) (f : ℝ → ℝ) (t : ℝ) :
    fbmPathY H (fun s ↦ f (θ * s)) t = θ ^ (H - 1 / 2) * fbmPathY H f (θ * t) := by
  rcases le_or_gt t 0 with ht | ht
  · have hθt : θ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le ht
    rw [fbmPathY_of_le ht, fbmPathY_of_le hθt, mul_zero]
  have hθt : 0 < θ * t := mul_pos hθ ht
  rw [fbmPathY_apply_of_pos ht, fbmPathY_apply_of_pos hθt]
  have hpow1 : (θ * t) ^ (1 / 2 - H) = θ ^ (1 / 2 - H) * t ^ (1 / 2 - H) :=
    Real.mul_rpow hθ.le ht.le
  have hθ_cancel : θ ^ (H - 1 / 2) * θ ^ (1 / 2 - H) = 1 := by
    rw [← Real.rpow_add hθ, show (H - 1 / 2) + (1 / 2 - H) = 0 by ring, Real.rpow_zero]
  have hθ1 : θ * θ ^ (-1 / 2 - H) = θ ^ (1 / 2 - H) := by
    rw [show (1 / 2 - H : ℝ) = 1 + (-1 / 2 - H) by ring, Real.rpow_add hθ, Real.rpow_one]
  have hint : (∫ s in Ioo 0 (θ * t), s ^ (-1 / 2 - H) * f s) =
      θ ^ (1 / 2 - H) * ∫ x in Ioo 0 t, x ^ (-1 / 2 - H) * f (θ * x) := by
    rw [show Ioo 0 (θ * t) = Ioo (θ * 0) (θ * t) by rw [mul_zero], integral_Ioo_scale_abel hθ]
    have hcongr : EqOn (fun x ↦ (θ * x) ^ (-1 / 2 - H) * f (θ * x))
        (fun x ↦ θ ^ (-1 / 2 - H) * (x ^ (-1 / 2 - H) * f (θ * x))) (Ioo 0 t) := fun x hx ↦ by
      dsimp only; rw [Real.mul_rpow hθ.le hx.1.le]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, ← mul_assoc, hθ1]
  rw [hpow1, hint]
  linear_combination -(t ^ (1 / 2 - H) * f (θ * t) -
    (1 / 2 - H) * ∫ x in Ioo 0 t, x ^ (-1 / 2 - H) * f (θ * x)) * hθ_cancel

/-- Scaling homogeneity of `fbmPathM` under time dilation `s ↦ θ * s` (`0 < θ`). -/
theorem fbmPathM_scale {H θ : ℝ} (hθ : 0 < θ) (f : ℝ → ℝ) (t : ℝ) :
    fbmPathM H (fun s ↦ f (θ * s)) t = θ ^ (2 * H - 1) * fbmPathM H f (θ * t) := by
  rcases le_or_gt t 0 with ht | ht
  · have hθt : θ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le ht
    rw [fbmPathM_of_le ht, fbmPathM_of_le hθt, mul_zero]
  have hθt : 0 < θ * t := mul_pos hθ ht
  rw [fbmPathM_apply_of_pos ht, fbmPathM_apply_of_pos hθt]
  have hw_eq : fbmWeightKernel H (θ * t) (θ * t / 2) =
      θ ^ (1 - 2 * H) * fbmWeightKernel H t (t / 2) := by
    rw [fbmWeightKernel_apply_of_mem_Ioo ⟨half_pos hθt, half_lt_self hθt⟩,
      fbmWeightKernel_apply_of_mem_Ioo ⟨half_pos ht, half_lt_self ht⟩,
      show θ * t / 2 = θ * (t / 2) by ring, show θ * t - θ * (t / 2) = θ * (t - t / 2) by ring,
      Real.mul_rpow hθ.le (half_pos ht).le, Real.mul_rpow hθ.le (sub_pos.mpr (half_lt_self ht)).le]
    have hθ_pow : θ ^ (1 / 2 - H) * θ ^ (1 / 2 - H) = θ ^ (1 - 2 * H) := by
      rw [← Real.rpow_add hθ]; congr 1; ring
    linear_combination fbmConstC1 H * (t / 2) ^ (1 / 2 - H) * (t - t / 2) ^ (1 / 2 - H) * hθ_pow
  have hpd_scale {s : ℝ} (hs0 : 0 < s) (hst : s < t) :
      fbmPartialWeightDeriv H (θ * t) (θ * s) = θ ^ (-2 * H) * fbmPartialWeightDeriv H t s := by
    simp only [fbmPartialWeightDeriv_apply, show θ * t - θ * s = θ * (t - s) by ring,
      Real.mul_rpow hθ.le hs0.le, Real.mul_rpow hθ.le (sub_pos.mpr hst).le]
    have hθ_pow : θ ^ (-1 / 2 - H) * θ ^ (1 / 2 - H) = θ ^ (-2 * H) := by
      rw [← Real.rpow_add hθ]; congr 1; ring
    have hθ_pow2 : θ ^ (1 / 2 - H) * θ ^ (-1 / 2 - H) = θ ^ (-2 * H) := by
      rw [mul_comm, hθ_pow]
    calc fbmConstC1 H * (1 / 2 - H) *
          (θ ^ (-1 / 2 - H) * s ^ (-1 / 2 - H) * (θ ^ (1 / 2 - H) * (t - s) ^ (1 / 2 - H)) -
            θ ^ (1 / 2 - H) * s ^ (1 / 2 - H) * (θ ^ (-1 / 2 - H) * (t - s) ^ (-1 / 2 - H)))
        = fbmConstC1 H * (1 / 2 - H) *
            ((θ ^ (-1 / 2 - H) * θ ^ (1 / 2 - H)) * (s ^ (-1 / 2 - H) * (t - s) ^ (1 / 2 - H)) -
              (θ ^ (1 / 2 - H) * θ ^ (-1 / 2 - H)) *
                (s ^ (1 / 2 - H) * (t - s) ^ (-1 / 2 - H))) := by ring
      _ = θ ^ (-2 * H) * (fbmConstC1 H * (1 / 2 - H) *
            (s ^ (-1 / 2 - H) * (t - s) ^ (1 / 2 - H) -
              s ^ (1 / 2 - H) * (t - s) ^ (-1 / 2 - H))) := by
          rw [hθ_pow, hθ_pow2]; ring
  have hθ1 : θ * θ ^ (-2 * H) = θ ^ (1 - 2 * H) := by
    rw [show (1 - 2 * H : ℝ) = 1 + (-2 * H) by ring, Real.rpow_add hθ, Real.rpow_one]
  have hint1 : (∫ s in Ioo 0 (θ * t / 2), fbmPartialWeightDeriv H (θ * t) s * f s) =
      θ ^ (1 - 2 * H) * ∫ x in Ioo 0 (t / 2), fbmPartialWeightDeriv H t x * f (θ * x) := by
    rw [show Ioo 0 (θ * t / 2) = Ioo (θ * 0) (θ * (t / 2)) by rw [mul_zero, mul_div_assoc],
      integral_Ioo_scale_abel hθ]
    have hcongr : EqOn (fun x ↦ fbmPartialWeightDeriv H (θ * t) (θ * x) * f (θ * x))
        (fun x ↦ θ ^ (-2 * H) * (fbmPartialWeightDeriv H t x * f (θ * x)))
        (Ioo 0 (t / 2)) := by
      intro x hx; dsimp only
      rw [hpd_scale hx.1 (hx.2.trans (half_lt_self ht))]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, ← mul_assoc, hθ1]
  have hint2 : (∫ s in Ioo (θ * t / 2) (θ * t),
        fbmPartialWeightDeriv H (θ * t) s * (f s - f (θ * t))) =
      θ ^ (1 - 2 * H) *
        ∫ x in Ioo (t / 2) t, fbmPartialWeightDeriv H t x * (f (θ * x) - f (θ * t)) := by
    rw [show Ioo (θ * t / 2) (θ * t) = Ioo (θ * (t / 2)) (θ * t) by rw [mul_div_assoc],
      integral_Ioo_scale_abel hθ]
    have hcongr : EqOn (fun x ↦ fbmPartialWeightDeriv H (θ * t) (θ * x) * (f (θ * x) - f (θ * t)))
        (fun x ↦ θ ^ (-2 * H) * (fbmPartialWeightDeriv H t x * (f (θ * x) - f (θ * t))))
        (Ioo (t / 2) t) := by
      intro x hx; dsimp only
      rw [hpd_scale ((half_pos ht).trans hx.1) hx.2]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, ← mul_assoc, hθ1]
  have hθ_cancel : θ ^ (2 * H - 1) * θ ^ (1 - 2 * H) = 1 := by
    rw [← Real.rpow_add hθ, show (2 * H - 1) + (1 - 2 * H) = 0 by ring, Real.rpow_zero]
  rw [hw_eq, hint1, hint2]
  simp_rw [mul_sub, ← mul_assoc, hθ_cancel, one_mul]

/-- Scaling homogeneity of `fbmPathBFromM` under time dilation `s ↦ θ * s` (`0 < θ`). -/
theorem fbmPathBFromM_scale {H θ : ℝ} (hθ : 0 < θ) (m : ℝ → ℝ) (t : ℝ) :
    fbmPathBFromM H (fun s ↦ m (θ * s)) t = θ ^ (1 / 2 - H) * fbmPathBFromM H m (θ * t) := by
  rcases le_or_gt t 0 with ht | ht
  · have hθt : θ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le ht
    rw [fbmPathBFromM_of_le ht, fbmPathBFromM_of_le hθt, mul_zero]
  have hθt : 0 < θ * t := mul_pos hθ ht
  rw [fbmPathBFromM_apply_of_pos ht, fbmPathBFromM_apply_of_pos hθt]
  have hpow1 : (θ * t) ^ (H - 1 / 2) = θ ^ (H - 1 / 2) * t ^ (H - 1 / 2) :=
    Real.mul_rpow hθ.le ht.le
  have hθ_cancel : θ ^ (1 / 2 - H) * θ ^ (H - 1 / 2) = 1 := by
    rw [← Real.rpow_add hθ, show (1 / 2 - H) + (H - 1 / 2) = 0 by ring, Real.rpow_zero]
  have hθ1 : θ * θ ^ (H - 3 / 2) = θ ^ (H - 1 / 2) := by
    rw [show (H - 1 / 2 : ℝ) = 1 + (H - 3 / 2) by ring, Real.rpow_add hθ, Real.rpow_one]
  have hint : (∫ s in Ioo 0 (θ * t), s ^ (H - 3 / 2) * m s) =
      θ ^ (H - 1 / 2) * ∫ x in Ioo 0 t, x ^ (H - 3 / 2) * m (θ * x) := by
    rw [show Ioo 0 (θ * t) = Ioo (θ * 0) (θ * t) by rw [mul_zero], integral_Ioo_scale_abel hθ]
    have hcongr : EqOn (fun x ↦ (θ * x) ^ (H - 3 / 2) * m (θ * x))
        (fun x ↦ θ ^ (H - 3 / 2) * (x ^ (H - 3 / 2) * m (θ * x))) (Ioo 0 t) := fun x hx ↦ by
      dsimp only; rw [Real.mul_rpow hθ.le hx.1.le]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, ← mul_assoc, hθ1]
  rw [hpow1, hint]
  linear_combination -((2 * H / fbmConstCH H) * (t ^ (H - 1 / 2) * m (θ * t) -
    (H - 1 / 2) * ∫ x in Ioo 0 t, x ^ (H - 3 / 2) * m (θ * x))) * hθ_cancel

/-- Scaling homogeneity of `fbmPathB` under time dilation `s ↦ θ * s` (`0 < θ`). -/
theorem fbmPathB_scale {H θ : ℝ} (hθ : 0 < θ) (f : ℝ → ℝ) (t : ℝ) :
    fbmPathB H (fun s ↦ f (θ * s)) t = θ ^ (H - 1 / 2) * fbmPathB H f (θ * t) := by
  rw [fbmPathB_apply, fbmPathB_apply]
  have hM_eq : fbmPathM H (fun s ↦ f (θ * s)) = fun s ↦ θ ^ (2 * H - 1) * fbmPathM H f (θ * s) :=
    funext fun s ↦ fbmPathM_scale hθ f s
  rw [hM_eq, fbmPathBFromM_smul, fbmPathBFromM_scale hθ, ← mul_assoc, ← Real.rpow_add hθ]
  congr 2; ring

/-- Scaling invariance of `bmPathToY` under time dilation `s ↦ θ * s` (`0 < θ`). -/
theorem bmPathToY_scale {H θ : ℝ} (hθ : 0 < θ) (b : ℝ → ℝ) (u : ℝ) :
    bmPathToY H (fun s ↦ b (θ * s)) u = bmPathToY H b (θ * u) := by
  rcases le_or_gt u 0 with hu | hu
  · have hθu : θ * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le hu
    rw [bmPathToY_of_le hu, bmPathToY_of_le hθu]
  have hθu : 0 < θ * u := mul_pos hθ hu
  rw [bmPathToY_apply_of_pos hu, bmPathToY_apply_of_pos hθu]
  have hθm1 : θ * θ ^ (-2 : ℝ) = θ⁻¹ := by
    rw [← Real.rpow_neg_one θ, show (-1 : ℝ) = 1 + (-2 : ℝ) by ring, Real.rpow_add hθ,
      Real.rpow_one]
  have hint1 : (∫ s in Ioo 0 (θ * u / 2), (θ * u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s) =
      θ⁻¹ * ∫ x in Ioo 0 (u / 2), (u - x) ^ (H - 3 / 2) * x ^ (-1 / 2 - H) * b (θ * x) := by
    rw [show Ioo 0 (θ * u / 2) = Ioo (θ * 0) (θ * (u / 2)) by ring_nf, integral_Ioo_scale_abel hθ]
    have hcongr : EqOn (fun x ↦ (θ * u - θ * x) ^ (H - 3 / 2) * (θ * x) ^ (-1 / 2 - H) * b (θ * x))
        (fun x ↦ θ ^ (-2 : ℝ) * ((u - x) ^ (H - 3 / 2) * x ^ (-1 / 2 - H) * b (θ * x)))
        (Ioo 0 (u / 2)) := fun x hx ↦ by
      dsimp only
      have hxu : x < u := hx.2.trans (half_lt_self hu)
      rw [show θ * u - θ * x = θ * (u - x) by ring, Real.mul_rpow hθ.le (sub_pos.mpr hxu).le,
        Real.mul_rpow hθ.le hx.1.le]
      have hθ_pow : θ ^ (H - 3 / 2) * θ ^ (-1 / 2 - H) = θ ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hθ]; congr 1; ring
      linear_combination (u - x) ^ (H - 3 / 2) * x ^ (-1 / 2 - H) * b (θ * x) * hθ_pow
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, ← mul_assoc, hθm1]
  have hint2 : (∫ s in Ioo (θ * u / 2) (θ * u),
        (θ * u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b (θ * u))) =
      θ⁻¹ * ∫ x in Ioo (u / 2) u,
        (u - x) ^ (H - 3 / 2) * x ^ (-1 / 2 - H) * (b (θ * x) - b (θ * u)) := by
    rw [show Ioo (θ * u / 2) (θ * u) = Ioo (θ * (u / 2)) (θ * u) by ring_nf,
      integral_Ioo_scale_abel hθ]
    have hcongr : EqOn (fun x ↦ (θ * u - θ * x) ^ (H - 3 / 2) * (θ * x) ^ (-1 / 2 - H) *
          (b (θ * x) - b (θ * u)))
        (fun x ↦ θ ^ (-2 : ℝ) *
          ((u - x) ^ (H - 3 / 2) * x ^ (-1 / 2 - H) * (b (θ * x) - b (θ * u))))
        (Ioo (u / 2) u) := fun x hx ↦ by
      dsimp only
      have hx0 : 0 < x := (half_pos hu).trans hx.1
      rw [show θ * u - θ * x = θ * (u - x) by ring, Real.mul_rpow hθ.le (sub_pos.mpr hx.2).le,
        Real.mul_rpow hθ.le hx0.le]
      have hθ_pow : θ ^ (H - 3 / 2) * θ ^ (-1 / 2 - H) = θ ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hθ]; congr 1; ring
      linear_combination (u - x) ^ (H - 3 / 2) * x ^ (-1 / 2 - H) *
        (b (θ * x) - b (θ * u)) * hθ_pow
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, ← mul_assoc, hθm1]
  rw [hint1, hint2]
  have hθ_ne : θ ≠ 0 := hθ.ne'
  field_simp

/-- Scaling homogeneity of `yPathToFBM` under time dilation `s ↦ θ * s` (`0 < θ`). -/
theorem yPathToFBM_scale {H θ : ℝ} (hθ : 0 < θ) (y : ℝ → ℝ) (t : ℝ) :
    yPathToFBM H (fun s ↦ y (θ * s)) t = θ ^ (1 / 2 - H) * yPathToFBM H y (θ * t) := by
  rcases le_or_gt t 0 with ht | ht
  · have hθt : θ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le ht
    rw [yPathToFBM_of_le ht, yPathToFBM_of_le hθt, mul_zero]
  have hθt : 0 < θ * t := mul_pos hθ ht
  rw [yPathToFBM_apply_of_pos ht, yPathToFBM_apply_of_pos hθt]
  have hpow1 : (θ * t) ^ (H - 1 / 2) = θ ^ (H - 1 / 2) * t ^ (H - 1 / 2) :=
    Real.mul_rpow hθ.le ht.le
  have hθ_cancel : θ ^ (1 / 2 - H) * θ ^ (H - 1 / 2) = 1 := by
    rw [← Real.rpow_add hθ, show (1 / 2 - H) + (H - 1 / 2) = 0 by ring, Real.rpow_zero]
  have hθ1 : θ * θ ^ (H - 3 / 2) = θ ^ (H - 1 / 2) := by
    rw [show (H - 1 / 2 : ℝ) = 1 + (H - 3 / 2) by ring, Real.rpow_add hθ, Real.rpow_one]
  have hint : (∫ u in Ioo 0 (θ * t), u ^ (H - 3 / 2) * y u) =
      θ ^ (H - 1 / 2) * ∫ x in Ioo 0 t, x ^ (H - 3 / 2) * y (θ * x) := by
    rw [show Ioo 0 (θ * t) = Ioo (θ * 0) (θ * t) by rw [mul_zero], integral_Ioo_scale_abel hθ]
    have hcongr : EqOn (fun x ↦ (θ * x) ^ (H - 3 / 2) * y (θ * x))
        (fun x ↦ θ ^ (H - 3 / 2) * (x ^ (H - 3 / 2) * y (θ * x))) (Ioo 0 t) := fun x hx ↦ by
      dsimp only; rw [Real.mul_rpow hθ.le hx.1.le]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, ← mul_assoc, hθ1]
  rw [hpow1, hint]
  linear_combination -(t ^ (H - 1 / 2) * y (θ * t) -
    (H - 1 / 2) * ∫ x in Ioo 0 t, x ^ (H - 3 / 2) * y (θ * x)) * hθ_cancel

/-- Scaling homogeneity of `bmPathToFBM` under time dilation `s ↦ θ * s` (`0 < θ`). -/
theorem bmPathToFBM_scale {H θ : ℝ} (hθ : 0 < θ) (b : ℝ → ℝ) (t : ℝ) :
    bmPathToFBM H (fun s ↦ b (θ * s)) t = θ ^ (1 / 2 - H) * bmPathToFBM H b (θ * t) := by
  rw [bmPathToFBM_apply, bmPathToFBM_apply]
  have hY_eq : bmPathToY H (fun s ↦ b (θ * s)) = fun s ↦ bmPathToY H b (θ * s) :=
    funext fun s ↦ bmPathToY_scale hθ b s
  rw [hY_eq, yPathToFBM_scale hθ]

end InversionAndAlgebra

/-! ### Section 3: Action on Indefinite Integrals -/

section IntegralOperators

private lemma hasDerivAt_fbmWeightKernel {H t s : ℝ} (hs0 : 0 < s) (hst : s < t) :
    HasDerivAt (fbmWeightKernel H t) (fbmPartialWeightDeriv H t s) s := by
  have hopen : Ioo 0 t ∈ 𝓝 s := Ioo_mem_nhds hs0 hst
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (1 / 2 - H))
      ((1 / 2 - H) * s ^ (-1 / 2 - H)) s := by
    have h := (hasDerivAt_id' s).rpow_const (Or.inl hs0.ne') (p := 1 / 2 - H)
    convert h using 1
    rw [show (1 / 2 - H : ℝ) - 1 = -1 / 2 - H by ring, one_mul]
  have hd2 : HasDerivAt (fun x : ℝ ↦ (t - x) ^ (1 / 2 - H))
      (-(1 / 2 - H) * (t - s) ^ (-1 / 2 - H)) s := by
    have h := ((hasDerivAt_id' s).const_sub t).rpow_const (Or.inl (sub_pos.mpr hst).ne')
      (p := 1 / 2 - H)
    convert h using 1
    rw [show (1 / 2 - H : ℝ) - 1 = -1 / 2 - H by ring]; ring
  have hprod := (hd1.const_mul (fbmConstC1 H)).mul hd2
  have hder : ((fbmConstC1 H * ((1 / 2 - H) * s ^ (-1 / 2 - H))) * (t - s) ^ (1 / 2 - H) +
      (fbmConstC1 H * s ^ (1 / 2 - H)) * (-(1 / 2 - H) * (t - s) ^ (-1 / 2 - H))) =
      fbmPartialWeightDeriv H t s := by
    rw [fbmPartialWeightDeriv_apply]; ring
  rw [hder] at hprod
  refine hprod.congr_of_eventuallyEq (Filter.eventually_of_mem hopen fun x hx ↦ ?_)
  exact fbmWeightKernel_apply_of_mem_Ioo hx

private lemma split_integral_Ioo_abel {a c b : ℝ} {f : ℝ → ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hf : IntegrableOn f (Ioo a b)) :
    (∫ s in Ioo a b, f s) = (∫ s in Ioo a c, f s) + ∫ s in Ioo c b, f s := by
  have hfic := hf.congr_set_ae Ioo_ae_eq_Ioc.symm
  rw [← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hac hcb,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hfic.mono_set (Ioc_subset_Ioc_right hcb)) (hfic.mono_set (Ioc_subset_Ioc_left hac)),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

private lemma integral_fbmPartialWeightDeriv_Ioo {H t a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < t) :
    (∫ s in Ioo a b, fbmPartialWeightDeriv H t s) =
      fbmWeightKernel H t b - fbmWeightKernel H t a := by
  have hcont : ContinuousOn (fbmPartialWeightDeriv H t) (Icc a b) := by
    have hfun : fbmPartialWeightDeriv H t = fun s ↦ fbmConstC1 H * (1 / 2 - H) *
        (s ^ (-1 / 2 - H) * (t - s) ^ (1 / 2 - H) -
          s ^ (1 / 2 - H) * (t - s) ^ (-1 / 2 - H)) :=
      funext fun s ↦ fbmPartialWeightDeriv_apply H t s
    rw [hfun]
    have h1 : ContinuousOn (fun x : ℝ ↦ x ^ (-1 / 2 - H)) (Icc a b) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (lt_of_lt_of_le ha hx.1).ne'
    have h2 : ContinuousOn (fun x : ℝ ↦ (t - x) ^ (1 / 2 - H)) (Icc a b) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx ↦
        Or.inl (sub_pos.mpr (lt_of_le_of_lt hx.2 hb)).ne'
    have h3 : ContinuousOn (fun x : ℝ ↦ x ^ (1 / 2 - H)) (Icc a b) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (lt_of_lt_of_le ha hx.1).ne'
    have h4 : ContinuousOn (fun x : ℝ ↦ (t - x) ^ (-1 / 2 - H)) (Icc a b) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx ↦
        Or.inl (sub_pos.mpr (lt_of_le_of_lt hx.2 hb)).ne'
    exact continuousOn_const.mul ((h1.mul h2).sub (h3.mul h4))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ by
      rw [uIcc_of_le hab] at hx
      exact hasDerivAt_fbmWeightKernel (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 hb))
    (hcont.intervalIntegrable_of_Icc hab)
  rwa [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hftc

private lemma hasDerivAt_invWeightKernel {H u s : ℝ} (hs0 : 0 < s) (hsu : s < u) :
    HasDerivAt (fun x : ℝ ↦ x ^ (1 / 2 - H) * (u - x) ^ (H - 1 / 2))
      ((1 / 2 - H) * u * ((u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H))) s := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (1 / 2 - H)) ((1 / 2 - H) * s ^ (-1 / 2 - H)) s := by
    have h := (hasDerivAt_id' s).rpow_const (Or.inl hs0.ne') (p := 1 / 2 - H)
    convert h using 1
    rw [show (1 / 2 - H : ℝ) - 1 = -1 / 2 - H by ring, one_mul]
  have hd2 : HasDerivAt (fun x : ℝ ↦ (u - x) ^ (H - 1 / 2))
      (-(H - 1 / 2) * (u - s) ^ (H - 3 / 2)) s := by
    have h := ((hasDerivAt_id' s).const_sub u).rpow_const (Or.inl (sub_pos.mpr hsu).ne')
      (p := H - 1 / 2)
    convert h using 1
    rw [show (H - 1 / 2 : ℝ) - 1 = H - 3 / 2 by ring]; ring
  have hprod := hd1.mul hd2
  have hpus : (u - s) ^ (H - 1 / 2) = (u - s) * (u - s) ^ (H - 3 / 2) := by
    rw [show (H - 1 / 2 : ℝ) = 1 + (H - 3 / 2) by ring, Real.rpow_add (sub_pos.mpr hsu),
      Real.rpow_one]
  have hps : s ^ (1 / 2 - H) = s * s ^ (-1 / 2 - H) := by
    rw [show (1 / 2 - H : ℝ) = 1 + (-1 / 2 - H) by ring, Real.rpow_add hs0, Real.rpow_one]
  convert hprod using 1
  calc (1 / 2 - H) * u * ((u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H))
      = (1 / 2 - H) * s ^ (-1 / 2 - H) * ((u - s) * (u - s) ^ (H - 3 / 2)) +
          (s * s ^ (-1 / 2 - H)) * (-(H - 1 / 2) * (u - s) ^ (H - 3 / 2)) := by ring
    _ = (1 / 2 - H) * s ^ (-1 / 2 - H) * (u - s) ^ (H - 1 / 2) +
          s ^ (1 / 2 - H) * (-(H - 1 / 2) * (u - s) ^ (H - 3 / 2)) := by rw [← hpus, ← hps]

private lemma integral_invWeightKernel_Ioo {H u a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < u) :
    (1 / 2 - H) * u * ∫ s in Ioo a b, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) =
      b ^ (1 / 2 - H) * (u - b) ^ (H - 1 / 2) - a ^ (1 / 2 - H) * (u - a) ^ (H - 1 / 2) := by
  have hcont : ContinuousOn
      (fun s : ℝ ↦ (1 / 2 - H) * u * ((u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H))) (Icc a b) :=
    continuousOn_const.mul (ContinuousOn.mul
      (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx ↦
        Or.inl (sub_pos.mpr (lt_of_le_of_lt hx.2 hb)).ne')
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (lt_of_lt_of_le ha hx.1).ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ by
      rw [uIcc_of_le hab] at hs
      exact hasDerivAt_invWeightKernel (lt_of_lt_of_le ha hs.1) (lt_of_le_of_lt hs.2 hb))
    (hcont.intervalIntegrable_of_Icc hab)
  rwa [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    integral_const_mul] at hftc

/-- Action of `fbmPathM H` on an indefinite integral `G(t) = ∫ r in Ioo 0 t, g r` recovers
`∫ r in Ioo 0 t, fbmWeightKernel H t r * g r`. -/
theorem fbmPathM_integral {H T M : ℝ} {g : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (_hT : 0 ≤ T)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_bdd : ∀ s ∈ Ioo 0 T, |g s| ≤ M) :
    ∀ t ∈ Icc 0 T,
      fbmPathM H (fun u ↦ ∫ r in Ioo 0 u, g r) t =
        ∫ r in Ioo 0 t, fbmWeightKernel H t r * g r := by
  set M₀ : ℝ := max M 0
  have hM0_nn : 0 ≤ M₀ := le_max_right _ _
  have hg_bdd' : ∀ s ∈ Ioo 0 T, |g s| ≤ M₀ := fun s hs ↦ (hg_bdd s hs).trans (le_max_left _ _)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  let G : ℝ → ℝ := fun u ↦ ∫ r in Ioo 0 u, g r
  have hg_t : IntegrableOn g (Ioo 0 t) :=
    ((integrableOn_Ioo_rpow_abel (α := 0) (by norm_num) ht_pos).const_mul M₀).mono'
      (hg_meas.mono_set (Ioo_subset_Ioo_right ht.2))
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ by
        rw [Real.norm_eq_abs, Real.rpow_zero, mul_one]
        exact hg_bdd' s ⟨hs.1, hs.2.trans_le ht.2⟩))
  have hc1_pos : 0 < fbmConstC1 H := fbmConstC1_pos hH0 hH1
  set A₁ : ℝ := max ((t / 2) ^ (1 / 2 - H)) (t ^ (1 / 2 - H))
  set A₂ : ℝ := max ((t / 2) ^ (-1 / 2 - H)) (t ^ (-1 / 2 - H))
  have hA1_nn : 0 ≤ A₁ := le_max_of_le_right (Real.rpow_nonneg ht_pos.le _)
  have hA2_nn : 0 ≤ A₂ := le_max_of_le_right (Real.rpow_nonneg ht_pos.le _)
  have hhalf_pos : 0 < t / 2 := half_pos ht_pos
  have hhalf_lt : t / 2 < t := half_lt_self ht_pos
  have hfub₁ :
      (∫ s in Ioo 0 (t / 2), fbmPartialWeightDeriv H t s * G s) =
        ∫ r in Ioo 0 (t / 2), (fbmWeightKernel H t (t / 2) - fbmWeightKernel H t r) * g r := by
    let K₁ : ℝ → ℝ → ℝ := fun s r ↦ fbmPartialWeightDeriv H t s * g r
    have hK₁_meas : AEStronglyMeasurable (Function.uncurry K₁)
        ((volume.restrict (Ioo 0 (t / 2))).prod (volume.restrict (Ioo 0 (t / 2)))) :=
      ((by simp only [fbmPartialWeightDeriv_def]; fun_prop :
        Measurable fun s : ℝ ↦ fbmPartialWeightDeriv H t s).aestronglyMeasurable.comp_fst).mul
        ((hg_t.aestronglyMeasurable.mono_set (Ioo_subset_Ioo_right hhalf_lt.le)).comp_snd)
    set C₁ : ℝ := M₀ * fbmConstC1 H * |1 / 2 - H|
    have hC1_nn : 0 ≤ C₁ := by positivity
    let B₁ : ℝ → ℝ → ℝ := fun s _ ↦ C₁ * (A₁ * s ^ (-1 / 2 - H) + A₂ * s ^ (1 / 2 - H))
    have hB₁_int : ∀ s ∈ Ioo 0 (t / 2), IntegrableOn (B₁ s) (Ioo 0 s) := fun _ _ ↦ by
      rw [IntegrableOn]; exact integrable_const _
    have hB₁_outer : IntegrableOn (fun s ↦ ∫ r in Ioo 0 s, B₁ s r) (Ioo 0 (t / 2)) := by
      refine IntegrableOn.congr_fun
        ((((integrableOn_Ioo_rpow_abel (α := 1 / 2 - H) (by linarith) hhalf_pos).const_mul A₁
        ).add ((integrableOn_Ioo_rpow_abel (α := 3 / 2 - H) (by linarith) hhalf_pos).const_mul
          A₂)).const_mul C₁) (fun s hs ↦ ?_) measurableSet_Ioo
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hs.1.le]
      have hp1 : s * s ^ (-1 / 2 - H) = s ^ (1 / 2 - H) := by
        rw [show (1 / 2 - H : ℝ) = 1 + (-1 / 2 - H) by ring, Real.rpow_add hs.1, Real.rpow_one]
      have hp2 : s * s ^ (1 / 2 - H) = s ^ (3 / 2 - H) := by
        rw [show (3 / 2 - H : ℝ) = 1 + (1 / 2 - H) by ring, Real.rpow_add hs.1, Real.rpow_one]
      simp only [Pi.add_apply]; rw [← hp2, ← hp1]; ring
    have hB₁_le : ∀ s ∈ Ioo 0 (t / 2), ∀ r ∈ Ioo 0 s, |K₁ s r| ≤ B₁ s r := by
      intro s hs r hr
      dsimp only [K₁, B₁]
      rw [abs_mul]
      have hts_pos : 0 < t - s := sub_pos.mpr (hs.2.trans hhalf_lt)
      have hpd_le : |fbmPartialWeightDeriv H t s| ≤
          fbmConstC1 H * |1 / 2 - H| * (A₁ * s ^ (-1 / 2 - H) + A₂ * s ^ (1 / 2 - H)) := by
        rw [fbmPartialWeightDeriv_apply, abs_mul, abs_mul, abs_of_pos hc1_pos]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_))
          (mul_nonneg hc1_pos.le (abs_nonneg _))
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _),
            abs_of_pos (Real.rpow_pos_of_pos hts_pos _), mul_comm A₁]
          exact mul_le_mul_of_nonneg_left
            (rpow_le_max_endpoints_abel hhalf_pos (by linarith [hs.2]) (by linarith [hs.1]))
            (Real.rpow_nonneg hs.1.le _)
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _),
            abs_of_pos (Real.rpow_pos_of_pos hts_pos _), mul_comm A₂]
          exact mul_le_mul_of_nonneg_left
            (rpow_le_max_endpoints_abel hhalf_pos (by linarith [hs.2]) (by linarith [hs.1]))
            (Real.rpow_nonneg hs.1.le _)
      have hg_r : |g r| ≤ M₀ := hg_bdd' r ⟨hr.1, (hr.2.trans hs.2).trans (hhalf_lt.trans_le ht.2)⟩
      calc |fbmPartialWeightDeriv H t s| * |g r|
          ≤ (fbmConstC1 H * |1 / 2 - H| * (A₁ * s ^ (-1 / 2 - H) + A₂ * s ^ (1 / 2 - H))) *
              M₀ := mul_le_mul hpd_le hg_r (abs_nonneg _)
                (mul_nonneg (mul_nonneg hc1_pos.le (abs_nonneg _))
                  (add_nonneg (mul_nonneg hA1_nn (Real.rpow_nonneg hs.1.le _))
                    (mul_nonneg hA2_nn (Real.rpow_nonneg hs.1.le _))))
        _ = C₁ * (A₁ * s ^ (-1 / 2 - H) + A₂ * s ^ (1 / 2 - H)) := by dsimp [C₁]; ring
    have hfub := triangle_fubini_Ioo_interval_abel hK₁_meas B₁ hB₁_le hB₁_int hB₁_outer
    have hpull_l : (∫ s in Ioo 0 (t / 2), fbmPartialWeightDeriv H t s * G s) =
        ∫ s in Ioo 0 (t / 2), ∫ r in Ioo 0 s, K₁ s r :=
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (integral_const_mul _ _).symm
    rw [hpull_l, hfub.2]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hcomm : (∫ s in Ioo r (t / 2), K₁ s r) =
        g r * ∫ s in Ioo r (t / 2), fbmPartialWeightDeriv H t s := by
      dsimp only [K₁]; simp_rw [mul_comm _ (g r)]; exact integral_const_mul _ _
    rw [hcomm, integral_fbmPartialWeightDeriv_Ioo hr.1 hr.2.le hhalf_lt, mul_comm]
  have hfub₂ :
      (∫ s in Ioo (t / 2) t, fbmPartialWeightDeriv H t s * (G s - G t)) =
        -∫ r in Ioo (t / 2) t, (fbmWeightKernel H t r - fbmWeightKernel H t (t / 2)) * g r := by
    let K₂ : ℝ → ℝ → ℝ := fun s r ↦ fbmPartialWeightDeriv H t s * (-g r)
    have hK₂_meas : AEStronglyMeasurable (Function.uncurry K₂)
        ((volume.restrict (Ioo (t / 2) t)).prod (volume.restrict (Ioo (t / 2) t))) :=
      ((by simp only [fbmPartialWeightDeriv_def]; fun_prop :
        Measurable fun s : ℝ ↦ fbmPartialWeightDeriv H t s).aestronglyMeasurable.comp_fst).mul
        ((hg_t.aestronglyMeasurable.mono_set (Ioo_subset_Ioo_left hhalf_pos.le)).neg.comp_snd)
    set C₂ : ℝ := M₀ * fbmConstC1 H * |1 / 2 - H|
    let B₂ : ℝ → ℝ → ℝ := fun s _ ↦
      C₂ * (A₂ * (t - s) ^ (1 / 2 - H) + A₁ * (t - s) ^ (-1 / 2 - H))
    have hB₂_int : ∀ s ∈ Ioo (t / 2) t, IntegrableOn (B₂ s) (Ioo s t) := fun _ _ ↦ by
      rw [IntegrableOn]; exact integrable_const _
    have hB₂_outer : IntegrableOn (fun s ↦ ∫ r in Ioo s t, B₂ s r) (Ioo (t / 2) t) := by
      refine IntegrableOn.congr_fun
        (((((integrableOn_Ioo_sub_rpow_abel (α := 3 / 2 - H) (by linarith) ht_pos).mono_set
          (Ioo_subset_Ioo_left hhalf_pos.le)).const_mul A₂).add
        (((integrableOn_Ioo_sub_rpow_abel (α := 1 / 2 - H) (by linarith) ht_pos).mono_set
          (Ioo_subset_Ioo_left hhalf_pos.le)).const_mul A₁)).const_mul C₂)
        (fun s hs ↦ ?_) measurableSet_Ioo
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_pos.mpr hs.2).le]
      have hp1 : (t - s) * (t - s) ^ (1 / 2 - H) = (t - s) ^ (3 / 2 - H) := by
        rw [show (3 / 2 - H : ℝ) = 1 + (1 / 2 - H) by ring, Real.rpow_add (sub_pos.mpr hs.2),
          Real.rpow_one]
      have hp2 : (t - s) * (t - s) ^ (-1 / 2 - H) = (t - s) ^ (1 / 2 - H) := by
        rw [show (1 / 2 - H : ℝ) = 1 + (-1 / 2 - H) by ring, Real.rpow_add (sub_pos.mpr hs.2),
          Real.rpow_one]
      simp only [Pi.add_apply]; rw [← hp1, ← hp2]; ring
    have hB₂_le : ∀ s ∈ Ioo (t / 2) t, ∀ r ∈ Ioo s t, |K₂ s r| ≤ B₂ s r := by
      intro s hs r hr
      dsimp only [K₂, B₂]
      rw [abs_mul, abs_neg]
      have hs0 : 0 < s := hhalf_pos.trans hs.1
      have hts_pos : 0 < t - s := sub_pos.mpr hs.2
      have hpd_le : |fbmPartialWeightDeriv H t s| ≤ fbmConstC1 H * |1 / 2 - H| *
          (A₂ * (t - s) ^ (1 / 2 - H) + A₁ * (t - s) ^ (-1 / 2 - H)) := by
        rw [fbmPartialWeightDeriv_apply, abs_mul, abs_mul, abs_of_pos hc1_pos]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_))
          (mul_nonneg hc1_pos.le (abs_nonneg _))
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _),
            abs_of_pos (Real.rpow_pos_of_pos hts_pos _)]
          exact mul_le_mul_of_nonneg_right
            (rpow_le_max_endpoints_abel hhalf_pos hs.1.le hs.2.le)
            (Real.rpow_nonneg hts_pos.le _)
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _),
            abs_of_pos (Real.rpow_pos_of_pos hts_pos _)]
          exact mul_le_mul_of_nonneg_right
            (rpow_le_max_endpoints_abel hhalf_pos hs.1.le hs.2.le)
            (Real.rpow_nonneg hts_pos.le _)
      have hg_r : |g r| ≤ M₀ := hg_bdd' r ⟨hhalf_pos.trans (hs.1.trans hr.1), hr.2.trans_le ht.2⟩
      calc |fbmPartialWeightDeriv H t s| * |g r|
          ≤ (fbmConstC1 H * |1 / 2 - H| *
              (A₂ * (t - s) ^ (1 / 2 - H) + A₁ * (t - s) ^ (-1 / 2 - H))) * M₀ :=
            mul_le_mul hpd_le hg_r (abs_nonneg _)
              (mul_nonneg (mul_nonneg hc1_pos.le (abs_nonneg _))
                (add_nonneg (mul_nonneg hA2_nn (Real.rpow_nonneg hts_pos.le _))
                  (mul_nonneg hA1_nn (Real.rpow_nonneg hts_pos.le _))))
        _ = C₂ * (A₂ * (t - s) ^ (1 / 2 - H) + A₁ * (t - s) ^ (-1 / 2 - H)) := by dsimp [C₂]; ring
    have hfub := upper_triangle_fubini_Ioo_interval_abel hK₂_meas B₂ hB₂_le hB₂_int hB₂_outer
    have hpull_l : (∫ s in Ioo (t / 2) t, fbmPartialWeightDeriv H t s * (G s - G t)) =
        ∫ s in Ioo (t / 2) t, ∫ r in Ioo s t, K₂ s r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hGt : G t = G s + ∫ r in Ioo s t, g r :=
        split_integral_Ioo_abel (hhalf_pos.trans hs.1).le hs.2.le hg_t
      have hdiff : G s - G t = ∫ r in Ioo s t, (-g r) := by
        rw [integral_neg]; linarith
      rw [hdiff, ← integral_const_mul]
    rw [hpull_l, hfub.2, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hcomm : (∫ s in Ioo (t / 2) r, K₂ s r) =
        (-g r) * ∫ s in Ioo (t / 2) r, fbmPartialWeightDeriv H t s := by
      dsimp only [K₂]; simp_rw [mul_comm _ (-g r)]; exact integral_const_mul _ _
    rw [hcomm, integral_fbmPartialWeightDeriv_Ioo hhalf_pos hr.1.le hr.2]; ring
  have hw_t_int : IntegrableOn (fun r ↦ fbmWeightKernel H t r * g r) (Ioo 0 t) := by
    have hw_int := integrableOn_fbmWeightKernel (t := t) hH0 hH1
    refine (hw_int.const_mul M₀).mono' (hw_int.aestronglyMeasurable.mul hg_t.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fbmWeightKernel_nonneg hH0 hH1 t r), mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_bdd' r ⟨hr.1, hr.2.trans_le ht.2⟩)
      (fbmWeightKernel_nonneg hH0 hH1 t r)
  have hwt_const_int1 : IntegrableOn (fun r ↦ fbmWeightKernel H t (t / 2) * g r) (Ioo 0 (t / 2)) :=
    (hg_t.mono_set (Ioo_subset_Ioo_right hhalf_lt.le)).const_mul _
  have hwt_const_int2 : IntegrableOn (fun r ↦ fbmWeightKernel H t (t / 2) * g r) (Ioo (t / 2) t) :=
    (hg_t.mono_set (Ioo_subset_Ioo_left hhalf_pos.le)).const_mul _
  have hw_int1 : IntegrableOn (fun r ↦ fbmWeightKernel H t r * g r) (Ioo 0 (t / 2)) :=
    hw_t_int.mono_set (Ioo_subset_Ioo_right hhalf_lt.le)
  have hw_int2 : IntegrableOn (fun r ↦ fbmWeightKernel H t r * g r) (Ioo (t / 2) t) :=
    hw_t_int.mono_set (Ioo_subset_Ioo_left hhalf_pos.le)
  have hf1_eq :
      (∫ r in Ioo 0 (t / 2), (fbmWeightKernel H t (t / 2) - fbmWeightKernel H t r) * g r) =
      (∫ r in Ioo 0 (t / 2), fbmWeightKernel H t (t / 2) * g r) -
        ∫ r in Ioo 0 (t / 2), fbmWeightKernel H t r * g r := by
    rw [← integral_sub hwt_const_int1 hw_int1]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have hf2_eq :
      (∫ r in Ioo (t / 2) t, (fbmWeightKernel H t r - fbmWeightKernel H t (t / 2)) * g r) =
      (∫ r in Ioo (t / 2) t, fbmWeightKernel H t r * g r) -
        ∫ r in Ioo (t / 2) t, fbmWeightKernel H t (t / 2) * g r := by
    rw [← integral_sub hw_int2 hwt_const_int2]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have hGt_split : fbmWeightKernel H t (t / 2) * G t =
      (∫ r in Ioo 0 (t / 2), fbmWeightKernel H t (t / 2) * g r) +
        ∫ r in Ioo (t / 2) t, fbmWeightKernel H t (t / 2) * g r := by
    dsimp only [G]
    rw [split_integral_Ioo_abel hhalf_pos.le hhalf_lt.le hg_t, mul_add,
      ← integral_const_mul, ← integral_const_mul]
  rw [fbmPathM_apply_of_pos ht_pos, hfub₁, hfub₂, hf1_eq, hf2_eq, hGt_split,
    split_integral_Ioo_abel hhalf_pos.le hhalf_lt.le hw_t_int]
  ring

/-- Action of `fbmPathBFromM H` on an indefinite integral `m(t) = ∫ s in Ioo 0 t, m' s` recovers
`∫ s in Ioo 0 t, (2 * H / fbmConstCH H) * s ^ (H - 1 / 2) * m' s`. -/
theorem fbmPathBFromM_integral {H T M : ℝ} {m' : ℝ → ℝ}
    (hH0 : 0 < H) (_hH1 : H < 1) (_hT : 0 ≤ T)
    (hm'_meas : AEStronglyMeasurable m' (volume.restrict (Ioo 0 T)))
    (hm'_bdd : ∀ s ∈ Ioo 0 T, |m' s| ≤ M) :
    ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ (2 * H / fbmConstCH H) * s ^ (H - 1 / 2) * m' s) (Ioo 0 t) ∧
      fbmPathBFromM H (fun u ↦ ∫ s in Ioo 0 u, m' s) t =
        ∫ s in Ioo 0 t, (2 * H / fbmConstCH H) * s ^ (H - 1 / 2) * m' s := by
  set M₀ : ℝ := max M 0
  have hM0_nn : 0 ≤ M₀ := le_max_right _ _
  have hm'_bdd' : ∀ s ∈ Ioo 0 T, |m' s| ≤ M₀ := fun s hs ↦ (hm'_bdd s hs).trans (le_max_left _ _)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  have hm'_t_meas : AEStronglyMeasurable m' (volume.restrict (Ioo 0 t)) :=
    hm'_meas.mono_set (Ioo_subset_Ioo_right ht.2)
  have hm'_t : IntegrableOn m' (Ioo 0 t) :=
    ((integrableOn_Ioo_rpow_abel (α := 0) (by norm_num) ht_pos).const_mul M₀).mono' hm'_t_meas
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ by
        rw [Real.norm_eq_abs, Real.rpow_zero, mul_one]
        exact hm'_bdd' s ⟨hs.1, hs.2.trans_le ht.2⟩))
  have hpow_m_int : IntegrableOn (fun s ↦ s ^ (H - 1 / 2) * m' s) (Ioo 0 t) := by
    refine ((integrableOn_Ioo_rpow_abel (α := H - 1 / 2) (by linarith) ht_pos).const_mul M₀).mono'
      (((by fun_prop : Measurable fun s : ℝ ↦ s ^ (H - 1 / 2)).aestronglyMeasurable).mul
        hm'_t_meas) ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hm'_bdd' s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (Real.rpow_nonneg hs.1.le _)
  have hout_int : IntegrableOn (fun s ↦ (2 * H / fbmConstCH H) * s ^ (H - 1 / 2) * m' s)
      (Ioo 0 t) :=
    IntegrableOn.congr_fun (hpow_m_int.const_mul (2 * H / fbmConstCH H))
      (fun _ _ ↦ by ring) measurableSet_Ioo
  refine ⟨hout_int, ?_⟩
  rw [fbmPathBFromM_apply_of_pos ht_pos]
  by_cases hH_half : H = 1 / 2
  · subst hH_half
    have hcH : fbmConstCH (1 / 2) = 1 := fbmConstCH_half
    have hsimp : (fun s : ℝ ↦ (2 * (1 / 2) / fbmConstCH (1 / 2)) * s ^ (1 / 2 - 1 / 2 : ℝ) *
        m' s) = m' := by ext s; rw [hcH]; simp
    rw [hsimp, hcH]
    simp
  · let K : ℝ → ℝ → ℝ := fun u s ↦ u ^ (H - 3 / 2) * m' s
    have hK_meas : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) :=
      ((by fun_prop : Measurable fun u : ℝ ↦ u ^ (H - 3 / 2)).aestronglyMeasurable.comp_fst).mul
        hm'_t_meas.comp_snd
    let B : ℝ → ℝ → ℝ := fun u _ ↦ M₀ * u ^ (H - 3 / 2)
    have hB_outer : IntegrableOn (fun u ↦ ∫ s in Ioo 0 u, B u s) (Ioo 0 t) := by
      refine IntegrableOn.congr_fun
        ((integrableOn_Ioo_rpow_abel (α := H - 1 / 2) (by linarith) ht_pos).const_mul M₀)
        (fun u hu ↦ ?_) measurableSet_Ioo
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hu.1.le]
      have hup : u * u ^ (H - 3 / 2) = u ^ (H - 1 / 2) := by
        rw [show (H - 1 / 2 : ℝ) = 1 + (H - 3 / 2) by ring, Real.rpow_add hu.1, Real.rpow_one]
      rw [← hup]; ring
    have hfub := triangle_fubini_Ioo_interval_abel hK_meas B
      (fun u hu s hs ↦ by
        dsimp only [K, B]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hm'_bdd' s ⟨hs.1, (hs.2.trans hu.2).trans_le ht.2⟩) (Real.rpow_nonneg hu.1.le _))
      (fun _ _ ↦ by rw [IntegrableOn]; exact integrable_const _) hB_outer
    have hpull_l : (∫ u in Ioo 0 t, u ^ (H - 3 / 2) * ∫ s in Ioo 0 u, m' s) =
        ∫ u in Ioo 0 t, ∫ s in Ioo 0 u, K u s :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (integral_const_mul _ _).symm
    rw [hpull_l, hfub.2]
    have hne : H - 1 / 2 ≠ 0 := sub_ne_zero.mpr hH_half
    have h_inner_s : EqOn (fun s ↦ ∫ u in Ioo s t, K u s)
        (fun s ↦ (H - 1 / 2)⁻¹ * (t ^ (H - 1 / 2) * m' s - s ^ (H - 1 / 2) * m' s)) (Ioo 0 t) := by
      intro s hs; dsimp only [K]
      have hcomm : (∫ u in Ioo s t, u ^ (H - 3 / 2) * m' s) =
          m' s * ∫ u in Ioo s t, u ^ (H - 3 / 2) := by
        simp_rw [mul_comm _ (m' s)]; exact integral_const_mul _ _
      have hint_u : (∫ u in Ioo s t, u ^ (H - 3 / 2)) =
          (t ^ (H - 1 / 2) - s ^ (H - 1 / 2)) / (H - 1 / 2) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
          integral_rpow (Or.inr ⟨fun h ↦ hne (by linarith),
            Set.notMem_uIcc_of_lt hs.1 (lt_trans hs.1 hs.2)⟩),
          show (H - 3 / 2 : ℝ) + 1 = H - 1 / 2 by ring]
      rw [hcomm, hint_u]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo h_inner_s, integral_const_mul,
      integral_sub (hm'_t.const_mul _) hpow_m_int, integral_const_mul,
      ← mul_assoc (H - 1 / 2) (H - 1 / 2)⁻¹, mul_inv_cancel₀ hne, one_mul,
      sub_sub_cancel, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

/-- Action of `bmPathToY H` on an indefinite integral `b(s) = ∫ r in Ioo 0 s, β' r` recovers
`fbmConstCH H * ∫ r in Ioo 0 u, r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2) * β' r`. -/
theorem bmPathToY_integral {H T M p : ℝ} {β' : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (_hT : 0 ≤ T) (hp1 : -1 < p) (hp2 : H - 3 / 2 < p)
    (hβ'_meas : AEStronglyMeasurable β' (volume.restrict (Ioo 0 T)))
    (hβ'_bdd : ∀ s ∈ Ioo 0 T, |β' s| ≤ M * s ^ p) :
    ∀ u ∈ Icc 0 T,
      IntegrableOn (fun r ↦ r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2) * β' r) (Ioo 0 u) ∧
      bmPathToY H (fun s ↦ ∫ r in Ioo 0 s, β' r) u =
        fbmConstCH H * ∫ r in Ioo 0 u, r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2) * β' r := by
  set M₀ : ℝ := max M 0
  have hM0_nn : 0 ≤ M₀ := le_max_right _ _
  have hβ'_bdd' : ∀ s ∈ Ioo 0 T, |β' s| ≤ M₀ * s ^ p := fun s hs ↦
    (hβ'_bdd s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.1.le _))
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp
  have hβ'_u_meas : AEStronglyMeasurable β' (volume.restrict (Ioo 0 u)) :=
    hβ'_meas.mono_set (Ioo_subset_Ioo_right hu.2)
  have hβ'_u : IntegrableOn β' (Ioo 0 u) :=
    ((integrableOn_Ioo_rpow_abel hp1 hu_pos).const_mul M₀).mono' hβ'_u_meas
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ by
        rw [Real.norm_eq_abs]; exact hβ'_bdd' r ⟨hr.1, hr.2.trans_le hu.2⟩))
  have hker_int : IntegrableOn
      (fun r ↦ r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2) * β' r) (Ioo 0 u) := by
    have hbeta_dom : IntegrableOn
        (fun r : ℝ ↦ |r - 0| ^ (1 / 2 - H + p) * |r - u| ^ (H - 1 / 2)) (Ioo 0 u) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu_pos.le).mp
        (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (by linarith) (by linarith))
    have hm : AEStronglyMeasurable (fun r ↦ r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2) * β' r)
        (volume.restrict (Ioo 0 u)) :=
      ((by fun_prop : Measurable fun r : ℝ ↦
        r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2)).aestronglyMeasurable).mul hβ'_u_meas
    refine (hbeta_dom.const_mul M₀).mono' hm
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 _),
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _), sub_zero, abs_of_pos hr.1,
      abs_sub_comm r u, abs_of_pos (sub_pos.mpr hr.2)]
    calc r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2) * |β' r|
        ≤ r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2) * (M₀ * r ^ p) :=
          mul_le_mul_of_nonneg_left (hβ'_bdd' r ⟨hr.1, hr.2.trans_le hu.2⟩)
            (mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg (sub_pos.mpr hr.2).le _))
      _ = M₀ * (r ^ (1 / 2 - H + p) * (u - r) ^ (H - 1 / 2)) := by
          rw [show 1 / 2 - H + p = (1 / 2 - H) + p by ring, Real.rpow_add hr.1]; ring
  refine ⟨hker_int, ?_⟩
  let b : ℝ → ℝ := fun s ↦ ∫ r in Ioo 0 s, β' r
  have hhalf_pos : 0 < u / 2 := half_pos hu_pos
  have hhalf_lt : u / 2 < u := half_lt_self hu_pos
  have hfub₁ :
      (1 / 2 - H) * u * ∫ s in Ioo 0 (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s =
        ∫ r in Ioo 0 (u / 2), (1 - r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2)) * β' r := by
    let K₁ : ℝ → ℝ → ℝ := fun s r ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * β' r
    have hK₁_meas : AEStronglyMeasurable (Function.uncurry K₁)
        ((volume.restrict (Ioo 0 (u / 2))).prod (volume.restrict (Ioo 0 (u / 2)))) :=
      ((by fun_prop : Measurable fun s : ℝ ↦
        (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H)).aestronglyMeasurable.comp_fst).mul
        ((hβ'_u_meas.mono_set (Ioo_subset_Ioo_right hhalf_lt.le)).comp_snd)
    set Au : ℝ := max ((u / 2) ^ (H - 3 / 2)) (u ^ (H - 3 / 2))
    have hAu_nn : 0 ≤ Au := le_max_of_le_right (Real.rpow_nonneg hu_pos.le _)
    let B₁ : ℝ → ℝ → ℝ := fun s r ↦ M₀ * Au * s ^ (-1 / 2 - H) * r ^ p
    have hB₁_int : ∀ s ∈ Ioo 0 (u / 2), IntegrableOn (B₁ s) (Ioo 0 s) := fun s hs ↦
      IntegrableOn.congr_fun ((integrableOn_Ioo_rpow_abel hp1 hs.1).const_mul (M₀ * Au *
        s ^ (-1 / 2 - H))) (fun _ _ ↦ by dsimp [B₁]) measurableSet_Ioo
    have hB₁_outer : IntegrableOn (fun s ↦ ∫ r in Ioo 0 s, B₁ s r) (Ioo 0 (u / 2)) := by
      refine IntegrableOn.congr_fun
        ((integrableOn_Ioo_rpow_abel (α := p + 1 / 2 - H) (by linarith) hhalf_pos).const_mul
          (M₀ * Au / (p + 1))) (fun s hs ↦ ?_) measurableSet_Ioo
      have hpull : (∫ r in Ioo 0 s, B₁ s r) =
          (M₀ * Au * s ^ (-1 / 2 - H)) * ∫ r in Ioo 0 s, r ^ p :=
        integral_const_mul (M₀ * Au * s ^ (-1 / 2 - H)) _
      rw [hpull, integral_Ioo_rpow_interval_abel hp1 le_rfl hs.1.le,
        Real.zero_rpow (by linarith), sub_zero]
      have hsp : s ^ (-1 / 2 - H) * s ^ (p + 1) = s ^ (p + 1 / 2 - H) := by
        rw [← Real.rpow_add hs.1]; congr 1; ring
      calc M₀ * Au / (p + 1) * s ^ (p + 1 / 2 - H)
          = M₀ * Au / (p + 1) * (s ^ (-1 / 2 - H) * s ^ (p + 1)) := by rw [hsp]
        _ = M₀ * Au * s ^ (-1 / 2 - H) * (s ^ (p + 1) / (p + 1)) := by ring
    have hB₁_le : ∀ s ∈ Ioo 0 (u / 2), ∀ r ∈ Ioo 0 s, |K₁ s r| ≤ B₁ s r := by
      intro s hs r hr
      dsimp only [K₁, B₁]
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr (hs.2.trans hhalf_lt)) _),
        abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
      have h1 : (u - s) ^ (H - 3 / 2) ≤ Au :=
        rpow_le_max_endpoints_abel hhalf_pos (by linarith [hs.2]) (by linarith [hs.1])
      have h2 : |β' r| ≤ M₀ * r ^ p :=
        hβ'_bdd' r ⟨hr.1, (hr.2.trans hs.2).trans (hhalf_lt.trans_le hu.2)⟩
      calc (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * |β' r|
          ≤ (Au * s ^ (-1 / 2 - H)) * (M₀ * r ^ p) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs.1.le _)) h2
              (abs_nonneg _) (mul_nonneg hAu_nn (Real.rpow_nonneg hs.1.le _))
        _ = M₀ * Au * s ^ (-1 / 2 - H) * r ^ p := by ring
    have hfub := triangle_fubini_Ioo_interval_abel hK₁_meas B₁ hB₁_le hB₁_int hB₁_outer
    have hpull_l : (∫ s in Ioo 0 (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s) =
        ∫ s in Ioo 0 (u / 2), ∫ r in Ioo 0 s, K₁ s r :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (integral_const_mul _ _).symm
    rw [hpull_l, hfub.2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hcomm : (∫ s in Ioo r (u / 2), K₁ s r) =
        β' r * ∫ s in Ioo r (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) := by
      dsimp only [K₁]; simp_rw [mul_comm _ (β' r)]; exact integral_const_mul _ _
    have hhalf_val : (u / 2) ^ (1 / 2 - H) * (u - u / 2) ^ (H - 1 / 2) = 1 := by
      rw [show u - u / 2 = u / 2 by ring, ← Real.rpow_add hhalf_pos,
        show (1 / 2 - H : ℝ) + (H - 1 / 2) = 0 by ring, Real.rpow_zero]
    rw [hcomm, mul_left_comm ((1 / 2 - H) * u),
      integral_invWeightKernel_Ioo hr.1 hr.2.le hhalf_lt, hhalf_val, mul_comm]
  have hfub₂ :
      (1 / 2 - H) * u *
          ∫ s in Ioo (u / 2) u, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u) =
        ∫ r in Ioo (u / 2) u, (1 - r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2)) * β' r := by
    let K₂ : ℝ → ℝ → ℝ := fun s r ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (-β' r)
    have hK₂_meas : AEStronglyMeasurable (Function.uncurry K₂)
        ((volume.restrict (Ioo (u / 2) u)).prod (volume.restrict (Ioo (u / 2) u))) :=
      ((by fun_prop : Measurable fun s : ℝ ↦
        (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H)).aestronglyMeasurable.comp_fst).mul
        ((hβ'_u_meas.mono_set (Ioo_subset_Ioo_left hhalf_pos.le)).neg.comp_snd)
    set As : ℝ := max ((u / 2) ^ (-1 / 2 - H)) (u ^ (-1 / 2 - H))
    set Ap : ℝ := max ((u / 2) ^ p) (u ^ p)
    have hAs_nn : 0 ≤ As := le_max_of_le_right (Real.rpow_nonneg hu_pos.le _)
    have hAp_nn : 0 ≤ Ap := le_max_of_le_right (Real.rpow_nonneg hu_pos.le _)
    let B₂ : ℝ → ℝ → ℝ := fun s _ ↦ M₀ * As * Ap * (u - s) ^ (H - 3 / 2)
    have hB₂_int : ∀ s ∈ Ioo (u / 2) u, IntegrableOn (B₂ s) (Ioo s u) := fun _ _ ↦ by
      rw [IntegrableOn]; exact integrable_const _
    have hB₂_outer : IntegrableOn (fun s ↦ ∫ r in Ioo s u, B₂ s r) (Ioo (u / 2) u) := by
      refine IntegrableOn.congr_fun
        (((integrableOn_Ioo_sub_rpow_abel (α := H - 1 / 2) (by linarith) hu_pos).mono_set
          (Ioo_subset_Ioo_left hhalf_pos.le)).const_mul (M₀ * As * Ap))
        (fun s hs ↦ ?_) measurableSet_Ioo
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_pos.mpr hs.2).le]
      have hsp : (u - s) * (u - s) ^ (H - 3 / 2) = (u - s) ^ (H - 1 / 2) := by
        rw [show (H - 1 / 2 : ℝ) = 1 + (H - 3 / 2) by ring, Real.rpow_add (sub_pos.mpr hs.2),
          Real.rpow_one]
      rw [← hsp]; ring
    have hB₂_le : ∀ s ∈ Ioo (u / 2) u, ∀ r ∈ Ioo s u, |K₂ s r| ≤ B₂ s r := by
      intro s hs r hr
      dsimp only [K₂, B₂]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
        abs_of_pos (Real.rpow_pos_of_pos (hhalf_pos.trans hs.1) _)]
      have h1 : s ^ (-1 / 2 - H) ≤ As := rpow_le_max_endpoints_abel hhalf_pos hs.1.le hs.2.le
      have h2 : r ^ p ≤ Ap :=
        rpow_le_max_endpoints_abel hhalf_pos (hs.1.trans hr.1).le hr.2.le
      have h3 : |β' r| ≤ M₀ * r ^ p :=
        hβ'_bdd' r ⟨hhalf_pos.trans (hs.1.trans hr.1), hr.2.trans_le hu.2⟩
      calc (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * |β' r|
          ≤ ((u - s) ^ (H - 3 / 2) * As) * (M₀ * Ap) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
              (h3.trans (mul_le_mul_of_nonneg_left h2 hM0_nn))
              (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hAs_nn)
        _ = M₀ * As * Ap * (u - s) ^ (H - 3 / 2) := by ring
    have hfub := upper_triangle_fubini_Ioo_interval_abel hK₂_meas B₂ hB₂_le hB₂_int hB₂_outer
    have hpull_l : (∫ s in Ioo (u / 2) u, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u)) =
        ∫ s in Ioo (u / 2) u, ∫ r in Ioo s u, K₂ s r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hbu : b u = b s + ∫ r in Ioo s u, β' r :=
        split_integral_Ioo_abel (hhalf_pos.trans hs.1).le hs.2.le hβ'_u
      have hdiff : b s - b u = ∫ r in Ioo s u, (-β' r) := by
        rw [integral_neg]; linarith
      rw [hdiff, ← integral_const_mul]
    rw [hpull_l, hfub.2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hcomm : (∫ s in Ioo (u / 2) r, K₂ s r) =
        (-β' r) * ∫ s in Ioo (u / 2) r, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) := by
      dsimp only [K₂]; simp_rw [mul_comm _ (-β' r)]; exact integral_const_mul _ _
    have hhalf_val : (u / 2) ^ (1 / 2 - H) * (u - u / 2) ^ (H - 1 / 2) = 1 := by
      rw [show u - u / 2 = u / 2 by ring, ← Real.rpow_add hhalf_pos,
        show (1 / 2 - H : ℝ) + (H - 1 / 2) = 0 by ring, Real.rpow_zero]
    rw [hcomm, show (1 / 2 - H) * u * ((-β' r) *
        ∫ s in Ioo (u / 2) r, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H)) =
        (-β' r) * ((1 / 2 - H) * u *
          ∫ s in Ioo (u / 2) r, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H)) by ring,
      integral_invWeightKernel_Ioo hhalf_pos hr.1.le hr.2, hhalf_val]
    ring
  have hβ'_int1 : IntegrableOn β' (Ioo 0 (u / 2)) :=
    hβ'_u.mono_set (Ioo_subset_Ioo_right hhalf_lt.le)
  have hβ'_int2 : IntegrableOn β' (Ioo (u / 2) u) :=
    hβ'_u.mono_set (Ioo_subset_Ioo_left hhalf_pos.le)
  have hker_int1 : IntegrableOn (fun r ↦ r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2) * β' r)
      (Ioo 0 (u / 2)) := hker_int.mono_set (Ioo_subset_Ioo_right hhalf_lt.le)
  have hker_int2 : IntegrableOn (fun r ↦ r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2) * β' r)
      (Ioo (u / 2) u) := hker_int.mono_set (Ioo_subset_Ioo_left hhalf_pos.le)
  have hs1 : (∫ r in Ioo 0 (u / 2), (1 - r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2)) * β' r) =
      (∫ r in Ioo 0 (u / 2), β' r) -
        ∫ r in Ioo 0 (u / 2), r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2) * β' r := by
    rw [← integral_sub hβ'_int1 hker_int1]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have hs2 : (∫ r in Ioo (u / 2) u, (1 - r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2)) * β' r) =
      (∫ r in Ioo (u / 2) u, β' r) -
        ∫ r in Ioo (u / 2) u, r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2) * β' r := by
    rw [← integral_sub hβ'_int2 hker_int2]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  rw [bmPathToY_apply_of_pos hu_pos]
  change fbmConstCH H * (b u - (1 / 2 - H) * u *
      ((∫ s in Ioo 0 (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s) +
        ∫ s in Ioo (u / 2) u, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u))) = _
  rw [mul_add ((1 / 2 - H) * u), hfub₁, hfub₂, hs1, hs2,
    show b u = (∫ r in Ioo 0 (u / 2), β' r) + ∫ r in Ioo (u / 2) u, β' r from
      split_integral_Ioo_abel hhalf_pos.le hhalf_lt.le hβ'_u,
    split_integral_Ioo_abel hhalf_pos.le hhalf_lt.le hker_int]
  ring

/-- Action of `bmPathToFBM H` on an indefinite integral `b(s) = ∫ r in Ioo 0 s, β' r` recovers
`∫ s in Ioo 0 t, fbmVolterraKernel H t s * β' s`. -/
theorem bmPathToFBM_integral {H T M p : ℝ} {β' : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (_hT : 0 ≤ T)
    (hp1 : -1 < p) (hp2 : H - 3 / 2 < p) (hp3 : -1 / 2 - H < p)
    (hβ'_meas : AEStronglyMeasurable β' (volume.restrict (Ioo 0 T)))
    (hβ'_bdd : ∀ s ∈ Ioo 0 T, |β' s| ≤ M * s ^ p) :
    ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ fbmVolterraKernel H t s * β' s) (Ioo 0 t) ∧
      bmPathToFBM H (fun u ↦ ∫ r in Ioo 0 u, β' r) t =
        ∫ s in Ioo 0 t, fbmVolterraKernel H t s * β' s := by
  set M₀ : ℝ := max M 0
  have hM0_nn : 0 ≤ M₀ := le_max_right _ _
  have hβ'_bdd' : ∀ s ∈ Ioo 0 T, |β' s| ≤ M₀ * s ^ p := fun s hs ↦
    (hβ'_bdd s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.1.le _))
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  have hcH_pos : 0 < fbmConstCH H := fbmConstCH_pos hH0 hH1
  have hY := bmPathToY_integral hH0 hH1 (by linarith : 0 ≤ T) hp1 hp2 hβ'_meas hβ'_bdd
  let y : ℝ → ℝ := bmPathToY H (fun u ↦ ∫ r in Ioo 0 u, β' r)
  have hβ'_t_meas : AEStronglyMeasurable β' (volume.restrict (Ioo 0 t)) :=
    hβ'_meas.mono_set (Ioo_subset_Ioo_right ht.2)
  let K : ℝ → ℝ → ℝ := fun u r ↦ u ^ (H - 3 / 2) * (r ^ (1 / 2 - H) * (u - r) ^ (H - 1 / 2) * β' r)
  have hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) :=
    ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
      p.1 ^ (H - 3 / 2) * (p.2 ^ (1 / 2 - H) * (p.1 - p.2) ^ (H - 1 / 2))).aestronglyMeasurable
      |>.mul hβ'_t_meas.comp_snd).congr (ae_of_all _ fun ⟨u, r⟩ ↦ by dsimp [K]; ring)
  let B : ℝ → ℝ → ℝ :=
    fun u r ↦ M₀ * u ^ (H - 3 / 2) * (r ^ (1 / 2 - H + p) * (u - r) ^ (H - 1 / 2))
  have hB_int : ∀ u ∈ Ioo 0 t, IntegrableOn (B u) (Ioo 0 u) := by
    intro u hu
    have hbd : IntegrableOn
        (fun r : ℝ ↦ |r - 0| ^ (1 / 2 - H + p) * |r - u| ^ (H - 1 / 2)) (Ioo 0 u) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).mp
        (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (by linarith) (by linarith))
    refine IntegrableOn.congr_fun (hbd.const_mul (M₀ * u ^ (H - 3 / 2)))
      (fun r hr ↦ ?_) measurableSet_Ioo
    dsimp only [B]
    rw [sub_zero, abs_of_pos hr.1, abs_sub_comm r u, abs_of_pos (sub_pos.mpr hr.2)]
  have hB_outer : IntegrableOn (fun u ↦ ∫ r in Ioo 0 u, B u r) (Ioo 0 t) := by
    set βc : ℝ := ProbabilityTheory.beta (3 / 2 - H + p) (H + 1 / 2)
    refine IntegrableOn.congr_fun
      ((integrableOn_Ioo_rpow_abel (α := H - 1 / 2 + p) (by linarith) ht_pos).const_mul (M₀ * βc))
      (fun u hu ↦ ?_) measurableSet_Ioo
    have hpull : (∫ r in Ioo 0 u, B u r) =
        (M₀ * u ^ (H - 3 / 2)) * ∫ r in Ioo 0 u, r ^ (1 / 2 - H + p) * (u - r) ^ (H - 1 / 2) :=
      integral_const_mul (M₀ * u ^ (H - 3 / 2)) _
    have hscale : (∫ r in Ioo 0 u, r ^ (1 / 2 - H + p) * (u - r) ^ (H - 1 / 2)) =
        u ^ (1 + p) * βc := by
      rw [show Ioo 0 u = Ioo (u * 0) (u * 1) by rw [mul_zero, mul_one],
        integral_Ioo_scale_abel hu.1]
      have hcongr : EqOn (fun x ↦ (u * x) ^ (1 / 2 - H + p) * (u - u * x) ^ (H - 1 / 2))
          (fun x ↦ u ^ p * (x ^ ((3 / 2 - H + p) - 1) * (1 - x) ^ ((H + 1 / 2) - 1)))
          (Ioo 0 1) := by
        intro x hx
        dsimp only
        rw [show u - u * x = u * (1 - x) by ring, Real.mul_rpow hu.1.le hx.1.le,
          Real.mul_rpow hu.1.le (sub_pos.mpr hx.2).le,
          show (3 / 2 - H + p) - 1 = 1 / 2 - H + p by ring,
          show (H + 1 / 2) - 1 = H - 1 / 2 by ring]
        have hup : u ^ (1 / 2 - H + p) * u ^ (H - 1 / 2) = u ^ p := by
          rw [← Real.rpow_add hu.1]; congr 1; ring
        calc u ^ (1 / 2 - H + p) * x ^ (1 / 2 - H + p) *
              (u ^ (H - 1 / 2) * (1 - x) ^ (H - 1 / 2))
            = (u ^ (1 / 2 - H + p) * u ^ (H - 1 / 2)) *
                (x ^ (1 / 2 - H + p) * (1 - x) ^ (H - 1 / 2)) := by ring
          _ = u ^ p * (x ^ (1 / 2 - H + p) * (1 - x) ^ (H - 1 / 2)) := by rw [hup]
      have hu1 : u * u ^ p = u ^ (1 + p) := by
        rw [Real.rpow_add hu.1, Real.rpow_one]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith), ← mul_assoc, hu1]
    rw [hpull, hscale]
    have hup : u ^ (H - 3 / 2) * u ^ (1 + p) = u ^ (H - 1 / 2 + p) := by
      rw [← Real.rpow_add hu.1]; congr 1; ring
    calc M₀ * βc * u ^ (H - 1 / 2 + p) = M₀ * βc * (u ^ (H - 3 / 2) * u ^ (1 + p)) := by rw [hup]
      _ = M₀ * u ^ (H - 3 / 2) * (u ^ (1 + p) * βc) := by ring
  have hB_le : ∀ u ∈ Ioo 0 t, ∀ r ∈ Ioo 0 u, |K u r| ≤ B u r := by
    intro u hu r hr
    dsimp only [K, B]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
      abs_of_pos (Real.rpow_pos_of_pos hr.1 _),
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _)]
    have hbd := mul_le_mul_of_nonneg_left (hβ'_bdd' r ⟨hr.1, (hr.2.trans hu.2).trans_le ht.2⟩)
      (mul_nonneg (Real.rpow_nonneg hu.1.le (H - 3 / 2))
        (mul_nonneg (Real.rpow_nonneg hr.1.le (1 / 2 - H))
          (Real.rpow_nonneg (sub_pos.mpr hr.2).le (H - 1 / 2))))
    rw [mul_assoc (u ^ (H - 3 / 2))] at hbd
    refine hbd.trans_eq ?_
    rw [show 1 / 2 - H + p = (1 / 2 - H) + p by ring, Real.rpow_add hr.1]; ring
  have hfub := triangle_fubini_Ioo_interval_abel hK_meas B hB_le hB_int hB_outer
  have hterm1_int : IntegrableOn
      (fun r ↦ fbmConstCH H * ((t / r) ^ (H - 1 / 2) * (t - r) ^ (H - 1 / 2)) * β' r)
      (Ioo 0 t) := by
    have ht_ker := (hY t ht).1.const_mul (fbmConstCH H * t ^ (H - 1 / 2))
    refine IntegrableOn.congr_fun ht_ker (fun r hr ↦ ?_) measurableSet_Ioo
    rw [Real.div_rpow ht_pos.le hr.1.le]
    have hpow : r ^ (1 / 2 - H) = (r ^ (H - 1 / 2))⁻¹ := by
      rw [← Real.rpow_neg hr.1.le]; congr 1; ring
    rw [hpow]; ring
  have hterm2_int : IntegrableOn
      (fun r ↦ (fbmConstCH H * (H - 1 / 2)) * ∫ u in Ioo r t, K u r) (Ioo 0 t) :=
    hfub.1.const_mul (fbmConstCH H * (H - 1 / 2))
  have hvolt_eq : EqOn (fun r ↦ fbmVolterraKernel H t r * β' r)
      (fun r ↦ (fbmConstCH H * ((t / r) ^ (H - 1 / 2) * (t - r) ^ (H - 1 / 2)) * β' r) -
        ((fbmConstCH H * (H - 1 / 2)) * ∫ u in Ioo r t, K u r)) (Ioo 0 t) := by
    intro r hr
    dsimp only
    rw [fbmVolterraKernel_apply_of_mem_Ioo hr]
    have hpull : (∫ u in Ioo r t, K u r) =
        (r ^ (1 / 2 - H) * β' r) * ∫ u in Ioo r t, u ^ (H - 3 / 2) * (u - r) ^ (H - 1 / 2) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by dsimp [K]; ring
    rw [hpull]; ring
  refine ⟨(hterm1_int.sub hterm2_int).congr_fun hvolt_eq.symm measurableSet_Ioo, ?_⟩
  rw [bmPathToFBM_apply, yPathToFBM_apply_of_pos ht_pos]
  change t ^ (H - 1 / 2) * y t - (H - 1 / 2) * ∫ u in Ioo 0 t, u ^ (H - 3 / 2) * y u = _
  have hy_t : y t = fbmConstCH H * ∫ r in Ioo 0 t, r ^ (1 / 2 - H) * (t - r) ^ (H - 1 / 2) * β' r :=
    (hY t ht).2
  have hy_int : (∫ u in Ioo 0 t, u ^ (H - 3 / 2) * y u) =
      fbmConstCH H * ∫ r in Ioo 0 t, ∫ u in Ioo r t, K u r := by
    have hcongr : EqOn (fun u ↦ u ^ (H - 3 / 2) * y u)
        (fun u ↦ fbmConstCH H * ∫ r in Ioo 0 u, K u r) (Ioo 0 t) := by
      intro u hu
      dsimp only [y]
      rw [(hY u ⟨hu.1.le, hu.2.le.trans ht.2⟩).2]
      dsimp only [K]
      rw [mul_left_comm, ← integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hfub.2]
  have h1_eq : t ^ (H - 1 / 2) * y t =
      ∫ r in Ioo 0 t, fbmConstCH H * ((t / r) ^ (H - 1 / 2) * (t - r) ^ (H - 1 / 2)) * β' r := by
    rw [hy_t, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [Real.div_rpow ht_pos.le hr.1.le]
    have hpow : r ^ (1 / 2 - H) = (r ^ (H - 1 / 2))⁻¹ := by
      rw [← Real.rpow_neg hr.1.le]; congr 1; ring
    rw [hpow]; ring
  have h2_eq : (H - 1 / 2) * ∫ u in Ioo 0 t, u ^ (H - 3 / 2) * y u =
      ∫ r in Ioo 0 t, (fbmConstCH H * (H - 1 / 2)) * ∫ u in Ioo r t, K u r := by
    rw [hy_int, ← mul_assoc, mul_comm (H - 1 / 2) (fbmConstCH H), ← integral_const_mul]
  rw [h1_eq, h2_eq, ← integral_sub hterm1_int hterm2_int]
  exact setIntegral_congr_fun measurableSet_Ioo hvolt_eq.symm

end IntegralOperators

end ProbabilityTheory
