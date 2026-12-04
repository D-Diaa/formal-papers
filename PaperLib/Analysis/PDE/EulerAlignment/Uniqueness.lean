module

public import PaperLib.Analysis.PDE.EulerAlignment.Defs

import PaperLib.Analysis.PDE.EulerAlignment.Conservation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic $L^2$ Convolution Stability and Uniqueness for 1D Euler-Alignment

Periodic $L^2$ Young convolution estimate for `PDE.EulerAlignment.torusConv`, continuous-in-time
$L^2$ Gronwall stability in `(ρ, G, u)` across `[0, min T₁ T₂]`, and uniqueness of smooth
`1`-periodic solutions (`IsSmoothPeriodicAlignmentSolOn` and `IsGlobalSmoothPeriodicAlignmentSol`)
without requiring symmetry or nonnegativity of the integrable kernel `ψ ∈ L¹(UnitAddCircle)`
under standard Lean axioms.

## Main declarations

* `PDE.EulerAlignment.intervalIntegral_sq_torusConv_le`
* `PDE.EulerAlignment.smoothPeriodicAlignmentSol_l2_stability`
* `PDE.EulerAlignment.IsSmoothPeriodicAlignmentSolOn.eq_on_Icc`
* `PDE.EulerAlignment.IsGlobalSmoothPeriodicAlignmentSol.eq_on_Ici`
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PDE.EulerAlignment

section PeriodicL2Young

private lemma continuous_lift_of_continuous_per {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Periodic f 1) : Continuous hf_per.lift := by
  rw [(QuotientAddGroup.isQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
  exact hf_cont

private lemma sq_integral_mul_le_integral_abs_mul {ψ h : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) (hh_cont : Continuous h) :
    (∫ y : UnitAddCircle, ψ y * h y) ^ 2 ≤
      (∫ y : UnitAddCircle, |ψ y|) * ∫ y : UnitAddCircle, |ψ y| * h y ^ 2 := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hh_cont.continuousOn
  have hM' : ∀ y : UnitAddCircle, |h y| ≤ M := fun y ↦ by
    simpa only [Real.norm_eq_abs] using hM y (mem_univ y)
  have h1 : Integrable (fun y : UnitAddCircle ↦ |ψ y|) volume := hψ.abs
  have h2 : Integrable (fun y : UnitAddCircle ↦ |ψ y| * |h y|) volume :=
    h1.mul_bdd hh_cont.abs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hM' y)
  have h3 : Integrable (fun y : UnitAddCircle ↦ |ψ y| * h y ^ 2) volume :=
    h1.mul_bdd (hh_cont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg (h y))]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (h y)) (hM' y) 2)
  set A : ℝ := ∫ y : UnitAddCircle, |ψ y|
  set B : ℝ := ∫ y : UnitAddCircle, |ψ y| * |h y|
  set C : ℝ := ∫ y : UnitAddCircle, |ψ y| * h y ^ 2
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ abs_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hI_abs : |∫ y : UnitAddCircle, ψ y * h y| ≤ B := by
    calc
      |∫ y : UnitAddCircle, ψ y * h y| = ‖∫ y : UnitAddCircle, ψ y * h y‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ∫ y : UnitAddCircle, ‖ψ y * h y‖ := norm_integral_le_integral_norm _
      _ = B := integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul])
  have hsq_le : (∫ y : UnitAddCircle, ψ y * h y) ^ 2 ≤ B ^ 2 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hI_abs 2
    simpa only [sq_abs] using hpow
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ y : UnitAddCircle, |ψ y| * (t - |h y|) ^ 2 :=
      integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
    have hexpand : (fun y : UnitAddCircle ↦ |ψ y| * (t - |h y|) ^ 2) =
        fun y ↦ t ^ 2 * |ψ y| - 2 * t * (|ψ y| * |h y|) + |ψ y| * h y ^ 2 := by
      ext y; rw [sub_sq, sq_abs]; ring
    have h1m : Integrable (fun y : UnitAddCircle ↦ t ^ 2 * |ψ y|) volume := h1.const_mul (t ^ 2)
    have h2m : Integrable (fun y : UnitAddCircle ↦ 2 * t * (|ψ y| * |h y|)) volume :=
      h2.const_mul (2 * t)
    have h12 : Integrable (fun y : UnitAddCircle ↦
        t ^ 2 * |ψ y| - 2 * t * (|ψ y| * |h y|)) volume := h1m.sub h2m
    rw [hexpand, integral_add h12 h3, integral_sub h1m h2m,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hB2_le : B ^ 2 ≤ A * C := by
    rcases hA_nn.eq_or_lt with hA0 | hA_pos
    · have hB_le : B ≤ M * A := by
        calc
          B ≤ ∫ y : UnitAddCircle, M * |ψ y| :=
            integral_mono h2 (h1.const_mul M) fun y ↦ by
              rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hM' y) (abs_nonneg _)
          _ = M * A := integral_const_mul M _
      rw [← hA0, mul_zero] at hB_le
      have hB0 : B = 0 := le_antisymm hB_le hB_nn
      rw [hB0, ← hA0]; norm_num
    · have hq := hquad (B / A)
      have heq : ((B / A) ^ 2 * A - 2 * (B / A) * B + C) * A = A * C - B ^ 2 := by
        field_simp [hA_pos.ne']; ring
      have hmul := mul_nonneg hq hA_pos.le
      rw [heq] at hmul
      linarith
  exact hsq_le.trans hB2_le

/-- Periodic $L^2$ Young inequality for `torusConv`: for any kernel `ψ ∈ L¹(UnitAddCircle)` and
any continuous `1`-periodic function `f : ℝ → ℝ`,
`∫ x in (-1/2)..(1/2), (torusConv ψ f x)^2 ≤ (∫ z, |ψ z|)^2 * ∫ x in (-1/2)..(1/2), f x ^ 2`.
-/
theorem intervalIntegral_sq_torusConv_le {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Periodic f 1) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), torusConv ψ f x ^ 2) ≤
      (∫ z : UnitAddCircle, |ψ z|) ^ 2 * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x ^ 2 := by
  let g : UnitAddCircle → ℝ := hf_per.lift
  have hg_cont : Continuous g := continuous_lift_of_continuous_per hf_cont hf_per
  have hconv_cont : Continuous (torusConv ψ f) := continuous_torusConv hψ hf_cont hf_per
  have hconv_per : Periodic (torusConv ψ f) 1 := periodic_torusConv ψ hf_per
  have hconv_sq_per : Periodic (fun x ↦ torusConv ψ f x ^ 2) 1 := fun x ↦ by
    change torusConv ψ f (x + 1) ^ 2 = torusConv ψ f x ^ 2
    rw [hconv_per x]
  have hf_sq_per : Periodic (fun x ↦ f x ^ 2) 1 := fun x ↦ by
    change f (x + 1) ^ 2 = f x ^ 2
    rw [hf_per x]
  rw [← integral_lift_eq_intervalIntegral hconv_sq_per,
    ← integral_lift_eq_intervalIntegral hf_sq_per]
  have hconv_lift_sq : hconv_sq_per.lift =
      fun x : UnitAddCircle ↦ MeasureTheory.scalarConv volume ψ g x ^ 2 := by
    ext x
    obtain ⟨rx, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hconv_sq_per.lift_coe, torusConv_eq_scalarConv_lift ψ hf_per rx]
  have hf_lift_sq : hf_sq_per.lift = fun x : UnitAddCircle ↦ g x ^ 2 := by
    ext x
    obtain ⟨rx, rfl⟩ := QuotientAddGroup.mk_surjective x
    dsimp only [g]
    rw [hf_sq_per.lift_coe, hf_per.lift_coe]
  rw [hconv_lift_sq, hf_lift_sq]
  set A : ℝ := ∫ z : UnitAddCircle, |ψ z|
  have hpt : ∀ x : UnitAddCircle,
      MeasureTheory.scalarConv volume ψ g x ^ 2 ≤
        A * ∫ y : UnitAddCircle, |ψ y| * g (x - y) ^ 2 := fun x ↦ by
    rw [MeasureTheory.scalarConv_apply]
    exact sq_integral_mul_le_integral_abs_mul hψ (hg_cont.comp (continuous_sub_left x))
  have hlhs_int : Integrable (fun x : UnitAddCircle ↦
      MeasureTheory.scalarConv volume ψ g x ^ 2) volume := by
    have hsc_cont : Continuous (MeasureTheory.scalarConv volume ψ g) := by
      have heq : MeasureTheory.scalarConv volume ψ g = hconv_per.lift := by
        ext x
        obtain ⟨rx, rfl⟩ := QuotientAddGroup.mk_surjective x
        rw [hconv_per.lift_coe, torusConv_eq_scalarConv_lift ψ hf_per rx]
      rw [heq]
      exact continuous_lift_of_continuous_per hconv_cont hconv_per
    exact (hsc_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  let F : UnitAddCircle × UnitAddCircle → ℝ := fun p ↦ |ψ p.2| * g (p.1 - p.2) ^ 2
  have hF_meas : AEStronglyMeasurable F (volume.prod (volume : Measure UnitAddCircle)) :=
    (hψ.abs.aestronglyMeasurable.comp_snd).mul
      (((hg_cont.comp continuous_sub).pow 2).aestronglyMeasurable)
  have hF_dom : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦ M ^ 2 * |ψ p.2|)
      (volume.prod (volume : Measure UnitAddCircle)) :=
    (hψ.abs.comp_snd (μ := (volume : Measure UnitAddCircle))).const_mul (M ^ 2)
  have hF_int : Integrable F (volume.prod (volume : Measure UnitAddCircle)) := by
    refine hF_dom.mono' hF_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    have hg_bd : |g (p.1 - p.2)| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM (p.1 - p.2) (mem_univ _)
    have hsq_bd : g (p.1 - p.2) ^ 2 ≤ M ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hg_bd 2
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    calc
      |ψ p.2| * g (p.1 - p.2) ^ 2 ≤ |ψ p.2| * M ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_bd (abs_nonneg _)
      _ = M ^ 2 * |ψ p.2| := mul_comm _ _
  have hrhs_int : Integrable (fun x : UnitAddCircle ↦
      A * ∫ y : UnitAddCircle, |ψ y| * g (x - y) ^ 2) volume :=
    (hF_int.integral_prod_left).const_mul A
  have hswap : (∫ x : UnitAddCircle, ∫ y : UnitAddCircle, F (x, y)) =
      ∫ y : UnitAddCircle, ∫ x : UnitAddCircle, F (x, y) :=
    integral_integral_swap hF_int
  have hinner : (∫ y : UnitAddCircle, ∫ x : UnitAddCircle, |ψ y| * g (x - y) ^ 2) =
      A * ∫ x : UnitAddCircle, g x ^ 2 := by
    have heq : (fun y : UnitAddCircle ↦ ∫ x : UnitAddCircle, |ψ y| * g (x - y) ^ 2) =
        fun y : UnitAddCircle ↦ |ψ y| * ∫ x : UnitAddCircle, g x ^ 2 := by
      ext y
      rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ g x ^ 2) y]
    rw [heq, integral_mul_const]
  calc
    ∫ x : UnitAddCircle, MeasureTheory.scalarConv volume ψ g x ^ 2
      ≤ ∫ x : UnitAddCircle, A * ∫ y : UnitAddCircle, |ψ y| * g (x - y) ^ 2 :=
        integral_mono hlhs_int hrhs_int hpt
    _ = A * ∫ x : UnitAddCircle, ∫ y : UnitAddCircle, F (x, y) := integral_const_mul A _
    _ = A * (A * ∫ x : UnitAddCircle, g x ^ 2) := by rw [hswap, hinner]
    _ = A ^ 2 * ∫ x : UnitAddCircle, g x ^ 2 := by ring

end PeriodicL2Young

section SmoothAlignmentUniqueness

private lemma hasDerivAt_spacetime_time_u {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    HasDerivAt (fun τ ↦ f (τ, x)) (fderiv ℝ f (t, x) (1, 0)) t :=
  (((hf.differentiable (by simp)) (t, x)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private lemma hasDerivAt_spacetime_space_u {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    HasDerivAt (fun y ↦ f (t, y)) (fderiv ℝ f (t, x) (0, 1)) x :=
  (((hf.differentiable (by simp)) (t, x)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))

private lemma hasDerivAt_sq_u {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f t * f') t := by
  simpa only [sq] using (h.fun_mul h).congr_deriv (by ring)

private lemma contDiff_spacetime_space_deriv_u {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f (q.1, y)) q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f (q.1, y)) q.2) =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)) (fderiv ℝ f q) := by
    ext q; exact (hasDerivAt_spacetime_space_u hf q.1 q.2).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp
    (hf.fderiv_right (m := ∞) (by simp))

private lemma hasDerivAt_intervalIntegral_spacetime_u {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F (τ, x))
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun τ ↦ F (τ, x)) t) t := by
  let D : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ F q (1, 0)
  have hD_cont : Continuous D :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous.comp
      ((hF.fderiv_right (m := ∞) (by simp)).continuous)
  have hD_eq : ∀ s x : ℝ, deriv (fun τ ↦ F (τ, x)) s = D (s, x) :=
    fun s x ↦ (hasDerivAt_spacetime_time_u hF s x).deriv
  have hK : IsCompact (Icc (t - 1) (t + 1) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hD_cont.continuousOn
  have huIoc : uIoc (-1 / 2 : ℝ) (1 / 2) ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
    rw [uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]; exact Ioc_subset_Icc_self
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (t - 1) (t + 1)) (F' := fun τ x ↦ deriv (fun s ↦ F (s, x)) τ)
    (bound := fun _ ↦ M) (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun τ ↦
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (by
      have heq : (fun x ↦ deriv (fun s ↦ F (s, x)) t) = fun x ↦ D (t, x) :=
        funext fun x ↦ hD_eq t x
      rw [heq]
      exact (hD_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x hx τ hτ ↦ by
      rw [hD_eq τ x]; exact hM (τ, x) ⟨Ioo_subset_Icc_self hτ, huIoc hx⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ τ _ ↦ by
      rw [hD_eq τ x]; exact hasDerivAt_spacetime_time_u hF τ x)).2

private lemma torusConv_sub {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (x : ℝ) :
    torusConv ψ (fun y ↦ f₁ y - f₂ y) x = torusConv ψ f₁ x - torusConv ψ f₂ x := by
  have hψ_i : IntervalIntegrable (fun y : ℝ ↦ ψ (y : UnitAddCircle)) volume (-1 / 2) (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hint := (UnitAddCircle.measurePreserving_mk (-1 / 2)).integrable_comp_of_integrable hψ
    rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hint
  have hi₁ : IntervalIntegrable (fun y : ℝ ↦ ψ (y : UnitAddCircle) * f₁ (x - y))
      volume (-1 / 2) (1 / 2) :=
    hψ_i.mul_continuousOn (hf₁.comp (continuous_const.sub continuous_id)).continuousOn
  have hi₂ : IntervalIntegrable (fun y : ℝ ↦ ψ (y : UnitAddCircle) * f₂ (x - y))
      volume (-1 / 2) (1 / 2) :=
    hψ_i.mul_continuousOn (hf₂.comp (continuous_const.sub continuous_id)).continuousOn
  simp only [torusConv_apply, mul_sub]
  exact intervalIntegral.integral_sub hi₁ hi₂

private lemma torusConv_add {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (x : ℝ) :
    torusConv ψ (fun y ↦ f₁ y + f₂ y) x = torusConv ψ f₁ x + torusConv ψ f₂ x := by
  have hψ_i : IntervalIntegrable (fun y : ℝ ↦ ψ (y : UnitAddCircle)) volume (-1 / 2) (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hint := (UnitAddCircle.measurePreserving_mk (-1 / 2)).integrable_comp_of_integrable hψ
    rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hint
  have hi₁ : IntervalIntegrable (fun y : ℝ ↦ ψ (y : UnitAddCircle) * f₁ (x - y))
      volume (-1 / 2) (1 / 2) :=
    hψ_i.mul_continuousOn (hf₁.comp (continuous_const.sub continuous_id)).continuousOn
  have hi₂ : IntervalIntegrable (fun y : ℝ ↦ ψ (y : UnitAddCircle) * f₂ (x - y))
      volume (-1 / 2) (1 / 2) :=
    hψ_i.mul_continuousOn (hf₂.comp (continuous_const.sub continuous_id)).continuousOn
  simp only [torusConv_apply, mul_add]
  exact intervalIntegral.integral_add hi₁ hi₂

private lemma bound_periodic_spacetime {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : ∀ t : ℝ, Periodic (fun x ↦ f (t, x)) 1) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |f (t, x)| ≤ B := by
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf_cont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := (hf_per t).exists_mem_Ico₀ one_pos x
  have hy_icc : y ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (by simpa [zero_add] using hy_mem)
  rw [hy_eq]
  exact le_trans (by simpa only [Real.norm_eq_abs] using hB (t, y) ⟨ht, hy_icc⟩) (le_max_left _ _)

private lemma integral_transport_diff_energy_id {w₁ w₂ u₁ u₂ : ℝ → ℝ}
    (hw₁ : ContDiff ℝ 1 w₁) (hw₂ : ContDiff ℝ 1 w₂)
    (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂)
    (hpw₁ : Periodic w₁ 1) (hpw₂ : Periodic w₂ 1) (hpu₁ : Periodic u₁ 1) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (2 * (w₁ x - w₂ x) * (-deriv (fun y ↦ w₁ y * u₁ y) x -
        (-deriv (fun y ↦ w₂ y * u₂ y) x)))) =
    ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (-(w₁ x - w₂ x) ^ 2 * deriv u₁ x -
        2 * (w₁ x - w₂ x) * (deriv w₂ x * (u₁ x - u₂ x) +
          w₂ x * (deriv u₁ x - deriv u₂ x))) := by
  have hdw₁ : Differentiable ℝ w₁ := hw₁.differentiable one_ne_zero
  have hdw₂ : Differentiable ℝ w₂ := hw₂.differentiable one_ne_zero
  have hdu₁ : Differentiable ℝ u₁ := hu₁.differentiable one_ne_zero
  have hdu₂ : Differentiable ℝ u₂ := hu₂.differentiable one_ne_zero
  have hflux_cd : ContDiff ℝ 1 (fun y ↦ (w₁ y - w₂ y) ^ 2 * u₁ y) :=
    ((hw₁.sub hw₂).pow 2).mul hu₁
  have hflux_int : IntervalIntegrable (fun y ↦ deriv (fun z ↦ (w₁ z - w₂ z) ^ 2 * u₁ z) y)
      volume (-1 / 2) (1 / 2) :=
    hflux_cd.continuous_deriv_one.intervalIntegrable _ _
  have hflux_neg_int : IntervalIntegrable
      (fun y ↦ -deriv (fun z ↦ (w₁ z - w₂ z) ^ 2 * u₁ z) y) volume (-1 / 2) (1 / 2) :=
    hflux_int.neg
  have hflux_zero :
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun y ↦ (w₁ y - w₂ y) ^ 2 * u₁ y) x) = 0 := by
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (hflux_cd.differentiable one_ne_zero) x) hflux_int
    have hper : ((w₁ (-1 / 2 + 1) - w₂ (-1 / 2 + 1)) ^ 2 * u₁ (-1 / 2 + 1)) =
        ((w₁ (-1 / 2) - w₂ (-1 / 2)) ^ 2 * u₁ (-1 / 2)) := by
      rw [hpw₁ _, hpw₂ _, hpu₁ _]
    rw [hftc, show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by norm_num, hper, sub_self]
  have hrhs_cont : Continuous (fun x : ℝ ↦ -(w₁ x - w₂ x) ^ 2 * deriv u₁ x -
      2 * (w₁ x - w₂ x) * (deriv w₂ x * (u₁ x - u₂ x) + w₂ x * (deriv u₁ x - deriv u₂ x))) :=
    ((((hw₁.continuous.sub hw₂.continuous).pow 2).neg.mul hu₁.continuous_deriv_one).sub
      (((continuous_const.mul (hw₁.continuous.sub hw₂.continuous)).mul
        ((hw₂.continuous_deriv_one.mul (hu₁.continuous.sub hu₂.continuous)).add
          (hw₂.continuous.mul (hu₁.continuous_deriv_one.sub hu₂.continuous_deriv_one))))))
  have hrhs_int : IntervalIntegrable (fun x : ℝ ↦ -(w₁ x - w₂ x) ^ 2 * deriv u₁ x -
      2 * (w₁ x - w₂ x) * (deriv w₂ x * (u₁ x - u₂ x) + w₂ x * (deriv u₁ x - deriv u₂ x)))
      volume (-1 / 2) (1 / 2) :=
    hrhs_cont.intervalIntegrable _ _
  have hid : (fun x : ℝ ↦ 2 * (w₁ x - w₂ x) * (-deriv (fun y ↦ w₁ y * u₁ y) x -
        (-deriv (fun y ↦ w₂ y * u₂ y) x))) =
      fun x : ℝ ↦ -(deriv (fun y ↦ (w₁ y - w₂ y) ^ 2 * u₁ y) x) +
        (-(w₁ x - w₂ x) ^ 2 * deriv u₁ x -
          2 * (w₁ x - w₂ x) * (deriv w₂ x * (u₁ x - u₂ x) +
            w₂ x * (deriv u₁ x - deriv u₂ x))) := by
    ext x
    have h1 : deriv (fun y ↦ w₁ y * u₁ y) x = deriv w₁ x * u₁ x + w₁ x * deriv u₁ x :=
      ((hdw₁ x).hasDerivAt.mul (hdu₁ x).hasDerivAt).deriv
    have h2 : deriv (fun y ↦ w₂ y * u₂ y) x = deriv w₂ x * u₂ x + w₂ x * deriv u₂ x :=
      ((hdw₂ x).hasDerivAt.mul (hdu₂ x).hasDerivAt).deriv
    have h3 : deriv (fun y ↦ (w₁ y - w₂ y) ^ 2 * u₁ y) x =
        2 * (w₁ x - w₂ x) * (deriv w₁ x - deriv w₂ x) * u₁ x +
          (w₁ x - w₂ x) ^ 2 * deriv u₁ x := by
      have hdiff : HasDerivAt (fun y ↦ w₁ y - w₂ y) (deriv w₁ x - deriv w₂ x) x :=
        (hdw₁ x).hasDerivAt.fun_sub (hdw₂ x).hasDerivAt
      have hsq := hasDerivAt_sq_u hdiff
      exact ((hsq.fun_mul (hdu₁ x).hasDerivAt).congr_deriv (by ring)).deriv
    rw [h1, h2, h3]
    ring
  have hneg0 : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      -deriv (fun y ↦ (w₁ y - w₂ y) ^ 2 * u₁ y) x) = 0 := by
    rw [intervalIntegral.integral_neg, hflux_zero, neg_zero]
  rw [hid, intervalIntegral.integral_add hflux_neg_int hrhs_int, hneg0, zero_add]

private lemma pointwise_energy_rhs_le {r g v c₀ c₁ c₂ ρ₂ G₂ u₂ du₁ dρ₂ dG₂ cρ₁ B : ℝ}
    (hρ₂ : |ρ₂| ≤ B) (hG₂ : |G₂| ≤ B) (hu₂ : |u₂| ≤ B)
    (hdu₁ : |du₁| ≤ B) (hdρ₂ : |dρ₂| ≤ B) (hdG₂ : |dG₂| ≤ B) (hcρ₁ : |cρ₁| ≤ B) :
    (-(r ^ 2 * du₁) - 2 * r * (dρ₂ * v + ρ₂ * (g - c₀))) +
      (-(g ^ 2 * du₁) - 2 * g * (dG₂ * v + G₂ * (g - c₀))) +
      2 * v * (-(v * du₁ + u₂ * (g - c₀)) + (c₁ + c₂) - (v * cρ₁ + u₂ * c₀)) ≤
    (7 * B + 2) * (r ^ 2 + g ^ 2 + v ^ 2) + 2 * B * c₀ ^ 2 + (c₁ ^ 2 + c₂ ^ 2) := by
  have hB_nn : 0 ≤ B := (abs_nonneg ρ₂).trans hρ₂
  have neg_sq_mul : ∀ a c : ℝ, |c| ≤ B → -(a ^ 2 * c) ≤ B * a ^ 2 := fun a c hc ↦ by
    have hl : -B ≤ c := (abs_le.mp hc).1
    nlinarith [sq_nonneg a]
  have two_mul_bd : ∀ a b c : ℝ, |c| ≤ B → 2 * a * c * b ≤ B * (a ^ 2 + b ^ 2) := fun a b c hc ↦ by
    have hl : -B ≤ c := (abs_le.mp hc).1
    have hr : c ≤ B := (abs_le.mp hc).2
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have e1 : -(r ^ 2 * du₁) ≤ B * r ^ 2 := neg_sq_mul r du₁ hdu₁
  have e2 : 2 * r * (-dρ₂) * v ≤ B * (r ^ 2 + v ^ 2) := two_mul_bd r v (-dρ₂) (by simpa)
  have e3 : 2 * r * (-ρ₂) * g ≤ B * (r ^ 2 + g ^ 2) := two_mul_bd r g (-ρ₂) (by simpa)
  have e4 : 2 * r * ρ₂ * c₀ ≤ B * (r ^ 2 + c₀ ^ 2) := two_mul_bd r c₀ ρ₂ hρ₂
  have e5 : -(g ^ 2 * du₁) ≤ B * g ^ 2 := neg_sq_mul g du₁ hdu₁
  have e6 : 2 * g * (-dG₂) * v ≤ B * (g ^ 2 + v ^ 2) := two_mul_bd g v (-dG₂) (by simpa)
  have e7 : -(2 * g ^ 2 * G₂) ≤ 2 * B * g ^ 2 := by
    have := neg_sq_mul g G₂ hG₂; linarith
  have e8 : 2 * g * G₂ * c₀ ≤ B * (g ^ 2 + c₀ ^ 2) := two_mul_bd g c₀ G₂ hG₂
  have e9 : -(2 * v ^ 2 * du₁) ≤ 2 * B * v ^ 2 := by
    have := neg_sq_mul v du₁ hdu₁; linarith
  have e10 : 2 * v * (-u₂) * g ≤ B * (v ^ 2 + g ^ 2) := two_mul_bd v g (-u₂) (by simpa)
  have e11 : 2 * v * c₁ ≤ v ^ 2 + c₁ ^ 2 := by nlinarith [sq_nonneg (v - c₁)]
  have e12 : 2 * v * c₂ ≤ v ^ 2 + c₂ ^ 2 := by nlinarith [sq_nonneg (v - c₂)]
  have e13 : -(2 * v ^ 2 * cρ₁) ≤ 2 * B * v ^ 2 := by
    have := neg_sq_mul v cρ₁ hcρ₁; linarith
  calc
    (-(r ^ 2 * du₁) - 2 * r * (dρ₂ * v + ρ₂ * (g - c₀))) +
        (-(g ^ 2 * du₁) - 2 * g * (dG₂ * v + G₂ * (g - c₀))) +
        2 * v * (-(v * du₁ + u₂ * (g - c₀)) + (c₁ + c₂) - (v * cρ₁ + u₂ * c₀))
      = -(r ^ 2 * du₁) + 2 * r * (-dρ₂) * v + 2 * r * (-ρ₂) * g + 2 * r * ρ₂ * c₀ +
          (-(g ^ 2 * du₁)) + 2 * g * (-dG₂) * v + (-(2 * g ^ 2 * G₂)) + 2 * g * G₂ * c₀ +
          (-(2 * v ^ 2 * du₁)) + 2 * v * (-u₂) * g + 2 * v * c₁ + 2 * v * c₂ +
          (-(2 * v ^ 2 * cρ₁)) := by ring
    _ ≤ B * r ^ 2 + B * (r ^ 2 + v ^ 2) + B * (r ^ 2 + g ^ 2) + B * (r ^ 2 + c₀ ^ 2) +
          B * g ^ 2 + B * (g ^ 2 + v ^ 2) + 2 * B * g ^ 2 + B * (g ^ 2 + c₀ ^ 2) +
          2 * B * v ^ 2 + B * (v ^ 2 + g ^ 2) + (v ^ 2 + c₁ ^ 2) + (v ^ 2 + c₂ ^ 2) +
          2 * B * v ^ 2 := by linarith
    _ = 4 * B * r ^ 2 + 7 * B * g ^ 2 + (7 * B + 2) * v ^ 2 + 2 * B * c₀ ^ 2 +
          (c₁ ^ 2 + c₂ ^ 2) := by ring
    _ ≤ (7 * B + 2) * (r ^ 2 + g ^ 2 + v ^ 2) + 2 * B * c₀ ^ 2 + (c₁ ^ 2 + c₂ ^ 2) := by
          nlinarith [hB_nn, sq_nonneg r, sq_nonneg g, sq_nonneg v]

private lemma l2_energy_deriv_le {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle))
    {ρ₀₁ u₀₁ ρ₀₂ u₀₂ : ℝ → ℝ} {T₁ T₂ : ℝ} {ρ₁ u₁ ρ₂ u₂ : ℝ × ℝ → ℝ}
    (h₁ : IsSmoothPeriodicAlignmentSolOn ψ ρ₀₁ u₀₁ T₁ ρ₁ u₁)
    (h₂ : IsSmoothPeriodicAlignmentSolOn ψ ρ₀₂ u₀₂ T₂ ρ₂ u₂)
    (heff₁ : IsSmoothPeriodicEffectiveSolOn ψ ρ₀₁ (torusEffectiveFlux ψ ρ₀₁ u₀₁) T₁ ρ₁ u₁
      (fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ₁ (q.1, y)) (fun y ↦ u₁ (q.1, y)) q.2))
    (heff₂ : IsSmoothPeriodicEffectiveSolOn ψ ρ₀₂ (torusEffectiveFlux ψ ρ₀₂ u₀₂) T₂ ρ₂ u₂
      (fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ₂ (q.1, y)) (fun y ↦ u₂ (q.1, y)) q.2))
    {B : ℝ}
    (hB₁ : ∀ t ∈ Icc (0 : ℝ) (min T₁ T₂), ∀ x : ℝ, |ρ₂ (t, x)| ≤ B)
    (hB₂ : ∀ t ∈ Icc (0 : ℝ) (min T₁ T₂), ∀ x : ℝ,
      |torusEffectiveFlux ψ (fun y ↦ ρ₂ (t, y)) (fun y ↦ u₂ (t, y)) x| ≤ B)
    (hB₃ : ∀ t ∈ Icc (0 : ℝ) (min T₁ T₂), ∀ x : ℝ, |u₁ (t, x)| ≤ B)
    (hB₄ : ∀ t ∈ Icc (0 : ℝ) (min T₁ T₂), ∀ x : ℝ, |u₂ (t, x)| ≤ B)
    (hB₅ : ∀ t ∈ Icc (0 : ℝ) (min T₁ T₂), ∀ x : ℝ, |deriv (fun y ↦ u₁ (t, y)) x| ≤ B)
    (hB₆ : ∀ t ∈ Icc (0 : ℝ) (min T₁ T₂), ∀ x : ℝ, |deriv (fun y ↦ ρ₂ (t, y)) x| ≤ B)
    (hB₇ : ∀ t ∈ Icc (0 : ℝ) (min T₁ T₂), ∀ x : ℝ,
      |deriv (fun y ↦ torusEffectiveFlux ψ (fun z ↦ ρ₂ (t, z)) (fun z ↦ u₂ (t, z)) y) x| ≤ B)
    (hB₈ : ∀ t ∈ Icc (0 : ℝ) (min T₁ T₂), ∀ x : ℝ,
      |torusConv ψ (fun y ↦ ρ₁ (t, y)) x| ≤ B)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (min T₁ T₂)) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun s ↦
      (ρ₁ (s, x) - ρ₂ (s, x)) ^ 2 +
        (torusEffectiveFlux ψ (fun y ↦ ρ₁ (s, y)) (fun y ↦ u₁ (s, y)) x -
          torusEffectiveFlux ψ (fun y ↦ ρ₂ (s, y)) (fun y ↦ u₂ (s, y)) x) ^ 2 +
        (u₁ (s, x) - u₂ (s, x)) ^ 2) τ) ≤
    (7 * B + 2 + 2 * B * (∫ z : UnitAddCircle, |ψ z|) ^ 2 +
      2 * (∫ z : UnitAddCircle, |ψ z|) ^ 2 * B ^ 2) *
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (ρ₁ (τ, x) - ρ₂ (τ, x)) ^ 2 +
          (torusEffectiveFlux ψ (fun y ↦ ρ₁ (τ, y)) (fun y ↦ u₁ (τ, y)) x -
            torusEffectiveFlux ψ (fun y ↦ ρ₂ (τ, y)) (fun y ↦ u₂ (τ, y)) x) ^ 2 +
          (u₁ (τ, x) - u₂ (τ, x)) ^ 2) := by
  rcases isSmoothPeriodicAlignmentSolOn_iff.mp h₁ with ⟨_, hρ₁, hu₁, hper₁, _, hpde₁⟩
  rcases isSmoothPeriodicAlignmentSolOn_iff.mp h₂ with ⟨_, hρ₂, hu₂, hper₂, _, hpde₂⟩
  rcases isSmoothPeriodicEffectiveSolOn_iff.mp heff₁ with ⟨_, _, _, hG₁_raw, hperG₁, _, hpdeG₁⟩
  rcases isSmoothPeriodicEffectiveSolOn_iff.mp heff₂ with ⟨_, _, _, hG₂_raw, hperG₂, _, hpdeG₂⟩
  let G₁ : ℝ × ℝ → ℝ :=
    fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ₁ (q.1, y)) (fun y ↦ u₁ (q.1, y)) q.2
  let G₂ : ℝ × ℝ → ℝ :=
    fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ₂ (q.1, y)) (fun y ↦ u₂ (q.1, y)) q.2
  have hG₁ : ContDiff ℝ ∞ G₁ := hG₁_raw
  have hG₂ : ContDiff ℝ ∞ G₂ := hG₂_raw
  have hτ₁ : τ ∈ Icc 0 T₁ := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hτ₂ : τ ∈ Icc 0 T₂ := ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
  let ρ₁τ : ℝ → ℝ := fun y ↦ ρ₁ (τ, y); let ρ₂τ : ℝ → ℝ := fun y ↦ ρ₂ (τ, y)
  let G₁τ : ℝ → ℝ := fun y ↦ G₁ (τ, y); let G₂τ : ℝ → ℝ := fun y ↦ G₂ (τ, y)
  let u₁τ : ℝ → ℝ := fun y ↦ u₁ (τ, y); let u₂τ : ℝ → ℝ := fun y ↦ u₂ (τ, y)
  let δρτ : ℝ → ℝ := fun y ↦ ρ₁τ y - ρ₂τ y
  let δGτ : ℝ → ℝ := fun y ↦ G₁τ y - G₂τ y
  let δuτ : ℝ → ℝ := fun y ↦ u₁τ y - u₂τ y
  have hρ₁τ_cd : ContDiff ℝ 1 ρ₁τ :=
    (hρ₁.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hρ₂τ_cd : ContDiff ℝ 1 ρ₂τ :=
    (hρ₂.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hG₁τ_cd : ContDiff ℝ 1 G₁τ :=
    (hG₁.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hG₂τ_cd : ContDiff ℝ 1 G₂τ :=
    (hG₂.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hu₁τ_cd : ContDiff ℝ 1 u₁τ :=
    (hu₁.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hu₂τ_cd : ContDiff ℝ 1 u₂τ :=
    (hu₂.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hper_δρ : Periodic δρτ 1 := fun y ↦ by simp [δρτ, ρ₁τ, ρ₂τ, (hper₁ τ).1 y, (hper₂ τ).1 y]
  have hper_δu : Periodic δuτ 1 := fun y ↦ by simp [δuτ, u₁τ, u₂τ, (hper₁ τ).2 y, (hper₂ τ).2 y]
  have hper_δρu₁ : Periodic (fun y ↦ δρτ y * u₁τ y) 1 := fun y ↦ by
    have hu₁_per : u₁τ (y + 1) = u₁τ y := (hper₁ τ).2 y
    dsimp only; rw [hper_δρ y, hu₁_per]
  have hper_ρ₂δu : Periodic (fun y ↦ ρ₂τ y * δuτ y) 1 := fun y ↦ by
    have hρ₂_per : ρ₂τ (y + 1) = ρ₂τ y := (hper₂ τ).1 y
    dsimp only; rw [hρ₂_per, hper_δu y]
  have hdu_x_eq : ∀ x : ℝ, deriv u₁τ x - deriv u₂τ x = δGτ x - torusConv ψ δρτ x := fun x ↦ by
    have hux₁ : deriv u₁τ x = G₁τ x - torusConv ψ ρ₁τ x := (hpdeG₁ τ hτ₁ x).2.2
    have hux₂ : deriv u₂τ x = G₂τ x - torusConv ψ ρ₂τ x := (hpdeG₂ τ hτ₂ x).2.2
    have hc := torusConv_sub hψ hρ₁τ_cd.continuous hρ₂τ_cd.continuous x
    change torusConv ψ δρτ x = torusConv ψ ρ₁τ x - torusConv ψ ρ₂τ x at hc
    dsimp only [δGτ]; linarith
  have hdt_δu_eq : ∀ x : ℝ, deriv (fun s ↦ u₁ (s, x) - u₂ (s, x)) τ =
      -(δuτ x * deriv u₁τ x + u₂τ x * (δGτ x - torusConv ψ δρτ x)) +
        (torusConv ψ (fun y ↦ δρτ y * u₁τ y) x + torusConv ψ (fun y ↦ ρ₂τ y * δuτ y) x) -
        (δuτ x * torusConv ψ ρ₁τ x + u₂τ x * torusConv ψ δρτ x) := fun x ↦ by
    have hu1 := (hasDerivAt_spacetime_time_u hu₁ τ x).differentiableAt
    have hu2 := (hasDerivAt_spacetime_time_u hu₂ τ x).differentiableAt
    have h1 := (hpde₁ τ hτ₁ x).2
    have h2 := (hpde₂ τ hτ₂ x).2
    rw [torusAlignForce_apply] at h1 h2
    have hm1 : torusConv ψ (fun y ↦ ρ₁τ y * u₁τ y) x - torusConv ψ (fun y ↦ ρ₂τ y * u₂τ y) x =
        torusConv ψ (fun y ↦ δρτ y * u₁τ y) x + torusConv ψ (fun y ↦ ρ₂τ y * δuτ y) x := by
      have hc1 : Continuous (fun y ↦ ρ₁τ y * u₁τ y) := (hρ₁τ_cd.mul hu₁τ_cd).continuous
      have hc2 : Continuous (fun y ↦ ρ₂τ y * u₂τ y) := (hρ₂τ_cd.mul hu₂τ_cd).continuous
      have hc3 : Continuous (fun y ↦ δρτ y * u₁τ y) :=
        ((hρ₁τ_cd.sub hρ₂τ_cd).mul hu₁τ_cd).continuous
      have hc4 : Continuous (fun y ↦ ρ₂τ y * δuτ y) :=
        (hρ₂τ_cd.mul (hu₁τ_cd.sub hu₂τ_cd)).continuous
      rw [← torusConv_sub hψ hc1 hc2 x, ← torusConv_add hψ hc3 hc4 x]
      congr 1; ext y; dsimp only [δρτ, δuτ]; ring
    have hc1 : torusConv ψ ρ₁τ x - torusConv ψ ρ₂τ x = torusConv ψ δρτ x :=
      (torusConv_sub hψ hρ₁τ_cd.continuous hρ₂τ_cd.continuous x).symm
    have hdt₁ : deriv (fun s ↦ u₁ (s, x)) τ = -u₁τ x * deriv u₁τ x +
        (torusConv ψ (fun y ↦ ρ₁τ y * u₁τ y) x - u₁τ x * torusConv ψ ρ₁τ x) := by linarith
    have hdt₂ : deriv (fun s ↦ u₂ (s, x)) τ = -u₂τ x * deriv u₂τ x +
        (torusConv ψ (fun y ↦ ρ₂τ y * u₂τ y) x - u₂τ x * torusConv ψ ρ₂τ x) := by linarith
    have hux := hdu_x_eq x
    have hsub_eq : deriv (fun s ↦ u₁ (s, x) - u₂ (s, x)) τ =
        deriv (fun s ↦ u₁ (s, x)) τ - deriv (fun s ↦ u₂ (s, x)) τ :=
      deriv_sub hu1 hu2
    rw [hsub_eq, hdt₁, hdt₂]
    dsimp only [δuτ]
    linear_combination hm1 - u₂τ x * hux - u₂τ x * hc1
  let T_ρ : ℝ → ℝ := fun x ↦ -(δρτ x ^ 2 * deriv u₁τ x) -
    2 * δρτ x * (deriv ρ₂τ x * δuτ x + ρ₂τ x * (δGτ x - torusConv ψ δρτ x))
  let T_G : ℝ → ℝ := fun x ↦ -(δGτ x ^ 2 * deriv u₁τ x) -
    2 * δGτ x * (deriv G₂τ x * δuτ x + G₂τ x * (δGτ x - torusConv ψ δρτ x))
  let T_u : ℝ → ℝ := fun x ↦ 2 * δuτ x * deriv (fun s ↦ u₁ (s, x) - u₂ (s, x)) τ
  have hd_split : (fun x : ℝ ↦ deriv (fun s ↦ (ρ₁ (s, x) - ρ₂ (s, x)) ^ 2 +
        (G₁ (s, x) - G₂ (s, x)) ^ 2 + (u₁ (s, x) - u₂ (s, x)) ^ 2) τ) = fun x : ℝ ↦
      2 * δρτ x * (-deriv (fun y ↦ ρ₁τ y * u₁τ y) x - (-deriv (fun y ↦ ρ₂τ y * u₂τ y) x)) +
      2 * δGτ x * (-deriv (fun y ↦ G₁τ y * u₁τ y) x - (-deriv (fun y ↦ G₂τ y * u₂τ y) x)) +
      T_u x := by
    ext x
    have hd1 := (hasDerivAt_spacetime_time_u hρ₁ τ x).differentiableAt.hasDerivAt
    have hd2 := (hasDerivAt_spacetime_time_u hρ₂ τ x).differentiableAt.hasDerivAt
    have hg1 := (hasDerivAt_spacetime_time_u hG₁ τ x).differentiableAt.hasDerivAt
    have hg2 := (hasDerivAt_spacetime_time_u hG₂ τ x).differentiableAt.hasDerivAt
    have hu1 := (hasDerivAt_spacetime_time_u hu₁ τ x).differentiableAt.hasDerivAt
    have hu2 := (hasDerivAt_spacetime_time_u hu₂ τ x).differentiableAt.hasDerivAt
    have hdt_ρ₁ : deriv (fun s ↦ ρ₁ (s, x)) τ = -deriv (fun y ↦ ρ₁τ y * u₁τ y) x := by
      linarith [(hpde₁ τ hτ₁ x).1]
    have hdt_ρ₂ : deriv (fun s ↦ ρ₂ (s, x)) τ = -deriv (fun y ↦ ρ₂τ y * u₂τ y) x := by
      linarith [(hpde₂ τ hτ₂ x).1]
    have hdt_G₁ : deriv (fun s ↦ G₁ (s, x)) τ = -deriv (fun y ↦ G₁τ y * u₁τ y) x := by
      have hfl := (hpdeG₁ τ hτ₁ x).2.1
      have heq : (fun y ↦ u₁τ y * G₁τ y) = fun y ↦ G₁τ y * u₁τ y := by ext y; ring
      change deriv (fun τ ↦ G₁ (τ, x)) τ + deriv (fun y ↦ u₁τ y * G₁τ y) x = 0 at hfl
      rw [heq] at hfl; linarith
    have hdt_G₂ : deriv (fun s ↦ G₂ (s, x)) τ = -deriv (fun y ↦ G₂τ y * u₂τ y) x := by
      have hfl := (hpdeG₂ τ hτ₂ x).2.1
      have heq : (fun y ↦ u₂τ y * G₂τ y) = fun y ↦ G₂τ y * u₂τ y := by ext y; ring
      change deriv (fun τ ↦ G₂ (τ, x)) τ + deriv (fun y ↦ u₂τ y * G₂τ y) x = 0 at hfl
      rw [heq] at hfl; linarith
    have hdt_δu : deriv (fun s ↦ u₁ (s, x) - u₂ (s, x)) τ =
        deriv (fun s ↦ u₁ (s, x)) τ - deriv (fun s ↦ u₂ (s, x)) τ :=
      deriv_sub hu1.differentiableAt hu2.differentiableAt
    have hsq_ρ : HasDerivAt (fun s ↦ (ρ₁ (s, x) - ρ₂ (s, x)) ^ 2)
        (2 * δρτ x * (-deriv (fun y ↦ ρ₁τ y * u₁τ y) x -
          (-deriv (fun y ↦ ρ₂τ y * u₂τ y) x))) τ := by
      simpa only [δρτ, ρ₁τ, ρ₂τ, hdt_ρ₁, hdt_ρ₂] using hasDerivAt_sq_u (hd1.fun_sub hd2)
    have hsq_G : HasDerivAt (fun s ↦ (G₁ (s, x) - G₂ (s, x)) ^ 2)
        (2 * δGτ x * (-deriv (fun y ↦ G₁τ y * u₁τ y) x -
          (-deriv (fun y ↦ G₂τ y * u₂τ y) x))) τ := by
      simpa only [δGτ, G₁τ, G₂τ, hdt_G₁, hdt_G₂] using hasDerivAt_sq_u (hg1.fun_sub hg2)
    have hsq_u : HasDerivAt (fun s ↦ (u₁ (s, x) - u₂ (s, x)) ^ 2) (T_u x) τ := by
      simpa only [T_u, δuτ, u₁τ, u₂τ, ← hdt_δu] using hasDerivAt_sq_u (hu1.fun_sub hu2)
    exact ((hsq_ρ.fun_add hsq_G).fun_add hsq_u).deriv
  have hint_ρ_eq : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      2 * δρτ x * (-deriv (fun y ↦ ρ₁τ y * u₁τ y) x - (-deriv (fun y ↦ ρ₂τ y * u₂τ y) x))) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), T_ρ x := by
    have hid := integral_transport_diff_energy_id hρ₁τ_cd hρ₂τ_cd hu₁τ_cd hu₂τ_cd
      (hper₁ τ).1 (hper₂ τ).1 (hper₁ τ).2
    refine hid.trans (intervalIntegral.integral_congr fun x _ ↦ ?_)
    dsimp only [T_ρ, δρτ, δuτ]; rw [← hdu_x_eq x]; ring
  have hint_G_eq : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      2 * δGτ x * (-deriv (fun y ↦ G₁τ y * u₁τ y) x - (-deriv (fun y ↦ G₂τ y * u₂τ y) x))) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), T_G x := by
    have hid := integral_transport_diff_energy_id hG₁τ_cd hG₂τ_cd hu₁τ_cd hu₂τ_cd
      (hperG₁ τ).2.2 (hperG₂ τ).2.2 (hper₁ τ).2
    refine hid.trans (intervalIntegral.integral_congr fun x _ ↦ ?_)
    dsimp only [T_G, δGτ, δuτ]; rw [← hdu_x_eq x]; ring
  have hδρ_c : Continuous δρτ := hρ₁τ_cd.continuous.sub hρ₂τ_cd.continuous
  have hδG_c : Continuous δGτ := hG₁τ_cd.continuous.sub hG₂τ_cd.continuous
  have hδu_c : Continuous δuτ := hu₁τ_cd.continuous.sub hu₂τ_cd.continuous
  have hconv_δρ_c : Continuous (torusConv ψ δρτ) := continuous_torusConv hψ hδρ_c hper_δρ
  have hconv_δρu₁_c : Continuous (torusConv ψ (fun y ↦ δρτ y * u₁τ y)) :=
    continuous_torusConv hψ (hδρ_c.mul hu₁τ_cd.continuous) hper_δρu₁
  have hconv_ρ₂δu_c : Continuous (torusConv ψ (fun y ↦ ρ₂τ y * δuτ y)) :=
    continuous_torusConv hψ (hρ₂τ_cd.continuous.mul hδu_c) hper_ρ₂δu
  have hTρ_cont : Continuous T_ρ :=
    (((hδρ_c.pow 2).mul hu₁τ_cd.continuous_deriv_one).neg).sub
      ((continuous_const.mul hδρ_c).mul
        ((hρ₂τ_cd.continuous_deriv_one.mul hδu_c).add
          (hρ₂τ_cd.continuous.mul (hδG_c.sub hconv_δρ_c))))
  have hTG_cont : Continuous T_G :=
    (((hδG_c.pow 2).mul hu₁τ_cd.continuous_deriv_one).neg).sub
      ((continuous_const.mul hδG_c).mul
        ((hG₂τ_cd.continuous_deriv_one.mul hδu_c).add
          (hG₂τ_cd.continuous.mul (hδG_c.sub hconv_δρ_c))))
  have hTu_cont : Continuous T_u := by
    have hdu_c : Continuous (fun x : ℝ ↦ deriv (fun s ↦ u₁ (s, x) - u₂ (s, x)) τ) := by
      have heq : (fun x : ℝ ↦ deriv (fun s ↦ u₁ (s, x) - u₂ (s, x)) τ) =
          fun x ↦ fderiv ℝ (fun q ↦ u₁ q - u₂ q) (τ, x) (1, 0) :=
        funext fun x ↦ (hasDerivAt_spacetime_time_u (hu₁.sub hu₂) τ x).deriv
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous.comp
        ((((hu₁.sub hu₂).fderiv_right (m := ∞) (by simp)).continuous).comp
          (continuous_const.prodMk continuous_id))
    exact (continuous_const.mul hδu_c).mul hdu_c
  have h_part1_int : IntervalIntegrable (fun x : ℝ ↦ 2 * δρτ x *
      (-deriv (fun y ↦ ρ₁τ y * u₁τ y) x - (-deriv (fun y ↦ ρ₂τ y * u₂τ y) x)))
      volume (-1 / 2) (1 / 2) :=
    ((continuous_const.mul hδρ_c).mul
      ((hρ₁τ_cd.mul hu₁τ_cd).continuous_deriv_one.neg.sub
        (hρ₂τ_cd.mul hu₂τ_cd).continuous_deriv_one.neg)).intervalIntegrable _ _
  have h_part2_int : IntervalIntegrable (fun x : ℝ ↦ 2 * δGτ x *
      (-deriv (fun y ↦ G₁τ y * u₁τ y) x - (-deriv (fun y ↦ G₂τ y * u₂τ y) x)))
      volume (-1 / 2) (1 / 2) :=
    ((continuous_const.mul hδG_c).mul
      ((hG₁τ_cd.mul hu₁τ_cd).continuous_deriv_one.neg.sub
        (hG₂τ_cd.mul hu₂τ_cd).continuous_deriv_one.neg)).intervalIntegrable _ _
  let Wτ : ℝ → ℝ := fun x ↦ δρτ x ^ 2 + δGτ x ^ 2 + δuτ x ^ 2
  let R_rhs : ℝ → ℝ := fun x ↦
    (7 * B + 2) * Wτ x + 2 * B * torusConv ψ δρτ x ^ 2 +
      (torusConv ψ (fun y ↦ δρτ y * u₁τ y) x ^ 2 + torusConv ψ (fun y ↦ ρ₂τ y * δuτ y) x ^ 2)
  have hWτ_c : Continuous Wτ :=
    ((hδρ_c.pow 2).add (hδG_c.pow 2)).add (hδu_c.pow 2)
  have hpt_le : ∀ x : ℝ, T_ρ x + T_G x + T_u x ≤ R_rhs x := fun x ↦ by
    dsimp only [T_ρ, T_G, T_u, R_rhs, Wτ]
    rw [hdt_δu_eq x]
    exact pointwise_energy_rhs_le (hB₁ τ hτ x) (hB₂ τ hτ x) (hB₄ τ hτ x)
      (hB₅ τ hτ x) (hB₆ τ hτ x) (hB₇ τ hτ x) (hB₈ τ hτ x)
  have hi_W : IntervalIntegrable (fun x : ℝ ↦ (7 * B + 2) * Wτ x) volume (-1 / 2) (1 / 2) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (7 * B + 2) * Wτ x).intervalIntegrable _ _
  have hi_c0 : IntervalIntegrable (fun x : ℝ ↦ 2 * B * torusConv ψ δρτ x ^ 2)
      volume (-1 / 2) (1 / 2) :=
    (by fun_prop : Continuous fun x : ℝ ↦ 2 * B * torusConv ψ δρτ x ^ 2).intervalIntegrable _ _
  have hi_c1 : IntervalIntegrable (fun x : ℝ ↦ torusConv ψ (fun y ↦ δρτ y * u₁τ y) x ^ 2)
      volume (-1 / 2) (1 / 2) :=
    (by fun_prop :
      Continuous fun x : ℝ ↦ torusConv ψ (fun y ↦ δρτ y * u₁τ y) x ^ 2).intervalIntegrable _ _
  have hi_c2 : IntervalIntegrable (fun x : ℝ ↦ torusConv ψ (fun y ↦ ρ₂τ y * δuτ y) x ^ 2)
      volume (-1 / 2) (1 / 2) :=
    (by fun_prop :
      Continuous fun x : ℝ ↦ torusConv ψ (fun y ↦ ρ₂τ y * δuτ y) x ^ 2).intervalIntegrable _ _
  have h_sum_int :
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun s ↦
        (ρ₁ (s, x) - ρ₂ (s, x)) ^ 2 +
          (G₁ (s, x) - G₂ (s, x)) ^ 2 + (u₁ (s, x) - u₂ (s, x)) ^ 2) τ) =
        (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), T_ρ x) +
          (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), T_G x) +
          (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), T_u x) := by
    rw [hd_split, intervalIntegral.integral_add (h_part1_int.add h_part2_int)
        (hTu_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add h_part1_int h_part2_int, hint_ρ_eq, hint_G_eq]
  have h_R_int :
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), T_ρ x) +
        (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), T_G x) +
        (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), T_u x) ≤
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), R_rhs x := by
    have hTρG_int : IntervalIntegrable (fun x : ℝ ↦ T_ρ x + T_G x) volume (-1 / 2) (1 / 2) :=
      (by fun_prop : Continuous fun x : ℝ ↦ T_ρ x + T_G x).intervalIntegrable _ _
    have hTtot_int :
        IntervalIntegrable (fun x : ℝ ↦ T_ρ x + T_G x + T_u x) volume (-1 / 2) (1 / 2) :=
      (by fun_prop : Continuous fun x : ℝ ↦ T_ρ x + T_G x + T_u x).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add (hTρ_cont.intervalIntegrable _ _)
        (hTG_cont.intervalIntegrable _ _),
      ← intervalIntegral.integral_add hTρG_int (hTu_cont.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on (by norm_num) hTtot_int
      ((hi_W.add hi_c0).add (hi_c1.add hi_c2)) fun x _ ↦ hpt_le x
  set Iψ : ℝ := ∫ z : UnitAddCircle, |ψ z|
  set Eτ : ℝ := ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Wτ x
  have hB_nn : 0 ≤ B := (abs_nonneg (ρ₂ (τ, 0))).trans (hB₁ τ hτ 0)
  have h_young₀ : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), torusConv ψ δρτ x ^ 2) ≤
      Iψ ^ 2 * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), δρτ x ^ 2 :=
    intervalIntegral_sq_torusConv_le hψ hδρ_c hper_δρ
  have h_young₁ : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        torusConv ψ (fun y ↦ δρτ y * u₁τ y) x ^ 2) ≤
      Iψ ^ 2 * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (δρτ x * u₁τ x) ^ 2 :=
    intervalIntegral_sq_torusConv_le hψ (hδρ_c.mul hu₁τ_cd.continuous) hper_δρu₁
  have h_young₂ : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        torusConv ψ (fun y ↦ ρ₂τ y * δuτ y) x ^ 2) ≤
      Iψ ^ 2 * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (ρ₂τ x * δuτ x) ^ 2 :=
    intervalIntegral_sq_torusConv_le hψ (hρ₂τ_cd.continuous.mul hδu_c) hper_ρ₂δu
  have hδρu_int : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (δρτ x * u₁τ x) ^ 2) ≤
      B ^ 2 * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), δρτ x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((hδρ_c.mul hu₁τ_cd.continuous).pow 2).intervalIntegrable _ _)
      (((hδρ_c.pow 2).const_mul (B ^ 2)).intervalIntegrable _ _) fun x _ ↦ ?_
    have hsq : u₁τ x ^ 2 ≤ B ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB₃ τ hτ x) 2
    rw [mul_pow, mul_comm (B ^ 2)]; exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hρδu_int : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (ρ₂τ x * δuτ x) ^ 2) ≤
      B ^ 2 * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), δuτ x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((hρ₂τ_cd.continuous.mul hδu_c).pow 2).intervalIntegrable _ _)
      (((hδu_c.pow 2).const_mul (B ^ 2)).intervalIntegrable _ _) fun x _ ↦ ?_
    have hsq : ρ₂τ x ^ 2 ≤ B ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB₁ τ hτ x) 2
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hδρ_le_E : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), δρτ x ^ 2) ≤ Eτ :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((hδρ_c.pow 2).intervalIntegrable _ _) (hWτ_c.intervalIntegrable _ _) fun x _ ↦ by
        dsimp only [Wτ]; linarith [sq_nonneg (δGτ x), sq_nonneg (δuτ x)]
  have hδu_le_E : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), δuτ x ^ 2) ≤ Eτ :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((hδu_c.pow 2).intervalIntegrable _ _) (hWτ_c.intervalIntegrable _ _) fun x _ ↦ by
        dsimp only [Wτ]; linarith [sq_nonneg (δρτ x), sq_nonneg (δGτ x)]
  have h_R_split : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), R_rhs x) ≤
      (7 * B + 2 + 2 * B * Iψ ^ 2 + 2 * Iψ ^ 2 * B ^ 2) * Eτ := by
    dsimp only [R_rhs]
    rw [intervalIntegral.integral_add (hi_W.add hi_c0) (hi_c1.add hi_c2),
      intervalIntegral.integral_add hi_W hi_c0, intervalIntegral.integral_add hi_c1 hi_c2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h0 : 2 * B * (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), torusConv ψ δρτ x ^ 2) ≤
        2 * B * (Iψ ^ 2 * Eτ) :=
      mul_le_mul_of_nonneg_left (h_young₀.trans (mul_le_mul_of_nonneg_left hδρ_le_E (sq_nonneg _)))
        (by positivity)
    have h1' : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        torusConv ψ (fun y ↦ δρτ y * u₁τ y) x ^ 2) ≤ Iψ ^ 2 * (B ^ 2 * Eτ) :=
      h_young₁.trans (mul_le_mul_of_nonneg_left (hδρu_int.trans
        (mul_le_mul_of_nonneg_left hδρ_le_E (sq_nonneg _))) (sq_nonneg _))
    have h2' : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        torusConv ψ (fun y ↦ ρ₂τ y * δuτ y) x ^ 2) ≤ Iψ ^ 2 * (B ^ 2 * Eτ) :=
      h_young₂.trans (mul_le_mul_of_nonneg_left (hρδu_int.trans
        (mul_le_mul_of_nonneg_left hδu_le_E (sq_nonneg _))) (sq_nonneg _))
    have hE_eq : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Wτ x) = Eτ := rfl
    rw [hE_eq]
    linarith
  exact h_sum_int.le.trans (h_R_int.trans h_R_split)

/-- Continuous-in-time Periodic $L^2$ Gronwall Stability: for any `ψ ∈ L¹(UnitAddCircle)` (no sign
or symmetry required) and any two smooth `1`-periodic Euler-alignment solutions `(ρ₁, u₁)` on
`[0, T₁]` and `(ρ₂, u₂)` on `[0, T₂]`, there exists `C ≥ 0` such that on `[0, min T₁ T₂]` the
squared `L²(UnitAddCircle)` distance in `(ρ, G, u)` grows at most like `exp (C * t)` times its
initial value. -/
theorem smoothPeriodicAlignmentSol_l2_stability {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle))
    {ρ₀₁ u₀₁ ρ₀₂ u₀₂ : ℝ → ℝ} {T₁ T₂ : ℝ} {ρ₁ u₁ ρ₂ u₂ : ℝ × ℝ → ℝ}
    (h₁ : IsSmoothPeriodicAlignmentSolOn ψ ρ₀₁ u₀₁ T₁ ρ₁ u₁)
    (h₂ : IsSmoothPeriodicAlignmentSolOn ψ ρ₀₂ u₀₂ T₂ ρ₂ u₂) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) (min T₁ T₂),
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((ρ₁ (t, x) - ρ₂ (t, x)) ^ 2 +
          (torusEffectiveFlux ψ (fun y ↦ ρ₁ (t, y)) (fun y ↦ u₁ (t, y)) x -
            torusEffectiveFlux ψ (fun y ↦ ρ₂ (t, y)) (fun y ↦ u₂ (t, y)) x) ^ 2 +
          (u₁ (t, x) - u₂ (t, x)) ^ 2)) ≤
        Real.exp (C * t) *
          ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ((ρ₀₁ x - ρ₀₂ x) ^ 2 +
              (torusEffectiveFlux ψ ρ₀₁ u₀₁ x - torusEffectiveFlux ψ ρ₀₂ u₀₂ x) ^ 2 +
              (u₀₁ x - u₀₂ x) ^ 2) := by
  have heff₁ := h₁.isSmoothPeriodicEffectiveSolOn hψ
  have heff₂ := h₂.isSmoothPeriodicEffectiveSolOn hψ
  rcases isSmoothPeriodicAlignmentSolOn_iff.mp h₁ with ⟨hT₁, hρ₁, hu₁, hper₁, hinit₁, _⟩
  rcases isSmoothPeriodicAlignmentSolOn_iff.mp h₂ with ⟨hT₂, hρ₂, hu₂, hper₂, hinit₂, _⟩
  rcases isSmoothPeriodicEffectiveSolOn_iff.mp heff₁ with ⟨_, _, _, hG₁_raw, _, _, _⟩
  rcases isSmoothPeriodicEffectiveSolOn_iff.mp heff₂ with ⟨_, _, _, hG₂_raw, hperG₂, _, _⟩
  let G₁ : ℝ × ℝ → ℝ :=
    fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ₁ (q.1, y)) (fun y ↦ u₁ (q.1, y)) q.2
  let G₂ : ℝ × ℝ → ℝ :=
    fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ₂ (q.1, y)) (fun y ↦ u₂ (q.1, y)) q.2
  have hG₁ : ContDiff ℝ ∞ G₁ := hG₁_raw
  have hG₂ : ContDiff ℝ ∞ G₂ := hG₂_raw
  have hT : 0 < min T₁ T₂ := lt_min hT₁ hT₂
  obtain ⟨B₁, _, hB₁⟩ := bound_periodic_spacetime hρ₂.continuous fun s ↦ (hper₂ s).1
  obtain ⟨B₂, _, hB₂⟩ := bound_periodic_spacetime hG₂.continuous fun s ↦ (hperG₂ s).2.2
  obtain ⟨B₃, _, hB₃⟩ := bound_periodic_spacetime hu₁.continuous fun s ↦ (hper₁ s).2
  obtain ⟨B₄, _, hB₄⟩ := bound_periodic_spacetime hu₂.continuous fun s ↦ (hper₂ s).2
  obtain ⟨B₅, _, hB₅⟩ := bound_periodic_spacetime (contDiff_spacetime_space_deriv_u hu₁).continuous
    fun s ↦ periodic_deriv_of_periodic (hper₁ s).2
  obtain ⟨B₆, _, hB₆⟩ := bound_periodic_spacetime (contDiff_spacetime_space_deriv_u hρ₂).continuous
    fun s ↦ periodic_deriv_of_periodic (hper₂ s).1
  obtain ⟨B₇, _, hB₇⟩ := bound_periodic_spacetime (contDiff_spacetime_space_deriv_u hG₂).continuous
    fun s ↦ periodic_deriv_of_periodic (hperG₂ s).2.2
  obtain ⟨B₈, _, hB₈⟩ := bound_periodic_spacetime
    (contDiff_torusConv_spacetime hψ hρ₁ fun s ↦ (hper₁ s).1).continuous
    fun s ↦ periodic_torusConv ψ (hper₁ s).1
  let B : ℝ := max (max (max B₁ B₂) (max B₃ B₄)) (max (max B₅ B₆) (max B₇ B₈))
  have hB_nn : 0 ≤ B := (abs_nonneg (ρ₂ (0, 0))).trans ((hB₁ 0 (left_mem_Icc.mpr hT.le) 0).trans
    (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))))
  let Iψ : ℝ := ∫ z : UnitAddCircle, |ψ z|
  let C : ℝ := 7 * B + 2 + 2 * B * Iψ ^ 2 + 2 * Iψ ^ 2 * B ^ 2
  have hC_nn : 0 ≤ C := by positivity
  let W : ℝ × ℝ → ℝ := fun q ↦ (ρ₁ q - ρ₂ q) ^ 2 + (G₁ q - G₂ q) ^ 2 + (u₁ q - u₂ q) ^ 2
  have hW_smooth : ContDiff ℝ ∞ W :=
    ((hρ₁.sub hρ₂).pow 2).add ((hG₁.sub hG₂).pow 2) |>.add ((hu₁.sub hu₂).pow 2)
  let E : ℝ → ℝ := fun τ ↦ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), W (τ, x)
  have hE_deriv : ∀ τ : ℝ, HasDerivAt E
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun s ↦ W (s, x)) τ) τ :=
    fun τ ↦ hasDerivAt_intervalIntegral_spacetime_u hW_smooth τ
  have hE_ineq : ∀ τ ∈ Icc (0 : ℝ) (min T₁ T₂),
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun s ↦ W (s, x)) τ) ≤ C * E τ :=
    fun τ hτ ↦ l2_energy_deriv_le hψ h₁ h₂ heff₁ heff₂
      (fun t ht x ↦ (hB₁ t ht x).trans (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))))
      (fun t ht x ↦ (hB₂ t ht x).trans (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
      (fun t ht x ↦ (hB₃ t ht x).trans (le_max_of_le_left (le_max_of_le_right (le_max_left _ _))))
      (fun t ht x ↦ (hB₄ t ht x).trans (le_max_of_le_left (le_max_of_le_right (le_max_right _ _))))
      (fun t ht x ↦ (hB₅ t ht x).trans (le_max_of_le_right (le_max_of_le_left (le_max_left _ _))))
      (fun t ht x ↦ (hB₆ t ht x).trans (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))))
      (fun t ht x ↦ (hB₇ t ht x).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
      (fun t ht x ↦ (hB₈ t ht x).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
      hτ
  refine ⟨C, hC_nn, fun t ht ↦ ?_⟩
  let Φ : ℝ → ℝ := fun τ ↦ Real.exp (-C * τ) * E τ
  have hΦ_le : Φ t ≤ Φ 0 := by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · exact le_rfl
    · have hΦ_deriv : ∀ τ ∈ Icc (0 : ℝ) t,
          HasDerivAt Φ (Real.exp (-C * τ) *
            ((∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun s ↦ W (s, x)) τ) - C * E τ)) τ :=
        fun τ _ ↦ by
          have hexp : HasDerivAt (fun s ↦ Real.exp (-C * s)) (Real.exp (-C * τ) * (-C)) τ := by
            simpa using ((hasDerivAt_id τ).const_mul (-C)).exp
          exact (hexp.mul (hE_deriv τ)).congr_deriv (by ring)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Φ _ ht_pos
        (fun τ hτ ↦ (hΦ_deriv τ hτ).continuousAt.continuousWithinAt)
        fun τ hτ ↦ hΦ_deriv τ (Ioo_subset_Icc_self hτ)
      have hc_icc : c ∈ Icc (0 : ℝ) (min T₁ T₂) := ⟨hc_mem.1.le, hc_mem.2.le.trans ht.2⟩
      have hderiv_nonpos : Real.exp (-C * c) *
          ((∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun s ↦ W (s, x)) c) - C * E c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hE_ineq c hc_icc))
      have hdiv_nonpos : (Φ t - Φ 0) / (t - 0) ≤ 0 := hc_eq ▸ hderiv_nonpos
      have hsub_nonpos : Φ t - Φ 0 ≤ 0 := by
        by_contra! hpos
        exact not_lt_of_ge hdiv_nonpos (div_pos hpos (sub_pos.mpr ht_pos))
      linarith
  have hE0 : E 0 = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ((ρ₀₁ x - ρ₀₂ x) ^ 2 +
        (torusEffectiveFlux ψ ρ₀₁ u₀₁ x - torusEffectiveFlux ψ ρ₀₂ u₀₂ x) ^ 2 +
        (u₀₁ x - u₀₂ x) ^ 2) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [W, G₁, G₂]
    have hρ₁_eq : (fun y ↦ ρ₁ (0, y)) = ρ₀₁ := funext fun y ↦ (hinit₁ y).1
    have hρ₂_eq : (fun y ↦ ρ₂ (0, y)) = ρ₀₂ := funext fun y ↦ (hinit₂ y).1
    have hu₁_eq : (fun y ↦ u₁ (0, y)) = u₀₁ := funext fun y ↦ (hinit₁ y).2
    have hu₂_eq : (fun y ↦ u₂ (0, y)) = u₀₂ := funext fun y ↦ (hinit₂ y).2
    rw [(hinit₁ x).1, (hinit₂ x).1, (hinit₁ x).2, (hinit₂ x).2,
      hρ₁_eq, hρ₂_eq, hu₁_eq, hu₂_eq]
  have hΦ0 : Φ 0 = E 0 := by simp [Φ]
  have hmul := mul_le_mul_of_nonneg_left (hΦ_le.trans_eq hΦ0) (Real.exp_pos (C * t)).le
  have hcancel : Real.exp (C * t) * Φ t = E t := by
    dsimp only [Φ]
    rw [← mul_assoc, ← Real.exp_add, show C * t + -C * t = 0 by ring, Real.exp_zero, one_mul]
  change E t ≤ Real.exp (C * t) * _
  rw [← hcancel, ← hE0]
  exact hmul

/-- Uniqueness of smooth `1`-periodic Euler-alignment solutions on `[0, min T₁ T₂]` for any kernel
`ψ ∈ L¹(UnitAddCircle)`. -/
theorem IsSmoothPeriodicAlignmentSolOn.eq_on_Icc {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle))
    {ρ₀ u₀ : ℝ → ℝ} {T₁ T₂ : ℝ} {ρ₁ u₁ ρ₂ u₂ : ℝ × ℝ → ℝ}
    (h₁ : IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T₁ ρ₁ u₁)
    (h₂ : IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T₂ ρ₂ u₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (min T₁ T₂)) (x : ℝ) :
    ρ₁ (t, x) = ρ₂ (t, x) ∧ u₁ (t, x) = u₂ (t, x) := by
  obtain ⟨C, _, hstab⟩ := smoothPeriodicAlignmentSol_l2_stability hψ h₁ h₂
  have hE_le := hstab t ht
  have hzero : (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ((ρ₀ y - ρ₀ y) ^ 2 +
        (torusEffectiveFlux ψ ρ₀ u₀ y - torusEffectiveFlux ψ ρ₀ u₀ y) ^ 2 +
        (u₀ y - u₀ y) ^ 2)) = 0 := by simp
  rw [hzero, mul_zero] at hE_le
  rcases isSmoothPeriodicAlignmentSolOn_iff.mp h₁ with ⟨_, hρ₁, hu₁, hper₁, _, _⟩
  rcases isSmoothPeriodicAlignmentSolOn_iff.mp h₂ with ⟨_, hρ₂, hu₂, hper₂, _, _⟩
  have hG₁ := (isSmoothPeriodicEffectiveSolOn_iff.mp (h₁.isSmoothPeriodicEffectiveSolOn hψ)).2.2.2.1
  have hG₂ := (isSmoothPeriodicEffectiveSolOn_iff.mp (h₂.isSmoothPeriodicEffectiveSolOn hψ)).2.2.2.1
  let F : ℝ → ℝ := fun y ↦ (ρ₁ (t, y) - ρ₂ (t, y)) ^ 2 +
    (torusEffectiveFlux ψ (fun z ↦ ρ₁ (t, z)) (fun z ↦ u₁ (t, z)) y -
      torusEffectiveFlux ψ (fun z ↦ ρ₂ (t, z)) (fun z ↦ u₂ (t, z)) y) ^ 2 +
    (u₁ (t, y) - u₂ (t, y)) ^ 2
  have hF_cont : Continuous F := by
    have hc1 : Continuous (fun y ↦ ρ₁ (t, y)) :=
      hρ₁.continuous.comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun y ↦ ρ₂ (t, y)) :=
      hρ₂.continuous.comp (continuous_const.prodMk continuous_id)
    have hcu1 : Continuous (fun y ↦ u₁ (t, y)) :=
      hu₁.continuous.comp (continuous_const.prodMk continuous_id)
    have hcu2 : Continuous (fun y ↦ u₂ (t, y)) :=
      hu₂.continuous.comp (continuous_const.prodMk continuous_id)
    have hcg1 : Continuous (fun y ↦
        torusEffectiveFlux ψ (fun z ↦ ρ₁ (t, z)) (fun z ↦ u₁ (t, z)) y) :=
      hG₁.continuous.comp (continuous_const.prodMk continuous_id)
    have hcg2 : Continuous (fun y ↦
        torusEffectiveFlux ψ (fun z ↦ ρ₂ (t, z)) (fun z ↦ u₂ (t, z)) y) :=
      hG₂.continuous.comp (continuous_const.prodMk continuous_id)
    exact (((hc1.sub hc2).pow 2).add ((hcg1.sub hcg2).pow 2)).add ((hcu1.sub hcu2).pow 2)
  have hF_nn : ∀ y : ℝ, 0 ≤ F y := fun y ↦ by dsimp only [F]; positivity
  have hF_zero_on : ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), F y = 0 := fun y hy ↦ by
    by_contra hne
    have hy_pos : 0 < F y := lt_of_le_of_ne (hF_nn y) (Ne.symm hne)
    have hpos := intervalIntegral.integral_pos (by norm_num : (-1 / 2 : ℝ) < 1 / 2)
      hF_cont.continuousOn (fun z _ ↦ hF_nn z) ⟨y, hy, hy_pos⟩
    linarith
  have hF_per : Periodic F 1 := fun y ↦ by
    dsimp only [F]
    rw [show ρ₁ (t, y + 1) = ρ₁ (t, y) from (hper₁ t).1 y,
      show ρ₂ (t, y + 1) = ρ₂ (t, y) from (hper₂ t).1 y,
      show u₁ (t, y + 1) = u₁ (t, y) from (hper₁ t).2 y,
      show u₂ (t, y + 1) = u₂ (t, y) from (hper₂ t).2 y,
      periodic_torusEffectiveFlux ψ (hper₁ t).1 (hper₁ t).2 y,
      periodic_torusEffectiveFlux ψ (hper₂ t).1 (hper₂ t).2 y]
  let z := toIcoMod zero_lt_one (-1 / 2) x
  have hz_mem : z ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    have hm := toIcoMod_mem_Ico zero_lt_one (-1 / 2) x
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hm
    exact Ico_subset_Icc_self hm
  have hz_eq : F z = F x := by
    rw [show z = x - toIcoDiv zero_lt_one (-1 / 2) x • (1 : ℝ) from
      (self_sub_toIcoDiv_zsmul zero_lt_one (-1 / 2) x).symm, hF_per.sub_zsmul_eq]
  have hFx0 : F x = 0 := hz_eq.symm.trans (hF_zero_on z hz_mem)
  dsimp only [F] at hFx0
  have hρ_sq : (ρ₁ (t, x) - ρ₂ (t, x)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (ρ₁ (t, x) - ρ₂ (t, x)),
      sq_nonneg (torusEffectiveFlux ψ (fun z ↦ ρ₁ (t, z)) (fun z ↦ u₁ (t, z)) x -
        torusEffectiveFlux ψ (fun z ↦ ρ₂ (t, z)) (fun z ↦ u₂ (t, z)) x),
      sq_nonneg (u₁ (t, x) - u₂ (t, x))]
  have hu_sq : (u₁ (t, x) - u₂ (t, x)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (ρ₁ (t, x) - ρ₂ (t, x)),
      sq_nonneg (torusEffectiveFlux ψ (fun z ↦ ρ₁ (t, z)) (fun z ↦ u₁ (t, z)) x -
        torusEffectiveFlux ψ (fun z ↦ ρ₂ (t, z)) (fun z ↦ u₂ (t, z)) x),
      sq_nonneg (u₁ (t, x) - u₂ (t, x))]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hρ_sq), sub_eq_zero.mp (sq_eq_zero_iff.mp hu_sq)⟩

/-- Uniqueness of global smooth `1`-periodic Euler-alignment solutions on `[0, +∞)` for any kernel
`ψ ∈ L¹(UnitAddCircle)`. -/
theorem IsGlobalSmoothPeriodicAlignmentSol.eq_on_Ici {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle))
    {ρ₀ u₀ : ℝ → ℝ} {ρ₁ u₁ ρ₂ u₂ : ℝ × ℝ → ℝ}
    (h₁ : IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ₁ u₁)
    (h₂ : IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ₂ u₂)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (x : ℝ) :
    ρ₁ (t, x) = ρ₂ (t, x) ∧ u₁ (t, x) = u₂ (t, x) := by
  have hT_pos : 0 < max t 1 := lt_max_of_lt_right zero_lt_one
  exact IsSmoothPeriodicAlignmentSolOn.eq_on_Icc hψ
    (h₁.restrict_Icc hT_pos) (h₂.restrict_Icc hT_pos) ⟨ht, by simp [le_max_left t 1]⟩ x

end SmoothAlignmentUniqueness

end PDE.EulerAlignment
