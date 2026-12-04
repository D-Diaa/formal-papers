/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FractionalEvolution.FractionalHeatSemigroup

import PaperLib.Analysis.FractionalEvolution.SemilinearBlowUp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Heat Cauchy Problem on `ℝ^m`: Duhamel Predicate and Fujita–Hayakawa–Sugitani Blow-Up

Defines nonnegative bounded continuous Duhamel mild solutions `IsFractionalHeatDuhamelSolution`
to `∂_t u + (-Δ)^α u = u^p` on `ℝ^m` (`0 < α ≤ 1`, `p > 1`), proves the restart and test-profile
integral inequalities via Jensen's inequality against the fractional heat kernel, establishes the
parabolic ball kernel lower bound, and proves subcritical, critical (Hayakawa–Sugitani `log T`),
and large-data supercritical finite-time blow-up directly for PDE solutions.

## Main declarations

* `FractionalEvolution.IsFractionalHeatDuhamelSolution`,
  `fractionalHeatDuhamel_restart`, `fractionalHeatDuhamel_test_profile_ineq`,
  `exists_pos_le_fractionalHeatSemigroup_closedBall`, `exists_pos_le_fractionalHeatSemigroup`.
* `FractionalEvolution.fujita_pde_subcritical_blowup`, `fujita_pde_critical_blowup`,
  `fujita_pde_supercritical_large_data_blowup`, `fujita_pde_large_data_blowup_smul`.
* `FractionalEvolution.witness_fractionalHeatDuhamel_zero`,
  `witness_not_fractionalHeatDuhamel_one`, `witness_fractionalHeatDuhamel_subcritical_blowup`,
  `witness_fractionalHeatDuhamel_critical_blowup`.
-/

public section

noncomputable section

namespace FractionalEvolution

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise RealInnerProductSpace Topology
  ZeroAtInfty

private lemma bcf_abs_le_norm {E : Type*} [TopologicalSpace E] (u : E →ᵇ ℝ) (y : E) :
    |u y| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm y

private lemma integral_kernel_conv_symm (m : ℕ) (k u : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ∫ y, k (x - y) * u y = ∫ z, k z * u (x - z) :=
  (integral_congr_ae (Eventually.of_forall fun y ↦
    congrArg (fun z ↦ k (x - y) * u z) (sub_sub_cancel x y).symm)).trans
    (MeasureTheory.integral_sub_left_eq_self (fun z ↦ k z * u (x - z)) volume x)

/-! ### Actual `ℝ^m` fractional heat Duhamel mild solutions -/

section DuhamelPredicate

/-- Nonnegative Duhamel mild solution on `[0, T]` of `∂_t u + (-Δ)^α u = u^p` on `ℝ^m`. -/
def IsFractionalHeatDuhamelSolution (m : ℕ) (α p : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    Prop :=
  0 ≤ T ∧ u 0 = u₀ ∧ ContinuousOn u (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u t x) ∧
    ∀ t ∈ Set.Ioc 0 T, ∀ x, u t x = fractionalHeatSemigroup m α t u₀ x +
      ∫ s in Set.Ioc 0 t, fractionalHeatSemigroup m α (t - s) (fun y ↦ (u s y) ^ p) x

theorem isFractionalHeatDuhamelSolution_def (m : ℕ) (α p : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    IsFractionalHeatDuhamelSolution m α p u₀ T u = (0 ≤ T ∧ u 0 = u₀ ∧
      ContinuousOn u (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u t x) ∧
      ∀ t ∈ Set.Ioc 0 T, ∀ x, u t x = fractionalHeatSemigroup m α t u₀ x +
        ∫ s in Set.Ioc 0 t, fractionalHeatSemigroup m α (t - s) (fun y ↦ (u s y) ^ p) x) := by
  rw [IsFractionalHeatDuhamelSolution]

@[simp, grind =]
theorem isFractionalHeatDuhamelSolution_iff (m : ℕ) (α p : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    IsFractionalHeatDuhamelSolution m α p u₀ T u ↔ 0 ≤ T ∧ u 0 = u₀ ∧
      ContinuousOn u (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u t x) ∧
      ∀ t ∈ Set.Ioc 0 T, ∀ x, u t x = fractionalHeatSemigroup m α t u₀ x +
        ∫ s in Set.Ioc 0 t, fractionalHeatSemigroup m α (t - s) (fun y ↦ (u s y) ^ p) x :=
  Iff.rfl

section
variable {m : ℕ} {α p : ℝ} {u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} {T T' : ℝ}
  {u : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ}

theorem IsFractionalHeatDuhamelSolution.nonneg_time
    (hu : IsFractionalHeatDuhamelSolution m α p u₀ T u) : 0 ≤ T := hu.1

theorem IsFractionalHeatDuhamelSolution.apply_zero
    (hu : IsFractionalHeatDuhamelSolution m α p u₀ T u) : u 0 = u₀ := hu.2.1

theorem IsFractionalHeatDuhamelSolution.continuousOn
    (hu : IsFractionalHeatDuhamelSolution m α p u₀ T u) : ContinuousOn u (Set.Icc 0 T) := hu.2.2.1

theorem IsFractionalHeatDuhamelSolution.nonneg
    (hu : IsFractionalHeatDuhamelSolution m α p u₀ T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (x : EuclideanSpace ℝ (Fin m)) : 0 ≤ u t x := hu.2.2.2.1 t ht x

theorem IsFractionalHeatDuhamelSolution.eq_duhamel
    (hu : IsFractionalHeatDuhamelSolution m α p u₀ T u) {t : ℝ} (ht : t ∈ Set.Ioc 0 T)
    (x : EuclideanSpace ℝ (Fin m)) : u t x = fractionalHeatSemigroup m α t u₀ x +
      ∫ s in Set.Ioc 0 t, fractionalHeatSemigroup m α (t - s) (fun y ↦ (u s y) ^ p) x :=
  hu.2.2.2.2 t ht x

theorem IsFractionalHeatDuhamelSolution.mono
    (hu : IsFractionalHeatDuhamelSolution m α p u₀ T u) (hT' : 0 ≤ T') (hTT' : T' ≤ T) :
    IsFractionalHeatDuhamelSolution m α p u₀ T' u :=
  ⟨hT', hu.apply_zero, hu.continuousOn.mono (Set.Icc_subset_Icc_right hTT'),
    fun _ ht ↦ hu.nonneg (Set.Icc_subset_Icc_right hTT' ht),
    fun _ ht ↦ hu.eq_duhamel (Set.Ioc_subset_Ioc_right hTT' ht)⟩

end

end DuhamelPredicate

/-! ### Fujita–Hayakawa–Sugitani PDE blow-up from `IsFractionalHeatDuhamelSolution` -/

section BlowUp

private lemma exists_pos_of_ne_zero {E : Type*} [TopologicalSpace E] {u₀ : E →ᵇ ℝ}
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_ne : u₀ ≠ 0) : ∃ x₀ : E, 0 < u₀ x₀ := by
  by_contra h; apply hu₀_ne; ext x
  exact le_antisymm (not_lt.mp fun hx ↦ h ⟨x, hx⟩) (hu₀_nn x)

private lemma fractionalHeatSemigroup_eq_rescaled (m : ℕ) {α t : ℝ} (hα₀ : 0 < α)
    (ht : 0 < t) (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatSemigroup m α t u x = ∫ w : EuclideanSpace ℝ (Fin m),
      fractionalHeatKernel m α 1 w * u (x - t ^ ((1 : ℝ) / (2 * α)) • w) := by
  set R : ℝ := t ^ ((1 : ℝ) / (2 * α))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos ht _
  have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun z ↦ fractionalHeatKernel m α 1 (t ^ (-(1 : ℝ) / (2 * α)) • z) * u (x - z))
    R (hR := hR_pos.le)
  have hRm : R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = t ^ ((m : ℝ) / (2 * α)) := by
    rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring
  have hcancel : t ^ (-(1 : ℝ) / (2 * α)) * R = 1 := by
    rw [← Real.rpow_add ht, show -(1 : ℝ) / (2 * α) + 1 / (2 * α) = 0 by ring, Real.rpow_zero]
  have h1 := congrArg (R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) * ·) hcomp
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hR_pos _).ne', one_mul, hRm] at h1
  rw [fractionalHeatSemigroup_apply, integral_kernel_conv_symm]
  simp_rw [fractionalHeatKernel_self_similar m hα₀ ht, mul_assoc]
  rw [integral_const_mul, ← h1, ← mul_assoc, ← Real.rpow_add ht,
    show -(m : ℝ) / (2 * α) + m / (2 * α) = 0 by ring, Real.rpow_zero, one_mul]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only; rw [smul_smul, hcancel, one_smul])

private lemma continuous_kernel_smul_conv (m : ℕ) {k : EuclideanSpace ℝ (Fin m) → ℝ}
    (hk_int : Integrable k) (hk_nn : ∀ w, 0 ≤ k w) (f₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦
      ∫ w : EuclideanSpace ℝ (Fin m), k w * f₀ (q.2 - q.1 • w)) :=
  continuous_of_dominated (bound := fun w ↦ k w * ‖f₀‖)
    (fun q ↦ hk_int.aestronglyMeasurable.mul (f₀.continuous.comp
      (continuous_const.sub (continuous_id.const_smul q.1))).aestronglyMeasurable)
    (fun _ ↦ Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nn w)]
      exact mul_le_mul_of_nonneg_left (bcf_abs_le_norm f₀ _) (hk_nn w))
    (hk_int.mul_const ‖f₀‖) (Eventually.of_forall fun _ ↦ continuous_const.mul
      (f₀.continuous.comp (continuous_snd.sub (continuous_fst.smul continuous_const))))

private lemma continuousOn_fractionalHeatSemigroup_comp (m : ℕ) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    {t : Y → ℝ} {f : Y → EuclideanSpace ℝ (Fin m) →ᵇ ℝ} {x : Y → EuclideanSpace ℝ (Fin m)}
    (ht : ContinuousOn t s) (ht_pos : ∀ y ∈ s, 0 < t y)
    (hf : ContinuousOn f s) (hx : ContinuousOn x s) :
    ContinuousOn (fun y ↦ fractionalHeatSemigroup m α (t y) (f y) (x y)) s := by
  intro y₀ hy₀
  have ht₀ : 0 < t y₀ := ht_pos y₀ hy₀
  have hF_cont := continuous_kernel_smul_conv m
    (integrable_fractionalHeatKernel m hα₀ hα₁ one_pos)
    (fractionalHeatKernel_nonneg m hα₀ hα₁ one_pos) (f y₀)
  have hpow : ContinuousWithinAt (fun y ↦ (t y) ^ ((1 : ℝ) / (2 * α))) s y₀ :=
    ((continuousAt_id.rpow_const (Or.inl ht₀.ne')).tendsto).comp (ht y₀ hy₀)
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(hF_cont.continuousAt.tendsto.comp (hpow.prodMk (hx y₀ hy₀))).eventually
      (Metric.ball_mem_nhds _ (half_pos hε)),
    (ht y₀ hy₀).eventually (isOpen_Ioi.mem_nhds ht₀),
    (hf y₀ hy₀).eventually (Metric.ball_mem_nhds _ (half_pos hε))] with y hFy hty_pos hfy
  have hdiff : fractionalHeatSemigroup m α (t y) (f y) (x y) -
      fractionalHeatSemigroup m α (t y) (f y₀) (x y) =
      fractionalHeatSemigroup m α (t y) ⇑(f y - f y₀) (x y) := by
    have hadd := fractionalHeatSemigroup_add_bcf_pt m hα₀ hα₁ hty_pos (f y - f y₀) (f y₀) (x y)
    rw [show (fun z ↦ (f y - f y₀) z + f y₀ z) = f y from funext fun _ ↦ sub_add_cancel _ _]
      at hadd
    exact (eq_sub_of_add_eq hadd.symm).symm
  have hbd1 : |fractionalHeatSemigroup m α (t y) (f y) (x y) -
      fractionalHeatSemigroup m α (t y) (f y₀) (x y)| < ε / 2 :=
    hdiff ▸ (abs_fractionalHeatSemigroup_le_sup m hα₀ hα₁ hty_pos (f y - f y₀) (x y)).trans_lt
      (by simpa [dist_eq_norm] using hfy)
  dsimp only [Function.comp_apply] at hFy
  rw [Real.dist_eq, ← fractionalHeatSemigroup_eq_rescaled m hα₀ hty_pos,
    ← fractionalHeatSemigroup_eq_rescaled m hα₀ ht₀] at hFy
  rw [Real.dist_eq]
  linarith [abs_sub_le
    (fractionalHeatSemigroup m α (t y) (f y) (x y))
    (fractionalHeatSemigroup m α (t y) (f y₀) (x y))
    (fractionalHeatSemigroup m α (t y₀) (f y₀) (x y₀))]

private lemma max_zero_rpow_sub_le {p R a b : ℝ} (hp : 1 < p) (haR : |a| ≤ R) (hbR : |b| ≤ R) :
    |(max a 0) ^ p - (max b 0) ^ p| ≤ p * R ^ (p - 1) * |a - b| := by
  have hR : 0 ≤ R := (abs_nonneg a).trans haR
  have h1 : |(max a 0) ^ p - (max b 0) ^ p| ≤ p * R ^ (p - 1) * |max a 0 - max b 0| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le (f := (· ^ p))
        (f' := fun y : ℝ ↦ p * y ^ (p - 1))
        (fun _ _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hp.le)).hasDerivWithinAt)
        (fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hy.1 _))]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.1 hy.2 (by linarith)) (by linarith))
        ⟨le_max_right _ _, max_le ((le_abs_self b).trans hbR) hR⟩
        ⟨le_max_right _ _, max_le ((le_abs_self a).trans haR) hR⟩
  have h2 : |max a 0 - max b 0| ≤ |a - b| := by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · simp [ha, hb]
    · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

private def bcfPosRpow {E : Type*} [TopologicalSpace E] {p : ℝ} (hp : 0 ≤ p)
    (f : E →ᵇ ℝ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (max (f x) 0) ^ p)
    ((f.continuous.max continuous_const).rpow_const fun _ ↦ Or.inr hp) (‖f‖ ^ p) fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      exact Real.rpow_le_rpow (le_max_right _ _)
        (max_le ((le_abs_self _).trans (bcf_abs_le_norm f x)) (norm_nonneg f)) hp

private lemma norm_bcfPosRpow_sub_le {E : Type*} [TopologicalSpace E] {p : ℝ} (hp : 1 < p)
    (f g : E →ᵇ ℝ) :
    ‖bcfPosRpow (le_trans zero_le_one hp.le) f - bcfPosRpow (le_trans zero_le_one hp.le) g‖ ≤
      p * (max ‖f‖ ‖g‖) ^ (p - 1) * ‖f - g‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
  rw [sub_apply, Real.norm_eq_abs]
  exact (max_zero_rpow_sub_le hp ((bcf_abs_le_norm f x).trans (le_max_left _ _))
    ((bcf_abs_le_norm g x).trans (le_max_right _ _))).trans
    (mul_le_mul_of_nonneg_left (bcf_abs_le_norm (f - g) x) (by positivity))

private lemma continuous_bcfPosRpow {E : Type*} [TopologicalSpace E] {p : ℝ} (hp : 1 < p) :
    Continuous (bcfPosRpow (E := E) (le_trans zero_le_one hp.le)) := by
  rw [Metric.continuous_iff]; intro f₀ ε hε
  let M : ℝ := p * (‖f₀‖ + 1) ^ (p - 1) + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun {f} hf ↦ ?_⟩
  rw [dist_eq_norm] at hf ⊢
  have hfn : max ‖f‖ ‖f₀‖ ≤ ‖f₀‖ + 1 :=
    max_le (by linarith [norm_sub_norm_le f f₀, lt_of_lt_of_le hf (min_le_left _ _)]) (by linarith)
  have hle : p * (max ‖f‖ ‖f₀‖) ^ (p - 1) ≤ M := by
    have hpow := Real.rpow_le_rpow (z := p - 1) (le_max_of_le_right (norm_nonneg f₀)) hfn
      (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ p)]
  calc ‖bcfPosRpow (le_trans zero_le_one hp.le) f - bcfPosRpow (le_trans zero_le_one hp.le) f₀‖
      ≤ p * (max ‖f‖ ‖f₀‖) ^ (p - 1) * ‖f - f₀‖ := norm_bcfPosRpow_sub_le hp f f₀
    _ ≤ M * ‖f - f₀‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hf (min_le_right _ _)) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma continuousOn_duhamel_apply (m : ℕ) {α a b : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦
      fractionalHeatSemigroup m α (b - q.1) (f q.1) q.2) (Set.Ioo a b ×ˢ Set.univ) :=
  continuousOn_fractionalHeatSemigroup_comp m hα₀ hα₁
    (continuous_const.sub continuous_fst).continuousOn (fun _ hq ↦ sub_pos.mpr hq.1.2)
    (hf.comp' continuous_fst.continuousOn fun _ hq ↦ Ioo_subset_Icc_self hq.1)
    continuous_snd.continuousOn

private lemma integrableOn_duhamel_Ioo (m : ℕ) {α a b : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (x : EuclideanSpace ℝ (Fin m)) :
    IntegrableOn (fun s ↦ fractionalHeatSemigroup m α (b - s) (f s) x) (Set.Ioo a b) volume := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hcont : ContinuousOn (fun s ↦ fractionalHeatSemigroup m α (b - s) (f s) x) (Set.Ioo a b) :=
    continuousOn_fractionalHeatSemigroup_comp m hα₀ hα₁
      (continuous_const.sub continuous_id).continuousOn (fun _ hs ↦ sub_pos.mpr hs.2)
      (hf.mono Ioo_subset_Icc_self) continuousOn_const
  refine (integrableOn_const (C := max B 0) measure_Ioo_lt_top.ne).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact (abs_fractionalHeatSemigroup_le_sup m hα₀ hα₁ (sub_pos.mpr hs.2) (f s) x).trans
    ((hB s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _))

private lemma integral_kernel_mul_setIntegral_Ioo (m : ℕ) {α t' a b : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (ht' : 0 < t') (hab : a ≤ b)
    {f : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (x : EuclideanSpace ℝ (Fin m)) :
    ∫ y : EuclideanSpace ℝ (Fin m), fractionalHeatKernel m α t' (x - y) *
        ∫ s in Set.Ioc a b, fractionalHeatSemigroup m α (b - s) (f s) y =
      ∫ s in Set.Ioo a b, fractionalHeatSemigroup m α (t' + (b - s)) (f s) x := by
  rcases hab.eq_or_lt with rfl | _
  · simp
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hmeas : AEStronglyMeasurable (Function.uncurry fun s y ↦
        fractionalHeatKernel m α t' (x - y) * fractionalHeatSemigroup m α (b - s) (f s) y)
        ((volume.restrict (Set.Ioo a b)).prod volume) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact ((((continuous_fractionalHeatKernel m hα₀ ht').comp
        (continuous_const.sub continuous_snd)).continuousOn).mul
        (continuousOn_duhamel_apply m hα₀ hα₁ hf)).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    have hprod : Integrable (Function.uncurry fun s y ↦
        fractionalHeatKernel m α t' (x - y) * fractionalHeatSemigroup m α (b - s) (f s) y)
        ((volume.restrict (Set.Ioo a b)).prod volume) := by
      refine ((integrableOn_const (C := max B 0) measure_Ioo_lt_top.ne).mul_prod
        ((integrable_fractionalHeatKernel m hα₀ hα₁ ht').comp_sub_left x)).mono' hmeas ?_
      rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with ⟨s, y⟩ hsy
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (fractionalHeatKernel_nonneg m hα₀ hα₁ ht' _), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((abs_fractionalHeatSemigroup_le_sup m hα₀ hα₁ (sub_pos.mpr hsy.1.2) (f s) y).trans
          ((hB s (Ioo_subset_Icc_self hsy.1)).trans (le_max_left _ _)))
        (fractionalHeatKernel_nonneg m hα₀ hα₁ ht' _)
    rw [show (fun y ↦ fractionalHeatKernel m α t' (x - y) *
          ∫ s in Set.Ioc a b, fractionalHeatSemigroup m α (b - s) (f s) y) =
        fun y ↦ ∫ s in Set.Ioo a b,
          fractionalHeatKernel m α t' (x - y) * fractionalHeatSemigroup m α (b - s) (f s) y from
        funext fun y ↦ by rw [← integral_const_mul, integral_Ioc_eq_integral_Ioo],
      ← integral_integral_swap hprod]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      fractionalHeatSemigroup_add_bcf m hα₀ hα₁ ht' (sub_pos.mpr hs.2) (f s) x

private lemma integrable_kernel_mul_duhamel_Ioc (m : ℕ) {α p T t₀ t' : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) (ht' : 0 < t')
    {u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ}
    (hu : IsFractionalHeatDuhamelSolution m α p u₀ T u) (x₀ : EuclideanSpace ℝ (Fin m))
    {F : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ}
    (hF : ∀ s ∈ Set.Icc 0 t₀, (F s : EuclideanSpace ℝ (Fin m) → ℝ) = fun y ↦ (u s y) ^ p) :
    Integrable (fun y ↦ fractionalHeatKernel m α t' (x₀ - y) *
      ∫ s in Set.Ioc 0 t₀, fractionalHeatSemigroup m α (t₀ - s) (F s) y) := by
  have hI_lin := integrable_fractionalHeatKernel_mul_of_bdd m hα₀ hα₁ ht'
    (fractionalHeatSemigroup_continuous m hα₀ hα₁ ht₀ u₀).aestronglyMeasurable
    (fun y ↦ abs_fractionalHeatSemigroup_le_sup m hα₀ hα₁ ht₀ u₀ y) x₀
  refine ((integrable_kernel_mul_bcf m hα₀ hα₁ ht' (u t₀) x₀).sub hI_lin).congr
    (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [← mul_sub, hu.eq_duhamel ⟨ht₀, ht₀T⟩ y, add_sub_cancel_left]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    rw [hF s ⟨hs.1.le, hs.2⟩])

private lemma fractionalHeatSemigroup_le_duhamel_sol {m : ℕ} {α p T : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) {u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ} (hu : IsFractionalHeatDuhamelSolution m α p u₀ T u)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 T) (z : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatSemigroup m α s u₀ z ≤ u s z := by
  rw [hu.eq_duhamel hs z, integral_Ioc_eq_integral_Ioo]
  have hint_nn : 0 ≤ ∫ σ in Set.Ioo 0 s,
      fractionalHeatSemigroup m α (s - σ) (fun w ↦ (u σ w) ^ p) z :=
    setIntegral_nonneg measurableSet_Ioo fun σ hσ ↦
      fractionalHeatSemigroup_nonneg m hα₀ hα₁ (by linarith [hσ.2])
        (fun w ↦ Real.rpow_nonneg (hu.nonneg ⟨hσ.1.le, hσ.2.le.trans hs.2⟩ w) p) z
  linarith

/-- Restart identity for `IsFractionalHeatDuhamelSolution`: for `0 ≤ t₀`, `0 < τ`, and
`t₀ + τ ≤ T`, `u (t₀ + τ)` satisfies the Duhamel formula starting from `u t₀`. -/
theorem fractionalHeatDuhamel_restart {m : ℕ} {α p T t₀ τ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hp : 1 < p) (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (htT : t₀ + τ ≤ T)
    {u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ}
    (hu : IsFractionalHeatDuhamelSolution m α p u₀ T u) (x : EuclideanSpace ℝ (Fin m)) :
    u (t₀ + τ) x = fractionalHeatSemigroup m α τ (u t₀) x +
      ∫ s in Set.Ioc 0 τ,
        fractionalHeatSemigroup m α (τ - s) (fun y ↦ (u (t₀ + s) y) ^ p) x := by
  rcases ht₀.eq_or_lt with rfl | ht₀_pos
  · simp_rw [zero_add, hu.apply_zero]; exact hu.eq_duhamel ⟨hτ, by linarith⟩ x
  · let F : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ :=
      fun s ↦ bcfPosRpow (le_trans zero_le_one hp.le) (u s)
    have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
      (continuous_bcfPosRpow hp).comp_continuousOn hu.continuousOn
    have hF_eq : ∀ s ∈ Set.Icc 0 T, (F s : EuclideanSpace ℝ (Fin m) → ℝ) = fun y ↦ (u s y) ^ p :=
      fun s hs ↦ funext fun y ↦ by dsimp [F, bcfPosRpow]; rw [max_eq_left (hu.nonneg hs y)]
    have hTt := (integrableOn_duhamel_Ioo m hα₀ hα₁
      (hF_cont.mono (Set.Icc_subset_Icc_right htT)) x).congr_set_ae Ioo_ae_eq_Ioc.symm
    have hsplit : ∫ s in Set.Ioc 0 (t₀ + τ),
        fractionalHeatSemigroup m α (t₀ + τ - s) (fun y ↦ (u s y) ^ p) x =
        (∫ s in Set.Ioc 0 t₀, fractionalHeatSemigroup m α (t₀ + τ - s) (F s) x) +
        (∫ s in Set.Ioc t₀ (t₀ + τ), fractionalHeatSemigroup m α (t₀ + τ - s) (F s) x) := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            rw [← hF_eq s ⟨hs.1.le, hs.2.trans htT⟩],
        ← Set.Ioc_union_Ioc_eq_Ioc ht₀_pos.le (by linarith : t₀ ≤ t₀ + τ)]
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hTt.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
        (hTt.mono_set (Set.Ioc_subset_Ioc_left ht₀_pos.le))
    have hshift : ∫ s in Set.Ioc t₀ (t₀ + τ), fractionalHeatSemigroup m α (t₀ + τ - s) (F s) x =
        ∫ s in Set.Ioc 0 τ,
          fractionalHeatSemigroup m α (τ - s) (fun y ↦ (u (t₀ + s) y) ^ p) x := by
      have hc := intervalIntegral.integral_comp_add_left
        (fun s ↦ fractionalHeatSemigroup m α (t₀ + τ - s) (F s) x) t₀ (a := 0) (b := τ)
      rw [add_zero] at hc
      rw [← intervalIntegral.integral_of_le (by linarith : t₀ ≤ t₀ + τ), ← hc,
        intervalIntegral.integral_of_le hτ.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [show t₀ + τ - (t₀ + s) = τ - s by ring,
          hF_eq (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    have hswap : ∫ s in Set.Ioc 0 t₀, fractionalHeatSemigroup m α (t₀ + τ - s) (F s) x =
        ∫ y, fractionalHeatKernel m α τ (x - y) *
          ∫ s in Set.Ioc 0 t₀, fractionalHeatSemigroup m α (t₀ - s) (F s) y := by
      rw [integral_kernel_mul_setIntegral_Ioo m hα₀ hα₁ hτ ht₀_pos.le
        (hF_cont.mono (Set.Icc_subset_Icc_right (by linarith))) x, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [show τ + (t₀ - s) = t₀ + τ - s by ring]
    have hlin : fractionalHeatSemigroup m α (t₀ + τ) u₀ x =
        ∫ y, fractionalHeatKernel m α τ (x - y) * fractionalHeatSemigroup m α t₀ u₀ y := by
      rw [show t₀ + τ = τ + t₀ by ring,
        ← fractionalHeatSemigroup_add_bcf m hα₀ hα₁ hτ ht₀_pos u₀ x, fractionalHeatSemigroup_apply]
    have hI_lin := integrable_fractionalHeatKernel_mul_of_bdd m hα₀ hα₁ hτ
      (fractionalHeatSemigroup_continuous m hα₀ hα₁ ht₀_pos u₀).aestronglyMeasurable
      (fun y ↦ abs_fractionalHeatSemigroup_le_sup m hα₀ hα₁ ht₀_pos u₀ y) x
    have hI_nl := integrable_kernel_mul_duhamel_Ioc m hα₀ hα₁ ht₀_pos (by linarith) hτ hu x
      fun s hs ↦ hF_eq s ⟨hs.1, hs.2.trans (by linarith)⟩
    rw [hu.eq_duhamel ⟨by linarith, htT⟩ x, hsplit, hshift, ← add_assoc, hlin, hswap,
      ← integral_add hI_lin hI_nl, fractionalHeatSemigroup_apply]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
    rw [← mul_add, hu.eq_duhamel ⟨ht₀_pos, by linarith⟩ y]
    congr 2; exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [hF_eq s ⟨hs.1.le, hs.2.trans (by linarith)⟩]

/-- Test-profile integral inequality for `IsFractionalHeatDuhamelSolution`:
for `0 ≤ t₀`, `0 < τ₀`, `t₀ + τ₀ ≤ T`, `φ(τ) := (K_α(2τ₀ - τ) ⋆ u(t₀ + τ))(x₀)` is continuous,
nonnegative, and satisfies `K_α(2τ₀) ⋆ u(t₀)(x₀) + ∫ σ in 0..τ, φ(σ)^p ≤ φ(τ)` on `[0, τ₀]`. -/
theorem fractionalHeatDuhamel_test_profile_ineq {m : ℕ} {α p T t₀ τ₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : 1 < p) (ht₀ : 0 ≤ t₀) (hτ₀ : 0 < τ₀)
    (htT : t₀ + τ₀ ≤ T) {u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ}
    (hu : IsFractionalHeatDuhamelSolution m α p u₀ T u) (x₀ : EuclideanSpace ℝ (Fin m)) :
    let φ : ℝ → ℝ := fun τ ↦ fractionalHeatSemigroup m α (2 * τ₀ - τ) (u (t₀ + τ)) x₀
    ContinuousOn φ (Set.Icc 0 τ₀) ∧ (∀ τ ∈ Set.Icc 0 τ₀, 0 ≤ φ τ) ∧ ∀ τ ∈ Set.Icc 0 τ₀,
      fractionalHeatSemigroup m α (2 * τ₀) (u t₀) x₀ + ∫ σ in (0 : ℝ)..τ, (φ σ) ^ p ≤ φ τ := by
  intro φ
  have hp0 : 0 ≤ p := le_trans zero_le_one hp.le
  have hsub_mem : ∀ τ ∈ Set.Icc 0 τ₀, t₀ + τ ∈ Set.Icc 0 T := fun _ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hcont : ContinuousOn φ (Set.Icc 0 τ₀) :=
    continuousOn_fractionalHeatSemigroup_comp m hα₀ hα₁
      (continuous_const.sub continuous_id).continuousOn (fun _ hτ ↦ by linarith [hτ.2])
      (hu.continuousOn.comp (continuous_const.add continuous_id).continuousOn hsub_mem)
      continuousOn_const
  have hnn : ∀ τ ∈ Set.Icc 0 τ₀, 0 ≤ φ τ := fun τ hτ ↦
    fractionalHeatSemigroup_nonneg m hα₀ hα₁ (by linarith [hτ.2])
      (hu.nonneg (hsub_mem τ hτ)) x₀
  refine ⟨hcont, hnn, fun τ hτ ↦ ?_⟩
  rcases hτ.1.eq_or_lt with rfl | hτ_pos
  · simp [φ]
  · have h2τ : 0 < 2 * τ₀ - τ := by linarith [hτ.2]
    let F : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ := fun σ ↦ bcfPosRpow hp0 (u (t₀ + σ))
    have hF_cont : ContinuousOn F (Set.Icc 0 τ) :=
      (continuous_bcfPosRpow hp).comp_continuousOn
        (hu.continuousOn.comp (continuous_const.add continuous_id).continuousOn
          fun σ hσ ↦ hsub_mem σ ⟨hσ.1, hσ.2.trans hτ.2⟩)
    have hF_eq : ∀ σ ∈ Set.Icc 0 τ, (F σ : EuclideanSpace ℝ (Fin m) → ℝ) =
        fun y ↦ (u (t₀ + σ) y) ^ p := fun σ hσ ↦ funext fun y ↦ by
      dsimp [F, bcfPosRpow]; rw [max_eq_left (hu.nonneg (hsub_mem σ ⟨hσ.1, hσ.2.trans hτ.2⟩) y)]
    have hres_eq : (fun y ↦ fractionalHeatKernel m α (2 * τ₀ - τ) (x₀ - y) * u (t₀ + τ) y) =
        fun y ↦ fractionalHeatKernel m α (2 * τ₀ - τ) (x₀ - y) *
            fractionalHeatSemigroup m α τ (u t₀) y +
          fractionalHeatKernel m α (2 * τ₀ - τ) (x₀ - y) *
            ∫ σ in Set.Ioc 0 τ, fractionalHeatSemigroup m α (τ - σ) (F σ) y := by
      ext y; rw [fractionalHeatDuhamel_restart hα₀ hα₁ hp ht₀ hτ_pos (by linarith [hτ.2]) hu y,
        mul_add]
      congr 2; exact setIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ by
        rw [hF_eq σ ⟨hσ.1.le, hσ.2⟩]
    have hI_lin := integrable_fractionalHeatKernel_mul_of_bdd m hα₀ hα₁ h2τ
      (fractionalHeatSemigroup_continuous m hα₀ hα₁ hτ_pos (u t₀)).aestronglyMeasurable
      (fun y ↦ abs_fractionalHeatSemigroup_le_sup m hα₀ hα₁ hτ_pos (u t₀) y) x₀
    have hI_u := integrable_kernel_mul_bcf m hα₀ hα₁ h2τ (u (t₀ + τ)) x₀
    have hI_nl : Integrable (fun y ↦ fractionalHeatKernel m α (2 * τ₀ - τ) (x₀ - y) *
        ∫ σ in Set.Ioc 0 τ, fractionalHeatSemigroup m α (τ - σ) (F σ) y) :=
      (hI_u.sub hI_lin).congr (Eventually.of_forall fun y ↦ by
        have hy := congrFun hres_eq y; dsimp only [Pi.sub_apply] at hy ⊢; linarith)
    have hlin_eq : ∫ y, fractionalHeatKernel m α (2 * τ₀ - τ) (x₀ - y) *
        fractionalHeatSemigroup m α τ (u t₀) y =
        fractionalHeatSemigroup m α (2 * τ₀) (u t₀) x₀ := by
      rw [← fractionalHeatSemigroup_apply]
      conv_rhs => rw [show 2 * τ₀ = (2 * τ₀ - τ) + τ by ring]
      exact fractionalHeatSemigroup_add_bcf m hα₀ hα₁ h2τ hτ_pos (u t₀) x₀
    have hφ_eq : φ τ = fractionalHeatSemigroup m α (2 * τ₀) (u t₀) x₀ +
        ∫ σ in Set.Ioo 0 τ, fractionalHeatSemigroup m α (2 * τ₀ - σ) (F σ) x₀ := by
      dsimp only [φ]
      rw [fractionalHeatSemigroup_apply, hres_eq, integral_add hI_lin hI_nl, hlin_eq,
        integral_kernel_mul_setIntegral_Ioo m hα₀ hα₁ h2τ hτ_pos.le hF_cont x₀]
      exact congrArg _ (setIntegral_congr_fun measurableSet_Ioo fun σ _ ↦ by
        rw [show (2 * τ₀ - τ) + (τ - σ) = 2 * τ₀ - σ by ring])
    have hjensen : ∀ σ ∈ Set.Ioo 0 τ,
        (φ σ) ^ p ≤ fractionalHeatSemigroup m α (2 * τ₀ - σ) (F σ) x₀ := fun σ hσ ↦ by
      have hσ_pos : 0 < 2 * τ₀ - σ := by linarith [hσ.2, hτ.2]
      have hσ_mem : t₀ + σ ∈ Set.Icc 0 T := hsub_mem σ ⟨hσ.1.le, hσ.2.le.trans hτ.2⟩
      let μσ : Measure (EuclideanSpace ℝ (Fin m)) := volume.withDensity
        (fun z ↦ ENNReal.ofReal (fractionalHeatKernel m α (2 * τ₀ - σ) (x₀ - z)))
      have hK_cont : Continuous (fun z ↦ fractionalHeatKernel m α (2 * τ₀ - σ) (x₀ - z)) :=
        (continuous_fractionalHeatKernel m hα₀ hσ_pos).comp (continuous_const.sub continuous_id)
      have hμ_prob : IsProbabilityMeasure μσ := isProbabilityMeasure_iff.mpr <| by
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal
            ((integrable_fractionalHeatKernel m hα₀ hα₁ hσ_pos).comp_sub_left x₀)
            (ae_of_all _ fun z ↦ fractionalHeatKernel_nonneg m hα₀ hα₁ hσ_pos _),
          MeasureTheory.integral_sub_left_eq_self (fractionalHeatKernel m α (2 * τ₀ - σ))
            volume x₀,
          integral_fractionalHeatKernel m hα₀ hα₁ hσ_pos, ENNReal.ofReal_one]
      have hfin : μσ Set.univ ≠ ∞ := by rw [hμ_prob.measure_univ]; exact ENNReal.one_ne_top
      have hug_int : Integrable (u (t₀ + σ)) μσ :=
        ((integrableOn_univ (μ := μσ)).mp (integrableOn_const (C := ‖u (t₀ + σ)‖) hfin)).mono'
          (u (t₀ + σ)).continuous.aestronglyMeasurable
          (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using bcf_abs_le_norm _ z)
      have hugp_int : Integrable (fun z ↦ (u (t₀ + σ) z) ^ p) μσ :=
        ((integrableOn_univ (μ := μσ)).mp (integrableOn_const (C := ‖u (t₀ + σ)‖ ^ p) hfin)).mono'
          ((u (t₀ + σ)).continuous.rpow_const fun _ ↦ Or.inr hp0).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ by
            have hnnz := hu.nonneg hσ_mem z
            rw [Real.norm_of_nonneg (Real.rpow_nonneg hnnz _)]
            exact Real.rpow_le_rpow hnnz ((le_abs_self _).trans (bcf_abs_le_norm _ z)) hp0)
      have hj := @kaplan_jensen_rpow _ _ μσ hμ_prob p hp.le (u (t₀ + σ))
        (ae_of_all _ fun z ↦ hu.nonneg hσ_mem z) hug_int hugp_int
      have hdens : ∀ g : EuclideanSpace ℝ (Fin m) → ℝ,
          ∫ z, g z ∂μσ = fractionalHeatSemigroup m α (2 * τ₀ - σ) g x₀ := fun g ↦ by
        dsimp only [μσ]
        rw [show (fun z ↦ ENNReal.ofReal (fractionalHeatKernel m α (2 * τ₀ - σ) (x₀ - z))) =
            ENNReal.ofReal ∘ fun z ↦ fractionalHeatKernel m α (2 * τ₀ - σ) (x₀ - z) from rfl,
          integral_withDensity_eq_integral_toReal_smul
            (ENNReal.continuous_ofReal.comp hK_cont).measurable
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), fractionalHeatSemigroup_apply]
        exact integral_congr_ae (Eventually.of_forall fun z ↦ by
          dsimp only [Function.comp_apply]
          rw [ENNReal.toReal_ofReal (fractionalHeatKernel_nonneg m hα₀ hα₁ hσ_pos _), smul_eq_mul])
      rw [hdens (u (t₀ + σ)), hdens (fun z ↦ (u (t₀ + σ) z) ^ p)] at hj
      simpa [φ, hF_eq σ ⟨hσ.1.le, hσ.2.le⟩] using hj
    have hint_lhs : IntegrableOn (fun σ ↦ (φ σ) ^ p) (Set.Ioo 0 τ) volume :=
      (((hcont.mono (Set.Icc_subset_Icc_right hτ.2)).rpow_const
        fun _ _ ↦ Or.inr hp0).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_rhs : IntegrableOn (fun σ ↦ fractionalHeatSemigroup m α (2 * τ₀ - σ) (F σ) x₀)
        (Set.Ioo 0 τ) volume := by
      have hclamp : IntegrableOn (fun σ ↦ fractionalHeatSemigroup m α (2 * τ₀ - σ)
          (F (min σ τ)) x₀) (Set.Ioo 0 (2 * τ₀)) volume :=
        integrableOn_duhamel_Ioo m hα₀ hα₁ (b := 2 * τ₀)
          (hF_cont.comp (continuous_id.min continuous_const).continuousOn
            fun _ hσ ↦ ⟨le_min hσ.1 hτ_pos.le, min_le_right _ _⟩) x₀
      exact (hclamp.mono_set (Set.Ioo_subset_Ioo_right (by linarith [hτ.2]))).congr_fun
        (fun σ hσ ↦ by dsimp only; rw [min_eq_left hσ.2.le]) measurableSet_Ioo
    rw [intervalIntegral.integral_of_le hτ.1, integral_Ioc_eq_integral_Ioo, hφ_eq]
    linarith [setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo hjensen]

/-- Uniform parabolic ball lower bound for `fractionalHeatSemigroup m α s u₀` whenever
`0 ≤ u₀` and `u₀ ≠ 0`. -/
theorem exists_pos_le_fractionalHeatSemigroup_closedBall {m : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) {u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_ne : u₀ ≠ 0) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin m)) (c₁ : ℝ), 0 < c₁ ∧
      ∀ s ≥ 1, ∀ z ∈ Metric.closedBall x₀ (s ^ ((1 : ℝ) / (2 * α))),
        c₁ * s ^ (-(m : ℝ) / (2 * α)) ≤ fractionalHeatSemigroup m α s u₀ z := by
  obtain ⟨x₀, hx₀⟩ := exists_pos_of_ne_zero hu₀_nn hu₀_ne
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (u₀.continuous.continuousAt (x := x₀))
    (u₀ x₀ / 2) (half_pos hx₀)
  have hu₀_r : ∀ y ∈ Metric.closedBall x₀ (r / 2), u₀ x₀ / 2 ≤ u₀ y := fun y hy ↦ by
    have hd := hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (half_lt_self hr))
    rw [Real.dist_eq, abs_lt] at hd; linarith
  obtain ⟨w₀, _, hw₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (1 + r / 2)).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩
      (continuous_fractionalHeatKernel m hα₀ one_pos).continuousOn
  set κ : ℝ := fractionalHeatKernel m α 1 w₀
  have hκ : 0 < κ := fractionalHeatKernel_pos m hα₀ hα₁ one_pos w₀
  have hvol_pos : 0 < volume.real (Metric.closedBall x₀ (r / 2)) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x₀ (half_pos hr)).ne'
      measure_closedBall_lt_top.ne
  refine ⟨x₀, κ * (u₀ x₀ / 2) * volume.real (Metric.closedBall x₀ (r / 2)), by positivity,
    fun s hs z hz ↦ ?_⟩
  have hs_pos : 0 < s := by linarith
  have hsub_le : ∀ y ∈ Metric.closedBall x₀ (r / 2),
      κ * s ^ (-(m : ℝ) / (2 * α)) ≤ fractionalHeatKernel m α s (z - y) := fun y hy ↦ by
    have hs1 : s ^ (-(1 : ℝ) / (2 * α)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hs
        (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    have hzy : ‖z - y‖ ≤ s ^ ((1 : ℝ) / (2 * α)) + r / 2 :=
      (congrArg norm (by abel : z - y = (z - x₀) + (x₀ - y))).trans_le ((norm_add_le _ _).trans
        (add_le_add (mem_closedBall_iff_norm.mp hz)
          (by rw [norm_sub_rev]; exact mem_closedBall_iff_norm.mp hy)))
    have hnorm : ‖s ^ (-(1 : ℝ) / (2 * α)) • (z - y)‖ ≤ 1 + r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
      calc s ^ (-(1 : ℝ) / (2 * α)) * ‖z - y‖
          ≤ s ^ (-(1 : ℝ) / (2 * α)) * (s ^ ((1 : ℝ) / (2 * α)) + r / 2) :=
            mul_le_mul_of_nonneg_left hzy (Real.rpow_nonneg hs_pos.le _)
        _ = 1 + (r / 2) * s ^ (-(1 : ℝ) / (2 * α)) := by
            rw [mul_add, ← Real.rpow_add hs_pos,
              show -(1 : ℝ) / (2 * α) + 1 / (2 * α) = 0 by ring, Real.rpow_zero]; ring
        _ ≤ 1 + r / 2 := by nlinarith [mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ r / 2)]
    rw [fractionalHeatKernel_self_similar m hα₀ hs_pos (z - y)]
    exact (mul_le_mul_of_nonneg_left (hw₀ (mem_closedBall_zero_iff.mpr hnorm))
      (Real.rpow_nonneg hs_pos.le _)).trans_eq' (mul_comm _ _)
  have hint_full := integrable_kernel_mul_bcf m hα₀ hα₁ hs_pos u₀ z
  calc κ * (u₀ x₀ / 2) * volume.real (Metric.closedBall x₀ (r / 2)) * s ^ (-(m : ℝ) / (2 * α))
      = ∫ _y in Metric.closedBall x₀ (r / 2), κ * (u₀ x₀ / 2) * s ^ (-(m : ℝ) / (2 * α)) := by
        rw [setIntegral_const, smul_eq_mul]; ring
    _ ≤ ∫ y in Metric.closedBall x₀ (r / 2), fractionalHeatKernel m α s (z - y) * u₀ y :=
        setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
          hint_full.integrableOn measurableSet_closedBall fun y hy ↦ by
            have := mul_le_mul (hsub_le y hy) (hu₀_r y hy) (by positivity)
              (fractionalHeatKernel_nonneg m hα₀ hα₁ hs_pos _)
            linarith
    _ ≤ fractionalHeatSemigroup m α s u₀ z := by
        rw [fractionalHeatSemigroup_apply]
        exact setIntegral_le_integral hint_full (Eventually.of_forall fun y ↦
          mul_nonneg (fractionalHeatKernel_nonneg m hα₀ hα₁ hs_pos _) (hu₀_nn y))

/-- Pointwise polynomial lower bound `c₀ * t ^ (-m / (2α)) ≤ (K_α(t) ⋆ u₀)(x₀)` for `t ≥ 1`. -/
theorem exists_pos_le_fractionalHeatSemigroup {m : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_ne : u₀ ≠ 0) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin m)) (c₀ : ℝ), 0 < c₀ ∧
      ∀ t ≥ 1, c₀ * t ^ (-(m : ℝ) / (2 * α)) ≤ fractionalHeatSemigroup m α t u₀ x₀ := by
  obtain ⟨x₀, c₁, hc₁, hbd⟩ :=
    exists_pos_le_fractionalHeatSemigroup_closedBall hα₀ hα₁ hu₀_nn hu₀_ne
  exact ⟨x₀, c₁, hc₁, fun t ht ↦
    hbd t ht x₀ (Metric.mem_closedBall_self (Real.rpow_nonneg (by linarith) _))⟩

/-- **Subcritical Fujita blow-up for the fractional heat Cauchy problem**: for `0 < m`,
`0 < α ≤ 1`, `1 < p < 1 + 2α/m`, and any nonzero nonnegative `u₀ : ℝ^m →ᵇ ℝ`, no global
nonnegative Duhamel mild solution exists. -/
theorem fujita_pde_subcritical_blowup (m : ℕ) {α p : ℝ} (hm : 0 < m) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hp1 : 1 < p) (hp : p < fujitaExponent m α)
    {u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_ne : u₀ ≠ 0) :
    ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ,
      ∀ T > 0, IsFractionalHeatDuhamelSolution m α p u₀ T u := by
  rintro ⟨u, hu⟩
  obtain ⟨x₀, c₀, hc₀, hlow⟩ := exists_pos_le_fractionalHeatSemigroup hα₀ hα₁ hu₀_nn hu₀_ne
  set c' : ℝ := c₀ * 2 ^ (-(m : ℝ) / (2 * α))
  refine fujita_subcritical_blowup (c₀ := c') hm hα₀ hp1 hp
    (mul_pos hc₀ (Real.rpow_pos_of_pos two_pos _))
    ⟨fun T τ ↦ fractionalHeatSemigroup m α (2 * T - τ) (u (0 + τ)) x₀, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  obtain ⟨hcont, hnn, hineq⟩ := fractionalHeatDuhamel_test_profile_ineq hα₀ hα₁ hp1 le_rfl hT_pos
    (by linarith) (hu T hT_pos) x₀
  refine ⟨hcont, hnn, fun τ hτ ↦ ?_⟩
  have hpow : c' * T ^ (-((m : ℝ) / (2 * α))) ≤ fractionalHeatSemigroup m α (2 * T) (u 0) x₀ := by
    rw [(hu T hT_pos).apply_zero, ← neg_div]
    calc c' * T ^ (-(m : ℝ) / (2 * α))
        = c₀ * (2 * T) ^ (-(m : ℝ) / (2 * α)) := by
          dsimp [c']; rw [Real.mul_rpow two_pos.le hT_pos.le]; ring
      _ ≤ fractionalHeatSemigroup m α (2 * T) u₀ x₀ := hlow (2 * T) (by linarith)
  linarith [hineq τ hτ]

/-- **Critical Fujita blow-up for the fractional heat Cauchy problem**: for `0 < m`, `0 < α ≤ 1`,
`p = fujitaExponent m α`, and any nonzero nonnegative `u₀ : ℝ^m →ᵇ ℝ`, no global nonnegative
Duhamel mild solution exists. -/
theorem fujita_pde_critical_blowup (m : ℕ) {α : ℝ} (hm : 0 < m) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_ne : u₀ ≠ 0) :
    ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ,
      ∀ T > 0, IsFractionalHeatDuhamelSolution m α (fujitaExponent m α) u₀ T u := by
  rintro ⟨u, hu⟩
  set p : ℝ := fujitaExponent m α
  have hp1 : 1 < p := fujitaExponent_gt_one hm hα₀
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1.le
  have hp1_pos : 0 < p - 1 := by linarith
  set γ : ℝ := (m : ℝ) / (2 * α)
  have hγ : 0 < γ := by positivity
  have hcrit : (p - 1) * γ = 1 := by
    change (fujitaExponent m α - 1) * ((m : ℝ) / (2 * α)) = 1
    rw [fujitaExponent_apply]; field_simp [(Nat.cast_pos.mpr hm).ne', hα₀.ne']; ring
  obtain ⟨x₀, c₁, hc₁, hball_low⟩ :=
    exists_pos_le_fractionalHeatSemigroup_closedBall hα₀ hα₁ hu₀_nn hu₀_ne
  obtain ⟨w₀, _, hw₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (continuous_fractionalHeatKernel m hα₀ one_pos).continuousOn
  set κ₀ : ℝ := fractionalHeatKernel m α 1 w₀
  have hκ₀ : 0 < κ₀ := fractionalHeatKernel_pos m hα₀ hα₁ one_pos w₀
  set ωm : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
  have hωm : 0 < ωm := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume 0 one_pos).ne' measure_closedBall_lt_top.ne
  set C_low : ℝ := κ₀ * 3 ^ (-γ) * c₁ ^ p * ωm
  have hC_low : 0 < C_low := by positivity
  have hbound_log : ∀ T : ℝ, 1 < T → C_low * Real.log T ≤ (p - 1) ^ (-γ) := fun T hT1 ↦ by
    have hT_pos : 0 < T := by linarith
    have h2T : 0 < 2 * T := by positivity
    have hu2T := hu (2 * T) h2T
    obtain ⟨hcont, hnn, hineq⟩ := fractionalHeatDuhamel_test_profile_ineq hα₀ hα₁ hp1 hT_pos.le
      hT_pos (by linarith) hu2T x₀
    have ha_ge : c₁ * (3 * T) ^ (-γ) ≤ fractionalHeatSemigroup m α (2 * T) (u T) x₀ :=
      calc c₁ * (3 * T) ^ (-γ)
          ≤ fractionalHeatSemigroup m α (3 * T) u₀ x₀ := by
            rw [show -γ = -(m : ℝ) / (2 * α) by dsimp [γ]; ring]
            exact hball_low (3 * T) (by linarith) x₀
              (Metric.mem_closedBall_self (Real.rpow_nonneg (by positivity) _))
        _ = fractionalHeatSemigroup m α (2 * T) (fractionalHeatSemigroup m α T u₀) x₀ := by
            rw [show (3 : ℝ) * T = 2 * T + T by ring]
            exact (fractionalHeatSemigroup_add_bcf m hα₀ hα₁ h2T hT_pos u₀ x₀).symm
        _ ≤ fractionalHeatSemigroup m α (2 * T) (u T) x₀ :=
            fractionalHeatSemigroup_mono m hα₀ hα₁ h2T
              (fun y ↦ fractionalHeatSemigroup_le_duhamel_sol hα₀ hα₁ hu2T
                ⟨hT_pos, by linarith⟩ y) x₀
              (integrable_fractionalHeatKernel_mul_of_bdd m hα₀ hα₁ h2T
                (fractionalHeatSemigroup_continuous m hα₀ hα₁ hT_pos u₀).aestronglyMeasurable
                (fun y ↦ abs_fractionalHeatSemigroup_le_sup m hα₀ hα₁ hT_pos u₀ y) x₀)
              (integrable_kernel_mul_bcf m hα₀ hα₁ h2T (u T) x₀)
    have ha_pos : 0 < fractionalHeatSemigroup m α (2 * T) (u T) x₀ :=
      lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos (by positivity) _)) ha_ge
    have hstep1 : T ^ γ * fractionalHeatSemigroup m α (2 * T) (u T) x₀ ≤ (p - 1) ^ (-γ) := by
      have hsug := sugitani_integral_blowup_bound hp1 hT_pos ha_pos hcont hnn hineq
      have hrp : ((p - 1) * T *
          (fractionalHeatSemigroup m α (2 * T) (u T) x₀) ^ (p - 1)) ^ γ ≤ 1 :=
        (Real.rpow_le_rpow (by positivity) hsug hγ.le).trans_eq (Real.one_rpow _)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ha_pos.le _),
        Real.mul_rpow hp1_pos.le hT_pos.le, ← Real.rpow_mul ha_pos.le, hcrit, Real.rpow_one]
        at hrp
      have hmul := mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg hp1_pos.le (-γ))
      rwa [mul_one, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hp1_pos, neg_add_cancel,
        Real.rpow_zero, one_mul] at hmul
    let F : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ := fun s ↦ bcfPosRpow hp0 (u s)
    have hF_cont : ContinuousOn F (Set.Icc 0 T) := (continuous_bcfPosRpow hp1).comp_continuousOn
      (hu2T.continuousOn.mono (Set.Icc_subset_Icc_right (by linarith)))
    have hF_eq : ∀ s ∈ Set.Icc 0 T, (F s : EuclideanSpace ℝ (Fin m) → ℝ) = fun y ↦ (u s y) ^ p :=
      fun s hs ↦ funext fun y ↦ by
        dsimp [F, bcfPosRpow]; rw [max_eq_left (hu2T.nonneg ⟨hs.1, hs.2.trans (by linarith)⟩ y)]
    have hI_u := integrable_kernel_mul_bcf m hα₀ hα₁ h2T (u T) x₀
    have hI_nl := integrable_kernel_mul_duhamel_Ioc m hα₀ hα₁ hT_pos (by linarith) h2T hu2T
      x₀ hF_eq
    have hmono_nl : ∫ y, fractionalHeatKernel m α (2 * T) (x₀ - y) *
          ∫ s in Set.Ioc 0 T, fractionalHeatSemigroup m α (T - s) (F s) y ≤
        fractionalHeatSemigroup m α (2 * T) (u T) x₀ := by
      rw [fractionalHeatSemigroup_apply]
      refine integral_mono hI_nl hI_u fun y ↦ mul_le_mul_of_nonneg_left ?_
        (fractionalHeatKernel_nonneg m hα₀ hα₁ h2T _)
      rw [hu2T.eq_duhamel ⟨hT_pos, by linarith⟩ y, setIntegral_congr_fun measurableSet_Ioc
        fun s hs ↦ by rw [hF_eq s ⟨hs.1.le, hs.2⟩]]
      linarith [fractionalHeatSemigroup_nonneg m hα₀ hα₁ hT_pos hu₀_nn y]
    have hswap : ∫ y, fractionalHeatKernel m α (2 * T) (x₀ - y) *
          ∫ s in Set.Ioc 0 T, fractionalHeatSemigroup m α (T - s) (F s) y =
        ∫ s in Set.Ioo 0 T, fractionalHeatSemigroup m α (3 * T - s) (F s) x₀ := by
      rw [integral_kernel_mul_setIntegral_Ioo m hα₀ hα₁ h2T hT_pos.le hF_cont x₀]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [show 2 * T + (T - s) = 3 * T - s by ring]
    have hpt_s : ∀ s ∈ Set.Ioo (1 : ℝ) T,
        C_low * T ^ (-γ) * s⁻¹ ≤ fractionalHeatSemigroup m α (3 * T - s) (F s) x₀ := fun s hs ↦ by
      have hs_pos : 0 < s := by linarith [hs.1]
      have h3Ts_pos : 0 < 3 * T - s := by linarith [hs.2]
      let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall x₀ (s ^ ((1 : ℝ) / (2 * α)))
      have hu_s : ∀ z ∈ S, c₁ * s ^ (-γ) ≤ u s z := fun z hz ↦ by
        rw [show -γ = -(m : ℝ) / (2 * α) by dsimp [γ]; ring]
        exact (hball_low s hs.1.le z hz).trans
          (fractionalHeatSemigroup_le_duhamel_sol hα₀ hα₁ hu2T ⟨hs_pos, by linarith [hs.2]⟩ z)
      have hK_low : ∀ z ∈ S,
          κ₀ * 3 ^ (-γ) * T ^ (-γ) ≤ fractionalHeatKernel m α (3 * T - s) (x₀ - z) := fun z hz ↦ by
        have hle_exp : ‖(3 * T - s) ^ (-(1 : ℝ) / (2 * α)) • (x₀ - z)‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h3Ts_pos.le _), norm_sub_rev]
          calc (3 * T - s) ^ (-(1 : ℝ) / (2 * α)) * ‖z - x₀‖
              ≤ (3 * T - s) ^ (-(1 : ℝ) / (2 * α)) * (3 * T - s) ^ ((1 : ℝ) / (2 * α)) :=
                mul_le_mul_of_nonneg_left ((mem_closedBall_iff_norm.mp hz).trans
                  (Real.rpow_le_rpow hs_pos.le (by linarith [hs.2]) (by positivity)))
                  (Real.rpow_nonneg h3Ts_pos.le _)
            _ = 1 := by rw [← Real.rpow_add h3Ts_pos,
                show -(1 : ℝ) / (2 * α) + 1 / (2 * α) = 0 by ring, Real.rpow_zero]
        rw [fractionalHeatKernel_self_similar m hα₀ h3Ts_pos (x₀ - z),
          show -(m : ℝ) / (2 * α) = -γ by dsimp [γ]; ring]
        calc κ₀ * 3 ^ (-γ) * T ^ (-γ) = (3 * T) ^ (-γ) * κ₀ := by
              rw [Real.mul_rpow (by norm_num) hT_pos.le]; ring
          _ ≤ (3 * T - s) ^ (-γ) * κ₀ := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos h3Ts_pos (by linarith [hs.1]) (by linarith)) hκ₀.le
          _ ≤ _ := mul_le_mul_of_nonneg_left (hw₀ (mem_closedBall_zero_iff.mpr hle_exp))
              (Real.rpow_nonneg h3Ts_pos.le _)
      have hvol_S : volume.real S = s ^ γ * ωm := by
        have hadd := MeasureTheory.Measure.addHaar_closedBall' (μ := volume) x₀
          (Real.rpow_nonneg hs_pos.le ((1 : ℝ) / (2 * α)))
        rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le,
          show ((1 : ℝ) / (2 * α)) * (m : ℝ) = γ by dsimp [γ]; ring] at hadd
        dsimp [S, ωm, Measure.real]
        rw [hadd, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hs_pos.le _)]
      have hint_z := integrable_kernel_mul_bcf m hα₀ hα₁ h3Ts_pos (F s) x₀
      have hsp_eq : s ^ (-(p * γ)) * s ^ γ = s⁻¹ := by
        rw [← Real.rpow_add hs_pos, show -(p * γ) + γ = -(p - 1) * γ by ring,
          neg_mul, hcrit, Real.rpow_neg_one]
      calc C_low * T ^ (-γ) * s⁻¹
          = (κ₀ * 3 ^ (-γ) * T ^ (-γ) * (c₁ ^ p * s ^ (-(p * γ)))) * volume.real S := by
            rw [hvol_S]; dsimp [C_low]; linear_combination
              (κ₀ * 3 ^ (-γ) * T ^ (-γ) * c₁ ^ p * ωm) * hsp_eq.symm
        _ = ∫ _z in S, κ₀ * 3 ^ (-γ) * T ^ (-γ) * (c₁ ^ p * s ^ (-(p * γ))) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in S, fractionalHeatKernel m α (3 * T - s) (x₀ - z) * F s z :=
            setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
              hint_z.integrableOn measurableSet_closedBall fun z hz ↦ by
                have hFp : c₁ ^ p * s ^ (-(p * γ)) ≤ F s z := by
                  rw [hF_eq s ⟨hs_pos.le, hs.2.le⟩]
                  calc c₁ ^ p * s ^ (-(p * γ)) = (c₁ * s ^ (-γ)) ^ p := by
                        rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hs_pos.le _),
                          ← Real.rpow_mul hs_pos.le]; congr 2; ring
                    _ ≤ (u s z) ^ p := Real.rpow_le_rpow (by positivity) (hu_s z hz) hp0
                exact mul_le_mul (hK_low z hz) hFp (by positivity)
                  (fractionalHeatKernel_nonneg m hα₀ hα₁ h3Ts_pos _)
        _ ≤ fractionalHeatSemigroup m α (3 * T - s) (F s) x₀ := by
            rw [fractionalHeatSemigroup_apply]
            exact setIntegral_le_integral hint_z (Eventually.of_forall fun z ↦ mul_nonneg
              (fractionalHeatKernel_nonneg m hα₀ hα₁ h3Ts_pos _)
              (by rw [hF_eq s ⟨hs_pos.le, hs.2.le⟩]
                  exact Real.rpow_nonneg (hu2T.nonneg ⟨hs_pos.le, by linarith [hs.2]⟩ z) p))
    have hint_oo : IntegrableOn (fun s ↦ fractionalHeatSemigroup m α (3 * T - s) (F s) x₀)
        (Set.Ioo 0 T) volume :=
      ((integrableOn_duhamel_Ioo (b := 3 * T) m hα₀ hα₁
          (hF_cont.comp (continuous_id.min continuous_const).continuousOn
            fun s hs ↦ ⟨le_min hs.1 hT_pos.le, min_le_right _ _⟩) x₀).mono_set
        (Set.Ioo_subset_Ioo_right (by linarith))).congr_fun
        (fun s hs ↦ by simp [min_eq_left hs.2.le]) measurableSet_Ioo
    have hstep2 : C_low * T ^ (-γ) * Real.log T ≤
        fractionalHeatSemigroup m α (2 * T) (u T) x₀ :=
      calc C_low * T ^ (-γ) * Real.log T
          = ∫ s in Set.Ioo 1 T, C_low * T ^ (-γ) * s⁻¹ := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT1.le,
              intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hT_pos, div_one]
        _ ≤ ∫ s in Set.Ioo 1 T, fractionalHeatSemigroup m α (3 * T - s) (F s) x₀ :=
            setIntegral_mono_on
              (((continuousOn_const.mul ((continuousOn_id (α := ℝ)).inv₀ fun s
                (hs : s ∈ Set.Icc (1 : ℝ) T) ↦ show s ≠ 0 by linarith [hs.1])).integrableOn_compact
                (isCompact_Icc (a := (1 : ℝ)) (b := T))).mono_set Ioo_subset_Icc_self)
              (hint_oo.mono_set (Set.Ioo_subset_Ioo_left zero_le_one)) measurableSet_Ioo hpt_s
        _ ≤ ∫ s in Set.Ioo 0 T, fractionalHeatSemigroup m α (3 * T - s) (F s) x₀ :=
            setIntegral_mono_set hint_oo ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
              fractionalHeatSemigroup_nonneg m hα₀ hα₁ (by linarith [hs.2])
                (fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _) x₀)
              (Eventually.of_forall (Set.Ioo_subset_Ioo_left zero_le_one))
        _ ≤ fractionalHeatSemigroup m α (2 * T) (u T) x₀ := by rw [← hswap]; exact hmono_nl
    have hmul := mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg hT_pos.le γ)
    rw [← mul_assoc, mul_left_comm (T ^ γ) C_low (T ^ (-γ)), ← Real.rpow_add hT_pos,
      add_neg_cancel, Real.rpow_zero, mul_one] at hmul
    exact hmul.trans hstep1
  let T₀ : ℝ := Real.exp (((p - 1) ^ (-γ) + 1) / C_low) + 1
  have hlog : ((p - 1) ^ (-γ) + 1) / C_low ≤ Real.log T₀ :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) (by dsimp [T₀]; linarith))
  have := mul_le_mul_of_nonneg_left hlog hC_low.le
  rw [mul_div_cancel₀ _ hC_low.ne'] at this
  linarith [hbound_log T₀ (by dsimp [T₀]; linarith [Real.exp_pos (((p - 1) ^ (-γ) + 1) / C_low)])]

/-- **Large-data finite-time blow-up for `IsFractionalHeatDuhamelSolution`** (valid for all
`p > 1` including supercritical `p > p_F`): if `(K_α(2T) ⋆ u₀)(x₀) > ((p - 1) T)^{-1/(p - 1)}`,
no nonnegative Duhamel mild solution exists on `[0, T]`. -/
theorem fujita_pde_supercritical_large_data_blowup (m : ℕ) {α p T : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hp : 1 < p) (hT : 0 < T)
    {u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} {x₀ : EuclideanSpace ℝ (Fin m)}
    (hlarge : ((p - 1) * T) ^ (-(1 / (p - 1))) <
      fractionalHeatSemigroup m α (2 * T) u₀ x₀) :
    ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ,
      IsFractionalHeatDuhamelSolution m α p u₀ T u := by
  rintro ⟨u, hu⟩
  obtain ⟨hcont, hnn, hineq⟩ := fractionalHeatDuhamel_test_profile_ineq hα₀ hα₁ hp le_rfl hT
    (by linarith) hu x₀
  refine fujita_supercritical_large_data_blowup hp hT
    (lt_trans (Real.rpow_pos_of_pos (mul_pos (by linarith) hT) _) hlarge) hlarge
    ⟨fun τ ↦ fractionalHeatSemigroup m α (2 * T - τ) (u (0 + τ)) x₀, hcont, hnn, fun τ hτ ↦ ?_⟩
  simpa [hu.apply_zero] using hineq τ hτ

/-- Scaling corollary: for any `p > 1`, `T > 0`, and nonzero nonnegative profile `ψ₀`, there
exists `Λ > 0` such that no Duhamel solution on `[0, T]` exists for `lam • ψ₀` with `lam > Λ`. -/
theorem fujita_pde_large_data_blowup_smul (m : ℕ) {α p T : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hp : 1 < p) (hT : 0 < T) {ψ₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ}
    (hψ₀_nn : ∀ x, 0 ≤ ψ₀ x) (hψ₀_ne : ψ₀ ≠ 0) :
    ∃ Λ > 0, ∀ lam : ℝ, Λ < lam →
      ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ,
        IsFractionalHeatDuhamelSolution m α p (lam • ψ₀) T u := by
  obtain ⟨x₁, hx₁⟩ := exists_pos_of_ne_zero hψ₀_nn hψ₀_ne
  have h2T : 0 < 2 * T := by positivity
  have hpos : 0 < fractionalHeatSemigroup m α (2 * T) ψ₀ 0 := by
    rw [fractionalHeatSemigroup_apply]
    exact integral_pos_of_integrable_nonneg_ne_zero
      (((continuous_fractionalHeatKernel m hα₀ h2T).comp
        (continuous_const.sub continuous_id)).mul ψ₀.continuous)
      (integrable_kernel_mul_bcf m hα₀ hα₁ h2T ψ₀ 0)
      (fun y ↦ mul_nonneg (fractionalHeatKernel_nonneg m hα₀ hα₁ h2T _) (hψ₀_nn y))
      (mul_ne_zero (fractionalHeatKernel_pos m hα₀ hα₁ h2T _).ne' hx₁.ne')
  set thr : ℝ := ((p - 1) * T) ^ (-(1 / (p - 1)))
  refine ⟨thr / fractionalHeatSemigroup m α (2 * T) ψ₀ 0,
    div_pos (Real.rpow_pos_of_pos (mul_pos (by linarith) hT) _) hpos, fun lam hlam ↦ ?_⟩
  refine fujita_pde_supercritical_large_data_blowup m hα₀ hα₁ hp hT (x₀ := 0) ?_
  rw [show fractionalHeatSemigroup m α (2 * T) ⇑(lam • ψ₀) 0 =
      lam * fractionalHeatSemigroup m α (2 * T) ψ₀ 0 from by
    rw [fractionalHeatSemigroup_apply, fractionalHeatSemigroup_apply, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)]
  exact (div_lt_iff₀ hpos).mp hlam

end BlowUp
/-! ### Non-vacuity positive and negative PDE witnesses -/

section Witnesses

private def gaussianProfile (m : ℕ) : C₀(EuclideanSpace ℝ (Fin m), ℝ) where
  toFun := fractionalHeatKernel m 1 1
  continuous_toFun := continuous_fractionalHeatKernel m zero_lt_one one_pos
  zero_at_infty' := by
    have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖) (cocompact _) atTop :=
      Metric.cobounded_eq_cocompact (α := EuclideanSpace ℝ (Fin m)) ▸ tendsto_norm_cobounded_atTop
    have hexp : Tendsto (fun x : EuclideanSpace ℝ (Fin m) ↦
        (4 * Real.pi * 1) ^ (-(m : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * 1)))
        (cocompact _) (𝓝 0) := by
      have hsq : Tendsto (fun x : EuclideanSpace ℝ (Fin m) ↦ -‖x‖ ^ 2 / (4 * 1))
          (cocompact _) atBot := by
        have h1 := Filter.tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm)
        have h2 : Tendsto (fun r : ℝ ↦ r / 4) atBot atBot :=
          tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 4)
        exact (h2.comp h1).congr fun x ↦ by dsimp [Function.comp_apply]; ring
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hsq)
    exact hexp.congr fun x ↦ (fractionalHeatKernel_one_eq_gaussian m one_pos x).symm

/-- Positive witness: `u ≡ 0` is a Duhamel solution for `u₀ = 0`. -/
theorem witness_fractionalHeatDuhamel_zero :
    IsFractionalHeatDuhamelSolution 1 1 2 (0 : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ) 1 0 :=
  ⟨zero_le_one, rfl, continuousOn_const, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ by
    simp [fractionalHeatSemigroup_apply]⟩

/-- Negative witness: constant `u ≡ 1` fails the Duhamel equation for `u₀ = 1` on `[0, 1]`. -/
theorem witness_not_fractionalHeatDuhamel_one :
    ¬ IsFractionalHeatDuhamelSolution 1 1 2 (1 : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ) 1 (fun _ ↦ 1) := by
  intro hu
  have heq := hu.eq_duhamel (t := 1) ⟨zero_lt_one, le_rfl⟩ 0
  have hconst : ∀ r > 0, fractionalHeatSemigroup 1 1 r (fun _ ↦ (1 : ℝ)) 0 = 1 := fun r hr ↦ by
    rw [fractionalHeatSemigroup_apply]
    simp_rw [mul_one, MeasureTheory.integral_sub_left_eq_self (fractionalHeatKernel 1 1 r)
      volume 0]
    exact integral_fractionalHeatKernel 1 zero_lt_one le_rfl hr
  have hint : ∫ s in Set.Ioc (0 : ℝ) 1,
      fractionalHeatSemigroup 1 1 (1 - s) (fun y ↦ ((1 : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ) y) ^
        (2 : ℝ)) 0 = 1 := by
    rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      have : (fun y : EuclideanSpace ℝ (Fin 1) ↦
          ((1 : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ) y) ^ (2 : ℝ)) = fun _ ↦ 1 := by
        ext y; change (1 : ℝ) ^ (2 : ℝ) = 1; norm_num
      rw [this, hconst (1 - s) (sub_pos.mpr hs.2)]]
    simp
  have h1 : (1 : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ) 0 = 1 := rfl
  have hlin : fractionalHeatSemigroup 1 1 1 ⇑(1 : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ) 0 = 1 :=
    (congrArg (fun f ↦ fractionalHeatSemigroup 1 1 1 f 0)
      (show ⇑(1 : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ) = fun _ ↦ 1 from rfl)).trans
      (hconst 1 zero_lt_one)
  rw [h1, hlin, hint] at heq
  norm_num at heq


/-- Concrete subcritical blow-up witness (`m = 1, α = 1, p = 2 < 3`). -/
theorem witness_fractionalHeatDuhamel_subcritical_blowup :
    ∃ u₀ : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ, (∀ x, 0 ≤ u₀ x) ∧ u₀ ≠ 0 ∧
      ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin 1) →ᵇ ℝ,
        ∀ T > 0, IsFractionalHeatDuhamelSolution 1 1 2 u₀ T u := by
  let g₀ := (gaussianProfile 1).toBCF
  refine ⟨g₀, fun x ↦ fractionalHeatKernel_nonneg 1 zero_lt_one le_rfl one_pos x, fun h ↦ ?_,
    fujita_pde_subcritical_blowup 1 Nat.zero_lt_one zero_lt_one le_rfl (by norm_num)
      (by simp [fujitaExponent_apply])
      (fun x ↦ fractionalHeatKernel_nonneg 1 zero_lt_one le_rfl one_pos x) (fun h ↦ ?_)⟩ <;>
  · have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ ↦ f 0) h
    have hpos :=
      fractionalHeatKernel_pos 1 zero_lt_one le_rfl one_pos (0 : EuclideanSpace ℝ (Fin 1))
    change fractionalHeatKernel 1 1 1 0 = 0 at h0; linarith

/-- Concrete critical blow-up witness (`m = 1, α = 1, p = fujitaExponent 1 1 = 3`). -/
theorem witness_fractionalHeatDuhamel_critical_blowup :
    ∃ u₀ : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ, (∀ x, 0 ≤ u₀ x) ∧ u₀ ≠ 0 ∧
      ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin 1) →ᵇ ℝ,
        ∀ T > 0, IsFractionalHeatDuhamelSolution 1 1 (fujitaExponent 1 1) u₀ T u := by
  let g₀ := (gaussianProfile 1).toBCF
  refine ⟨g₀, fun x ↦ fractionalHeatKernel_nonneg 1 zero_lt_one le_rfl one_pos x, fun h ↦ ?_,
    fujita_pde_critical_blowup 1 Nat.zero_lt_one zero_lt_one le_rfl
      (fun x ↦ fractionalHeatKernel_nonneg 1 zero_lt_one le_rfl one_pos x) (fun h ↦ ?_)⟩ <;>
  · have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ ↦ f 0) h
    have hpos :=
      fractionalHeatKernel_pos 1 zero_lt_one le_rfl one_pos (0 : EuclideanSpace ℝ (Fin 1))
    change fractionalHeatKernel 1 1 1 0 = 0 at h0; linarith

end Witnesses

end FractionalEvolution
end
end
