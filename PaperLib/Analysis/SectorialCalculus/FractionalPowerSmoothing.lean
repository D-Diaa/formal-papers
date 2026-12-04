/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SectorialCalculus.FractionalPowerSpace

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Complexification
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Identity

/-!
# Parabolic Smoothing and Time-Increment Bounds on Fractional Power Spaces

This module establishes Henry's parabolic smoothing, compact semigroup lifts into fractional power
spaces, and fractional time-increment continuity estimates for zero-shift real sectorial operators
$\Lambda$ on real Banach spaces $X$ (Henry [1981, §1.4, Theorem 1.4.3]), together with an explicit
two-dimensional non-vacuity witness on `diagOneTwoRealPMap`.

## Main declarations

* `LinearPMap.IsShiftedRealSectorial.realNegPow_sub_one_apply_domain`: cancellation identity
  $\Lambda^{-\alpha} \Lambda^{-(1 - \alpha)} \Lambda u = u$ for $u \in D(\Lambda)$ and
  $0 \le \alpha \le 1$.
* `LinearPMap.FractionalPowerSpace.realOperator_mem_range_realNegPow`,
  `FractionalPowerSpace.semigroupLiftPow`, `FractionalPowerSpace.val_semigroupLiftPow`:
  lifting `hΛ.semigroup.realOperator t` ($t > 0$) into `FractionalPowerSpace hΛ α` for
  $0 \le \alpha \le 1$.
* `LinearPMap.FractionalPowerSpace.exists_parabolicSmoothing_pow`: parabolic smoothing bound
  $\|S(t) x\|_\alpha \le C t^{-\alpha} e^{-\delta t} \|x\|$ ($t > 0$).
* `LinearPMap.FractionalPowerSpace.isCompactOperator_semigroupLiftPow`: compactness of the lifted
  semigroup operator when `Λ` has compact resolvent.
* `LinearPMap.FractionalPowerSpace.norm_realOperator_sub_self_le_pow`: fractional time-increment
  estimate $\|S(t) u - u\| \le C t^\alpha \|u\|_\alpha$ ($t \ge 0$, $0 \le \alpha \le 1$).
* `LinearPMap.realNegPow_half_diagOneTwoRealPMap_e0`,
  `LinearPMap.diagOneTwoRealPMap_fractionalPowerSpace_witness`: concrete witness on
  `diagOneTwoRealPMap`.

## Source correspondence

* D. Henry, *Geometric Theory of Semilinear Parabolic Equations*, LNM 840, Springer, 1981, §1.4.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Interval NNReal Real

namespace LinearPMap

open TauCeti TauCeti.Complexification TauCeti.Semigroups

/-! ### 1. Fractional power domain identity -/

section RealNegPowDomain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {Λ : X →ₗ.[ℝ] X} {ω : ℝ}

/-- On the operator domain `Λ.domain`, `hΛ.realNegPow α (hΛ.realNegPow (1 - α) (Λ ⟨u, hu⟩)) = u`
for every `0 ≤ α ≤ 1`. -/
theorem IsShiftedRealSectorial.realNegPow_sub_one_apply_domain
    (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {u : X} (hu : u ∈ Λ.domain) :
    hΛ.realNegPow α (hΛ.realNegPow (1 - α) (Λ ⟨u, hu⟩)) = u := by
  rw [← ContinuousLinearMap.comp_apply, hΛ.realNegPow_add hα0 (sub_nonneg.mpr hα1),
    add_sub_cancel, hΛ.realNegPow_one_eq_neg_resolvent, _root_.neg_apply]
  have h := Λ.resolvent_smul_sub_apply hΛ.zero_mem_realResolventSet ⟨u, hu⟩
  simpa only [zero_smul, zero_sub, _root_.map_neg, neg_neg] using h

end RealNegPowDomain

/-! ### 2. Parabolic smoothing and time-increment bounds (Henry [1981, Theorem 1.4.3]) -/

namespace FractionalPowerSpace

section ParabolicSmoothing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {Λ : X →ₗ.[ℝ] X} {ω : ℝ}

private lemma isBoundedAnalyticSemigroup_complexify (hΛ : Λ.IsShiftedRealSectorial 0 ω) :
    hΛ.semigroup.complexify.IsBoundedAnalyticSemigroup
      hΛ.semigroup.isComplexLinear_complexify := by
  have h := hΛ.isBoundedAnalyticSemigroup_complexify_expShift
  rwa [StronglyContinuousSemigroup.expShift_zero] at h

private lemma semigroup_domain_eq (hΛ : Λ.IsShiftedRealSectorial 0 ω) :
    hΛ.semigroup.domain = Λ.domain := by
  rw [← hΛ.semigroup.generator_domain, hΛ.generator_semigroup, LinearPMap.neg_domain]

private lemma generator_apply_neg_eq (hΛ : Λ.IsShiftedRealSectorial 0 ω) {u : X}
    (hu : u ∈ hΛ.semigroup.domain) :
    hΛ.semigroup.generator ⟨u, by rwa [hΛ.semigroup.generator_domain]⟩ =
      -Λ ⟨u, by rwa [← semigroup_domain_eq hΛ]⟩ := by
  have heq : ∀ h1 h2, hΛ.semigroup.generator ⟨u, h1⟩ = (-Λ) ⟨u, h2⟩ := by
    rw [hΛ.generator_semigroup]
    intro _ _; rfl
  rw [heq _ (by rwa [LinearPMap.neg_domain, ← semigroup_domain_eq hΛ]), LinearPMap.neg_apply]

private lemma complexGenerator_complexify_apply (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    {z : Complexification X}
    (hz : z ∈ (hΛ.semigroup.complexify.complexGenerator
      hΛ.semigroup.isComplexLinear_complexify).domain) :
    hΛ.semigroup.complexify.complexGenerator hΛ.semigroup.isComplexLinear_complexify ⟨z, hz⟩ =
      -(Λ.complexify ⟨z, by
        rwa [hΛ.complexGenerator_complexify_semigroup, LinearPMap.neg_domain] at hz⟩) := by
  have heq : ∀ h1 h2,
      hΛ.semigroup.complexify.complexGenerator hΛ.semigroup.isComplexLinear_complexify ⟨z, h1⟩ =
        (-Λ.complexify) ⟨z, h2⟩ := by
    rw [hΛ.complexGenerator_complexify_semigroup]
    intro _ _; rfl
  rw [heq _ (by rwa [hΛ.complexGenerator_complexify_semigroup] at hz), LinearPMap.neg_apply]

private lemma realOperator_mem_domain_of_pos (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    {t : ℝ} (ht : 0 < t) (x : X) :
    hΛ.semigroup.realOperator t x ∈ Λ.domain := by
  have hba := isBoundedAnalyticSemigroup_complexify hΛ
  have hmem := hba.realOperator_mem_complexDomain ht (ofReal x)
  rw [hΛ.complexGenerator_complexify_semigroup, LinearPMap.neg_domain,
    hΛ.semigroup.complexify_realOperator t] at hmem
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.complexify_ofReal,
    LinearPMap.mem_domain_complexify_iff, ofReal_re, ofReal_im] at hmem
  exact hmem.1

private lemma realNegPow_one_apply_domain (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    {u : X} (hu : u ∈ Λ.domain) :
    hΛ.realNegPow 1 (Λ ⟨u, hu⟩) = u := by
  simpa only [sub_zero, IsShiftedRealSectorial.realNegPow_zero, ContinuousLinearMap.id_apply]
    using hΛ.realNegPow_sub_one_apply_domain le_rfl zero_le_one hu

/-- For `0 ≤ α ≤ 1` and `t > 0`, `hΛ.semigroup.realOperator t x` lies in
`LinearMap.range (hΛ.realNegPow α).toLinearMap`. -/
theorem realOperator_mem_range_realNegPow (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : 0 < t) (x : X) :
    hΛ.semigroup.realOperator t x ∈ LinearMap.range (hΛ.realNegPow α).toLinearMap :=
  ⟨hΛ.realNegPow (1 - α)
    (Λ ⟨hΛ.semigroup.realOperator t x, realOperator_mem_domain_of_pos hΛ ht x⟩),
    hΛ.realNegPow_sub_one_apply_domain hα0 hα1 (realOperator_mem_domain_of_pos hΛ ht x)⟩

private lemma norm_realNegPow_sub_one_apply_semigroup_le (hΛ : Λ.IsShiftedRealSectorial 0 ω) :
    ∃ C > 0, ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 → ∀ {t : ℝ} (ht : 0 < t) (x : X),
      ‖hΛ.realNegPow (1 - α)
        (Λ ⟨hΛ.semigroup.realOperator t x, realOperator_mem_domain_of_pos hΛ ht x⟩)‖ ≤
        C * t ^ (-α) * ‖x‖ := by
  set S_C := hΛ.semigroup.complexify
  set hS_C := hΛ.semigroup.isComplexLinear_complexify
  have hba := isBoundedAnalyticSemigroup_complexify hΛ
  obtain ⟨M₀, _, hb⟩ := hΛ.exists_hasGrowthBound_complexify
  obtain ⟨M₁, hM₁_pos, hbd1, hsm1⟩ := hba.exists_uniform_bound_and_parabolicSmoothing
  set M : ℝ := max M₀ M₁
  have hM_pos : 0 < M := lt_of_lt_of_le hM₁_pos (le_max_right _ _)
  have hb_M : S_C.HasGrowthBound 0 M := hb.mono_const (le_max_left _ _)
  have h0_C := hΛ.zero_mem_resolventSet_complexGenerator
  refine ⟨(1 + 2 * M) * M, by positivity, fun {α} hα0 hα1 {t} ht x ↦ ?_⟩
  have hSt_norm : ‖hΛ.semigroup.realOperator t x‖ ≤ M * ‖x‖ := by
    have h1 := (hbd1 t ht.le).trans (le_max_right M₀ M₁)
    rw [hΛ.semigroup.norm_complexify_realOperator t] at h1
    exact (hΛ.semigroup.realOperator t).le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg x))
  have hLSt_norm : ‖Λ ⟨hΛ.semigroup.realOperator t x, realOperator_mem_domain_of_pos hΛ ht x⟩‖ ≤
      (M / t) * ‖x‖ := by
    have hgen := hba.norm_complexGenerator_realOperator_le ht
      ((hsm1 ht).trans (le_max_right M₀ M₁)) (ofReal x)
    have hmk : (⟨S_C.realOperator t (ofReal x), hba.realOperator_mem_complexDomain ht (ofReal x)⟩ :
        (S_C.complexGenerator hS_C).domain) =
        ⟨ofReal (hΛ.semigroup.realOperator t x), by
          rw [hΛ.complexGenerator_complexify_semigroup, LinearPMap.neg_domain,
            LinearPMap.mem_domain_complexify_iff, ofReal_re, ofReal_im]
          exact ⟨realOperator_mem_domain_of_pos hΛ ht x, Λ.domain.zero_mem⟩⟩ := by
      apply Subtype.ext; dsimp only; rw [hΛ.semigroup.complexify_realOperator t]; simp
    have heq_of : S_C.complexGenerator hS_C
        ⟨S_C.realOperator t (ofReal x), hba.realOperator_mem_complexDomain ht (ofReal x)⟩ =
        -ofReal (Λ ⟨hΛ.semigroup.realOperator t x, realOperator_mem_domain_of_pos hΛ ht x⟩) := by
      rw [hmk, complexGenerator_complexify_apply hΛ]
      apply Complexification.ext
      · simp [LinearPMap.complexify_apply_re]
      · simp only [neg_im, LinearPMap.complexify_apply_im, ofReal_im, neg_zero, neg_eq_zero]
        exact Λ.map_zero
    rw [heq_of, norm_neg, norm_ofReal, norm_ofReal] at hgen
    exact hgen
  rcases hα0.eq_or_lt with rfl | hα_pos
  · rw [sub_zero, neg_zero, Real.rpow_zero, mul_one, realNegPow_one_apply_domain]
    calc ‖hΛ.semigroup.realOperator t x‖
        ≤ M * ‖x‖ := hSt_norm
      _ = 1 * M * ‖x‖ := by ring
      _ ≤ (1 + 2 * M) * M * ‖x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + 2 * M) hM_pos.le)
            (norm_nonneg x)
  rcases hα1.eq_or_lt with rfl | hα_lt
  · rw [sub_self, hΛ.realNegPow_zero, ContinuousLinearMap.id_apply, Real.rpow_neg_one]
    calc ‖Λ ⟨hΛ.semigroup.realOperator t x, realOperator_mem_domain_of_pos hΛ ht x⟩‖
        ≤ (M / t) * ‖x‖ := hLSt_norm
      _ = M * (t⁻¹ * ‖x‖) := by rw [div_eq_mul_inv, mul_assoc]
      _ ≤ ((1 + 2 * M) * M) * (t⁻¹ * ‖x‖) :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left hM_pos.le (by linarith : (1 : ℝ) ≤ 1 + 2 * M)) (by positivity)
      _ = (1 + 2 * M) * M * t⁻¹ * ‖x‖ := by ring
  · set θ : ℝ := 1 - α
    have hθ0 : 0 < θ := sub_pos.mpr hα_lt
    have hθ1 : θ < 1 := by linarith
    set y : X := Λ ⟨hΛ.semigroup.realOperator t x, realOperator_mem_domain_of_pos hΛ ht x⟩
    have hnorm_of : ‖hΛ.realNegPow θ y‖ = ‖S_C.balakrishnanInv hS_C θ (ofReal y)‖ := by
      rw [← S_C.negPow_eq_balakrishnanInv hS_C hθ0 hθ1, ← hΛ.complexify_realNegPow θ,
        ContinuousLinearMap.complexify_ofReal, norm_ofReal]
    have hbal := S_C.norm_balakrishnanInv_apply_le hS_C hb_M h0_C hθ0 hθ1 (ofReal y)
    have hres0 : (S_C.complexGenerator hS_C).resolvent 0 (ofReal y) =
        ofReal (hΛ.semigroup.realOperator t x) := by
      rw [← _root_.pow_one ((S_C.complexGenerator hS_C).resolvent 0),
        ← S_C.negPow_natCast hS_C 1, Nat.cast_one,
        ← hΛ.complexify_realNegPow 1, ContinuousLinearMap.complexify_ofReal,
        realNegPow_one_apply_domain hΛ (realOperator_mem_domain_of_pos hΛ ht x)]
    rw [← hnorm_of, hres0, norm_ofReal, norm_ofReal] at hbal
    have hpow : (M * ‖x‖) ^ θ * ((M / t) * ‖x‖) ^ (1 - θ) = M * t ^ (-α) * ‖x‖ := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp [Real.zero_rpow hθ0.ne']
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [Real.mul_rpow hM_pos.le (norm_nonneg x), Real.mul_rpow (by positivity) (norm_nonneg x),
        Real.div_rpow hM_pos.le ht.le]
      have hM_rpow : M ^ θ * M ^ (1 - θ) = M := by
        rw [← Real.rpow_add hM_pos, add_sub_cancel, Real.rpow_one]
      have hx_rpow : ‖x‖ ^ θ * ‖x‖ ^ (1 - θ) = ‖x‖ := by
        rw [← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one]
      have ht_rpow : (t ^ (1 - θ))⁻¹ = t ^ (-α) := by
        rw [← Real.rpow_neg ht.le]; congr 1; dsimp [θ]; ring
      calc (M ^ θ * ‖x‖ ^ θ) * ((M ^ (1 - θ) / t ^ (1 - θ)) * ‖x‖ ^ (1 - θ))
          = (M ^ θ * M ^ (1 - θ)) * (t ^ (1 - θ))⁻¹ * (‖x‖ ^ θ * ‖x‖ ^ (1 - θ)) := by ring
        _ = M * t ^ (-α) * ‖x‖ := by rw [hM_rpow, ht_rpow, hx_rpow]
    calc ‖hΛ.realNegPow θ y‖
        ≤ (1 + 2 * M) * ‖hΛ.semigroup.realOperator t x‖ ^ θ * ‖y‖ ^ (1 - θ) := hbal
      _ ≤ (1 + 2 * M) * (M * ‖x‖) ^ θ * ((M / t) * ‖x‖) ^ (1 - θ) := by gcongr
      _ = (1 + 2 * M) * M * t ^ (-α) * ‖x‖ := by rw [mul_assoc (1 + 2 * M), hpow]; ring

/-- Lifting the semigroup operator `hΛ.semigroup.realOperator t` (`t > 0`) as a bounded linear
map `X →L[ℝ] FractionalPowerSpace hΛ α` for `0 ≤ α ≤ 1`. -/
def semigroupLiftPow (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α t : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (ht : 0 < t) : X →L[ℝ] FractionalPowerSpace hΛ α :=
  let C := (norm_realNegPow_sub_one_apply_semigroup_le hΛ).choose
  let hC := (norm_realNegPow_sub_one_apply_semigroup_le hΛ).choose_spec.2
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨hΛ.semigroup.realOperator t x,
        realOperator_mem_range_realNegPow hΛ hα0 hα1 ht x⟩
      map_add' := fun x y ↦
        FractionalPowerSpace.ext ((hΛ.semigroup.realOperator t).map_add x y)
      map_smul' := fun c x ↦
        FractionalPowerSpace.ext ((hΛ.semigroup.realOperator t).map_smul c x) }
    (C * t ^ (-α))
    fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_eq]
      have hpow : powApply (⟨hΛ.semigroup.realOperator t x,
          realOperator_mem_range_realNegPow hΛ hα0 hα1 ht x⟩ : FractionalPowerSpace hΛ α) =
          hΛ.realNegPow (1 - α)
            (Λ ⟨hΛ.semigroup.realOperator t x, realOperator_mem_domain_of_pos hΛ ht x⟩) := by
        apply hΛ.realNegPow_injective hα0
        rw [realNegPow_powApply hα0,
          hΛ.realNegPow_sub_one_apply_domain hα0 hα1 (realOperator_mem_domain_of_pos hΛ ht x)]
      rw [hpow]
      exact hC hα0 hα1 ht x

@[simp]
theorem val_semigroupLiftPow (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α t : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (ht : 0 < t) (x : X) :
    (semigroupLiftPow hΛ hα0 hα1 ht x).val = hΛ.semigroup.realOperator t x := (rfl)

private lemma semigroupLiftPow_split (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α t : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (ht : 0 < t) :
    semigroupLiftPow hΛ hα0 hα1 ht =
      (semigroupLiftPow hΛ hα0 hα1 (half_pos ht)).comp (hΛ.semigroup.realOperator (t / 2)) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, val_semigroupLiftPow]
  rw [← ContinuousLinearMap.comp_apply,
    ← hΛ.semigroup.realOperator_add (t / 2) (t / 2) (half_pos ht).le (half_pos ht).le,
    add_halves]

/-- **Parabolic smoothing in fractional power norms** (Henry [1981, Theorem 1.4.3]): for
`0 ≤ α ≤ 1`, there exist `C > 0` and `δ > 0` such that for all `t > 0` and `x ∈ X`,
`‖semigroupLiftPow hΛ hα0 hα1 ht x‖ ≤ C * t ^ (-α) * Real.exp (-δ * t) * ‖x‖`. -/
theorem exists_parabolicSmoothing_pow (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∃ δ > 0, ∀ {t : ℝ} (ht : 0 < t) (x : X),
      ‖semigroupLiftPow hΛ hα0 hα1 ht x‖ ≤ C * t ^ (-α) * Real.exp (-δ * t) * ‖x‖ := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := norm_realNegPow_sub_one_apply_semigroup_le hΛ
  obtain ⟨M, hM1, δ₁, hδ₁, hexp⟩ := hΛ.norm_semigroup_realOperator_le_exp_neg_of_zero
  refine ⟨C₀ * (2 : ℝ) ^ α * M, by positivity, δ₁ / 2, half_pos hδ₁, fun {t} ht x ↦ ?_⟩
  have hsplit : semigroupLiftPow hΛ hα0 hα1 ht x =
      semigroupLiftPow hΛ hα0 hα1 (half_pos ht) (hΛ.semigroup.realOperator (t / 2) x) := by
    rw [semigroupLiftPow_split hΛ hα0 hα1 ht, ContinuousLinearMap.comp_apply]
  have h1 : ‖semigroupLiftPow hΛ hα0 hα1 (half_pos ht) (hΛ.semigroup.realOperator (t / 2) x)‖ ≤
      C₀ * (t / 2) ^ (-α) * ‖hΛ.semigroup.realOperator (t / 2) x‖ := by
    simp only [norm_eq]
    have hpow : powApply (semigroupLiftPow hΛ hα0 hα1 (half_pos ht)
        (hΛ.semigroup.realOperator (t / 2) x)) =
        hΛ.realNegPow (1 - α)
          (Λ ⟨hΛ.semigroup.realOperator (t / 2) (hΛ.semigroup.realOperator (t / 2) x),
            realOperator_mem_domain_of_pos hΛ (half_pos ht) _⟩) := by
      apply hΛ.realNegPow_injective hα0
      rw [realNegPow_powApply hα0, val_semigroupLiftPow,
        hΛ.realNegPow_sub_one_apply_domain hα0 hα1
          (realOperator_mem_domain_of_pos hΛ (half_pos ht) _)]
    rw [hpow]
    exact hbd hα0 hα1 (half_pos ht) _
  have h2 : ‖hΛ.semigroup.realOperator (t / 2) x‖ ≤ M * Real.exp (-δ₁ * (t / 2)) * ‖x‖ :=
    (hΛ.semigroup.realOperator (t / 2)).le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right (hexp (t / 2) (half_pos ht).le) (norm_nonneg x))
  have hpow_t : (t / 2) ^ (-α) = (2 : ℝ) ^ α * t ^ (-α) := by
    rw [Real.div_rpow ht.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  have hexp_t : Real.exp (-δ₁ * (t / 2)) = Real.exp (-(δ₁ / 2) * t) := by congr 1; ring
  rw [hexp_t] at h2
  rw [hsplit]
  refine h1.trans ?_
  calc C₀ * (t / 2) ^ (-α) * ‖hΛ.semigroup.realOperator (t / 2) x‖
      ≤ C₀ * ((2 : ℝ) ^ α * t ^ (-α)) * (M * Real.exp (-(δ₁ / 2) * t) * ‖x‖) := by
        rw [hpow_t]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C₀ * (2 : ℝ) ^ α * M * t ^ (-α) * Real.exp (-(δ₁ / 2) * t) * ‖x‖ := by ring

/-- When `Λ` has compact resolvent, `semigroupLiftPow hΛ hα0 hα1 ht` is a compact operator
`X → FractionalPowerSpace hΛ α` for every `0 ≤ α ≤ 1` and `t > 0`. -/
theorem isCompactOperator_semigroupLiftPow (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    (hres : Λ.HasCompactResolvent) {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : 0 < t) :
    IsCompactOperator (semigroupLiftPow hΛ hα0 hα1 ht : X → FractionalPowerSpace hΛ α) := by
  have hcomp_s : IsCompactOperator (hΛ.semigroup.realOperator (t / 2) : X → X) :=
    (StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos.mp
      (hΛ.isImmediatelyCompact_semigroup hres)) (t / 2) (half_pos ht)
  have hfact : (semigroupLiftPow hΛ hα0 hα1 ht : X → FractionalPowerSpace hΛ α) =
      (semigroupLiftPow hΛ hα0 hα1 (half_pos ht) : X → FractionalPowerSpace hΛ α) ∘
        (hΛ.semigroup.realOperator (t / 2) : X → X) := by
    rw [semigroupLiftPow_split hΛ hα0 hα1 ht]; rfl
  rw [hfact]
  exact hcomp_s.clm_comp (semigroupLiftPow hΛ hα0 hα1 (half_pos ht))

/-- **Time-increment smoothing on fractional power spaces** (Henry [1981, Theorem 1.4.3]):
for `0 ≤ α ≤ 1`, there exists `C > 0` such that
`‖hΛ.semigroup.realOperator t u.val - u.val‖ ≤ C * t ^ α * ‖u‖` for all `t ≥ 0` and
`u : FractionalPowerSpace hΛ α`. -/
theorem norm_realOperator_sub_self_le_pow (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ u : FractionalPowerSpace hΛ α,
      ‖hΛ.semigroup.realOperator t u.val - u.val‖ ≤ C * t ^ α * ‖u‖ := by
  obtain ⟨M₀, hM₀_ge1, hbd⟩ := hΛ.exists_hasGrowthBound_semigroup
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_ge1
  have hSt_bd : ∀ s : ℝ, 0 ≤ s → ∀ x : X, ‖hΛ.semigroup.realOperator s x‖ ≤ M₀ * ‖x‖ := by
    intro s hs x
    have hb := hbd.bound s hs; rw [zero_mul, Real.exp_zero, mul_one] at hb
    exact (hΛ.semigroup.realOperator s).le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg x))
  rcases hα0.eq_or_lt with rfl | hα_pos
  · refine ⟨M₀ + 1, by positivity, fun {t} ht u ↦ ?_⟩
    have hu_norm : ‖u.val‖ = ‖u‖ := by
      rw [← realNegPow_powApply le_rfl u, hΛ.realNegPow_zero, ContinuousLinearMap.id_apply, norm_eq]
    rw [Real.rpow_zero, mul_one]
    calc ‖hΛ.semigroup.realOperator t u.val - u.val‖
        ≤ ‖hΛ.semigroup.realOperator t u.val‖ + ‖u.val‖ := norm_sub_le _ _
      _ ≤ M₀ * ‖u.val‖ + ‖u.val‖ := add_le_add (hSt_bd t ht u.val) le_rfl
      _ = (M₀ + 1) * ‖u‖ := by rw [hu_norm]; ring
  rcases hα1.eq_or_lt with rfl | hα_lt
  · refine ⟨M₀, hM₀_pos, fun {t} ht u ↦ ?_⟩
    set y : X := powCLE hΛ zero_le_one u
    have hu_val : u.val = hΛ.realNegPow 1 y := (realNegPow_powCLE hΛ zero_le_one u).symm
    have hu_dom : u.val ∈ hΛ.semigroup.domain := by
      rw [semigroup_domain_eq hΛ, hu_val, hΛ.realNegPow_one_eq_neg_resolvent, _root_.neg_apply]
      exact Λ.domain.neg_mem (Λ.resolvent_mem_domain hΛ.zero_mem_realResolventSet y)
    have hgen_u : hΛ.semigroup.generator ⟨u.val, by rwa [hΛ.semigroup.generator_domain]⟩ = -y := by
      rw [generator_apply_neg_eq hΛ hu_dom]
      have hΛu : Λ ⟨u.val, by rwa [← semigroup_domain_eq hΛ]⟩ = y :=
        hΛ.realNegPow_injective zero_le_one
          (by rw [realNegPow_one_apply_domain, ← hu_val])
      rw [hΛu]
    have hint_g : IntervalIntegrable (fun s : ℝ ↦ hΛ.semigroup.realOperator s (-y)) volume 0 t :=
      (hΛ.semigroup.continuous_realOperator_apply (-y)).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      ((hΛ.semigroup.realOperator_continuousOn_Ici u.val).mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ by
        have hderiv := (hΛ.semigroup.realOperator_hasDerivWithinAt_map_generator
          ⟨u.val, hu_dom⟩ hs.1.le).mono Set.Ioi_subset_Ici_self
        rwa [hgen_u] at hderiv)
      hint_g
    rw [hΛ.semigroup.realOperator_zero_apply] at hftc
    rw [← hftc, Real.rpow_one]
    have hnorm_le : ∀ s ∈ Set.uIoc 0 t, ‖hΛ.semigroup.realOperator s (-y)‖ ≤ M₀ * ‖u‖ := by
      intro s hs; rw [Set.uIoc_of_le ht] at hs
      exact (hSt_bd s hs.1.le (-y)).trans_eq (by rw [norm_neg, norm_powCLE_apply])
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le).trans_eq ?_
    rw [sub_zero, abs_of_nonneg ht]; ring
  · obtain ⟨C', hC'_pos, hbd'⟩ := norm_realNegPow_sub_one_apply_semigroup_le hΛ
    refine ⟨C' / α, div_pos hC'_pos hα_pos, fun {t} ht u ↦ ?_⟩
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [hΛ.semigroup.realOperator_zero_apply, sub_self, norm_zero,
        Real.zero_rpow hα_pos.ne', mul_zero, zero_mul]
    set y : X := powCLE hΛ hα_pos.le u
    have hu_val : u.val = hΛ.realNegPow α y := (realNegPow_powCLE hΛ hα_pos.le u).symm
    have hy_norm : ‖y‖ = ‖u‖ := norm_powCLE_apply hΛ hα_pos.le u
    let z : ∀ {s : ℝ}, 0 < s → X := fun {s} hs ↦
      hΛ.realNegPow α (Λ ⟨hΛ.semigroup.realOperator s y, realOperator_mem_domain_of_pos hΛ hs y⟩)
    have hz_eq : ∀ {s : ℝ} (hs : 0 < s),
        hΛ.semigroup.realOperator s y = hΛ.realNegPow (1 - α) (z hs) := fun {s} hs ↦ by
      dsimp only [z]
      rw [← ContinuousLinearMap.comp_apply, hΛ.realNegPow_add (sub_nonneg.mpr hα_lt.le) hα_pos.le,
        sub_add_cancel, realNegPow_one_apply_domain]
    have hz_norm : ∀ {s : ℝ} (hs : 0 < s), ‖z hs‖ ≤ C' * s ^ (α - 1) * ‖u‖ := fun {s} hs ↦ by
      have h := hbd' (sub_nonneg.mpr hα_lt.le) (sub_le_self 1 hα_pos.le) hs y
      rwa [sub_sub_cancel, neg_sub, hy_norm] at h
    have hε_bound : ∀ {ε : ℝ}, 0 < ε → ε < t →
        ‖hΛ.semigroup.realOperator t u.val - hΛ.semigroup.realOperator ε u.val‖ ≤
          (C' / α) * t ^ α * ‖u‖ := by
      intro ε hε_pos hεt
      have htε : 0 ≤ t - ε := sub_nonneg.mpr hεt.le
      have huε_dom : hΛ.semigroup.realOperator ε u.val ∈ hΛ.semigroup.domain := by
        have hu_mem : hΛ.semigroup.realOperator ε u.val = hΛ.realNegPow 1 (z hε_pos) := by
          rw [hu_val, hΛ.realOperator_realNegPow_comm α ε y, hz_eq hε_pos,
            ← ContinuousLinearMap.comp_apply,
            hΛ.realNegPow_add hα_pos.le (sub_nonneg.mpr hα_lt.le), add_sub_cancel]
        rw [semigroup_domain_eq hΛ, hu_mem, hΛ.realNegPow_one_eq_neg_resolvent, _root_.neg_apply]
        exact Λ.domain.neg_mem (Λ.resolvent_mem_domain hΛ.zero_mem_realResolventSet (z hε_pos))
      have hw_dom : hΛ.semigroup.realOperator ε y ∈ hΛ.semigroup.domain := by
        rw [semigroup_domain_eq hΛ]
        exact realOperator_mem_domain_of_pos hΛ hε_pos y
      let w0 : X := Λ ⟨hΛ.semigroup.realOperator ε y, realOperator_mem_domain_of_pos hΛ hε_pos y⟩
      let f_int : ℝ → X := fun v ↦ -(hΛ.realNegPow α (hΛ.semigroup.realOperator v w0))
      have hf_eq : ∀ {v : ℝ} (hv : 0 ≤ v),
          f_int v = -(z (add_pos_of_nonneg_of_pos hv hε_pos)) := fun {v} hv ↦ by
        dsimp only [f_int, z]
        congr 2
        have hv_mem := hΛ.semigroup.realOperator_mem_domain hw_dom (s := v)
        have hv_eq : hΛ.semigroup.realOperator (v + ε) y =
            hΛ.semigroup.realOperator v (hΛ.semigroup.realOperator ε y) := by
          rw [← ContinuousLinearMap.comp_apply, ← hΛ.semigroup.realOperator_add v ε hv hε_pos.le]
        have hmap := hΛ.semigroup.realOperator_generator_map
          ⟨hΛ.semigroup.realOperator ε y, hw_dom⟩ (s := v)
        have h1 := generator_apply_neg_eq hΛ hv_mem
        have h2 := generator_apply_neg_eq hΛ hw_dom
        have hdom_mk : (⟨hΛ.semigroup.realOperator v (hΛ.semigroup.realOperator ε y),
            by rwa [← semigroup_domain_eq hΛ]⟩ : Λ.domain) =
            ⟨hΛ.semigroup.realOperator (v + ε) y,
              realOperator_mem_domain_of_pos hΛ (add_pos_of_nonneg_of_pos hv hε_pos) y⟩ :=
          Subtype.ext hv_eq.symm
        rw [← hdom_mk]
        have hgen_eq : hΛ.semigroup.generator
            ⟨hΛ.semigroup.realOperator v (hΛ.semigroup.realOperator ε y),
              by rwa [hΛ.semigroup.generator_domain]⟩ =
            hΛ.semigroup.realOperator v
              (hΛ.semigroup.generator ⟨hΛ.semigroup.realOperator ε y,
                by rwa [hΛ.semigroup.generator_domain]⟩) := by
          dsimp only at hmap
          exact hmap
        rw [h1, h2, ContinuousLinearMap.map_neg, neg_inj] at hgen_eq
        exact hgen_eq.symm
      have hf_cont : Continuous f_int :=
        ((hΛ.realNegPow α).continuous.comp
          (hΛ.semigroup.continuous_realOperator_apply w0)).neg
      have hderiv_v : ∀ v ∈ Set.Ioo (0 : ℝ) (t - ε),
          HasDerivWithinAt (fun s : ℝ ↦ hΛ.semigroup.realOperator s
            (hΛ.semigroup.realOperator ε u.val)) (f_int v) (Set.Ioi v) v := by
        intro v hv
        have hv_nn : 0 ≤ v := hv.1.le
        have hvε_pos : 0 < v + ε := add_pos_of_nonneg_of_pos hv_nn hε_pos
        have horb := hΛ.semigroup.realOperator_hasDerivWithinAt_Ici ⟨_, huε_dom⟩ hv_nn
        have hdom_v : hΛ.semigroup.realOperator v (hΛ.semigroup.realOperator ε u.val) ∈
            hΛ.semigroup.domain := hΛ.semigroup.realOperator_mem_domain huε_dom
        have heq_v : hΛ.semigroup.realOperator v (hΛ.semigroup.realOperator ε u.val) =
            hΛ.realNegPow 1 (z hvε_pos) := by
          rw [← ContinuousLinearMap.comp_apply, ← hΛ.semigroup.realOperator_add v ε hv_nn hε_pos.le,
            hu_val, hΛ.realOperator_realNegPow_comm α (v + ε) y, hz_eq hvε_pos,
            ← ContinuousLinearMap.comp_apply,
            hΛ.realNegPow_add hα_pos.le (sub_nonneg.mpr hα_lt.le), add_sub_cancel]
        have hgen_v : hΛ.semigroup.generator ⟨hΛ.semigroup.realOperator v
            (hΛ.semigroup.realOperator ε u.val),
              by rwa [hΛ.semigroup.generator_domain]⟩ = f_int v := by
          rw [hf_eq hv_nn, generator_apply_neg_eq hΛ hdom_v]
          have hΛv : Λ ⟨hΛ.semigroup.realOperator v (hΛ.semigroup.realOperator ε u.val),
              by rwa [← semigroup_domain_eq hΛ]⟩ = z hvε_pos :=
            hΛ.realNegPow_injective zero_le_one
              (by rw [realNegPow_one_apply_domain, heq_v])
          rw [hΛv]
        rw [hgen_v] at horb
        exact horb.mono (Set.Ioi_subset_Ici hv_nn)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le htε
        ((hΛ.semigroup.realOperator_continuousOn_Ici _).mono Set.Icc_subset_Ici_self)
        hderiv_v (hf_cont.intervalIntegrable 0 (t - ε))
      have hdiff_eq : hΛ.semigroup.realOperator (t - ε) (hΛ.semigroup.realOperator ε u.val) -
          hΛ.semigroup.realOperator 0 (hΛ.semigroup.realOperator ε u.val) =
          hΛ.semigroup.realOperator t u.val - hΛ.semigroup.realOperator ε u.val := by
        rw [hΛ.semigroup.realOperator_zero_apply, ← ContinuousLinearMap.comp_apply,
          ← hΛ.semigroup.realOperator_add (t - ε) ε htε hε_pos.le, sub_add_cancel]
      rw [hdiff_eq] at hftc
      have hint_rpow : IntervalIntegrable (fun v : ℝ ↦ C' * (v + ε) ^ (α - 1) * ‖u‖) volume
          0 (t - ε) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le htε]
        intro v hv
        exact ((continuousAt_const.mul ((ContinuousAt.rpow
          (continuousAt_id.add continuousAt_const) continuousAt_const
          (Or.inl (by linarith [hv.1] : v + ε ≠ 0))))).mul
          continuousAt_const).continuousWithinAt
      have hnorm_mono : ‖∫ v in (0 : ℝ)..(t - ε), f_int v‖ ≤
          ∫ v in (0 : ℝ)..(t - ε), C' * (v + ε) ^ (α - 1) * ‖u‖ := by
        refine (intervalIntegral.norm_integral_le_integral_norm htε).trans ?_
        refine intervalIntegral.integral_mono_on htε
          (hf_cont.norm.intervalIntegrable 0 (t - ε)) hint_rpow fun v hv ↦ ?_
        rw [hf_eq hv.1, norm_neg]
        exact hz_norm (add_pos_of_nonneg_of_pos hv.1 hε_pos)
      have hint_val : ∫ v in (0 : ℝ)..(t - ε), C' * (v + ε) ^ (α - 1) * ‖u‖ =
          (C' / α) * (t ^ α - ε ^ α) * ‖u‖ := by
        have hcomp : ∫ v in (0 : ℝ)..(t - ε), (v + ε) ^ (α - 1) =
            ∫ s in ε..t, s ^ (α - 1) := by
          simpa using intervalIntegral.integral_comp_add_right
            (fun s : ℝ ↦ s ^ (α - 1)) ε (a := 0) (b := t - ε)
        have hmul : ∫ v in (0 : ℝ)..(t - ε), C' * (v + ε) ^ (α - 1) * ‖u‖ =
            (C' * ‖u‖) * ∫ v in (0 : ℝ)..(t - ε), (v + ε) ^ (α - 1) := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext v; ring
        rw [hmul, hcomp, integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_add_cancel]
        ring
      have hle_t : (C' / α) * (t ^ α - ε ^ α) * ‖u‖ ≤ (C' / α) * t ^ α * ‖u‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg hε_pos.le α))
            (div_nonneg hC'_pos.le hα_pos.le))
          (norm_nonneg u)
      rw [← hftc]
      exact hnorm_mono.trans (hint_val.symm ▸ hle_t)
    have htend : Tendsto
        (fun ε : ℝ ↦ ‖hΛ.semigroup.realOperator t u.val - hΛ.semigroup.realOperator ε u.val‖)
        (𝓝[>] 0) (𝓝 ‖hΛ.semigroup.realOperator t u.val - u.val‖) := by
      have hc : Tendsto (fun ε : ℝ ↦ hΛ.semigroup.realOperator ε u.val) (𝓝[>] 0) (𝓝 u.val) := by
        have h0 := (hΛ.semigroup.continuous_realOperator_apply u.val).continuousAt (x := 0)
        rw [ContinuousAt, hΛ.semigroup.realOperator_zero_apply] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      exact (continuous_const.sub continuous_id).norm.continuousAt.tendsto.comp hc
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε ⟨hε_pos, hεt⟩
    exact hε_bound hε_pos hεt

end ParabolicSmoothing

end FractionalPowerSpace

/-! ### 3. Concrete witness on `diagOneTwoRealPMap` -/

section Witness

private lemma diagOneTwoRealPMap_apply_e0 :
    diagOneTwoRealPMap ⟨WithLp.toLp 2 ![(1 : ℝ), 0],
      by simp [diagOneTwoRealPMap_domain]⟩ = WithLp.toLp 2 ![(1 : ℝ), 0] := by
  ext i
  fin_cases i <;> simp [diagOneTwoRealPMap_apply]

private lemma resolvent_diagOneTwoRealPMap_complexify_e0 {s : ℝ} (hs : 0 < s) :
    (isShiftedRealSectorial_diagOneTwoRealPMap.semigroup.complexify.complexGenerator
      isShiftedRealSectorial_diagOneTwoRealPMap.semigroup.isComplexLinear_complexify).resolvent
      (s : ℂ) (ofReal (WithLp.toLp 2 ![(1 : ℝ), 0])) =
      (((1 + s)⁻¹ : ℝ) : ℂ) • ofReal (WithLp.toLp 2 ![(1 : ℝ), 0]) := by
  set hA := isShiftedRealSectorial_diagOneTwoRealPMap
  set S_C := hA.semigroup.complexify
  set hS_C := hA.semigroup.isComplexLinear_complexify
  set e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  obtain ⟨M, _, hb⟩ := hA.exists_hasGrowthBound_complexify
  have hs_mem := S_C.mem_resolventSet_complexGenerator hS_C hb
    (by simpa using hs : (0 : ℝ) < (s : ℂ).re)
  have he₀_mem : ofReal e₀ ∈ (S_C.complexGenerator hS_C).domain := by
    rw [hA.complexGenerator_complexify_semigroup, LinearPMap.neg_domain,
      LinearPMap.complexify_domain, Submodule.ofReal_mem_complexify_iff,
      diagOneTwoRealPMap_domain]
    exact Submodule.mem_top
  have hgen_e₀ : S_C.complexGenerator hS_C ⟨ofReal e₀, he₀_mem⟩ = -(ofReal e₀) := by
    have heq : ∀ h1 h2, S_C.complexGenerator hS_C ⟨ofReal e₀, h1⟩ =
        (-diagOneTwoRealPMap.complexify) ⟨ofReal e₀, h2⟩ := by
      rw [hA.complexGenerator_complexify_semigroup]
      intro _ _; rfl
    have he₀_dom : ofReal e₀ ∈ diagOneTwoRealPMap.complexify.domain := by
      rw [LinearPMap.complexify_domain, Submodule.ofReal_mem_complexify_iff,
        diagOneTwoRealPMap_domain]
      exact Submodule.mem_top
    rw [heq he₀_mem (by rwa [LinearPMap.neg_domain]), LinearPMap.neg_apply]
    congr 1
    rw [LinearPMap.complexify_ofReal diagOneTwoRealPMap
      ⟨e₀, by simp [diagOneTwoRealPMap_domain]⟩, diagOneTwoRealPMap_apply_e0]
  have hsmul_sub : (s : ℂ) • ofReal e₀ - S_C.complexGenerator hS_C ⟨ofReal e₀, he₀_mem⟩ =
      ((1 + s : ℝ) : ℂ) • ofReal e₀ := by
    rw [hgen_e₀, sub_neg_eq_add, Complex.ofReal_add, Complex.ofReal_one,
      add_smul, one_smul, add_comm]
  have hres := LinearPMap.resolvent_smul_sub_apply hs_mem ⟨ofReal e₀, he₀_mem⟩
  rw [hsmul_sub, ContinuousLinearMap.map_smul] at hres
  have h1s_ne : ((1 + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hres' := congrArg ((((1 + s : ℝ) : ℂ)⁻¹) • ·) hres
  rw [smul_smul, inv_mul_cancel₀ h1s_ne, one_smul] at hres'; dsimp only at hres'
  rw [← Complex.ofReal_inv] at hres'; exact hres'

/-- Explicit evaluation of `realNegPow (1 / 2)` on the first basis vector of `ℝ²` for
`diagOneTwoRealPMap`. -/
theorem realNegPow_half_diagOneTwoRealPMap_e0 :
    isShiftedRealSectorial_diagOneTwoRealPMap.realNegPow (1 / 2)
      (WithLp.toLp 2 ![(1 : ℝ), 0]) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
  set hA := isShiftedRealSectorial_diagOneTwoRealPMap
  set S_C := hA.semigroup.complexify
  set hS_C := hA.semigroup.isComplexLinear_complexify
  set e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  obtain ⟨M, _, hb⟩ := hA.exists_hasGrowthBound_complexify
  have h0 := hA.zero_mem_resolventSet_complexGenerator
  set S₀ := (StronglyContinuousSemigroup.id ℂ).expShift 1
  have hb₀ : S₀.HasGrowthBound 0 1 := by
    simpa using ((StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift
      (lambda := 1)).mono_omega (by norm_num : (0 : ℝ) - 1 ≤ 0)
  have h0₀ : (0 : ℂ) ∈ (S₀.complexGenerator expNegOne_isComplexLinear).resolventSet :=
    (expNegOne_resolvent_nonneg_eq 0 le_rfl).1
  let φ : ℂ →L[ℝ] Complexification (EuclideanSpace ℝ (Fin 2)) :=
    (ContinuousLinearMap.toSpanSingleton ℂ (ofReal e₀)).restrictScalars ℝ
  have hφ_apply : ∀ c : ℂ, φ c = c • ofReal e₀ := fun _ ↦ rfl
  have hint : IntegrableOn (fun s : ℝ ↦
      (s ^ (-(1 / 2 : ℝ)) : ℝ) •
        (S₀.complexGenerator expNegOne_isComplexLinear).resolvent (s : ℂ) (1 : ℂ)) (Ioi 0) :=
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ).integrable_comp
      (S₀.integrableOn_rpow_neg_smul_resolvent expNegOne_isComplexLinear hb₀ h0₀
        (θ := 1 / 2) (by norm_num) (by norm_num))
  have hbal_eq : S_C.balakrishnanInv hS_C (1 / 2) (ofReal e₀) =
      φ (S₀.balakrishnanInv expNegOne_isComplexLinear (1 / 2) (1 : ℂ)) := by
    rw [S_C.balakrishnanInv_apply hS_C hb h0 (by norm_num) (by norm_num) (ofReal e₀),
      S₀.balakrishnanInv_apply expNegOne_isComplexLinear hb₀ h0₀
        (θ := 1 / 2) (by norm_num) (by norm_num) (1 : ℂ),
      ContinuousLinearMap.map_smul, ← φ.integral_comp_comm hint]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    rw [ContinuousLinearMap.map_smul, hφ_apply, (expNegOne_resolvent_nonneg_eq s hs0.le).2,
      _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
      resolvent_diagOneTwoRealPMap_complexify_e0 hs0]
  rw [balakrishnanInv_expNegOne_eq_id (by norm_num) (by norm_num),
    ContinuousLinearMap.id_apply, hφ_apply, one_smul] at hbal_eq
  rw [hA.realNegPow_apply, S_C.negPow_eq_balakrishnanInv hS_C (by norm_num) (by norm_num),
    hbal_eq, ofReal_re]

/-- **Concrete non-vacuity witness**: on `diagOneTwoRealPMap`, the fractional power space at
`α = 1 / 2` contains a nonzero unit vector `u` with `inclCLM _ (1 / 2) u = (1, 0)`, satisfies
parabolic smoothing and time-increment smoothing, and admits compact embeddings and compact
semigroup lifts. -/
theorem diagOneTwoRealPMap_fractionalPowerSpace_witness :
    let hA := isShiftedRealSectorial_diagOneTwoRealPMap
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    ∃ u : FractionalPowerSpace hA (1 / 2),
      u ≠ 0 ∧ ‖u‖ = 1 ∧ FractionalPowerSpace.inclCLM hA (1 / 2) u = e₀ ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (FractionalPowerSpace.semigroupLiftPow hA
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) one_pos x).val =
          hA.semigroup.realOperator 1 x) ∧
      (∃ C > 0, ∃ δ > 0, ∀ {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 2)),
        ‖FractionalPowerSpace.semigroupLiftPow hA
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) ht x‖ ≤
          C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * t) * ‖x‖) ∧
      (∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ v : FractionalPowerSpace hA (1 / 2),
        ‖hA.semigroup.realOperator t v.val - v.val‖ ≤ C * t ^ (1 / 2 : ℝ) * ‖v‖) ∧
      IsCompactOperator (FractionalPowerSpace.embedCLM hA (le_refl 0)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) :
          FractionalPowerSpace hA (1 / 2) → FractionalPowerSpace hA 0) ∧
      IsCompactOperator (FractionalPowerSpace.semigroupLiftPow hA
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        one_pos : EuclideanSpace ℝ (Fin 2) → FractionalPowerSpace hA (1 / 2)) := by
  intro hA e₀
  have h0le : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hle1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let u : FractionalPowerSpace hA (1 / 2) := (FractionalPowerSpace.powCLE hA h0le).symm e₀
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [FractionalPowerSpace.norm_powCLE_symm_apply, he₀_norm]
  have hu_ne : u ≠ 0 := fun hu0 ↦ by rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm
  have hincl : FractionalPowerSpace.inclCLM hA (1 / 2) u = e₀ := by
    dsimp only [u]
    rw [FractionalPowerSpace.inclCLM_apply, FractionalPowerSpace.powCLE_symm_val]
    exact realNegPow_half_diagOneTwoRealPMap_e0
  refine ⟨u, hu_ne, hu_norm, hincl,
    fun x ↦ FractionalPowerSpace.val_semigroupLiftPow hA h0le hle1 one_pos x,
    FractionalPowerSpace.exists_parabolicSmoothing_pow hA h0le hle1,
    FractionalPowerSpace.norm_realOperator_sub_self_le_pow hA h0le hle1,
    FractionalPowerSpace.isCompactOperator_embedCLM hA hasCompactResolvent_diagOneTwoRealPMap
      le_rfl (by norm_num),
    FractionalPowerSpace.isCompactOperator_semigroupLiftPow hA
      hasCompactResolvent_diagOneTwoRealPMap h0le hle1 one_pos⟩

end Witness

end LinearPMap

end
