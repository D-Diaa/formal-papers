module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit

import PaperLib.NumberTheory.ClassFieldHecke.AbelianChebotarevAux
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import PaperLib.NumberTheory.Frobenian.PrimeAsymptoticsContour
import PaperLib.NumberTheory.Frobenian.PrimeAsymptoticsZeros

/-!
# Effective Prime Number Theorem for Ray Class Characters

This module proves the effective Prime Number Theorem for any primitive or imprimitive ray class
character `χ : RayClassCharacter 𝔪` over a number field `E`:

* `NumberTheory.exists_abs_rayClassLogDeriv_sum_sub_le`:
  `∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassLogDerivCoeff χ n = 1_{χ=1} x + O(x exp(-c √(log x)))`
  for all `x ≥ 2`, proved unconditionally from
  `heckeTate_analyticZeros_explicitFormula_and_primeIdeal`
  using the trapezoid contour weight `NumberTheory.trapWeight` (`PrimeAsymptoticsContour`),
  `NumberTheory.norm_rayClassLogDerivCoeff_le`, and `NumberTheory.sum_zeros_side_le`
  (`PrimeAsymptoticsZeros`).
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField Set
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NumberField nonZeroDivisors Pointwise Topology

namespace NumberTheory

private theorem rayClassLogDeriv_contour_bound {E : Type} [Field E] [NumberField E]
    {𝔪 : Modulus E} (χ : RayClassCharacter 𝔪) {C_LO Q c x a a_X δ : ℝ} {nE : ℕ}
    (hCLO : 0 < C_LO) (hQ1 : 1 ≤ Q) (hx : 2 ≤ x) (ha : a = Real.log x) (ha9 : 9 ≤ a)
    (hc_16 : c ≤ 1 / 16) (hsqrta_le : Real.sqrt a ≤ a / 3) (haX_ge1 : 1 ≤ a_X)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hδαX : δ * a_X = Real.exp (-c * Real.sqrt a))
    (hLogDeriv : ∀ t : ℝ, ‖-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
      rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
      C_LO * (Real.log Q + (nE : ℝ) * Real.log (|t| + 3)))
    (hInt : Integrable (fun t : ℝ ↦
      -(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
        rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I)) *
      bilatLaplace (trapWeight δ) (-(-1 / 2 + (t : ℂ) * Complex.I) * (a_X : ℂ))) volume) :
    ‖(a_X : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
      (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
          rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
        bilatLaplace (trapWeight δ) (-(-1 / 2 + (t : ℂ) * Complex.I) * (a_X : ℂ)))‖ ≤
    (4 * (2 * Real.pi)⁻¹ * C_LO * (8 * Real.log Q + 32 * (nE : ℝ)) *
      ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))) * x * Real.exp (-c * Real.sqrt a) := by
  set η : ℝ := Real.exp (-c * Real.sqrt a)
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith only [haX_ge1]),
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  set K_dom : ℝ := (4 / (δ * a_X ^ 2)) * C_LO * (8 * Real.log Q + 32 * (nE : ℝ))
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hpt : ∀ t : ℝ, ‖(-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
      rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
      bilatLaplace (trapWeight δ) (-(-1 / 2 + (t : ℂ) * Complex.I) * (a_X : ℂ))‖ ≤
      K_dom * (1 + |t|) ^ (-(3 / 2 : ℝ)) := fun t ↦ by
    rw [norm_mul]
    have h1 := hLogDeriv t
    have h2 := norm_bilatLaplace_trapWeight_half_line_le hδ0 hδ1 (by linarith only [haX_ge1]) t
    have hinv := inv_quarter_add_sq_le t
    have hlog3 := log_abs_add_three_div_quarter_add_sq_le t
    have hlogt_nn : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg (by linarith [abs_nonneg t])
    calc _ ≤ (C_LO * (Real.log Q + (nE : ℝ) * Real.log (|t| + 3))) *
            (4 / (δ * a_X ^ 2 * (1 / 4 + t ^ 2))) := mul_le_mul h1 h2 (norm_nonneg _)
          (mul_nonneg hCLO.le (add_nonneg hlogQ_nn (mul_nonneg (Nat.cast_nonneg _) hlogt_nn)))
      _ = (4 / (δ * a_X ^ 2)) * C_LO * (Real.log Q * (1 / (1 / 4 + t ^ 2)) +
            (nE : ℝ) * (Real.log (|t| + 3) / (1 / 4 + t ^ 2))) := by
          have hqt : 1 / 4 + t ^ 2 ≠ 0 := by positivity
          field_simp [hδ0.ne', (by linarith only [haX_ge1] : a_X ≠ 0), hqt]
      _ ≤ (4 / (δ * a_X ^ 2)) * C_LO * (Real.log Q * (8 * (1 + |t|) ^ (-(3 / 2 : ℝ))) +
            (nE : ℝ) * (32 * (1 + |t|) ^ (-(3 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hinv hlogQ_nn)
            (mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg _))) (by positivity)
      _ = K_dom * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by dsimp only [K_dom]; ring
  have hint_bd : ∫ t : ℝ, ‖(-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
        rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
      bilatLaplace (trapWeight δ) (-(-1 / 2 + (t : ℂ) * Complex.I) * (a_X : ℂ))‖ ≤
      K_dom * ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)) :=
    (integral_mono hInt.norm (integrable_one_add_abs_rpow_neg_three_halves.const_mul _)
      hpt).trans_eq (integral_const_mul _ _)
  have hinvη : 1 / η ≤ x * Real.exp (-c * Real.sqrt a) := by
    have hη_inv : η⁻¹ = Real.exp (c * Real.sqrt a) := by
      dsimp only [η]; rw [← Real.exp_neg, ← neg_mul, neg_neg]
    rw [one_div, hη_inv, ← Real.exp_log (by linarith only [hx] : 0 < x), ← Real.exp_add]
    have hc_a : c * Real.sqrt a ≤ (1 / 16) * (a / 3) :=
      mul_le_mul hc_16 hsqrta_le (Real.sqrt_nonneg a) (by norm_num)
    exact Real.exp_le_exp.mpr (by linarith only [ha, ha9, hc_a])
  have hK_eq : a_X * (2 * Real.pi)⁻¹ * K_dom =
      (1 / η) * (4 * (2 * Real.pi)⁻¹ * C_LO * (8 * Real.log Q + 32 * (nE : ℝ))) := by
    have ha_ne : a_X ≠ 0 := by linarith only [haX_ge1]
    have h1 : a_X * (4 / (δ * a_X ^ 2)) = (1 / η) * 4 := by
      rw [show δ * a_X ^ 2 = (δ * a_X) * a_X by ring, hδαX]
      calc a_X * (4 / (η * a_X)) = (4 * a_X) / (η * a_X) := by ring
        _ = 4 / η := mul_div_mul_right 4 η ha_ne
        _ = (1 / η) * 4 := by ring
    calc a_X * (2 * Real.pi)⁻¹ * K_dom = (a_X * (4 / (δ * a_X ^ 2))) *
          ((2 * Real.pi)⁻¹ * C_LO * (8 * Real.log Q + 32 * (nE : ℝ))) := by dsimp only [K_dom]; ring
      _ = (1 / η) * (4 * (2 * Real.pi)⁻¹ * C_LO * (8 * Real.log Q + 32 * (nE : ℝ))) := by
          rw [h1]; ring
  have hint_nn : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hfactor_nn : 0 ≤ 4 * (2 * Real.pi)⁻¹ * C_LO * (8 * Real.log Q + 32 * (nE : ℝ)) := by
    positivity
  have haπ_nn : 0 ≤ a_X * (2 * Real.pi)⁻¹ := mul_nonneg (by linarith only [haX_ge1]) (by positivity)
  calc a_X * ((2 * Real.pi)⁻¹ * ‖∫ t : ℝ, _‖)
      = (a_X * (2 * Real.pi)⁻¹) * ‖∫ t : ℝ, _‖ := (mul_assoc _ _ _).symm
    _ ≤ (a_X * (2 * Real.pi)⁻¹) * (K_dom * ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hint_bd) haπ_nn
    _ = (1 / η) * (4 * (2 * Real.pi)⁻¹ * C_LO * (8 * Real.log Q + 32 * (nE : ℝ))) *
          ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)) := by rw [← mul_assoc, hK_eq]
    _ ≤ (x * Real.exp (-c * Real.sqrt a)) *
          (4 * (2 * Real.pi)⁻¹ * C_LO * (8 * Real.log Q + 32 * (nE : ℝ))) *
          ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinvη hfactor_nn) hint_nn
    _ = (4 * (2 * Real.pi)⁻¹ * C_LO * (8 * Real.log Q + 32 * (nE : ℝ)) *
          ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))) * x * Real.exp (-c * Real.sqrt a) := by ring

private theorem rayClassLogDeriv_zeros_bound (E : Type) [Field E] [NumberField E]
    {𝔪 : Modulus E} (χ : RayClassCharacter 𝔪) {C_LO c_ZFR γ₀ c x a a_X δ : ℝ}
    (hCLO : 0 < C_LO) (hQ1 : 1 ≤ (modulusAnalyticConductor E 𝔪 : ℝ)) (hcZFR : 0 < c_ZFR)
    (hnE_ne : Module.finrank ℚ E ≠ 0)
    (hlogQ4_pos : 0 < Real.log ((modulusAnalyticConductor E 𝔪 : ℝ) * (4 : ℝ) ^ Module.finrank ℚ E))
    (hγ₀_pos : 0 < γ₀) (hc_pos : 0 < c) (hc_16 : c ≤ 1 / 16)
    (hc_ZFR : c ≤ c_ZFR / (8 * (Module.finrank ℚ E : ℝ))) (hc_γ₀ : c ≤ γ₀ / 2)
    (hx : 2 ≤ x) (ha : a = Real.log x) (ha9 : 9 ≤ a) (hsqrta3 : 3 ≤ Real.sqrt a)
    (hQ4_sq : (Real.log ((modulusAnalyticConductor E 𝔪 : ℝ) * (4 : ℝ) ^ Module.finrank ℚ E) /
      (Module.finrank ℚ E : ℝ)) ^ 2 ≤ a)
    (haX_eq : a_X = a + Real.exp (-c * Real.sqrt a)) (haX_ge1 : 1 ≤ a_X)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hδαX : δ * a_X = Real.exp (-c * Real.sqrt a))
    (hη_le : Real.exp (-c * Real.sqrt a) ≤ 1 / 6)
    (hBand : ∀ t : ℝ, (rayClassBandZeroCount χ t 1 : ℝ) ≤
      C_LO * (Real.log (modulusAnalyticConductor E 𝔪 : ℝ) +
        (Module.finrank ℚ E : ℝ) * Real.log (|t| + 3)))
    (hzfr : ∀ ρ ∈ criticalStrip, rayClassHeckeL χ ρ = 0 → ρ.im ≠ 0 →
      c_ZFR / Real.log ((modulusAnalyticConductor E 𝔪 : ℝ) *
        (|ρ.im| + 3) ^ Module.finrank ℚ E) ≤ 1 - ρ.re)
    (hzero_small : ∀ ρ ∈ criticalStrip, rayClassHeckeL χ ρ = 0 → |ρ.im| ≤ 1 → γ₀ ≤ 1 - ρ.re)
    (hSumm : Summable (criticalStrip.indicator fun ρ : ℂ ↦
      (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
        bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ)))) :
    ‖(a_X : ℂ) * ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
      (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
        bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))) ρ‖ ≤
    (C_LO * (Real.log (modulusAnalyticConductor E 𝔪 : ℝ) +
        (Module.finrank ℚ E : ℝ) * Real.log 4) * Real.exp 1 * (4 / γ₀) +
      2 * (48 * Real.exp 1 * C_LO * (Real.log (modulusAnalyticConductor E 𝔪 : ℝ) +
        8 * (Module.finrank ℚ E : ℝ)) *
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))))) * x * Real.exp (-c * Real.sqrt a) := by
  classical
  set Q : ℝ := (modulusAnalyticConductor E 𝔪 : ℝ)
  set nE : ℕ := Module.finrank ℚ E
  set η : ℝ := Real.exp (-c * Real.sqrt a)
  have hη_pos : 0 < η := Real.exp_pos _
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have htsum_nn : 0 ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [haX_ge1])]
  have htsum_norm := norm_tsum_le_tsum_norm (summable_norm_iff.mpr hSumm)
  have hmul_tsum : a_X * ∑' ρ : ℂ, ‖criticalStrip.indicator (fun ρ : ℂ ↦
        (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))) ρ‖ =
      ∑' ρ : ℂ, a_X * ‖criticalStrip.indicator (fun ρ : ℂ ↦
        (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))) ρ‖ := tsum_mul_left.symm
  refine (mul_le_mul_of_nonneg_left htsum_norm (by linarith only [haX_ge1])).trans (hmul_tsum ▸ ?_)
  refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun s ↦ ?_
  set s_good := s.filter fun ρ : ℂ ↦
    ρ ∈ criticalStrip ∧ analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0
  have hdrop : ∑ ρ ∈ s, a_X * ‖criticalStrip.indicator (fun ρ : ℂ ↦
        (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))) ρ‖ =
      ∑ ρ ∈ s_good, a_X * ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))‖ :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρ hnot ↦ by
      by_cases hcs : ρ ∈ criticalStrip
      · have h0 : analyticOrderNatAt (rayClassHeckeL χ) ρ = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hρ, hcs, hne⟩)
        simp [h0]
      · simp [Set.indicator_of_notMem hcs]).symm.trans (Finset.sum_congr rfl fun ρ hρ ↦ by
      rw [Set.indicator_of_mem (Finset.mem_filter.mp hρ).2.1])
  rw [hdrop]
  set T_cut : ℝ := Real.exp (Real.sqrt a)
  have hT_cut : 1 ≤ T_cut := Real.one_le_exp (Real.sqrt_nonneg a)
  set s₁ := s_good.filter fun ρ : ℂ ↦ |ρ.im| ≤ 1
  set s₂ := s_good.filter fun ρ : ℂ ↦ 1 < |ρ.im| ∧ |ρ.im| ≤ T_cut
  set s₃ := s_good.filter fun ρ : ℂ ↦ T_cut < |ρ.im|
  let g : ℂ → ℝ := fun ρ ↦ a_X * ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
    bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))‖
  have hsplit : ∑ ρ ∈ s_good, g ρ = (∑ ρ ∈ s₁, g ρ) + (∑ ρ ∈ s₂, g ρ) + (∑ ρ ∈ s₃, g ρ) := by
    have h1 := Finset.sum_filter_add_sum_filter_not s_good (fun ρ : ℂ ↦ |ρ.im| ≤ 1) g
    have hgt : s_good.filter (fun ρ : ℂ ↦ ¬ |ρ.im| ≤ 1) =
        s_good.filter (fun ρ : ℂ ↦ 1 < |ρ.im|) := by ext ρ; simp [not_le]
    have h2 := Finset.sum_filter_add_sum_filter_not
      (s_good.filter fun ρ : ℂ ↦ 1 < |ρ.im|) (fun ρ : ℂ ↦ |ρ.im| ≤ T_cut) g
    have hs₂' :
        (s_good.filter fun ρ : ℂ ↦ 1 < |ρ.im|).filter (fun ρ : ℂ ↦ |ρ.im| ≤ T_cut) = s₂ := by
      ext ρ; simp [s₂, Finset.mem_filter, and_assoc]
    have hs₃' :
        (s_good.filter fun ρ : ℂ ↦ 1 < |ρ.im|).filter (fun ρ : ℂ ↦ ¬ |ρ.im| ≤ T_cut) = s₃ := by
      ext ρ; simp only [s₃, Finset.mem_filter, not_le]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hT_cut.trans_lt h2⟩, h2⟩⟩
    rw [← h1, hgt, ← h2, hs₂', hs₃', add_assoc]
  rw [hsplit]; dsimp only [g]
  have hs₁_le : ∑ ρ ∈ s₁, a_X * ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
        bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))‖ ≤
      (C_LO * (Real.log Q + (nE : ℝ) * Real.log 4) * Real.exp 1 * (4 / γ₀)) * x *
        Real.exp (-c * Real.sqrt a) := by
    have hterm : ∀ ρ ∈ s₁, a_X * ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))‖ ≤
        (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
          (a_X * Real.exp 1 * x * Real.exp (-γ₀ * a)) := fun ρ hρ ↦ by
      obtain ⟨hρg, him⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hcs, hord⟩ := (Finset.mem_filter.mp hρg).2
      have hcs' := (mem_criticalStrip_iff ρ).mp hcs
      have hz := rayClassHeckeL_eq_zero_of_analyticOrderNatAt_ne_zero χ
        (fun h ↦ hcs'.2.ne (by rw [h]; simp)) hord
      have hgap := hzero_small ρ hcs hz him
      have hbl := norm_bilatLaplace_trapWeight_neg_le_exp hδ0 (z := ρ * (a_X : ℂ))
        (by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]; positivity [hcs'.1])
      have hre_eq : (ρ * (a_X : ℂ)).re = ρ.re * a_X := by simp
      have hexp_le : Real.exp (ρ.re * a_X) ≤ Real.exp 1 * x * Real.exp (-γ₀ * a) := by
        have hmul0 : ρ.re * a_X ≤ (1 - γ₀) * a_X :=
          mul_le_mul_of_nonneg_right (by linarith only [hgap]) (by linarith only [haX_ge1])
        have hη_le1 : (1 - γ₀) * η ≤ η :=
          mul_le_of_le_one_left hη_pos.le (by linarith only [hγ₀_pos])
        have h1 : (1 - γ₀) * a_X = (1 - γ₀) * a + (1 - γ₀) * η := by rw [haX_eq, mul_add]
        have hmul1 : ρ.re * a_X ≤ (1 - γ₀) * a + η := by linarith only [hmul0, h1, hη_le1]
        calc Real.exp (ρ.re * a_X) ≤ Real.exp ((1 - γ₀) * a + η) := Real.exp_le_exp.mpr hmul1
          _ = Real.exp η * Real.exp a * Real.exp (-γ₀ * a) := by
              simp only [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp 1 * x * Real.exp (-γ₀ * a) := by
              rw [show Real.exp a = x by rw [ha]; exact Real.exp_log (by linarith only [hx])]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (by linarith only [hη_le])) (by linarith only [hx]))
                (Real.exp_pos _).le
      rw [norm_mul, Complex.norm_natCast, show -ρ * (a_X : ℂ) = -(ρ * (a_X : ℂ)) by ring]
      calc a_X * ((analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            ‖bilatLaplace (trapWeight δ) (-(ρ * (a_X : ℂ)))‖)
          ≤ a_X * ((analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            (Real.exp 1 * x * Real.exp (-γ₀ * a))) := by
              gcongr; exact hbl.trans (hre_eq ▸ hexp_le)
        _ = _ := by ring
    have hcnt : ∑ ρ ∈ s₁, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) ≤
        C_LO * (Real.log Q + (nE : ℝ) * Real.log 4) := by
      refine (finset_sum_analyticOrderNatAt_le_bandZeroCount χ (t := 0) fun ρ hρ ↦ ?_).trans
        ((hBand 0).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num)
            (by norm_num : |(0 : ℝ)| + 3 ≤ 4)) (Nat.cast_nonneg _))) hCLO.le))
      obtain ⟨hρg, him⟩ := Finset.mem_filter.mp hρ
      have hcs' := (mem_criticalStrip_iff ρ).mp (Finset.mem_filter.mp hρg).2.1
      exact (mem_criticalHorizontalBand_iff 0 1 ρ).mpr ⟨hcs'.1, hcs'.2, by simpa using him⟩
    have ha_exp : a_X * Real.exp (-γ₀ * a) ≤ (4 / γ₀) * Real.exp (-c * Real.sqrt a) := by
      have haX_le : a_X ≤ 2 * a := by linarith only [haX_eq, hη_le, ha9]
      have hlin : (γ₀ / 2) * a ≤ Real.exp ((γ₀ / 2) * a) := by
        linarith only [Real.add_one_le_exp ((γ₀ / 2) * a)]
      have h2a : 2 * a ≤ (4 / γ₀) * Real.exp ((γ₀ / 2) * a) :=
        (show 2 * a = (4 / γ₀) * ((γ₀ / 2) * a) by field_simp [hγ₀_pos.ne']; ring) ▸
          mul_le_mul_of_nonneg_left hlin (by positivity)
      have hcmul : c * Real.sqrt a ≤ (γ₀ / 2) * a := by
        have h1 : Real.sqrt a ≤ a := by
          have hmul_s := mul_le_mul_of_nonneg_left
            (by linarith only [hsqrta3] : (1 : ℝ) ≤ Real.sqrt a) (Real.sqrt_nonneg a)
          rwa [mul_one, Real.mul_self_sqrt (by linarith only [ha9])] at hmul_s
        exact (mul_le_mul_of_nonneg_right hc_γ₀ (Real.sqrt_nonneg a)).trans
          (mul_le_mul_of_nonneg_left h1 (by positivity))
      calc a_X * Real.exp (-γ₀ * a) ≤ (2 * a) * Real.exp (-γ₀ * a) :=
            mul_le_mul_of_nonneg_right haX_le (Real.exp_pos _).le
        _ ≤ ((4 / γ₀) * Real.exp ((γ₀ / 2) * a)) * Real.exp (-γ₀ * a) :=
            mul_le_mul_of_nonneg_right h2a (Real.exp_pos _).le
        _ = (4 / γ₀) * Real.exp (-((γ₀ / 2) * a)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (4 / γ₀) * Real.exp (-c * Real.sqrt a) := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith only [hcmul])) (by positivity)
    calc ∑ ρ ∈ s₁, a_X * ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
            bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))‖
        ≤ ∑ ρ ∈ s₁, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            (a_X * Real.exp 1 * x * Real.exp (-γ₀ * a)) := Finset.sum_le_sum hterm
      _ = (∑ ρ ∈ s₁, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) *
            (Real.exp 1 * x * (a_X * Real.exp (-γ₀ * a))) := by rw [← Finset.sum_mul]; ring_nf
      _ ≤ (C_LO * (Real.log Q + (nE : ℝ) * Real.log 4)) *
            (Real.exp 1 * x * ((4 / γ₀) * Real.exp (-c * Real.sqrt a))) := by gcongr
      _ = (C_LO * (Real.log Q + (nE : ℝ) * Real.log 4) * Real.exp 1 * (4 / γ₀)) * x *
            Real.exp (-c * Real.sqrt a) := by ring
  have hs₂_le : ∑ ρ ∈ s₂, a_X * ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
        bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))‖ ≤
      (48 * Real.exp 1 * C_LO * (Real.log Q + 8 * (nE : ℝ)) *
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) * x * Real.exp (-c * Real.sqrt a) := by
    set M₂ : ℝ := Real.exp 1 * x * Real.exp (-(2 * c) * Real.sqrt a)
    have hM₂_nn : 0 ≤ M₂ := by positivity
    have hexp_M₂ : ∀ ρ ∈ s₂, Real.exp (ρ.re * a_X) ≤ M₂ := fun ρ hρ ↦ by
      obtain ⟨hρg, him_lo, him_hi⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hcs, hord⟩ := (Finset.mem_filter.mp hρg).2
      have hcs' := (mem_criticalStrip_iff ρ).mp hcs
      have him_ne : ρ.im ≠ 0 := by intro h0; rw [h0, abs_zero] at him_lo; linarith
      have hz := rayClassHeckeL_eq_zero_of_analyticOrderNatAt_ne_zero χ
        (fun h ↦ hcs'.2.ne (by rw [h]; simp)) hord
      have hz_bd := hzfr ρ hcs hz him_ne
      have hlog_bd : Real.log (Q * (|ρ.im| + 3) ^ nE) ≤ 2 * (nE : ℝ) * Real.sqrt a := by
        have hT_le : |ρ.im| + 3 ≤ 4 * T_cut := by linarith
        have hmul_le : Q * (|ρ.im| + 3) ^ nE ≤ (Q * (4 : ℝ) ^ nE) * T_cut ^ nE := by
          calc Q * (|ρ.im| + 3) ^ nE ≤ Q * (4 * T_cut) ^ nE := by gcongr
            _ = (Q * (4 : ℝ) ^ nE) * T_cut ^ nE := by rw [mul_pow]; ring
        have hlog_T : Real.log (T_cut ^ nE) = (nE : ℝ) * Real.sqrt a := by
          dsimp only [T_cut]; rw [Real.log_pow, Real.log_exp]
        have hlog_Q4 : Real.log (Q * (4 : ℝ) ^ nE) ≤ (nE : ℝ) * Real.sqrt a := by
          have hle_sqrt := (Real.sqrt_sq (div_nonneg hlogQ4_pos.le (by positivity))).symm.trans_le
            (Real.sqrt_le_sqrt hQ4_sq)
          exact ((div_le_iff₀ (by positivity : (0 : ℝ) < (nE : ℝ))).mp hle_sqrt).trans_eq
            (mul_comm _ _)
        calc Real.log (Q * (|ρ.im| + 3) ^ nE)
            ≤ Real.log ((Q * (4 : ℝ) ^ nE) * T_cut ^ nE) := Real.log_le_log (by positivity) hmul_le
          _ = Real.log (Q * (4 : ℝ) ^ nE) + Real.log (T_cut ^ nE) :=
              Real.log_mul (by positivity) (by positivity)
          _ ≤ 2 * (nE : ℝ) * Real.sqrt a := by linarith only [hlog_Q4, hlog_T]
      have hgap : c_ZFR / (2 * (nE : ℝ) * Real.sqrt a) ≤ 1 - ρ.re := by
        have hlog_pos : 0 < Real.log (Q * (|ρ.im| + 3) ^ nE) := by
          refine Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) ?_)
          have h3 : (3 : ℝ) ≤ (|ρ.im| + 3) ^ nE :=
            (by linarith [abs_nonneg ρ.im] : (3 : ℝ) ≤ |ρ.im| + 3).trans
              (le_self_pow₀ (by linarith [abs_nonneg ρ.im]) hnE_ne)
          exact h3.trans (le_mul_of_one_le_left (by positivity) hQ1)
        exact (div_le_div_of_nonneg_left hcZFR.le hlog_pos hlog_bd).trans hz_bd
      have hre_aX : ρ.re * a_X ≤ 1 + a - 2 * c * Real.sqrt a := by
        have hre1 : ρ.re ≤ 1 - c_ZFR / (2 * (nE : ℝ) * Real.sqrt a) := by linarith
        have ha_sqrt : a / Real.sqrt a = Real.sqrt a := by
          rw [div_eq_iff (by positivity : Real.sqrt a ≠ 0),
            Real.mul_self_sqrt (by linarith only [ha9])]
        have hc_le : 2 * c * Real.sqrt a ≤ (c_ZFR / (2 * (nE : ℝ) * Real.sqrt a)) * a := by
          have hne_pos : (0 : ℝ) < (nE : ℝ) := by positivity
          have hc4 : 4 * c ≤ c_ZFR / (2 * (nE : ℝ)) := by
            calc 4 * c ≤ 4 * (c_ZFR / (8 * (nE : ℝ))) := by gcongr
              _ = c_ZFR / (2 * (nE : ℝ)) := by field_simp [hne_pos.ne']; ring
          calc 2 * c * Real.sqrt a ≤ (c_ZFR / (2 * (nE : ℝ))) * Real.sqrt a := by
                gcongr; linarith
            _ = (c_ZFR / (2 * (nE : ℝ) * Real.sqrt a)) * a := by
                field_simp [hne_pos.ne', (by positivity : Real.sqrt a ≠ 0)]
                exact Real.sq_sqrt (by linarith only [ha9])
        have hmul1 : ρ.re * a_X ≤ (1 - c_ZFR / (2 * (nE : ℝ) * Real.sqrt a)) * a_X :=
          mul_le_mul_of_nonneg_right hre1 (by linarith only [haX_ge1])
        have hmul2 : (1 - c_ZFR / (2 * (nE : ℝ) * Real.sqrt a)) * a_X ≤
            a + η - (c_ZFR / (2 * (nE : ℝ) * Real.sqrt a)) * a := by
          rw [haX_eq, sub_mul, one_mul, mul_add]
          have hpos_term : 0 ≤ (c_ZFR / (2 * (nE : ℝ) * Real.sqrt a)) * η := by positivity
          linarith
        linarith
      calc Real.exp (ρ.re * a_X)
          ≤ Real.exp (1 + a - 2 * c * Real.sqrt a) := Real.exp_le_exp.mpr hre_aX
        _ = Real.exp 1 * Real.exp a * Real.exp (-(2 * c) * Real.sqrt a) := by
            simp only [← Real.exp_add]; congr 1; ring
        _ = M₂ := by rw [show Real.exp a = x by rw [ha]; exact Real.exp_log (by linarith only [hx])]
    have hs₂p_le := sum_zeros_side_le χ hCLO hδ0 hδ1 haX_ge1 hδαX hη_pos hM₂_nn le_rfl
      (Or.inl rfl) hBand (S := s₂.filter fun ρ : ℂ ↦ 0 < ρ.im) fun ρ hρ ↦ by
        obtain ⟨hρ2, him_pos⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hρg, him_lo, _⟩ := Finset.mem_filter.mp hρ2
        have him_gt : 1 < 1 * ρ.im := by rwa [one_mul, ← abs_of_pos him_pos]
        exact ⟨(Finset.mem_filter.mp hρg).2.1, him_gt.le, him_gt, hexp_M₂ ρ hρ2⟩
    have hs₂n_le := sum_zeros_side_le χ hCLO hδ0 hδ1 haX_ge1 hδαX hη_pos hM₂_nn le_rfl
      (Or.inr rfl) hBand (S := s₂.filter fun ρ : ℂ ↦ ¬ 0 < ρ.im) fun ρ hρ ↦ by
        obtain ⟨hρ2, him_npos⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hρg, him_lo, _⟩ := Finset.mem_filter.mp hρ2
        have him_gt : 1 < (-1) * ρ.im := by
          rw [neg_one_mul, ← abs_of_nonpos (not_lt.mp him_npos)]; exact him_lo
        exact ⟨(Finset.mem_filter.mp hρg).2.1, him_gt.le, him_gt, hexp_M₂ ρ hρ2⟩
    have hM₂_div : M₂ / η = Real.exp 1 * x * Real.exp (-c * Real.sqrt a) := by
      dsimp only [M₂, η]
      rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc (Real.exp 1 * x), ← Real.exp_add]
      congr 2; ring
    rw [← Finset.sum_filter_add_sum_filter_not s₂ (fun ρ : ℂ ↦ 0 < ρ.im)]
    refine (add_le_add hs₂p_le hs₂n_le).trans_eq ?_
    rw [Real.one_rpow, mul_one, show 24 * M₂ / η = 24 * (M₂ / η) by ring, hM₂_div]; ring
  have hs₃_le : ∑ ρ ∈ s₃, a_X * ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
        bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))‖ ≤
      (48 * Real.exp 1 * C_LO * (Real.log Q + 8 * (nE : ℝ)) *
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) * x * Real.exp (-c * Real.sqrt a) := by
    set M₃ : ℝ := Real.exp 1 * x
    have hM₃_nn : 0 ≤ M₃ := by positivity
    have hexp_M₃ : ∀ ρ ∈ s₃, Real.exp (ρ.re * a_X) ≤ M₃ := fun ρ hρ ↦ by
      have hcs' := (mem_criticalStrip_iff ρ).mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2.1
      have hmul : ρ.re * a_X ≤ 1 + a := by
        calc ρ.re * a_X ≤ 1 * a_X :=
              mul_le_mul_of_nonneg_right hcs'.2.le (by linarith only [haX_ge1])
          _ = a + η := by rw [one_mul, haX_eq]
          _ ≤ 1 + a := by linarith only [hη_le]
      calc Real.exp (ρ.re * a_X) ≤ Real.exp (1 + a) := Real.exp_le_exp.mpr hmul
        _ = Real.exp 1 * Real.exp a := Real.exp_add 1 a
        _ = M₃ := by rw [show Real.exp a = x by rw [ha]; exact Real.exp_log (by linarith only [hx])]
    have hs₃p_le := sum_zeros_side_le χ hCLO hδ0 hδ1 haX_ge1 hδαX hη_pos hM₃_nn hT_cut
      (Or.inl rfl) hBand (S := s₃.filter fun ρ : ℂ ↦ 0 < ρ.im) fun ρ hρ ↦ by
        obtain ⟨hρ3, him_pos⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hρg, him_gt⟩ := Finset.mem_filter.mp hρ3
        have hT_gt : T_cut < 1 * ρ.im := by rw [one_mul, ← abs_of_pos him_pos]; exact him_gt
        exact ⟨(Finset.mem_filter.mp hρg).2.1, hT_gt.le, hT_cut.trans_lt hT_gt, hexp_M₃ ρ hρ3⟩
    have hs₃n_le := sum_zeros_side_le χ hCLO hδ0 hδ1 haX_ge1 hδαX hη_pos hM₃_nn hT_cut
      (Or.inr rfl) hBand (S := s₃.filter fun ρ : ℂ ↦ ¬ 0 < ρ.im) fun ρ hρ ↦ by
        obtain ⟨hρ3, him_npos⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hρg, him_gt⟩ := Finset.mem_filter.mp hρ3
        have hT_gt : T_cut < (-1) * ρ.im := by
          rw [neg_one_mul, ← abs_of_nonpos (not_lt.mp him_npos)]; exact him_gt
        exact ⟨(Finset.mem_filter.mp hρg).2.1, hT_gt.le, hT_cut.trans_lt hT_gt, hexp_M₃ ρ hρ3⟩
    have hM₃_bd : (M₃ / η) * T_cut ^ (-(1 / 4 : ℝ)) ≤
        Real.exp 1 * x * Real.exp (-c * Real.sqrt a) := by
      have hT_rpow : T_cut ^ (-(1 / 4 : ℝ)) = Real.exp (-(1 / 4 : ℝ) * Real.sqrt a) := by
        dsimp only [T_cut]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
      have hexp_mul : (M₃ / η) * T_cut ^ (-(1 / 4 : ℝ)) =
          Real.exp 1 * x * Real.exp ((c - 1 / 4) * Real.sqrt a) := by
        dsimp only [M₃, η]
        rw [hT_rpow, div_eq_mul_inv, ← Real.exp_neg, mul_assoc (Real.exp 1 * x), ← Real.exp_add]
        congr 2; ring
      rw [hexp_mul]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith only [hc_16]) (Real.sqrt_nonneg a)))
        (by positivity)
    rw [← Finset.sum_filter_add_sum_filter_not s₃ (fun ρ : ℂ ↦ 0 < ρ.im)]
    calc _ ≤ 2 * ((24 * M₃ / η) * C_LO * (Real.log Q + 8 * (nE : ℝ)) *
            (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) * T_cut ^ (-(1 / 4 : ℝ))) := by linarith
      _ = 48 * ((M₃ / η) * T_cut ^ (-(1 / 4 : ℝ))) * C_LO * (Real.log Q + 8 * (nE : ℝ)) *
            (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ 48 * (Real.exp 1 * x * Real.exp (-c * Real.sqrt a)) * C_LO *
            (Real.log Q + 8 * (nE : ℝ)) *
            (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = (48 * Real.exp 1 * C_LO * (Real.log Q + 8 * (nE : ℝ)) *
            (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) * x *
            Real.exp (-c * Real.sqrt a) := by ring
  dsimp only [Q, nE]; exact (add_le_add (add_le_add hs₁_le hs₂_le) hs₃_le).trans_eq (by ring)

/-- Effective Prime Number Theorem for any ray class character `χ : RayClassCharacter 𝔪` over a
number field `E`: `∑_{n ≤ x} rayClassLogDerivCoeff χ n = 1_{χ=1} x + O(x exp(-c √(log x)))`. -/
theorem exists_abs_rayClassLogDeriv_sum_sub_le (E : Type) [Field E] [NumberField E]
    {𝔪 : Modulus E} (χ : RayClassCharacter 𝔪) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassLogDerivCoeff χ n) -
        ({1} : Set (RayClassCharacter 𝔪)).indicator (fun _ ↦ (x : ℂ)) χ‖ ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  classical
  obtain ⟨_, _, ⟨c_ZFR, hcZFR, C_LO, hCLO, hZFR⟩, _, hExp, _, _⟩ :=
    heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}
  obtain ⟨hBand0, hL_info, exc, hexc, hzfr⟩ := hZFR E 𝔪
  obtain ⟨_, hOrig, hLogDeriv0⟩ := hL_info χ
  obtain ⟨c_pnt, C_pnt, hc_pnt, hC_pnt, hPNT⟩ := Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log
  set Q : ℝ := (modulusAnalyticConductor E 𝔪 : ℝ)
  set nE : ℕ := Module.finrank ℚ E
  have hQ1 : 1 ≤ Q := Nat.one_le_cast.mpr (one_le_modulusAnalyticConductor E 𝔪)
  have hnE_ne : nE ≠ 0 := Module.finrank_pos.ne'
  have hdiscr_le := NumberField.Chebotarev.discr_mul_primitive_conductor_le_modulusConductor χ
  have hdiscr_ge : (1 : ℝ) ≤ (NumberField.discr E).natAbs *
      Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart := by
    exact_mod_cast Nat.mul_pos
      (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero E)))
      (Ideal.absNorm_pos_of_nonZeroDivisors ⟨_, mem_nonZeroDivisors_of_ne_zero
        (PrimitiveRayClassCharacter.of χ).conductor.finitePart_ne_zero⟩)
  have hlog_d_le := Real.log_le_log (by linarith) hdiscr_le
  have hBand : ∀ t : ℝ, (rayClassBandZeroCount χ t 1 : ℝ) ≤
      C_LO * (Real.log Q + (nE : ℝ) * Real.log (|t| + 3)) := fun t ↦
    (hBand0 χ t).trans (mul_le_mul_of_nonneg_left (add_le_add hlog_d_le le_rfl) hCLO.le)
  have hLogDeriv : ∀ t : ℝ, ‖-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
      rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
      C_LO * (Real.log Q + (nE : ℝ) * Real.log (|t| + 3)) := fun t ↦
    (hLogDeriv0 t).trans (mul_le_mul_of_nonneg_left (add_le_add hlog_d_le le_rfl) hCLO.le)
  have hQ4 : 4 ≤ Q * (4 : ℝ) ^ nE := by
    have h4pow : (4 : ℝ) ≤ (4 : ℝ) ^ nE := le_self_pow₀ (by norm_num) hnE_ne
    nlinarith
  have hlogQ4_pos : 0 < Real.log (Q * (4 : ℝ) ^ nE) := Real.log_pos (by linarith)
  have hc_exc_ex : ∃ c_exc : ℝ, 0 < c_exc ∧ c_exc ≤ 1 ∧
      ∀ β₁ : ℝ, (∃ χ₁, exc = some (χ₁, β₁)) → c_exc ≤ 1 - β₁ := by
    rcases exc with _ | ⟨χ₁, β₁⟩
    · exact ⟨1 / 2, by norm_num, by norm_num, by rintro _ ⟨_, h⟩; cases h⟩
    · obtain ⟨_, _, hβ₁, _, _⟩ := hexc χ₁ β₁ rfl
      refine ⟨min (1 - β₁) (1 / 2), lt_min (by linarith) (by norm_num),
        (min_le_right _ _).trans (by norm_num), fun β' ⟨χ', h'⟩ ↦ ?_⟩
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      exact min_le_left _ _
  obtain ⟨c_exc, hc_exc, hc_exc_le1, hc_exc_sub⟩ := hc_exc_ex
  set γ₀ : ℝ := min c_exc (c_ZFR / Real.log (Q * (4 : ℝ) ^ nE))
  have hγ₀_pos : 0 < γ₀ := lt_min hc_exc (div_pos hcZFR hlogQ4_pos)
  have hγ₀_le1 : γ₀ ≤ 1 := (min_le_left _ _).trans hc_exc_le1
  have hzero_small : ∀ ρ : ℂ, ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 → |ρ.im| ≤ 1 →
      γ₀ ≤ 1 - ρ.re := fun ρ hcs hz him ↦ by
    by_cases hmatch : exc = some (χ, ρ.re) ∧ ρ.im = 0
    · exact (min_le_left _ _).trans (hc_exc_sub ρ.re ⟨χ, hmatch.1⟩)
    · have hz0 := hzfr χ ρ hcs hz (not_and_or.mp hmatch)
      have hlog_le : Real.log (Q * (|ρ.im| + 3) ^ nE) ≤ Real.log (Q * (4 : ℝ) ^ nE) :=
        Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) nE) (by positivity))
      have h3pow : (3 : ℝ) ≤ (|ρ.im| + 3) ^ nE :=
        (by linarith [abs_nonneg ρ.im] : (3 : ℝ) ≤ |ρ.im| + 3).trans
          (le_self_pow₀ (by linarith [abs_nonneg ρ.im]) hnE_ne)
      have h3Q : 3 ≤ Q * (|ρ.im| + 3) ^ nE := by nlinarith
      exact (min_le_right _ _).trans
        ((div_le_div_of_nonneg_left hcZFR.le (Real.log_pos (by linarith)) hlog_le).trans hz0)
  set c : ℝ := min (1 / 16) (min (c_ZFR / (8 * (nE : ℝ))) (min (γ₀ / 2) (c_pnt / 2)))
  have hc_pos : 0 < c :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hc_16 : c ≤ 1 / 16 := min_le_left _ _
  have hc_ZFR : c ≤ c_ZFR / (8 * (nE : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hc_γ₀ : c ≤ γ₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc_pnt' : c ≤ c_pnt / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set A₀ : ℝ := max 9 (max ((Real.log (Q * (4 : ℝ) ^ nE) / (nE : ℝ)) ^ 2) ((Real.log 6 / c) ^ 2))
  set X₀ : ℝ := Real.exp A₀
  have hA₀_ge : 9 ≤ A₀ := le_max_left _ _
  set C_band : ℝ := C_LO * (Real.log Q + (nE : ℝ) * Real.log 4) * Real.exp 1 * (4 / γ₀)
  set C_side : ℝ := 48 * Real.exp 1 * C_LO * (Real.log Q + 8 * (nE : ℝ)) *
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))
  set C_cont : ℝ := 4 * (2 * Real.pi)⁻¹ * C_LO * (8 * Real.log Q + 32 * (nE : ℝ)) *
    (∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)))
  set C_big : ℝ := (nE : ℝ) * (2 + 2 * Real.exp 1 * C_pnt) + 3 + Real.exp 1 +
    C_band + 2 * C_side + 2 * (nE : ℝ) + C_cont
  have hC_big_pos : 0 < C_big := by
    have htsum_nn : 0 ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hint_nn : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ1
    dsimp only [C_big, C_band, C_side, C_cont]; positivity [Real.pi_pos, hγ₀_pos]
  set C_small : ℝ := ((nE : ℝ) * Chebyshev.psi X₀ + X₀) * Real.exp (c * Real.sqrt A₀) / 2
  set C : ℝ := max C_big (C_small + 1)
  refine ⟨c, C, hc_pos, lt_of_lt_of_le (by positivity [Real.exp_pos (c * Real.sqrt A₀)])
    (le_max_right _ _), fun x hx ↦ ?_⟩
  have hind_x : ({1} : Set (RayClassCharacter 𝔪)).indicator (fun _ ↦ (x : ℂ)) χ =
      if χ = 1 then (x : ℂ) else 0 := by by_cases hχ : χ = 1 <;> simp [hχ]
  rw [hind_x]
  by_cases hbig : X₀ ≤ x
  · set a : ℝ := Real.log x
    have ha_ge : A₀ ≤ a := by rw [← Real.log_exp A₀]; exact Real.log_le_log (Real.exp_pos _) hbig
    have ha9 : 9 ≤ a := hA₀_ge.trans ha_ge
    have hsqrta3 : 3 ≤ Real.sqrt a :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)).symm.trans_le
        (Real.sqrt_le_sqrt (by norm_num; linarith))
    have hsqrta_le : Real.sqrt a ≤ a / 3 := by
      have hsq := mul_le_mul_of_nonneg_left hsqrta3 (Real.sqrt_nonneg a)
      rw [Real.mul_self_sqrt (by linarith)] at hsq; linarith
    set η : ℝ := Real.exp (-c * Real.sqrt a)
    have hη_pos : 0 < η := Real.exp_pos _
    have hη_le : η ≤ 1 / 6 := by
      have h1 : Real.log 6 / c ≤ Real.sqrt a :=
        (Real.sqrt_sq (div_nonneg (Real.log_nonneg (by norm_num)) hc_pos.le)).symm.trans_le
          (Real.sqrt_le_sqrt (((le_max_right _ _).trans (le_max_right _ _)).trans ha_ge))
      have h2 : Real.log 6 ≤ c * Real.sqrt a :=
        ((div_le_iff₀ hc_pos).mp h1).trans_eq (mul_comm _ _)
      rw [show η = (Real.exp (c * Real.sqrt a))⁻¹ by dsimp only [η]; rw [← Real.exp_neg]; ring_nf,
        show (1 / 6 : ℝ) = (6 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by rw [← Real.exp_log (by norm_num : (0 : ℝ) < 6)]; gcongr)
    set X : ℝ := x * Real.exp η
    have hX_ge : x ≤ X := le_mul_of_one_le_right (by linarith) (Real.one_le_exp hη_pos.le)
    have hX_gt1 : 1 < X := lt_of_lt_of_le (by linarith) hX_ge
    set a_X : ℝ := Real.log X
    have haX_eq : a_X = a + η := by
      dsimp only [a_X, X, a]; rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    have haX_ge1 : 1 ≤ a_X := by linarith
    set δ : ℝ := η / a_X
    have hδ0 : 0 < δ := div_pos hη_pos (by linarith)
    have hδ1 : δ < 1 / 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have hδαX : δ * a_X = η := by dsimp only [δ]; exact div_mul_cancel₀ η (by linarith)
    have hadm : IsAdmissibleContourWeight (trapWeight δ) :=
      isAdmissibleContourWeight_trapWeight hδ0 hδ1
    obtain ⟨hSumm, hInt, hFormula⟩ := hExp E 𝔪 χ hadm hX_gt1
    have hFormula' := congrArg ((a_X : ℂ) * ·) hFormula
    have haXc_ne : (a_X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    rw [← mul_assoc, mul_inv_cancel₀ haXc_ne, one_mul] at hFormula'
    have hLHS_diff : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassLogDerivCoeff χ n) -
        ∑ᶠ n : ℕ, rayClassLogDerivCoeff χ n *
          (trapWeight δ (Real.log (n : ℝ) / a_X) : ℂ)‖ ≤
        (nE : ℝ) * (Chebyshev.psi X - Chebyshev.psi x) := by
      have hsupp : Function.support (fun n : ℕ ↦ rayClassLogDerivCoeff χ n *
          (trapWeight δ (Real.log (n : ℝ) / a_X) : ℂ)) ⊆
          (Finset.Icc 1 ⌊X⌋₊ : Set ℕ) := fun n hn ↦ by
        rw [Function.mem_support] at hn; rw [Finset.mem_coe, Finset.mem_Icc]
        have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp [hadm.apply_zero])
        have hmem : Real.log (n : ℝ) / a_X ∈ Set.Icc 0 1 := by
          by_contra hnot; exact hn (by simp [trapWeight_eq_zero_of_notMem hδ0 hnot])
        refine ⟨Nat.pos_of_ne_zero hn0, Nat.le_floor ?_⟩
        rw [← Real.exp_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)),
          show X = Real.exp a_X from (Real.exp_log (by linarith)).symm]
        exact Real.exp_le_exp.mpr ((div_le_iff₀ (by linarith)).mp hmem.2 |>.trans_eq (one_mul _))
      rw [finsum_eq_sum_of_support_subset _ hsupp,
        finset_sum_Icc_eq_add_Ioc _ (Nat.floor_mono hX_ge)]
      have hmid_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassLogDerivCoeff χ n *
          (trapWeight δ (Real.log (n : ℝ) / a_X) : ℂ) =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassLogDerivCoeff χ n := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
        rcases eq_or_lt_of_le hn1 with rfl | hn2
        · have h10 : rayClassLogDerivCoeff χ 1 = 0 :=
            norm_eq_zero.mp (le_antisymm ((norm_rayClassLogDerivCoeff_le E χ 1).trans
              (by simp [ArithmeticFunction.vonMangoldt_apply_one])) (norm_nonneg _))
          simp [h10]
        · have hlogn_lo : η ≤ Real.log (n : ℝ) := by
            have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
            have hlog2 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
              (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
                (Real.log_le_log (by norm_num) h2)
            linarith
          have hlogn_hi : Real.log (n : ℝ) ≤ a := Real.log_le_log (by positivity)
            ((Nat.cast_le.mpr hnx).trans (Nat.floor_le (by linarith)))
          have hmem : Real.log (n : ℝ) / a_X ∈ Set.Icc δ (1 - δ) := by
            refine ⟨(le_div_iff₀ (by linarith only [haX_ge1])).mpr (hδαX ▸ hlogn_lo),
              (div_le_iff₀ (by linarith only [haX_ge1])).mpr ?_⟩
            rw [sub_mul, one_mul, hδαX, haX_eq, add_sub_cancel_right]; exact hlogn_hi
          rw [trapWeight_eq_mid hδ0 hmem, Complex.ofReal_one, mul_one]
      rw [hmid_eq, sub_add_cancel_left, norm_neg]
      calc ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊X⌋₊, rayClassLogDerivCoeff χ n *
            (trapWeight δ (Real.log (n : ℝ) / a_X) : ℂ)‖
          ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊X⌋₊, ‖rayClassLogDerivCoeff χ n *
              (trapWeight δ (Real.log (n : ℝ) / a_X) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊X⌋₊, (nE : ℝ) * ArithmeticFunction.vonMangoldt n := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (trapWeight_nonneg δ _)]
            exact (mul_le_mul (norm_rayClassLogDerivCoeff_le E χ n) (trapWeight_le_one δ _)
              (trapWeight_nonneg _ _)
              (mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)).trans_eq
              (mul_one _)
        _ = (nE : ℝ) * (Chebyshev.psi X - Chebyshev.psi x) := by
            rw [← Finset.mul_sum]; congr 1
            have hioc (m : ℕ) : Finset.Ioc 0 m = Finset.Icc 1 m := by ext k; simp; omega
            rw [Chebyshev.psi, Chebyshev.psi, hioc, hioc,
              finset_sum_Icc_eq_add_Ioc _ (Nat.floor_mono hX_ge)]; ring
    have hψ_diff : Chebyshev.psi X - Chebyshev.psi x ≤
        (2 + 2 * Real.exp 1 * C_pnt) * x * Real.exp (-c * Real.sqrt a) := by
      have hX_err := hPNT X (by linarith)
      have hx_err := hPNT x hx
      have hlogX_ge : a ≤ Real.log X := Real.log_le_log (by linarith) hX_ge
      have hexp_c : Real.exp (-c_pnt * Real.sqrt (Real.log X)) ≤
          Real.exp (-c * Real.sqrt a) := Real.exp_le_exp.mpr (by
        have h1 := mul_le_mul_of_nonneg_right (by linarith : c ≤ c_pnt) (Real.sqrt_nonneg a)
        have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogX_ge) hc_pnt.le
        linarith)
      have hexp_cx : Real.exp (-c_pnt * Real.sqrt a) ≤ Real.exp (-c * Real.sqrt a) :=
        Real.exp_le_exp.mpr (by
          have h1 := mul_le_mul_of_nonneg_right (by linarith : c ≤ c_pnt) (Real.sqrt_nonneg a)
          linarith)
      have hX_le : X ≤ Real.exp 1 * x := by
        dsimp only [X]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith only [hη_le])) (by linarith only [hx])
      have hX_sub : X - x ≤ 2 * x * η := by
        have hexpη : Real.exp η - 1 ≤ 2 * η := by
          have h1 : 1 - η ≤ Real.exp (-η) := by linarith only [Real.add_one_le_exp (-η), hη_le]
          have h2 : Real.exp η ≤ (1 - η)⁻¹ := by
            rw [← inv_inv (Real.exp η), ← Real.exp_neg]
            exact inv_anti₀ (by linarith only [hη_le]) h1
          have h3 : (1 - η)⁻¹ ≤ 1 + 2 * η := by
            rw [inv_eq_one_div, div_le_iff₀ (by linarith only [hη_le])]
            have hmul3 : (1 + 2 * η) * (1 - η) = 1 + η - 2 * η ^ 2 := by ring
            have h2η_sq : 2 * η ^ 2 ≤ η := by
              rw [sq, ← mul_assoc]
              exact (mul_le_mul_of_nonneg_right (by linarith only [hη_le] : 2 * η ≤ 1)
                hη_pos.le).trans_eq (one_mul η)
            linarith only [hmul3, h2η_sq]
          linarith only [h2, h3]
        have hmul_x : x * (Real.exp η - 1) ≤ x * (2 * η) :=
          mul_le_mul_of_nonneg_left hexpη (by linarith only [hx])
        dsimp only [X]; linarith only [hmul_x]
      have h1 := (abs_le.mp hX_err).2
      have h2 := (abs_le.mp hx_err).1
      calc Chebyshev.psi X - Chebyshev.psi x
          ≤ (X - x) + C_pnt * X * Real.exp (-c_pnt * Real.sqrt (Real.log X)) +
              C_pnt * x * Real.exp (-c_pnt * Real.sqrt a) := by linarith
        _ ≤ 2 * x * η + C_pnt * (Real.exp 1 * x) * Real.exp (-c * Real.sqrt a) +
              C_pnt * x * Real.exp (-c * Real.sqrt a) := by gcongr
        _ ≤ (2 + 2 * Real.exp 1 * C_pnt) * x * Real.exp (-c * Real.sqrt a) := by
            have hle1 : C_pnt * x * Real.exp (-c * Real.sqrt a) ≤
                C_pnt * (Real.exp 1 * x) * Real.exp (-c * Real.sqrt a) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (by linarith only [hx]) (Real.one_le_exp zero_le_one))
                hC_pnt.le) (Real.exp_pos _).le
            dsimp only [η]; linarith only [hle1]
    have hMain_err : ‖(if χ = 1 then (a_X : ℂ) * bilatLaplace (trapWeight δ) (-(a_X : ℂ))
          else 0) - (if χ = 1 then (x : ℂ) else 0)‖ ≤
        (3 + Real.exp 1) * x * Real.exp (-c * Real.sqrt a) := by
      split_ifs with hχ
      · have hm := norm_mul_bilatLaplace_trapWeight_sub_le hx hη_pos hη_le
        dsimp only at hm; rw [← haX_eq, show η / a_X = δ from rfl] at hm
        have hc_a : c * Real.sqrt a ≤ (1 / 16) * (a / 3) :=
          mul_le_mul hc_16 hsqrta_le (Real.sqrt_nonneg a) (by norm_num)
        have hxe : 1 ≤ x * Real.exp (-c * Real.sqrt a) := by
          rw [← Real.exp_log (by linarith only [hx] : 0 < x), ← Real.exp_add]
          exact Real.one_le_exp (by linarith only [ha9, hc_a])
        have h_exp1 : Real.exp η ≤ Real.exp 1 * x * Real.exp (-c * Real.sqrt a) :=
          ((Real.exp_le_exp.mpr (by linarith only [hη_le])).trans
            (le_mul_of_one_le_right (Real.exp_pos 1).le hxe)).trans_eq (mul_assoc _ _ _).symm
        have hsum := add_le_add (le_refl (2 * x * η)) h_exp1
        have h3 : (2 + Real.exp 1) * x * Real.exp (-c * Real.sqrt a) ≤
            (3 + Real.exp 1) * x * Real.exp (-c * Real.sqrt a) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
            (by linarith only [hx])) (Real.exp_pos _).le
        have hstep : 2 * x * η + Real.exp η ≤
            (3 + Real.exp 1) * x * Real.exp (-c * Real.sqrt a) := by
          dsimp only [η] at hsum; linarith only [hsum, h3]
        exact hm.trans hstep
      · rw [sub_self, norm_zero]; positivity
    have hZeros_err : ‖(a_X : ℂ) * ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
          (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
            bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))) ρ‖ ≤
        (C_band + 2 * C_side) * x * Real.exp (-c * Real.sqrt a) :=
      rayClassLogDeriv_zeros_bound E χ hCLO hQ1 hcZFR hnE_ne hlogQ4_pos hγ₀_pos hc_pos hc_16
        hc_ZFR hc_γ₀ hx rfl ha9 hsqrta3 (((le_max_left _ _).trans (le_max_right _ _)).trans ha_ge)
        haX_eq haX_ge1 hδ0 hδ1 hδαX hη_le hBand
        (fun ρ hcs hz him ↦ hzfr χ ρ hcs hz (Or.inr him)) hzero_small hSumm
    have hOrig_err : ‖(a_X : ℂ) * ((analyticOrderNatAt (rayClassHeckeL χ) 0 : ℂ) *
          bilatLaplace (trapWeight δ) 0)‖ ≤ 2 * (nE : ℝ) * x * Real.exp (-c * Real.sqrt a) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg (by linarith only [haX_ge1])]
      have haX_le2 : a_X ≤ 2 * x * Real.exp (-c * Real.sqrt a) := by
        have hc_a : c * Real.sqrt a ≤ (1 / 16) * (a / 3) :=
          mul_le_mul hc_16 hsqrta_le (Real.sqrt_nonneg a) (by norm_num)
        have hexp_le : Real.exp (a / 2) ≤ x * Real.exp (-c * Real.sqrt a) := by
          rw [← Real.exp_log (by linarith only [hx] : 0 < x), ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [ha9, hc_a])
        have haX_le : a_X ≤ 2 * (a / 2 + 1) := by linarith only [haX_eq, hη_le]
        have hstep : 2 * (a / 2 + 1) ≤ 2 * (x * Real.exp (-c * Real.sqrt a)) :=
          mul_le_mul_of_nonneg_left ((Real.add_one_le_exp (a / 2)).trans hexp_le) (by norm_num)
        linarith only [haX_le, hstep]
      have h1 : (analyticOrderNatAt (rayClassHeckeL χ) 0 : ℝ) *
          ‖bilatLaplace (trapWeight δ) 0‖ ≤ (nE : ℝ) * 1 :=
        mul_le_mul (Nat.cast_le.mpr hOrig) (norm_bilatLaplace_trapWeight_zero_le hδ0)
          (norm_nonneg _) (Nat.cast_nonneg _)
      exact (mul_le_mul haX_le2 h1 (by positivity) (by positivity)).trans_eq (by ring)
    have hCont_err : ‖(a_X : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
          (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
              rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
            bilatLaplace (trapWeight δ)
              (-(-1 / 2 + (t : ℂ) * Complex.I) * (a_X : ℂ)))‖ ≤
        C_cont * x * Real.exp (-c * Real.sqrt a) :=
      rayClassLogDeriv_contour_bound χ hCLO hQ1 hx rfl ha9 hc_16 hsqrta_le haX_ge1 hδ0 hδ1
        hδαX hLogDeriv hInt
    have hDecomp : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassLogDerivCoeff χ n) -
          (if χ = 1 then (x : ℂ) else 0) =
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassLogDerivCoeff χ n) -
          ∑ᶠ n : ℕ, rayClassLogDerivCoeff χ n * (trapWeight δ (Real.log (n : ℝ) / a_X) : ℂ)) +
        ((if χ = 1 then (a_X : ℂ) * bilatLaplace (trapWeight δ) (-(a_X : ℂ)) else 0) -
          (if χ = 1 then (x : ℂ) else 0)) -
        (a_X : ℂ) * ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
          (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
            bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))) ρ -
        (a_X : ℂ) * ((analyticOrderNatAt (rayClassHeckeL χ) 0 : ℂ) *
          bilatLaplace (trapWeight δ) 0) +
        (a_X : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
          (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
              rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
            bilatLaplace (trapWeight δ)
              (-(-1 / 2 + (t : ℂ) * Complex.I) * (a_X : ℂ))) := by
      have hind_eq : (a_X : ℂ) * Set.indicator ({1} : Set (RayClassCharacter 𝔪))
            (fun _ ↦ bilatLaplace (trapWeight δ) (-(a_X : ℂ))) χ =
          if χ = 1 then (a_X : ℂ) * bilatLaplace (trapWeight δ) (-(a_X : ℂ)) else 0 := by
        split_ifs with hχ
        · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hχ)]
        · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hχ), mul_zero]
      rw [mul_add, mul_sub, mul_sub, hind_eq] at hFormula'; rw [hFormula']; ring
    rw [hDecomp]
    have htri : ∀ u₁ u₂ u₃ u₄ u₅ : ℂ,
        ‖u₁ + u₂ - u₃ - u₄ + u₅‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ + ‖u₅‖ := fun u₁ u₂ u₃ u₄ u₅ ↦
      (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    have h1 := hLHS_diff.trans (mul_le_mul_of_nonneg_left hψ_diff (Nat.cast_nonneg _))
    have h5 := add_le_add (add_le_add (add_le_add (add_le_add h1 hMain_err) hZeros_err) hOrig_err)
      hCont_err
    have hsum_eq : (nE : ℝ) * ((2 + 2 * Real.exp 1 * C_pnt) * x * Real.exp (-c * Real.sqrt a)) +
        (3 + Real.exp 1) * x * Real.exp (-c * Real.sqrt a) +
        (C_band + 2 * C_side) * x * Real.exp (-c * Real.sqrt a) +
        2 * (nE : ℝ) * x * Real.exp (-c * Real.sqrt a) +
        C_cont * x * Real.exp (-c * Real.sqrt a) = C_big * x * Real.exp (-c * Real.sqrt a) := by
      dsimp only [C_big]; ring
    exact (htri _ _ _ _ _).trans ((h5.trans_eq hsum_eq).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hx])) (Real.exp_pos _).le))
  · push Not at hbig
    have hC_s_nn : 0 ≤ C_small := by
      dsimp only [C_small]; have hψ0 := Chebyshev.psi_nonneg X₀; positivity
    rw [← hind_x]
    exact rayClassLogDeriv_small_x_bound E χ hc_pos hx hbig.le hC_s_nn (le_max_right _ _)

end NumberTheory
