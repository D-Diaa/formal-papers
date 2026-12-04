module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Dynamics.Melnikov.SaddleDichotomy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Hamiltonian Energy Splitting and Melnikov Integral Estimates

This module defines the unperturbed Hamiltonian energy `Dynamics.planarEnergy` and improper
Melnikov integral `Dynamics.melnikovIntegral`, proves transverse section injectivity of the energy
along any linear Poincaré section (`Dynamics.eq_of_planarEnergy_eq_of_mem_section`), derives
first-order bounds on `g` from an `O(ε ^ 2)` expansion `|h c ε u - ε * g c u| ≤ C₃ * ε ^ 2`, and
establishes the quantitative energy-splitting formula and `O(ε * (√ε + ε))` error bound for
perturbed stable and unstable branches.

## Main declarations

* `Dynamics.planarEnergy`, `Dynamics.hasDerivAt_planarEnergy_comp`,
  `Dynamics.lipschitzOn_planarEnergy_closedBall`: Hamiltonian energy and local Lipschitz bound.
* `Dynamics.eq_of_planarEnergy_eq_of_mem_section`: injectivity of `planarEnergy` on a neighborhood
  of `Γ 0` along any linear section `ℓ` transverse to `planarSecondOrderField f (Γ 0)`.
* `Dynamics.melnikovIntegral`, `Dynamics.melnikovIntegral_integrable`,
  `Dynamics.lipschitzOn_melnikovIntegral`: integrability and parameter-Lipschitz regularity of the
  Melnikov integral.
* `Dynamics.energyGap`, `Dynamics.energyGap_splitting_estimate`: exact integral representation and
  quantitative `O(ε * (√ε + ε))` Melnikov splitting approximation.

## References

* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Springer, 1983, §4.5.
* C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Springer, 2006, Ch. 4.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Dynamics

/-! ### Unperturbed Hamiltonian Energy and Local Transverse Injectivity -/

section PlanarEnergy

/-- Unperturbed planar Hamiltonian energy `E₀(z, y) = y ^ 2 / 2 - ∫ t in z_star..z, f t`
normalized so `E₀(z_star, 0) = 0`. -/
noncomputable def planarEnergy (f : ℝ → ℝ) (z_star : ℝ) (u : ℝ × ℝ) : ℝ :=
  u.2 ^ 2 / 2 - ∫ t in z_star..u.1, f t

/-- Definitional expansion of `Dynamics.planarEnergy`. -/
lemma planarEnergy_def (f : ℝ → ℝ) (z_star : ℝ) (u : ℝ × ℝ) :
    planarEnergy f z_star u = u.2 ^ 2 / 2 - ∫ t in z_star..u.1, f t := rfl

/-- The unperturbed Hamiltonian energy vanishes at the saddle `(z_star, 0)`. -/
@[simp]
theorem planarEnergy_saddle (f : ℝ → ℝ) (z_star : ℝ) :
    planarEnergy f z_star (z_star, 0) = 0 := by
  simp [planarEnergy_def]

/-- Differentiability of `z ↦ ∫ t in z_star..z, f t` when `f` is continuous. -/
theorem hasDerivAt_potential {f : ℝ → ℝ} (hf : Continuous f) (z_star z : ℝ) :
    HasDerivAt (fun x ↦ ∫ t in z_star..x, f t) (f z) z :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable z_star z)
    (hf.stronglyMeasurableAtFilter volume (𝓝 z)) hf.continuousAt

/-- `planarEnergy f z_star` is continuous whenever `f` is continuous. -/
theorem continuous_planarEnergy {f : ℝ → ℝ} (hf : Continuous f) (z_star : ℝ) :
    Continuous (planarEnergy f z_star) := by
  refine (Continuous.div_const ((continuous_snd).pow 2) 2).sub ?_
  exact (continuous_iff_continuousAt.2 fun x ↦
    (hasDerivAt_potential hf z_star x).continuousAt).comp continuous_fst

/-- Chain rule for `planarEnergy f z_star` along a forced planar second-order trajectory
`γ'(t) = (γ₂(t), f(γ₁(t)) + force t)`. -/
theorem hasDerivAt_planarEnergy_comp {f : ℝ → ℝ} (hf : Continuous f) (z_star : ℝ)
    {γ : ℝ → ℝ × ℝ} {force : ℝ → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (planarSecondOrderField f (γ t) + (0, force t)) t) :
    HasDerivAt (fun s ↦ planarEnergy f z_star (γ s)) ((γ t).2 * force t) t := by
  have h1 : HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv
      (by simp [planarSecondOrderField_def])
  have h2 : HasDerivAt (fun s ↦ (γ s).2) (f (γ t).1 + force t) t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv
      (by simp [planarSecondOrderField_def])
  have hpot : HasDerivAt (fun s ↦ ∫ x in z_star..(γ s).1, f x) (f (γ t).1 * (γ t).2) t :=
    (hasDerivAt_potential hf z_star (γ t).1).comp (h₂ := fun x ↦ ∫ t in z_star..x, f t)
      t h1
  have hkin : HasDerivAt (fun s ↦ (γ s).2 ^ 2 / 2) ((γ t).2 * (f (γ t).1 + force t)) t := by
    convert (h2.pow 2).div_const 2 using 1; simp; ring
  exact (hkin.sub hpot).congr_deriv (by ring)

/-- Difference of `planarEnergy` in terms of endpoints when `f` is continuous. -/
theorem planarEnergy_sub {f : ℝ → ℝ} (hf : Continuous f) (z_star : ℝ) (u v : ℝ × ℝ) :
    planarEnergy f z_star u - planarEnergy f z_star v =
      (u.2 ^ 2 - v.2 ^ 2) / 2 - ∫ t in v.1..u.1, f t := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable z_star v.1) (hf.intervalIntegrable v.1 u.1)
  simp only [planarEnergy_def]; linarith

/-- Local Lipschitz estimate for `planarEnergy f z_star` on any closed ball around `p₀`. -/
theorem exists_lipschitz_planarEnergy_closedBall {f : ℝ → ℝ} (hf : Continuous f)
    (z_star : ℝ) (p₀ : ℝ × ℝ) (R : ℝ) :
    ∃ C_E > 0, ∀ u ∈ closedBall p₀ R, ∀ v ∈ closedBall p₀ R,
      |planarEnergy f z_star u - planarEnergy f z_star v| ≤ C_E * ‖u - v‖ := by
  have hfc : ContinuousOn f (Icc (p₀.1 - max R 0) (p₀.1 + max R 0)) := hf.continuousOn
  obtain ⟨M_f, hM_f⟩ := (isCompact_Icc.image_of_continuousOn hfc).isBounded.exists_norm_le
  let B_f : ℝ := max M_f 0
  let B_y : ℝ := ‖p₀‖ + max R 0
  let C_E : ℝ := B_y + B_f + 1
  refine ⟨C_E, by positivity, fun u hu v hv ↦ ?_⟩
  rw [planarEnergy_sub hf z_star u v]
  have hu_le : ‖u‖ ≤ B_y := calc
    ‖u‖ ≤ ‖p₀‖ + ‖u - p₀‖ := norm_le_norm_add_norm_sub' u p₀
    _ ≤ ‖p₀‖ + max R 0 := by gcongr; exact (mem_closedBall_iff_norm.1 hu).trans (le_max_left R 0)
  have hv_le : ‖v‖ ≤ B_y := calc
    ‖v‖ ≤ ‖p₀‖ + ‖v - p₀‖ := norm_le_norm_add_norm_sub' v p₀
    _ ≤ ‖p₀‖ + max R 0 := by gcongr; exact (mem_closedBall_iff_norm.1 hv).trans (le_max_left R 0)
  have hy_bd : |(u.2 ^ 2 - v.2 ^ 2) / 2| ≤ B_y * ‖u - v‖ := by
    rw [show (u.2 ^ 2 - v.2 ^ 2) / 2 = ((u.2 + v.2) / 2) * (u.2 - v.2) by ring, abs_mul]
    have hsum : |(u.2 + v.2) / 2| ≤ B_y := by
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      linarith [(abs_add_le u.2 v.2).trans (add_le_add
        ((le_max_right _ _).trans hu_le) ((le_max_right _ _).trans hv_le))]
    exact mul_le_mul hsum (le_max_right _ _) (abs_nonneg _) (by positivity)
  have hf_bd : ∀ t ∈ uIcc v.1 u.1, ‖f t‖ ≤ B_f := fun t ht ↦ by
    have hu1 : |u.1 - p₀.1| ≤ max R 0 := (le_max_left _ _).trans
      ((mem_closedBall_iff_norm.1 hu).trans (le_max_left _ _))
    have hv1 : |v.1 - p₀.1| ≤ max R 0 := (le_max_left _ _).trans
      ((mem_closedBall_iff_norm.1 hv).trans (le_max_left _ _))
    have ht_mem : t ∈ Icc (p₀.1 - max R 0) (p₀.1 + max R 0) := by
      have hmin : p₀.1 - max R 0 ≤ min v.1 u.1 :=
        le_min (by linarith [(abs_le.1 hv1).1]) (by linarith [(abs_le.1 hu1).1])
      have hmax : max v.1 u.1 ≤ p₀.1 + max R 0 :=
        max_le (by linarith [(abs_le.1 hv1).2]) (by linarith [(abs_le.1 hu1).2])
      exact ⟨hmin.trans ht.1, ht.2.trans hmax⟩
    exact (hM_f _ ⟨t, ht_mem, rfl⟩).trans (le_max_left _ _)
  have hint_bd : |∫ t in v.1..u.1, f t| ≤ B_f * ‖u - v‖ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := v.1) (b := u.1)
      (C := B_f) (fun t ht ↦ hf_bd t (uIoc_subset_uIcc ht))
    rw [Real.norm_eq_abs] at h1
    have h_fst : |u.1 - v.1| ≤ ‖u - v‖ := le_max_left _ _
    exact h1.trans (mul_le_mul_of_nonneg_left h_fst (le_max_right _ _))
  calc |(u.2 ^ 2 - v.2 ^ 2) / 2 - ∫ t in v.1..u.1, f t|
      ≤ |(u.2 ^ 2 - v.2 ^ 2) / 2| + |∫ t in v.1..u.1, f t| := abs_sub _ _
    _ ≤ B_y * ‖u - v‖ + B_f * ‖u - v‖ := add_le_add hy_bd hint_bd
    _ ≤ C_E * ‖u - v‖ := by
        have : B_y + B_f ≤ C_E := by dsimp [C_E]; linarith
        nlinarith [norm_nonneg (u - v)]

/-- **Transverse section injectivity of Hamiltonian energy**: on a sufficiently small ball around
`u₀`, if `ℓ (planarSecondOrderField f u₀) ≠ 0`, then `planarEnergy f z_star` is strictly monotone
along every linear slice `{u | ℓ u = ℓ₀}` inside that ball. Hence `planarEnergy f z_star u₁ =
planarEnergy f z_star u₂` and `ℓ u₁ = ℓ u₂` force `u₁ = u₂`. -/
theorem exists_radius_eq_of_planarEnergy_eq {f : ℝ → ℝ} (hf : Continuous f) (z_star : ℝ)
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (u₀ : ℝ × ℝ) (htrans : ℓ (planarSecondOrderField f u₀) ≠ 0) :
    ∃ δ_E > 0, ∀ u₁ ∈ closedBall u₀ δ_E, ∀ u₂ ∈ closedBall u₀ δ_E,
      ℓ u₁ = ℓ u₂ → planarEnergy f z_star u₁ = planarEnergy f z_star u₂ → u₁ = u₂ := by
  let m : ℝ := |ℓ (planarSecondOrderField f u₀)|
  have hm : 0 < m := abs_pos.2 htrans
  have hcont_lV : Continuous (fun x ↦ ℓ (planarSecondOrderField f x)) :=
    ℓ.continuous.comp ((continuous_snd).prodMk (hf.comp continuous_fst))
  obtain ⟨δ_E, hδ_E, hball⟩ :=
    Metric.continuousAt_iff.1 hcont_lV.continuousAt (m / 2) (by positivity)
  refine ⟨δ_E / 2, half_pos hδ_E, fun u₁ hu₁ u₂ hu₂ hℓeq hEeq ↦ ?_⟩
  let a : ℝ := ℓ (1, 0)
  let b : ℝ := ℓ (0, 1)
  have hℓ_coord : ∀ x : ℝ × ℝ, ℓ x = a * x.1 + b * x.2 := fun ⟨x₁, x₂⟩ ↦ by
    have hsm : (x₁, x₂) = x₁ • (1, 0) + x₂ • (0, 1) := by ext <;> simp
    conv_lhs => rw [hsm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm x₁,
      mul_comm x₂]
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle; push Not at hle
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    apply htrans; rw [hℓ_coord, ha0, hb0]; simp
  let s : ℝ := (a * (u₂.2 - u₁.2) - b * (u₂.1 - u₁.1)) / (a ^ 2 + b ^ 2)
  have hsub1 : u₂.1 - u₁.1 = -s * b := by
    have hdiff : a * (u₂.1 - u₁.1) + b * (u₂.2 - u₁.2) = 0 := by
      have h := congrArg (· - ℓ u₁) hℓeq
      rw [hℓ_coord u₂, hℓ_coord u₁, sub_self] at h
      linarith
    dsimp [s]; field_simp; linear_combination a * hdiff
  have hsub2 : u₂.2 - u₁.2 = s * a := by
    have hdiff : a * (u₂.1 - u₁.1) + b * (u₂.2 - u₁.2) = 0 := by
      have h := congrArg (· - ℓ u₁) hℓeq
      rw [hℓ_coord u₂, hℓ_coord u₁, sub_self] at h
      linarith
    dsimp [s]; field_simp; linear_combination b * hdiff
  let φ : ℝ → ℝ := fun θ ↦ planarEnergy f z_star (u₁ + θ • (u₂ - u₁))
  have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ
      (s * ℓ (planarSecondOrderField f (u₁ + θ • (u₂ - u₁)))) θ := fun θ ↦ by
    let γ : ℝ → ℝ × ℝ := fun r ↦ u₁ + r • (u₂ - u₁)
    have hγ_d : HasDerivAt γ (u₂ - u₁) θ :=
      ((hasDerivAt_const θ u₁).add ((hasDerivAt_id θ).smul_const (u₂ - u₁))).congr_deriv (by simp)
    have h1 : HasDerivAt (fun r ↦ (γ r).1) (u₂.1 - u₁.1) θ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hγ_d
    have h2 : HasDerivAt (fun r ↦ (γ r).2) (u₂.2 - u₁.2) θ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hγ_d
    have hpot : HasDerivAt (fun r ↦ ∫ t in z_star..(γ r).1, f t)
        (f (γ θ).1 * (u₂.1 - u₁.1)) θ :=
      (hasDerivAt_potential hf z_star (γ θ).1).comp (h₂ := fun x ↦ ∫ t in z_star..x, f t) θ h1
    have hkin : HasDerivAt (fun r ↦ (γ r).2 ^ 2 / 2) ((γ θ).2 * (u₂.2 - u₁.2)) θ := by
      convert ((h2.pow 2).div_const 2) using 1; simp; ring
    exact (hkin.sub hpot).congr_deriv (by
      rw [hℓ_coord, planarSecondOrderField_apply, hsub1, hsub2]; ring)
  have hφ_sign : (∀ θ ∈ Icc (0 : ℝ) 1, |s| * (m / 2) ≤ |deriv φ θ|) := fun θ hθ ↦ by
    have hmem : u₁ + θ • (u₂ - u₁) ∈ closedBall u₀ (δ_E / 2) :=
      (convex_closedBall u₀ (δ_E / 2)).add_smul_sub_mem hu₁ hu₂ hθ
    have hd_lt : dist (u₁ + θ • (u₂ - u₁)) u₀ < δ_E :=
      (mem_closedBall.1 hmem).trans_lt (half_lt_self hδ_E)
    have hnear := hball hd_lt
    rw [Real.dist_eq, abs_lt] at hnear
    have hmag : m / 2 ≤ |ℓ (planarSecondOrderField f (u₁ + θ • (u₂ - u₁)))| := by
      rcases abs_cases (ℓ (planarSecondOrderField f u₀)) with ⟨_, hpos⟩ | ⟨_, hneg⟩
      · have : m / 2 ≤ ℓ (planarSecondOrderField f (u₁ + θ • (u₂ - u₁))) := by linarith
        exact this.trans (le_abs_self _)
      · have : ℓ (planarSecondOrderField f (u₁ + θ • (u₂ - u₁))) ≤ -(m / 2) := by linarith
        exact (show m / 2 ≤ -ℓ (planarSecondOrderField f (u₁ + θ • (u₂ - u₁))) by linarith).trans
          (neg_le_abs _)
    rw [(hφ_deriv θ).deriv, abs_mul]
    exact mul_le_mul_of_nonneg_left hmag (abs_nonneg s)
  have hs0 : s = 0 := by
    have hcont_φ : ContinuousOn φ (Icc 0 1) := fun θ _ ↦
      (hφ_deriv θ).continuousAt.continuousWithinAt
    obtain ⟨θ, hθ, hmv⟩ := exists_hasDerivAt_eq_slope φ
      (fun θ ↦ s * ℓ (planarSecondOrderField f (u₁ + θ • (u₂ - u₁))))
      zero_lt_one hcont_φ (fun θ _ ↦ hφ_deriv θ)
    have hφ01 : φ 1 - φ 0 = 0 := by
      simp only [φ, one_smul, zero_smul, add_zero, add_sub_cancel]; exact sub_eq_zero.2 hEeq.symm
    rw [hφ01, sub_zero, div_one] at hmv
    have hbd := hφ_sign θ (Ioo_subset_Icc_self hθ)
    rw [(hφ_deriv θ).deriv, hmv, abs_zero] at hbd
    have hle0 : |s| ≤ 0 := by nlinarith
    exact abs_nonpos_iff.1 hle0
  rw [hs0, neg_zero, zero_mul, sub_eq_zero] at hsub1
  rw [hs0, zero_mul, sub_eq_zero] at hsub2
  ext <;> [exact hsub1.symm; exact hsub2.symm]

end PlanarEnergy

/-! ### Perturbation Expansion, Melnikov Integral, and Energy Splitting -/

section SplittingEstimate

/-- First-order Melnikov integral `M(c) = ∫ t, (Γ t).2 * g c (Γ t)`. -/
noncomputable def melnikovIntegral (Γ : ℝ → ℝ × ℝ) (g : ℝ → (ℝ × ℝ) → ℝ) (c : ℝ) : ℝ :=
  ∫ t : ℝ, (Γ t).2 * g c (Γ t)

/-- Definitional expansion of `Dynamics.melnikovIntegral`. -/
lemma melnikovIntegral_def (Γ : ℝ → ℝ × ℝ) (g : ℝ → (ℝ × ℝ) → ℝ) (c : ℝ) :
    melnikovIntegral Γ g c = ∫ t : ℝ, (Γ t).2 * g c (Γ t) := rfl

private lemma abs_le_of_mul_le_mul_add_sq {a b c ε_max : ℝ} (hε : 0 < ε_max)
    (h : ∀ ε ∈ Ioc 0 ε_max, ε * a ≤ b * ε + c * ε ^ 2) : a ≤ b := by
  have hdiv : ∀ ε ∈ Ioc 0 ε_max, a ≤ b + c * ε := fun ε hεm ↦ by
    have h1 := h ε hεm
    rw [mul_comm ε a, sq, ← mul_assoc] at h1
    have h2 := div_le_div_of_nonneg_right h1 hεm.1.le
    rwa [mul_div_cancel_right₀ _ hεm.1.ne', add_div, mul_div_cancel_right₀ _ hεm.1.ne',
      mul_div_cancel_right₀ _ hεm.1.ne'] at h2
  have htend : Tendsto (fun ε : ℝ ↦ b + c * ε) (𝓝[>] 0) (𝓝 b) := by
    have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := continuousWithinAt_id
    simpa using (tendsto_const_nhds (x := b)).add (tendsto_const_nhds.mul hid)
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioc_mem_nhdsGT hε] with ε hεm using hdiv ε hεm

/-- Derive uniform bounds and Lipschitz properties for `g` from `h c ε u = ε * g c u + O(ε^2)`. -/
theorem forcing_firstOrder_bounds {z_star c_lo c_hi ε_max C₁ C₂ C₃ C₄ : ℝ} (hε_max : 0 < ε_max)
    {h : ℝ → ℝ → (ℝ × ℝ) → ℝ} {g : ℝ → (ℝ × ℝ) → ℝ}
    (hhp : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, h c ε (z_star, 0) = 0)
    (hh_bd : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u| ≤ C₁ * ε)
    (hh_lip : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u v,
      |h c ε u - h c ε v| ≤ C₂ * ε * ‖u - v‖)
    (hh_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |h c' ε u - h c'' ε u| ≤ C₄ * ε * |c' - c''|)
    (hh_exp : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u - ε * g c u| ≤ C₃ * ε ^ 2) :
    (∀ c ∈ Icc c_lo c_hi, g c (z_star, 0) = 0) ∧
    (∀ c ∈ Icc c_lo c_hi, ∀ u, |g c u| ≤ C₁) ∧
    (∀ c ∈ Icc c_lo c_hi, ∀ u v, |g c u - g c v| ≤ C₂ * ‖u - v‖) ∧
    (∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ u, |g c' u - g c'' u| ≤ C₄ * |c' - c''|) := by
  refine ⟨fun c hc ↦ ?_, fun c hc u ↦ ?_, fun c hc u v ↦ ?_, fun c' hc' c'' hc'' u ↦ ?_⟩
  · have hle : |g c (z_star, 0)| ≤ 0 := abs_le_of_mul_le_mul_add_sq (c := C₃) hε_max fun ε hε ↦ by
      have h1 := hh_exp c hc ε ⟨hε.1.le, hε.2⟩ (z_star, 0)
      rw [hhp c hc ε ⟨hε.1.le, hε.2⟩, zero_sub, abs_neg, abs_mul, abs_of_pos hε.1] at h1
      linarith
    exact abs_nonpos_iff.1 hle
  · refine abs_le_of_mul_le_mul_add_sq (c := C₃) hε_max fun ε hε ↦ ?_
    have h1 := hh_bd c hc ε ⟨hε.1.le, hε.2⟩ u
    have h2 := hh_exp c hc ε ⟨hε.1.le, hε.2⟩ u
    calc ε * |g c u| = |ε| * |g c u| := by rw [abs_of_pos hε.1]
      _ = |ε * g c u| := (abs_mul _ _).symm
      _ = |h c ε u - (h c ε u - ε * g c u)| := by congr 1; ring
      _ ≤ |h c ε u| + |h c ε u - ε * g c u| := abs_sub _ _
      _ ≤ C₁ * ε + C₃ * ε ^ 2 := add_le_add h1 h2
  · refine abs_le_of_mul_le_mul_add_sq (c := 2 * C₃) hε_max fun ε hε ↦ ?_
    have h1 := hh_lip c hc ε ⟨hε.1.le, hε.2⟩ u v
    have h2 := hh_exp c hc ε ⟨hε.1.le, hε.2⟩ u
    have h3 := hh_exp c hc ε ⟨hε.1.le, hε.2⟩ v
    calc ε * |g c u - g c v| = |ε| * |g c u - g c v| := by rw [abs_of_pos hε.1]
      _ = |ε * g c u - ε * g c v| := by rw [← mul_sub, abs_mul]
      _ = |(h c ε u - h c ε v) + (-(h c ε u - ε * g c u)) + (h c ε v - ε * g c v)| := by
          congr 1; ring
      _ ≤ |h c ε u - h c ε v| + |-(h c ε u - ε * g c u)| + |h c ε v - ε * g c v| :=
          abs_add_three _ _ _
      _ = |h c ε u - h c ε v| + |h c ε u - ε * g c u| + |h c ε v - ε * g c v| := by
          rw [abs_neg]
      _ ≤ (C₂ * ‖u - v‖) * ε + (2 * C₃) * ε ^ 2 := by linarith
  · refine abs_le_of_mul_le_mul_add_sq (c := 2 * C₃) hε_max fun ε hε ↦ ?_
    have h1 := hh_param c' hc' c'' hc'' ε ⟨hε.1.le, hε.2⟩ u
    have h2 := hh_exp c' hc' ε ⟨hε.1.le, hε.2⟩ u
    have h3 := hh_exp c'' hc'' ε ⟨hε.1.le, hε.2⟩ u
    calc ε * |g c' u - g c'' u| = |ε| * |g c' u - g c'' u| := by rw [abs_of_pos hε.1]
      _ = |ε * g c' u - ε * g c'' u| := by rw [← mul_sub, abs_mul]
      _ = |(h c' ε u - h c'' ε u) + (-(h c' ε u - ε * g c' u)) +
            (h c'' ε u - ε * g c'' u)| := by congr 1; ring
      _ ≤ |h c' ε u - h c'' ε u| + |-(h c' ε u - ε * g c' u)| +
            |h c'' ε u - ε * g c'' u| := abs_add_three _ _ _
      _ = |h c' ε u - h c'' ε u| + |h c' ε u - ε * g c' u| +
            |h c'' ε u - ε * g c'' u| := by rw [abs_neg]
      _ ≤ (C₄ * |c' - c''|) * ε + (2 * C₃) * ε ^ 2 := by linarith

/-- Derive uniform bounds and Lipschitz properties for `g` at two saddles `(z_minus, 0)` and
`(z_plus, 0)` from the weighted remainder bound `|h c ε u - ε * g c u| ≤ C₃ * ε^2 * min ...`. -/
theorem forcing_firstOrder_bounds_weighted {z_minus z_plus c_lo c_hi ε_max C₁ C₂ C₃ C₄ : ℝ}
    (hε_max : 0 < ε_max) {h : ℝ → ℝ → (ℝ × ℝ) → ℝ} {g : ℝ → (ℝ × ℝ) → ℝ}
    (hhp_m : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, h c ε (z_minus, 0) = 0)
    (hhp_p : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, h c ε (z_plus, 0) = 0)
    (hh_bd : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u| ≤ C₁ * ε)
    (hh_lip : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u v,
      |h c ε u - h c ε v| ≤ C₂ * ε * ‖u - v‖)
    (hh_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |h c' ε u - h c'' ε u| ≤ C₄ * ε * |c' - c''|)
    (hh_exp_w : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |h c ε u - ε * g c u| ≤ C₃ * ε ^ 2 * min ‖u - (z_minus, 0)‖ ‖u - (z_plus, 0)‖) :
    (∀ c ∈ Icc c_lo c_hi, g c (z_minus, 0) = 0 ∧ g c (z_plus, 0) = 0) ∧
    (∀ c ∈ Icc c_lo c_hi, ∀ u, |g c u| ≤ C₁) ∧
    (∀ c ∈ Icc c_lo c_hi, ∀ u v, |g c u - g c v| ≤ C₂ * ‖u - v‖) ∧
    (∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ u, |g c' u - g c'' u| ≤ C₄ * |c' - c''|) := by
  let w : (ℝ × ℝ) → ℝ := fun u ↦ C₃ * min ‖u - (z_minus, 0)‖ ‖u - (z_plus, 0)‖
  have hpt : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u - ε * g c u| ≤ w u * ε ^ 2 :=
    fun c hc ε hε u ↦ (hh_exp_w c hc ε hε u).trans_eq (by dsimp [w]; ring)
  refine ⟨fun c hc ↦ ⟨?_, ?_⟩, fun c hc u ↦ ?_, fun c hc u v ↦ ?_,
      fun c' hc' c'' hc'' u ↦ ?_⟩
  · have hle : |g c (z_minus, 0)| ≤ 0 :=
      abs_le_of_mul_le_mul_add_sq (c := w (z_minus, 0)) hε_max fun ε hε ↦ by
        have h1 := hpt c hc ε ⟨hε.1.le, hε.2⟩ (z_minus, 0)
        rw [hhp_m c hc ε ⟨hε.1.le, hε.2⟩, zero_sub, abs_neg, abs_mul, abs_of_pos hε.1] at h1
        linarith
    exact abs_nonpos_iff.1 hle
  · have hle : |g c (z_plus, 0)| ≤ 0 :=
      abs_le_of_mul_le_mul_add_sq (c := w (z_plus, 0)) hε_max fun ε hε ↦ by
        have h1 := hpt c hc ε ⟨hε.1.le, hε.2⟩ (z_plus, 0)
        rw [hhp_p c hc ε ⟨hε.1.le, hε.2⟩, zero_sub, abs_neg, abs_mul, abs_of_pos hε.1] at h1
        linarith
    exact abs_nonpos_iff.1 hle
  · refine abs_le_of_mul_le_mul_add_sq (c := w u) hε_max fun ε hε ↦ ?_
    have h1 := hh_bd c hc ε ⟨hε.1.le, hε.2⟩ u
    have h2 := hpt c hc ε ⟨hε.1.le, hε.2⟩ u
    calc ε * |g c u| = |ε * g c u| := by rw [abs_mul, abs_of_pos hε.1]
      _ = |h c ε u - (h c ε u - ε * g c u)| := by congr 1; ring
      _ ≤ |h c ε u| + |h c ε u - ε * g c u| := abs_sub _ _
      _ ≤ C₁ * ε + w u * ε ^ 2 := add_le_add h1 h2
  · refine abs_le_of_mul_le_mul_add_sq (c := w u + w v) hε_max fun ε hε ↦ ?_
    have h1 := hh_lip c hc ε ⟨hε.1.le, hε.2⟩ u v
    have h2 := hpt c hc ε ⟨hε.1.le, hε.2⟩ u
    have h3 := hpt c hc ε ⟨hε.1.le, hε.2⟩ v
    calc ε * |g c u - g c v| = |ε * g c u - ε * g c v| := by
          rw [← mul_sub, abs_mul, abs_of_pos hε.1]
      _ = |(h c ε u - h c ε v) + (-(h c ε u - ε * g c u)) + (h c ε v - ε * g c v)| := by
          congr 1; ring
      _ ≤ |h c ε u - h c ε v| + |h c ε u - ε * g c u| + |h c ε v - ε * g c v| := by
          simpa only [abs_neg] using abs_add_three (h c ε u - h c ε v) (-(h c ε u - ε * g c u))
            (h c ε v - ε * g c v)
      _ ≤ (C₂ * ‖u - v‖) * ε + (w u + w v) * ε ^ 2 := by linarith
  · refine abs_le_of_mul_le_mul_add_sq (c := 2 * w u) hε_max fun ε hε ↦ ?_
    have h1 := hh_param c' hc' c'' hc'' ε ⟨hε.1.le, hε.2⟩ u
    have h2 := hpt c' hc' ε ⟨hε.1.le, hε.2⟩ u
    have h3 := hpt c'' hc'' ε ⟨hε.1.le, hε.2⟩ u
    calc ε * |g c' u - g c'' u| = |ε * g c' u - ε * g c'' u| := by
          rw [← mul_sub, abs_mul, abs_of_pos hε.1]
      _ = |(h c' ε u - h c'' ε u) + (-(h c' ε u - ε * g c' u)) +
            (h c'' ε u - ε * g c'' u)| := by congr 1; ring
      _ ≤ |h c' ε u - h c'' ε u| + |h c' ε u - ε * g c' u| + |h c'' ε u - ε * g c'' u| := by
          simpa only [abs_neg] using abs_add_three (h c' ε u - h c'' ε u)
            (-(h c' ε u - ε * g c' u)) (h c'' ε u - ε * g c'' u)
      _ ≤ (C₄ * |c' - c''|) * ε + (2 * w u) * ε ^ 2 := by linarith

private lemma continuous_of_lip_bound {φ : (ℝ × ℝ) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hφ : ∀ u v, |φ u - φ v| ≤ L * ‖u - v‖) : Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun u v ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL]; exact hφ u v).continuous

private lemma integrable_two_sided_exp (ω_m ω_p : ℝ) (hω_m : 0 < ω_m) (hω_p : 0 < ω_p) :
    Integrable (fun t : ℝ ↦
      if t ≤ 0 then Real.exp ((ω_m / 2) * t) else Real.exp (-(ω_p / 2) * t)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact ((integrableOn_exp_mul_Iic (half_pos hω_m) 0).congr_fun
    (fun t ht ↦ by simp only [mem_Iic.1 ht, ↓reduceIte]) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (by linarith : -(ω_p / 2) < 0) 0).congr_fun
      (fun t ht ↦ by simp only [not_le.2 (mem_Ioi.1 ht), ↓reduceIte]) measurableSet_Ioi)

/-- Integrability and Lipschitz continuity in `c` of `melnikovIntegral Γ g c` for any connecting
orbit `Γ` decaying exponentially to `(z_minus, 0)` at rate `ω_minus / 2` and to `(z_plus, 0)` at
rate `ω_plus / 2`. -/
theorem melnikovIntegral_integrable_and_lipschitz_connecting
    {z_minus z_plus ω_minus ω_plus c_lo c_hi C_dec C₁ C₂ C₄ : ℝ}
    (hω_m : 0 < ω_minus) (hω_p : 0 < ω_plus) (hC_dec : 0 ≤ C_dec)
    (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (_hC₄ : 0 ≤ C₄)
    {Γ : ℝ → ℝ × ℝ} (hΓ_cont : Continuous Γ)
    (hΓ_bot : ∀ t : ℝ, t ≤ 0 → ‖Γ t - (z_minus, 0)‖ ≤ C_dec * Real.exp ((ω_minus / 2) * t))
    (hΓ_top : ∀ t : ℝ, 0 ≤ t → ‖Γ t - (z_plus, 0)‖ ≤ C_dec * Real.exp (-(ω_plus / 2) * t))
    {g : ℝ → (ℝ × ℝ) → ℝ}
    (hg_bd : ∀ c ∈ Icc c_lo c_hi, ∀ u, |g c u| ≤ C₁)
    (hg_lip : ∀ c ∈ Icc c_lo c_hi, ∀ u v, |g c u - g c v| ≤ C₂ * ‖u - v‖)
    (hg_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ u,
      |g c' u - g c'' u| ≤ C₄ * |c' - c''|) :
    (∀ c ∈ Icc c_lo c_hi, Integrable (fun t : ℝ ↦ (Γ t).2 * g c (Γ t))) ∧
    (∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi,
      |melnikovIntegral Γ g c' - melnikovIntegral Γ g c''| ≤
        (2 * C_dec * C₄ / ω_minus + 2 * C_dec * C₄ / ω_plus) * |c' - c''|) := by
  let env : ℝ → ℝ := fun t ↦
    if t ≤ 0 then Real.exp ((ω_minus / 2) * t) else Real.exp (-(ω_plus / 2) * t)
  have hΓ2_bd : ∀ t : ℝ, |(Γ t).2| ≤ C_dec * env t := fun t ↦ by
    dsimp [env]; split_ifs with ht
    · have hn := hΓ_bot t ht; rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hn
      exact (le_max_right _ _).trans (by simpa using hn)
    · have hn := hΓ_top t (le_of_not_ge ht)
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hn
      exact (le_max_right _ _).trans (by simpa using hn)
  have henv_nn : ∀ t : ℝ, 0 ≤ env t := fun t ↦ by
    dsimp [env]; split_ifs <;> exact (Real.exp_pos _).le
  have hg_cont : ∀ c ∈ Icc c_lo c_hi, Continuous (g c) := fun c hc ↦
    continuous_of_lip_bound hC₂ (hg_lip c hc)
  have hint_env := integrable_two_sided_exp ω_minus ω_plus hω_m hω_p
  have hint : ∀ c ∈ Icc c_lo c_hi, Integrable (fun t : ℝ ↦ (Γ t).2 * g c (Γ t)) := fun c hc ↦ by
    refine (hint_env.const_mul (C_dec * C₁)).mono'
      ((continuous_snd.comp hΓ_cont).mul ((hg_cont c hc).comp hΓ_cont)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hΓ2_bd t) (hg_bd c hc (Γ t)) (abs_nonneg _)
      (mul_nonneg hC_dec (henv_nn t))).trans_eq (by ring)
  refine ⟨hint, fun c' hc' c'' hc'' ↦ ?_⟩
  rw [melnikovIntegral_def, melnikovIntegral_def, ← integral_sub (hint c' hc') (hint c'' hc'')]
  have hint_val : (∫ t : ℝ, env t) = 2 / ω_minus + 2 / ω_plus := by
    have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint_env
    rw [compl_Iic] at hsplit
    have h1 : (∫ t in Iic (0 : ℝ), env t) = 2 / ω_minus := by
      have hc : Set.EqOn env (fun t : ℝ ↦ Real.exp ((ω_minus / 2) * t)) (Iic 0) :=
        fun t ht ↦ by dsimp [env]; simp only [mem_Iic.1 ht, ↓reduceIte]
      rw [setIntegral_congr_fun measurableSet_Iic hc, integral_exp_mul_Iic (half_pos hω_m) 0,
        mul_zero, Real.exp_zero]; ring
    have h2 : (∫ t in Ioi (0 : ℝ), env t) = 2 / ω_plus := by
      have hc : Set.EqOn env (fun t : ℝ ↦ Real.exp (-(ω_plus / 2) * t)) (Ioi 0) :=
        fun t ht ↦ by dsimp [env]; simp only [not_le.2 (mem_Ioi.1 ht), ↓reduceIte]
      rw [setIntegral_congr_fun measurableSet_Ioi hc,
        integral_exp_mul_Ioi (by linarith : -(ω_plus / 2) < 0) 0, mul_zero, Real.exp_zero]; ring
    rw [← hsplit, h1, h2]
  have hle : ∀ t : ℝ, ‖(Γ t).2 * g c' (Γ t) - (Γ t).2 * g c'' (Γ t)‖ ≤
      (C_dec * C₄ * |c' - c''|) * env t := fun t ↦ by
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    calc |(Γ t).2| * |g c' (Γ t) - g c'' (Γ t)|
        ≤ (C_dec * env t) * (C₄ * |c' - c''|) :=
          mul_le_mul (hΓ2_bd t) (hg_param c' hc' c'' hc'' (Γ t)) (abs_nonneg _)
            (mul_nonneg hC_dec (henv_nn t))
      _ = _ := by ring
  calc |∫ t : ℝ, (Γ t).2 * g c' (Γ t) - (Γ t).2 * g c'' (Γ t)|
      = ‖∫ t : ℝ, (Γ t).2 * g c' (Γ t) - (Γ t).2 * g c'' (Γ t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t : ℝ, ‖(Γ t).2 * g c' (Γ t) - (Γ t).2 * g c'' (Γ t)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (C_dec * C₄ * |c' - c''|) * env t :=
        integral_mono ((hint c' hc').sub (hint c'' hc'')).norm (hint_env.const_mul _) hle
    _ = (C_dec * C₄ * |c' - c''|) * (2 / ω_minus + 2 / ω_plus) := by
        rw [integral_const_mul, hint_val]
    _ = (2 * C_dec * C₄ / ω_minus + 2 * C_dec * C₄ / ω_plus) * |c' - c''| := by ring

/-- Homoclinic specialization of `Dynamics.melnikovIntegral_integrable_and_lipschitz_connecting`. -/
theorem melnikovIntegral_integrable_and_lipschitz
    {z_star ω c_lo c_hi C_dec C₁ C₂ C₄ : ℝ} (hω : 0 < ω) (hC_dec : 0 ≤ C_dec)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄)
    {Γ : ℝ → ℝ × ℝ} (hΓ_cont : Continuous Γ)
    (hΓ_dec : ∀ t : ℝ, ‖Γ t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * |t|))
    {g : ℝ → (ℝ × ℝ) → ℝ}
    (hg_bd : ∀ c ∈ Icc c_lo c_hi, ∀ u, |g c u| ≤ C₁)
    (hg_lip : ∀ c ∈ Icc c_lo c_hi, ∀ u v, |g c u - g c v| ≤ C₂ * ‖u - v‖)
    (hg_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ u,
      |g c' u - g c'' u| ≤ C₄ * |c' - c''|) :
    (∀ c ∈ Icc c_lo c_hi, Integrable (fun t : ℝ ↦ (Γ t).2 * g c (Γ t))) ∧
    (∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi,
      |melnikovIntegral Γ g c' - melnikovIntegral Γ g c''| ≤
        (4 * C_dec * C₄ / ω) * |c' - c''|) := by
  have h := melnikovIntegral_integrable_and_lipschitz_connecting hω hω hC_dec hC₁ hC₂ hC₄
    hΓ_cont (fun t ht ↦ (hΓ_dec t).trans_eq (by rw [abs_of_nonpos ht]; ring_nf))
    (fun t ht ↦ (hΓ_dec t).trans_eq (by rw [abs_of_nonneg ht])) hg_bd hg_lip hg_param
  refine ⟨h.1, fun c' hc' c'' hc'' ↦ (h.2 c' hc' c'' hc'').trans_eq (by ring)⟩

/-- Energy gap `E₀(γ_u 0) - E₀(γ_s 0)` between unstable and stable branches at `t = 0`. -/
noncomputable def energyGap (f : ℝ → ℝ) (z_star : ℝ) (γ_u γ_s : ℝ → ℝ × ℝ) : ℝ :=
  planarEnergy f z_star (γ_u 0) - planarEnergy f z_star (γ_s 0)

/-- Definitional expansion of `Dynamics.energyGap`. -/
lemma energyGap_def (f : ℝ → ℝ) (z_star : ℝ) (γ_u γ_s : ℝ → ℝ × ℝ) :
    energyGap f z_star γ_u γ_s =
      planarEnergy f z_star (γ_u 0) - planarEnergy f z_star (γ_s 0) := rfl

private lemma tail_splitting_Ioi_le
    {z_star ω C_dec C_err C₂ C₃ ε : ℝ}
    (hω : 0 < ω) (hC_dec : 0 ≤ C_dec) (hC_err : 0 ≤ C_err) (hC₂ : 0 ≤ C₂)
    (_hC₃ : 0 ≤ C₃) (hε : 0 ≤ ε)
    {Γ γ : ℝ → ℝ × ℝ} {force g : (ℝ × ℝ) → ℝ}
    (hΓ_cont : Continuous Γ) (hγ_cont : Continuous γ)
    (hforce_cont : Continuous force) (hg_cont : Continuous g)
    (hΓ_dec : ∀ t : ℝ, 0 ≤ t → ‖Γ t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * t))
    (hγ_dec : ∀ t : ℝ, 0 ≤ t → ‖γ t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * t))
    (hγ_err : ∀ t : ℝ, 0 ≤ t → ‖γ t - Γ t‖ ≤ C_err * ε)
    (hg_zero : g (z_star, 0) = 0) (hg_lip : ∀ u v, |g u - g v| ≤ C₂ * ‖u - v‖)
    (hg_exp : ∀ t : ℝ, 0 ≤ t → |force (γ t) - ε * g (γ t)| ≤ C₃ * ε ^ 2) :
    |∫ t in Ioi (0 : ℝ), ((γ t).2 * force (γ t) - ε * ((Γ t).2 * g (Γ t)))| ≤
      (2 * C_dec * (C₃ + 2 * C₂ * C_err) / ω) * ε ^ 2 := by
  have hγ2_bd : ∀ t : ℝ, 0 ≤ t → |(γ t).2| ≤ C_dec * Real.exp (-(ω / 2) * t) := fun t ht ↦ by
    have hn := hγ_dec t ht
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hn
    exact (le_max_right _ _).trans (by simpa using hn)
  have hΓ2_bd : ∀ t : ℝ, 0 ≤ t → |(Γ t).2| ≤ C_dec * Real.exp (-(ω / 2) * t) := fun t ht ↦ by
    have hn := hΓ_dec t ht
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hn
    exact (le_max_right _ _).trans (by simpa using hn)
  have hint_half : IntegrableOn (fun t : ℝ ↦ Real.exp (-(ω / 2) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hval_half : (∫ t in Ioi (0 : ℝ), Real.exp (-(ω / 2) * t)) = 2 / ω := by
    rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero]; ring
  let c_a : ℝ := C_dec * (C₃ + 2 * C₂ * C_err) * ε ^ 2
  let dom : ℝ → ℝ := fun t ↦ c_a * Real.exp (-(ω / 2) * t)
  have hdom_int : IntegrableOn dom (Ioi 0) := hint_half.const_mul c_a
  have hdiff_cont : Continuous (fun t ↦ (γ t).2 * force (γ t) - ε * ((Γ t).2 * g (Γ t))) :=
    ((continuous_snd.comp hγ_cont).mul (hforce_cont.comp hγ_cont)).sub
      (continuous_const.mul ((continuous_snd.comp hΓ_cont).mul (hg_cont.comp hΓ_cont)))
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ‖(γ t).2 * force (γ t) - ε * ((Γ t).2 * g (Γ t))‖ ≤ dom t := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht.out.le
    rw [Real.norm_eq_abs, show (γ t).2 * force (γ t) - ε * ((Γ t).2 * g (Γ t)) =
      (γ t).2 * (force (γ t) - ε * g (γ t)) +
        ε * (((γ t).2 - (Γ t).2) * g (γ t) + (Γ t).2 * (g (γ t) - g (Γ t))) by ring]
    have ht1 : |(γ t).2 * (force (γ t) - ε * g (γ t))| ≤
        (C_dec * C₃ * ε ^ 2) * Real.exp (-(ω / 2) * t) := by
      rw [abs_mul]
      exact (mul_le_mul (hγ2_bd t ht0) (hg_exp t ht0) (abs_nonneg _)
        (mul_nonneg hC_dec (Real.exp_pos _).le)).trans_eq (by ring)
    have hg_tail : |g (γ t)| ≤ C₂ * C_dec * Real.exp (-(ω / 2) * t) := by
      rw [← sub_zero (g (γ t)), ← hg_zero]
      exact (hg_lip (γ t) (z_star, 0)).trans
        ((mul_le_mul_of_nonneg_left (hγ_dec t ht0) hC₂).trans_eq (by ring))
    have ht2a : |((γ t).2 - (Γ t).2) * g (γ t)| ≤
        (C_dec * C₂ * C_err * ε) * Real.exp (-(ω / 2) * t) := by
      rw [abs_mul]
      have h2_le : |(γ t).2 - (Γ t).2| ≤ ‖γ t - Γ t‖ := le_max_right _ _
      exact (mul_le_mul (h2_le.trans (hγ_err t ht0)) hg_tail (abs_nonneg _)
        (mul_nonneg hC_err hε)).trans_eq (by ring)
    have ht2b : |(Γ t).2 * (g (γ t) - g (Γ t))| ≤
        (C_dec * C₂ * C_err * ε) * Real.exp (-(ω / 2) * t) := by
      rw [abs_mul]
      exact (mul_le_mul (hΓ2_bd t ht0)
        ((hg_lip (γ t) (Γ t)).trans (mul_le_mul_of_nonneg_left (hγ_err t ht0) hC₂))
        (abs_nonneg _) (mul_nonneg hC_dec (Real.exp_pos _).le)).trans_eq (by ring)
    have ht2 : |ε * (((γ t).2 - (Γ t).2) * g (γ t) + (Γ t).2 * (g (γ t) - g (Γ t)))| ≤
        (2 * C_dec * C₂ * C_err * ε ^ 2) * Real.exp (-(ω / 2) * t) := by
      rw [abs_mul, abs_of_nonneg hε]
      exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht2a ht2b))
        hε).trans_eq (by ring)
    exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by dsimp [dom, c_a]; ring)
  have hdiff_int : IntegrableOn
      (fun t ↦ (γ t).2 * force (γ t) - ε * ((Γ t).2 * g (Γ t))) (Ioi 0) :=
    hdom_int.mono' hdiff_cont.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hpt))
  calc |∫ t in Ioi (0 : ℝ), ((γ t).2 * force (γ t) - ε * ((Γ t).2 * g (Γ t)))|
      = ‖∫ t in Ioi (0 : ℝ), ((γ t).2 * force (γ t) - ε * ((Γ t).2 * g (Γ t)))‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖(γ t).2 * force (γ t) - ε * ((Γ t).2 * g (Γ t))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), dom t :=
          setIntegral_mono_on hdiff_int.norm hdom_int measurableSet_Ioi hpt
    _ = c_a * (2 / ω) := by dsimp [dom]; rw [integral_const_mul, hval_half]
    _ = (2 * C_dec * (C₃ + 2 * C₂ * C_err) / ω) * ε ^ 2 := by dsimp [c_a]; ring

/-- **Sharp `O(ε ^ 2)` energy-splitting estimate for general connecting orbits**:
handles both homoclinic (`z_minus = z_plus`) and heteroclinic (`z_minus ≠ z_plus`) orbits
satisfying `planarEnergy f z_minus (z_plus, 0) = 0`. -/
theorem energyGap_splitting_estimate_connecting
    {f : ℝ → ℝ} (hf : Continuous f)
    {z_minus z_plus ω_minus ω_plus C_dec C_err C₁ C₂ C₃ ε : ℝ}
    (hω_m : 0 < ω_minus) (hω_p : 0 < ω_plus)
    (hE_saddle : planarEnergy f z_minus (z_plus, 0) = 0)
    (hC_dec : 0 ≤ C_dec) (hC_err : 0 ≤ C_err) (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hε : 0 ≤ ε)
    {Γ γ_s γ_u : ℝ → ℝ × ℝ} {force g : (ℝ × ℝ) → ℝ}
    (hΓ_cont : Continuous Γ)
    (hΓ_bot : ∀ t : ℝ, t ≤ 0 → ‖Γ t - (z_minus, 0)‖ ≤ C_dec * Real.exp ((ω_minus / 2) * t))
    (hΓ_top : ∀ t : ℝ, 0 ≤ t → ‖Γ t - (z_plus, 0)‖ ≤ C_dec * Real.exp (-(ω_plus / 2) * t))
    (hs_sol : ∀ t : ℝ, HasDerivAt γ_s (planarSecondOrderField f (γ_s t) + (0, force (γ_s t))) t)
    (hs_tend : Tendsto γ_s atTop (𝓝 (z_plus, 0)))
    (hs_dec : ∀ t : ℝ, 0 ≤ t → ‖γ_s t - (z_plus, 0)‖ ≤ C_dec * Real.exp (-(ω_plus / 2) * t))
    (hs_err : ∀ t : ℝ, 0 ≤ t → ‖γ_s t - Γ t‖ ≤ C_err * ε)
    (hu_sol : ∀ t : ℝ, HasDerivAt γ_u (planarSecondOrderField f (γ_u t) + (0, force (γ_u t))) t)
    (hu_tend : Tendsto γ_u atBot (𝓝 (z_minus, 0)))
    (hu_dec : ∀ t : ℝ, t ≤ 0 → ‖γ_u t - (z_minus, 0)‖ ≤ C_dec * Real.exp ((ω_minus / 2) * t))
    (hu_err : ∀ t : ℝ, t ≤ 0 → ‖γ_u t - Γ t‖ ≤ C_err * ε)
    (hf_bd : ∀ u, |force u| ≤ C₁ * ε) (hf_lip : ∀ u v, |force u - force v| ≤ C₂ * ε * ‖u - v‖)
    (hg_zero_m : g (z_minus, 0) = 0) (hg_zero_p : g (z_plus, 0) = 0)
    (hg_lip : ∀ u v, |g u - g v| ≤ C₂ * ‖u - v‖)
    (hg_exp_s : ∀ t : ℝ, 0 ≤ t → |force (γ_s t) - ε * g (γ_s t)| ≤ C₃ * ε ^ 2)
    (hg_exp_u : ∀ t : ℝ, t ≤ 0 → |force (γ_u t) - ε * g (γ_u t)| ≤ C₃ * ε ^ 2)
    (hg_int : Integrable (fun t : ℝ ↦ (Γ t).2 * g (Γ t))) :
    |energyGap f z_minus γ_u γ_s - ε * ∫ t : ℝ, (Γ t).2 * g (Γ t)| ≤
      (2 * C_dec * (C₃ + 2 * C₂ * C_err) / ω_minus +
        2 * C_dec * (C₃ + 2 * C₂ * C_err) / ω_plus) * ε ^ 2 := by
  have hcont_E := continuous_planarEnergy hf z_minus
  have hE_m : planarEnergy f z_minus (z_minus, 0) = 0 := planarEnergy_saddle f z_minus
  have hforce_cont := continuous_of_lip_bound (mul_nonneg hC₂ hε) hf_lip
  have hg_cont := continuous_of_lip_bound hC₂ hg_lip
  have hs_cont : Continuous γ_s := continuous_iff_continuousAt.2 fun t ↦ (hs_sol t).continuousAt
  have hu_cont : Continuous γ_u := continuous_iff_continuousAt.2 fun t ↦ (hu_sol t).continuousAt
  have hint_s : IntegrableOn (fun t ↦ (γ_s t).2 * force (γ_s t)) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -(ω_plus / 2) < 0) 0).const_mul
      (C_dec * (C₁ * ε))).mono' ((continuous_snd.comp hs_cont).mul
      (hforce_cont.comp hs_cont)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ ?_))
    have h2 : |(γ_s t).2| ≤ C_dec * Real.exp (-(ω_plus / 2) * t) := by
      have hn := hs_dec t ht.out.le
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hn
      exact (le_max_right _ _).trans (by simpa using hn)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul h2 (hf_bd (γ_s t)) (abs_nonneg _)
      (mul_nonneg hC_dec (Real.exp_pos _).le)).trans_eq (by ring)
  have hint_u : IntegrableOn (fun t ↦ (γ_u t).2 * force (γ_u t)) (Iic 0) := by
    refine ((integrableOn_exp_mul_Iic (half_pos hω_m) 0).const_mul
      (C_dec * (C₁ * ε))).mono' ((continuous_snd.comp hu_cont).mul
      (hforce_cont.comp hu_cont)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun t ht ↦ ?_))
    have h2 : |(γ_u t).2| ≤ C_dec * Real.exp ((ω_minus / 2) * t) := by
      have hn := hu_dec t ht.out
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hn
      exact (le_max_right _ _).trans (by simpa using hn)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul h2 (hf_bd (γ_u t)) (abs_nonneg _)
      (mul_nonneg hC_dec (Real.exp_pos _).le)).trans_eq (by ring)
  have hEs : (∫ t in Ioi (0 : ℝ), (γ_s t).2 * force (γ_s t)) =
      -planarEnergy f z_minus (γ_s 0) := by
    have htend : Tendsto (fun t ↦ planarEnergy f z_minus (γ_s t)) atTop (𝓝 0) := by
      change Tendsto (planarEnergy f z_minus ∘ γ_s) atTop (𝓝 0)
      simpa [hE_saddle] using hcont_E.continuousAt.tendsto.comp hs_tend
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun t ↦ planarEnergy f z_minus (γ_s t)) (f' := fun t ↦ (γ_s t).2 * force (γ_s t))
      (fun t _ ↦ hasDerivAt_planarEnergy_comp hf z_minus (force := fun s ↦ force (γ_s s))
        (hs_sol t)) hint_s htend
    linarith
  have hEu : (∫ t in Iic (0 : ℝ), (γ_u t).2 * force (γ_u t)) =
      planarEnergy f z_minus (γ_u 0) := by
    have htend : Tendsto (fun t ↦ planarEnergy f z_minus (γ_u t)) atBot (𝓝 0) := by
      change Tendsto (planarEnergy f z_minus ∘ γ_u) atBot (𝓝 0)
      simpa [hE_m] using hcont_E.continuousAt.tendsto.comp hu_tend
    have hftc := integral_Iic_of_hasDerivAt_of_tendsto'
      (f := fun t ↦ planarEnergy f z_minus (γ_u t)) (f' := fun t ↦ (γ_u t).2 * force (γ_u t))
      (fun t _ ↦ hasDerivAt_planarEnergy_comp hf z_minus (force := fun s ↦ force (γ_u s))
        (hu_sol t)) hint_u htend
    linarith
  have hΓ_split : (∫ t : ℝ, (Γ t).2 * g (Γ t)) =
      (∫ t in Iic (0 : ℝ), (Γ t).2 * g (Γ t)) + (∫ t in Ioi (0 : ℝ), (Γ t).2 * g (Γ t)) := by
    have h1 := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hg_int
    rw [compl_Iic] at h1
    exact h1.symm
  have h_gap_eq : energyGap f z_minus γ_u γ_s - ε * ∫ t : ℝ, (Γ t).2 * g (Γ t) =
      (∫ t in Iic (0 : ℝ), ((γ_u t).2 * force (γ_u t) - ε * ((Γ t).2 * g (Γ t)))) +
        (∫ t in Ioi (0 : ℝ), ((γ_s t).2 * force (γ_s t) - ε * ((Γ t).2 * g (Γ t)))) := by
    have h_int_u : (∫ t in Iic (0 : ℝ), ((γ_u t).2 * force (γ_u t) - ε * ((Γ t).2 * g (Γ t)))) =
        (∫ t in Iic (0 : ℝ), (γ_u t).2 * force (γ_u t)) -
          ε * ∫ t in Iic (0 : ℝ), (Γ t).2 * g (Γ t) := by
      rw [integral_sub hint_u (hg_int.integrableOn.const_mul ε), integral_const_mul]
    have h_int_s : (∫ t in Ioi (0 : ℝ), ((γ_s t).2 * force (γ_s t) - ε * ((Γ t).2 * g (Γ t)))) =
        (∫ t in Ioi (0 : ℝ), (γ_s t).2 * force (γ_s t)) -
          ε * ∫ t in Ioi (0 : ℝ), (Γ t).2 * g (Γ t) := by
      rw [integral_sub hint_s (hg_int.integrableOn.const_mul ε), integral_const_mul]
    rw [h_int_u, h_int_s, hEu, hEs, hΓ_split]
    dsimp [energyGap]; ring
  have hIoi_bd := tail_splitting_Ioi_le hω_p hC_dec hC_err hC₂ hC₃ hε hΓ_cont hs_cont
    hforce_cont hg_cont hΓ_top hs_dec hs_err hg_zero_p hg_lip hg_exp_s
  have hIic_bd : |∫ t in Iic (0 : ℝ), ((γ_u t).2 * force (γ_u t) - ε * ((Γ t).2 * g (Γ t)))| ≤
      (2 * C_dec * (C₃ + 2 * C₂ * C_err) / ω_minus) * ε ^ 2 := by
    have hrev := integral_comp_neg_Ioi (0 : ℝ)
      (fun t ↦ (γ_u t).2 * force (γ_u t) - ε * ((Γ t).2 * g (Γ t)))
    rw [neg_zero] at hrev
    rw [← hrev]
    exact tail_splitting_Ioi_le hω_m hC_dec hC_err hC₂ hC₃ hε
      (hΓ_cont.comp continuous_neg) (hu_cont.comp continuous_neg) hforce_cont hg_cont
      (fun t ht ↦ (hΓ_bot (-t) (neg_nonpos.2 ht)).trans_eq (by ring_nf))
      (fun t ht ↦ (hu_dec (-t) (neg_nonpos.2 ht)).trans_eq (by ring_nf))
      (fun t ht ↦ hu_err (-t) (neg_nonpos.2 ht)) hg_zero_m hg_lip
      (fun t ht ↦ hg_exp_u (-t) (neg_nonpos.2 ht))
  rw [h_gap_eq]
  exact ((abs_add_le _ _).trans (add_le_add hIic_bd hIoi_bd)).trans_eq (by ring)

/-- Homoclinic sharp `O(ε ^ 2)` specialization of `energyGap_splitting_estimate_connecting`. -/
theorem energyGap_splitting_estimate
    {f : ℝ → ℝ} (hf : Continuous f) {z_star ω C_dec C_err C₁ C₂ C₃ ε : ℝ}
    (hω : 0 < ω) (hC_dec : 0 ≤ C_dec) (hC_err : 0 ≤ C_err) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hε : 0 ≤ ε)
    {Γ γ_s γ_u : ℝ → ℝ × ℝ} {force g : (ℝ × ℝ) → ℝ}
    (hΓ_cont : Continuous Γ)
    (hΓ_dec : ∀ t : ℝ, ‖Γ t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * |t|))
    (hs_sol : ∀ t : ℝ, HasDerivAt γ_s (planarSecondOrderField f (γ_s t) + (0, force (γ_s t))) t)
    (hs_tend : Tendsto γ_s atTop (𝓝 (z_star, 0)))
    (hs_dec : ∀ t : ℝ, 0 ≤ t → ‖γ_s t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * t))
    (hs_err : ∀ t : ℝ, 0 ≤ t → ‖γ_s t - Γ t‖ ≤ C_err * ε)
    (hu_sol : ∀ t : ℝ, HasDerivAt γ_u (planarSecondOrderField f (γ_u t) + (0, force (γ_u t))) t)
    (hu_tend : Tendsto γ_u atBot (𝓝 (z_star, 0)))
    (hu_dec : ∀ t : ℝ, t ≤ 0 → ‖γ_u t - (z_star, 0)‖ ≤ C_dec * Real.exp ((ω / 2) * t))
    (hu_err : ∀ t : ℝ, t ≤ 0 → ‖γ_u t - Γ t‖ ≤ C_err * ε)
    (hf_bd : ∀ u, |force u| ≤ C₁ * ε) (hf_lip : ∀ u v, |force u - force v| ≤ C₂ * ε * ‖u - v‖)
    (hg_zero : g (z_star, 0) = 0) (hg_lip : ∀ u v, |g u - g v| ≤ C₂ * ‖u - v‖)
    (hg_exp : ∀ u, |force u - ε * g u| ≤ C₃ * ε ^ 2)
    (hg_int : Integrable (fun t : ℝ ↦ (Γ t).2 * g (Γ t))) :
    |energyGap f z_star γ_u γ_s - ε * ∫ t : ℝ, (Γ t).2 * g (Γ t)| ≤
      (4 * C_dec * (C₃ + 2 * C₂ * C_err) / ω) * ε ^ 2 := by
  have h := energyGap_splitting_estimate_connecting hf hω hω (planarEnergy_saddle f z_star)
    hC_dec hC_err hC₁ hC₂ hC₃ hε hΓ_cont
    (fun t ht ↦ (hΓ_dec t).trans_eq (by rw [abs_of_nonpos ht]; ring_nf))
    (fun t ht ↦ (hΓ_dec t).trans_eq (by rw [abs_of_nonneg ht]))
    hs_sol hs_tend hs_dec hs_err hu_sol hu_tend hu_dec hu_err hf_bd hf_lip hg_zero hg_zero hg_lip
    (fun t _ ↦ hg_exp (γ_s t)) (fun t _ ↦ hg_exp (γ_u t)) hg_int
  exact h.trans_eq (by ring)

private lemma tail_param_lipschitz_Ioi_le
    {z_star ω C_dec C_err C_lip C₂ C₃ C₅ C₆ ε ε_max dc : ℝ}
    (hω : 0 < ω) (hC_dec : 0 ≤ C_dec) (hC_err : 0 ≤ C_err) (hC_lip : 0 ≤ C_lip)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (_hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆)
    (hε : 0 ≤ ε) (hε_le : ε ≤ ε_max) (hdc : 0 ≤ dc)
    {Γ γ₁ γ₂ : ℝ → ℝ × ℝ} {force₁ force₂ g₁ g₂ : (ℝ × ℝ) → ℝ}
    (hΓ_cont : Continuous Γ) (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hf₁_cont : Continuous force₁) (hf₂_cont : Continuous force₂)
    (hg₁_cont : Continuous g₁) (hg₂_cont : Continuous g₂)
    (hΓ_dec : ∀ t : ℝ, 0 ≤ t → ‖Γ t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * t))
    (hγ₁_dec : ∀ t : ℝ, 0 ≤ t → ‖γ₁ t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * t))
    (hγ₂_dec : ∀ t : ℝ, 0 ≤ t → ‖γ₂ t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * t))
    (hγ₂_err : ∀ t : ℝ, 0 ≤ t → ‖γ₂ t - Γ t‖ ≤ C_err * ε)
    (hγ_lip : ∀ t : ℝ, 0 ≤ t → ‖γ₁ t - γ₂ t‖ ≤ C_lip * ε * dc)
    (hf₁_lip : ∀ u v, |force₁ u - force₁ v| ≤ C₂ * ε * ‖u - v‖)
    (hg₁_zero : g₁ (z_star, 0) = 0) (hg₂_zero : g₂ (z_star, 0) = 0)
    (hg₁_lip : ∀ u v, |g₁ u - g₁ v| ≤ C₂ * ‖u - v‖)
    (hg₂_lip : ∀ u v, |g₂ u - g₂ v| ≤ C₂ * ‖u - v‖)
    (hg_param_lip : ∀ u v, |(g₁ u - g₂ u) - (g₁ v - g₂ v)| ≤ C₆ * dc * ‖u - v‖)
    (hrem₁_bd : ∀ u, |force₁ u - ε * g₁ u| ≤ C₃ * ε ^ 2 * ‖u - (z_star, 0)‖)
    (hrem_param : ∀ u, |(force₁ u - ε * g₁ u) - (force₂ u - ε * g₂ u)| ≤ C₅ * ε ^ 2 * dc) :
    |∫ t in Ioi (0 : ℝ),
        (((γ₁ t).2 * force₁ (γ₁ t) - ε * ((Γ t).2 * g₁ (Γ t))) -
          ((γ₂ t).2 * force₂ (γ₂ t) - ε * ((Γ t).2 * g₂ (Γ t))))| ≤
      (2 * C_dec / ω *
        (C_lip * C₃ * ε_max + 6 * C₂ * C_lip + C₅ + 2 * C₆ * C_err)) * ε ^ 2 * dc := by
  have h2_bd : ∀ γ : ℝ → ℝ × ℝ,
      (∀ t : ℝ, 0 ≤ t → ‖γ t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * t)) →
      ∀ t : ℝ, 0 ≤ t → |(γ t).2| ≤ C_dec * Real.exp (-(ω / 2) * t) := fun γ hdec t ht ↦ by
    have hn := hdec t ht
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hn
    exact (le_max_right _ _).trans (by simpa using hn)
  have hint_half : IntegrableOn (fun t : ℝ ↦ Real.exp (-(ω / 2) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hval_half : (∫ t in Ioi (0 : ℝ), Real.exp (-(ω / 2) * t)) = 2 / ω := by
    rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero]; ring
  let K : ℝ := C_dec * (C_lip * C₃ * ε_max + 6 * C₂ * C_lip + C₅ + 2 * C₆ * C_err) * ε ^ 2 * dc
  let dom : ℝ → ℝ := fun t ↦ K * Real.exp (-(ω / 2) * t)
  have hdom_int : IntegrableOn dom (Ioi 0) := hint_half.const_mul K
  have hdiff_cont : Continuous (fun t ↦
      ((γ₁ t).2 * force₁ (γ₁ t) - ε * ((Γ t).2 * g₁ (Γ t))) -
        ((γ₂ t).2 * force₂ (γ₂ t) - ε * ((Γ t).2 * g₂ (Γ t)))) :=
    (((continuous_snd.comp hγ₁_cont).mul (hf₁_cont.comp hγ₁_cont)).sub
      (continuous_const.mul ((continuous_snd.comp hΓ_cont).mul (hg₁_cont.comp hΓ_cont)))).sub
      (((continuous_snd.comp hγ₂_cont).mul (hf₂_cont.comp hγ₂_cont)).sub
        (continuous_const.mul ((continuous_snd.comp hΓ_cont).mul (hg₂_cont.comp hΓ_cont))))
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ‖((γ₁ t).2 * force₁ (γ₁ t) - ε * ((Γ t).2 * g₁ (Γ t))) -
          ((γ₂ t).2 * force₂ (γ₂ t) - ε * ((Γ t).2 * g₂ (Γ t)))‖ ≤ dom t := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht.out.le
    let u₁ := γ₁ t; let u₂ := γ₂ t; let u₀ := Γ t
    let r₁ : (ℝ × ℝ) → ℝ := fun u ↦ force₁ u - ε * g₁ u
    let r₂ : (ℝ × ℝ) → ℝ := fun u ↦ force₂ u - ε * g₂ u
    have hsplit : ((u₁.2 * force₁ u₁ - ε * (u₀.2 * g₁ u₀)) -
          (u₂.2 * force₂ u₂ - ε * (u₀.2 * g₂ u₀))) =
        ((u₁.2 - u₂.2) * r₁ u₁ + u₂.2 * ((r₁ u₁ - r₁ u₂) + (r₁ u₂ - r₂ u₂))) +
          ε * ((u₁.2 - u₂.2) * g₁ u₁ + (u₂.2 - u₀.2) * (g₁ u₁ - g₂ u₁) +
            (u₂.2 - u₀.2) * (g₂ u₁ - g₂ u₂) +
            u₀.2 * ((g₁ u₁ - g₁ u₂) + ((g₁ u₂ - g₂ u₂) - (g₁ u₀ - g₂ u₀)))) := by
      dsimp [r₁, r₂]; ring
    have hu₁2_2 : |u₁.2 - u₂.2| ≤ C_lip * ε * dc :=
      (le_max_right _ _).trans (hγ_lip t ht0)
    have ht_rem1 : |(u₁.2 - u₂.2) * r₁ u₁| ≤
        (C_dec * C_lip * C₃ * ε_max * ε ^ 2 * dc) * Real.exp (-(ω / 2) * t) := by
      rw [abs_mul]
      have hr1 : |r₁ u₁| ≤ (C₃ * ε ^ 2 * C_dec) * Real.exp (-(ω / 2) * t) :=
        (hrem₁_bd u₁).trans ((mul_le_mul_of_nonneg_left (hγ₁_dec t ht0)
          (by positivity)).trans_eq (by ring))
      have hε_le' : ε * (ε ^ 2) ≤ ε_max * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hε_le (sq_nonneg ε)
      calc |u₁.2 - u₂.2| * |r₁ u₁|
          ≤ (C_lip * ε * dc) * ((C₃ * ε ^ 2 * C_dec) * Real.exp (-(ω / 2) * t)) :=
            mul_le_mul hu₁2_2 hr1 (abs_nonneg _) (by positivity)
        _ = (C_dec * C_lip * C₃ * (ε * ε ^ 2) * dc) * Real.exp (-(ω / 2) * t) := by ring
        _ ≤ (C_dec * C_lip * C₃ * (ε_max * ε ^ 2) * dc) * Real.exp (-(ω / 2) * t) := by
            gcongr
        _ = _ := by ring
    have hr1_diff : |r₁ u₁ - r₁ u₂| ≤ 2 * C₂ * C_lip * ε ^ 2 * dc := by
      have h1 := hf₁_lip u₁ u₂
      have h2 := hg₁_lip u₁ u₂
      calc |r₁ u₁ - r₁ u₂| = |(force₁ u₁ - force₁ u₂) - ε * (g₁ u₁ - g₁ u₂)| := by
            dsimp [r₁]; congr 1; ring
        _ ≤ |force₁ u₁ - force₁ u₂| + |ε * (g₁ u₁ - g₁ u₂)| := abs_sub _ _
        _ ≤ C₂ * ε * ‖u₁ - u₂‖ + ε * (C₂ * ‖u₁ - u₂‖) := by
            rw [abs_mul, abs_of_nonneg hε]
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hε)
        _ = 2 * C₂ * ε * ‖u₁ - u₂‖ := by ring
        _ ≤ 2 * C₂ * ε * (C_lip * ε * dc) :=
            mul_le_mul_of_nonneg_left (hγ_lip t ht0) (by positivity)
        _ = 2 * C₂ * C_lip * ε ^ 2 * dc := by ring
    have ht_rem2 : |u₂.2 * ((r₁ u₁ - r₁ u₂) + (r₁ u₂ - r₂ u₂))| ≤
        (C_dec * (2 * C₂ * C_lip + C₅) * ε ^ 2 * dc) * Real.exp (-(ω / 2) * t) := by
      rw [abs_mul]
      have hsum : |(r₁ u₁ - r₁ u₂) + (r₁ u₂ - r₂ u₂)| ≤ (2 * C₂ * C_lip + C₅) * ε ^ 2 * dc :=
        ((abs_add_le _ _).trans (add_le_add hr1_diff (hrem_param u₂))).trans_eq (by ring)
      exact (mul_le_mul (h2_bd γ₂ hγ₂_dec t ht0) hsum (abs_nonneg _)
        (mul_nonneg hC_dec (Real.exp_pos _).le)).trans_eq (by ring)
    have hg₁_u1 : |g₁ u₁| ≤ C₂ * C_dec * Real.exp (-(ω / 2) * t) := by
      rw [← sub_zero (g₁ u₁), ← hg₁_zero]
      exact (hg₁_lip u₁ (z_star, 0)).trans
        ((mul_le_mul_of_nonneg_left (hγ₁_dec t ht0) hC₂).trans_eq (by ring))
    have ht_g1 : |(u₁.2 - u₂.2) * g₁ u₁| ≤
        (C_dec * C₂ * C_lip * ε * dc) * Real.exp (-(ω / 2) * t) := by
      rw [abs_mul]
      exact (mul_le_mul hu₁2_2 hg₁_u1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hu₂0_2 : |u₂.2 - u₀.2| ≤ C_err * ε := (le_max_right _ _).trans (hγ₂_err t ht0)
    have hu₂0_dec : |u₂.2 - u₀.2| ≤ 2 * C_dec * Real.exp (-(ω / 2) * t) :=
      (abs_sub _ _).trans ((add_le_add (h2_bd γ₂ hγ₂_dec t ht0) (h2_bd Γ hΓ_dec t ht0)).trans_eq
        (by ring))
    have hg12_u1 : |g₁ u₁ - g₂ u₁| ≤ C₆ * C_dec * dc * Real.exp (-(ω / 2) * t) := by
      have h1 := hg_param_lip u₁ (z_star, 0)
      rw [hg₁_zero, hg₂_zero, sub_self, sub_zero] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (hγ₁_dec t ht0) (by positivity)).trans_eq
        (by ring))
    have ht_g2 : |(u₂.2 - u₀.2) * (g₁ u₁ - g₂ u₁)| ≤
        (C_dec * C₆ * C_err * ε * dc) * Real.exp (-(ω / 2) * t) := by
      rw [abs_mul]
      exact (mul_le_mul hu₂0_2 hg12_u1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht_g3 : |(u₂.2 - u₀.2) * (g₂ u₁ - g₂ u₂)| ≤
        (2 * C_dec * C₂ * C_lip * ε * dc) * Real.exp (-(ω / 2) * t) := by
      rw [abs_mul]
      have h2 := (hg₂_lip u₁ u₂).trans (mul_le_mul_of_nonneg_left (hγ_lip t ht0) hC₂)
      exact (mul_le_mul hu₂0_dec h2 (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hC_dec) (Real.exp_pos _).le)).trans_eq (by ring)
    have ht_g4 : |u₀.2 * ((g₁ u₁ - g₁ u₂) + ((g₁ u₂ - g₂ u₂) - (g₁ u₀ - g₂ u₀)))| ≤
        (C_dec * (C₂ * C_lip + C₆ * C_err) * ε * dc) * Real.exp (-(ω / 2) * t) := by
      rw [abs_mul]
      have h1 := (hg₁_lip u₁ u₂).trans (mul_le_mul_of_nonneg_left (hγ_lip t ht0) hC₂)
      have h2 := (hg_param_lip u₂ u₀).trans
        (mul_le_mul_of_nonneg_left (hγ₂_err t ht0) (by positivity))
      have hsum : |(g₁ u₁ - g₁ u₂) + ((g₁ u₂ - g₂ u₂) - (g₁ u₀ - g₂ u₀))| ≤
          (C₂ * C_lip + C₆ * C_err) * ε * dc :=
        ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
      exact (mul_le_mul (h2_bd Γ hΓ_dec t ht0) hsum (abs_nonneg _)
        (mul_nonneg hC_dec (Real.exp_pos _).le)).trans_eq (by ring)
    have ht_g : |ε * ((u₁.2 - u₂.2) * g₁ u₁ + (u₂.2 - u₀.2) * (g₁ u₁ - g₂ u₁) +
          (u₂.2 - u₀.2) * (g₂ u₁ - g₂ u₂) +
          u₀.2 * ((g₁ u₁ - g₁ u₂) + ((g₁ u₂ - g₂ u₂) - (g₁ u₀ - g₂ u₀))))| ≤
        (C_dec * (4 * C₂ * C_lip + 2 * C₆ * C_err) * ε ^ 2 * dc) *
          Real.exp (-(ω / 2) * t) := by
      rw [abs_mul, abs_of_nonneg hε]
      have htri : |(u₁.2 - u₂.2) * g₁ u₁ + (u₂.2 - u₀.2) * (g₁ u₁ - g₂ u₁) +
            (u₂.2 - u₀.2) * (g₂ u₁ - g₂ u₂) +
            u₀.2 * ((g₁ u₁ - g₁ u₂) + ((g₁ u₂ - g₂ u₂) - (g₁ u₀ - g₂ u₀)))| ≤
          (C_dec * (4 * C₂ * C_lip + 2 * C₆ * C_err) * ε * dc) * Real.exp (-(ω / 2) * t) := by
        have h12 := (abs_add_le _ _).trans (add_le_add ht_g1 ht_g2)
        have h123 := (abs_add_le _ _).trans (add_le_add h12 ht_g3)
        have h1234 := (abs_add_le _ _).trans (add_le_add h123 ht_g4)
        exact h1234.trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left htri hε).trans_eq (by ring)
    rw [Real.norm_eq_abs, hsplit]
    have hrem := (abs_add_le _ _).trans (add_le_add ht_rem1 ht_rem2)
    exact ((abs_add_le _ _).trans (add_le_add hrem ht_g)).trans_eq (by dsimp [dom, K]; ring)
  have hdiff_int : IntegrableOn (fun t ↦
      ((γ₁ t).2 * force₁ (γ₁ t) - ε * ((Γ t).2 * g₁ (Γ t))) -
        ((γ₂ t).2 * force₂ (γ₂ t) - ε * ((Γ t).2 * g₂ (Γ t)))) (Ioi 0) :=
    hdom_int.mono' hdiff_cont.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hpt))
  calc |∫ t in Ioi (0 : ℝ), (((γ₁ t).2 * force₁ (γ₁ t) - ε * ((Γ t).2 * g₁ (Γ t))) -
          ((γ₂ t).2 * force₂ (γ₂ t) - ε * ((Γ t).2 * g₂ (Γ t))))|
      = ‖∫ t in Ioi (0 : ℝ), (((γ₁ t).2 * force₁ (γ₁ t) - ε * ((Γ t).2 * g₁ (Γ t))) -
          ((γ₂ t).2 * force₂ (γ₂ t) - ε * ((Γ t).2 * g₂ (Γ t))))‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖((γ₁ t).2 * force₁ (γ₁ t) - ε * ((Γ t).2 * g₁ (Γ t))) -
          ((γ₂ t).2 * force₂ (γ₂ t) - ε * ((Γ t).2 * g₂ (Γ t)))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), dom t :=
          setIntegral_mono_on hdiff_int.norm hdom_int measurableSet_Ioi hpt
    _ = K * (2 / ω) := by dsimp [dom]; rw [integral_const_mul, hval_half]
    _ = (2 * C_dec / ω *
          (C_lip * C₃ * ε_max + 6 * C₂ * C_lip + C₅ + 2 * C₆ * C_err)) * ε ^ 2 * dc := by
          dsimp [K]; ring

/-- **Parameter-Lipschitz energy-splitting estimate** (used for local uniqueness of the wave speed
`c ε` in connecting-orbit Melnikov bifurcations): bounds
`|(energyGap f z_minus γ_u1 γ_s1 - ε * M c₁) - (energyGap f z_minus γ_u2 γ_s2 - ε * M c₂)|`
by `K_lip * ε ^ 2 * |c₁ - c₂|`. -/
theorem energyGap_param_lipschitz_estimate
    {f : ℝ → ℝ} (hf : Continuous f)
    {z_minus z_plus ω_minus ω_plus C_dec C_err C_lip C₁ C₂ C₃ C₅ C₆ ε ε_max dc : ℝ}
    (hω_m : 0 < ω_minus) (hω_p : 0 < ω_plus)
    (hE_saddle : planarEnergy f z_minus (z_plus, 0) = 0)
    (hC_dec : 0 ≤ C_dec) (hC_err : 0 ≤ C_err) (hC_lip : 0 ≤ C_lip)
    (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆)
    (hε : 0 ≤ ε) (hε_le : ε ≤ ε_max) (hdc : 0 ≤ dc)
    {Γ γ_s1 γ_s2 γ_u1 γ_u2 : ℝ → ℝ × ℝ} {force₁ force₂ g₁ g₂ : (ℝ × ℝ) → ℝ}
    (hΓ_cont : Continuous Γ)
    (hΓ_bot : ∀ t : ℝ, t ≤ 0 → ‖Γ t - (z_minus, 0)‖ ≤ C_dec * Real.exp ((ω_minus / 2) * t))
    (hΓ_top : ∀ t : ℝ, 0 ≤ t → ‖Γ t - (z_plus, 0)‖ ≤ C_dec * Real.exp (-(ω_plus / 2) * t))
    (hs₁_sol : ∀ t : ℝ,
      HasDerivAt γ_s1 (planarSecondOrderField f (γ_s1 t) + (0, force₁ (γ_s1 t))) t)
    (hs₁_tend : Tendsto γ_s1 atTop (𝓝 (z_plus, 0)))
    (hs₁_dec : ∀ t : ℝ, 0 ≤ t → ‖γ_s1 t - (z_plus, 0)‖ ≤ C_dec * Real.exp (-(ω_plus / 2) * t))
    (hs₂_sol : ∀ t : ℝ,
      HasDerivAt γ_s2 (planarSecondOrderField f (γ_s2 t) + (0, force₂ (γ_s2 t))) t)
    (hs₂_tend : Tendsto γ_s2 atTop (𝓝 (z_plus, 0)))
    (hs₂_dec : ∀ t : ℝ, 0 ≤ t → ‖γ_s2 t - (z_plus, 0)‖ ≤ C_dec * Real.exp (-(ω_plus / 2) * t))
    (hs₂_err : ∀ t : ℝ, 0 ≤ t → ‖γ_s2 t - Γ t‖ ≤ C_err * ε)
    (hs_lip : ∀ t : ℝ, 0 ≤ t → ‖γ_s1 t - γ_s2 t‖ ≤ C_lip * ε * dc)
    (hu₁_sol : ∀ t : ℝ,
      HasDerivAt γ_u1 (planarSecondOrderField f (γ_u1 t) + (0, force₁ (γ_u1 t))) t)
    (hu₁_tend : Tendsto γ_u1 atBot (𝓝 (z_minus, 0)))
    (hu₁_dec : ∀ t : ℝ, t ≤ 0 → ‖γ_u1 t - (z_minus, 0)‖ ≤ C_dec * Real.exp ((ω_minus / 2) * t))
    (hu₂_sol : ∀ t : ℝ,
      HasDerivAt γ_u2 (planarSecondOrderField f (γ_u2 t) + (0, force₂ (γ_u2 t))) t)
    (hu₂_tend : Tendsto γ_u2 atBot (𝓝 (z_minus, 0)))
    (hu₂_dec : ∀ t : ℝ, t ≤ 0 → ‖γ_u2 t - (z_minus, 0)‖ ≤ C_dec * Real.exp ((ω_minus / 2) * t))
    (hu₂_err : ∀ t : ℝ, t ≤ 0 → ‖γ_u2 t - Γ t‖ ≤ C_err * ε)
    (hu_lip : ∀ t : ℝ, t ≤ 0 → ‖γ_u1 t - γ_u2 t‖ ≤ C_lip * ε * dc)
    (hf₁_bd : ∀ u, |force₁ u| ≤ C₁ * ε) (hf₁_lip : ∀ u v, |force₁ u - force₁ v| ≤ C₂ * ε * ‖u - v‖)
    (hf₂_bd : ∀ u, |force₂ u| ≤ C₁ * ε) (hf₂_lip : ∀ u v, |force₂ u - force₂ v| ≤ C₂ * ε * ‖u - v‖)
    (hg₁_zero_m : g₁ (z_minus, 0) = 0) (hg₁_zero_p : g₁ (z_plus, 0) = 0)
    (hg₂_zero_m : g₂ (z_minus, 0) = 0) (hg₂_zero_p : g₂ (z_plus, 0) = 0)
    (hg₁_lip : ∀ u v, |g₁ u - g₁ v| ≤ C₂ * ‖u - v‖)
    (hg₂_lip : ∀ u v, |g₂ u - g₂ v| ≤ C₂ * ‖u - v‖)
    (hg_param_lip : ∀ u v, |(g₁ u - g₂ u) - (g₁ v - g₂ v)| ≤ C₆ * dc * ‖u - v‖)
    (hrem₁_bd : ∀ u, |force₁ u - ε * g₁ u| ≤ C₃ * ε ^ 2 * min ‖u - (z_minus, 0)‖ ‖u - (z_plus, 0)‖)
    (hrem_param : ∀ u, |(force₁ u - ε * g₁ u) - (force₂ u - ε * g₂ u)| ≤ C₅ * ε ^ 2 * dc)
    (hg₁_int : Integrable (fun t : ℝ ↦ (Γ t).2 * g₁ (Γ t)))
    (hg₂_int : Integrable (fun t : ℝ ↦ (Γ t).2 * g₂ (Γ t))) :
    |(energyGap f z_minus γ_u1 γ_s1 - ε * ∫ t : ℝ, (Γ t).2 * g₁ (Γ t)) -
        (energyGap f z_minus γ_u2 γ_s2 - ε * ∫ t : ℝ, (Γ t).2 * g₂ (Γ t))| ≤
      (2 * C_dec * (1 / ω_minus + 1 / ω_plus) *
        (C_lip * C₃ * ε_max + 6 * C₂ * C_lip + C₅ + 2 * C₆ * C_err)) * ε ^ 2 * dc := by
  have hcont_E := continuous_planarEnergy hf z_minus
  have hE_m : planarEnergy f z_minus (z_minus, 0) = 0 := planarEnergy_saddle f z_minus
  have hf₁_cont := continuous_of_lip_bound (mul_nonneg hC₂ hε) hf₁_lip
  have hf₂_cont := continuous_of_lip_bound (mul_nonneg hC₂ hε) hf₂_lip
  have hg₁_cont := continuous_of_lip_bound hC₂ hg₁_lip
  have hg₂_cont := continuous_of_lip_bound hC₂ hg₂_lip
  have hs₁_cont : Continuous γ_s1 := continuous_iff_continuousAt.2 fun t ↦ (hs₁_sol t).continuousAt
  have hs₂_cont : Continuous γ_s2 := continuous_iff_continuousAt.2 fun t ↦ (hs₂_sol t).continuousAt
  have hu₁_cont : Continuous γ_u1 := continuous_iff_continuousAt.2 fun t ↦ (hu₁_sol t).continuousAt
  have hu₂_cont : Continuous γ_u2 := continuous_iff_continuousAt.2 fun t ↦ (hu₂_sol t).continuousAt
  have h_int_s : ∀ (γ : ℝ → ℝ × ℝ) (force : (ℝ × ℝ) → ℝ),
      Continuous γ → Continuous force → (∀ u, |force u| ≤ C₁ * ε) →
      (∀ t : ℝ, 0 ≤ t → ‖γ t - (z_plus, 0)‖ ≤ C_dec * Real.exp (-(ω_plus / 2) * t)) →
      IntegrableOn (fun t ↦ (γ t).2 * force (γ t)) (Ioi 0) := fun γ force hγc hfc hfb hdec ↦ by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -(ω_plus / 2) < 0) 0).const_mul
      (C_dec * (C₁ * ε))).mono' ((continuous_snd.comp hγc).mul (hfc.comp hγc)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ ?_))
    have h2 : |(γ t).2| ≤ C_dec * Real.exp (-(ω_plus / 2) * t) := by
      have hn := hdec t ht.out.le
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hn
      exact (le_max_right _ _).trans (by simpa using hn)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul h2 (hfb (γ t)) (abs_nonneg _)
      (mul_nonneg hC_dec (Real.exp_pos _).le)).trans_eq (by ring)
  have h_int_u : ∀ (γ : ℝ → ℝ × ℝ) (force : (ℝ × ℝ) → ℝ),
      Continuous γ → Continuous force → (∀ u, |force u| ≤ C₁ * ε) →
      (∀ t : ℝ, t ≤ 0 → ‖γ t - (z_minus, 0)‖ ≤ C_dec * Real.exp ((ω_minus / 2) * t)) →
      IntegrableOn (fun t ↦ (γ t).2 * force (γ t)) (Iic 0) := fun γ force hγc hfc hfb hdec ↦ by
    refine ((integrableOn_exp_mul_Iic (half_pos hω_m) 0).const_mul
      (C_dec * (C₁ * ε))).mono' ((continuous_snd.comp hγc).mul (hfc.comp hγc)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun t ht ↦ ?_))
    have h2 : |(γ t).2| ≤ C_dec * Real.exp ((ω_minus / 2) * t) := by
      have hn := hdec t ht.out
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hn
      exact (le_max_right _ _).trans (by simpa using hn)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul h2 (hfb (γ t)) (abs_nonneg _)
      (mul_nonneg hC_dec (Real.exp_pos _).le)).trans_eq (by ring)
  have hint_s1 := h_int_s γ_s1 force₁ hs₁_cont hf₁_cont hf₁_bd hs₁_dec
  have hint_s2 := h_int_s γ_s2 force₂ hs₂_cont hf₂_cont hf₂_bd hs₂_dec
  have hint_u1 := h_int_u γ_u1 force₁ hu₁_cont hf₁_cont hf₁_bd hu₁_dec
  have hint_u2 := h_int_u γ_u2 force₂ hu₂_cont hf₂_cont hf₂_bd hu₂_dec
  have hEs : ∀ (γ : ℝ → ℝ × ℝ) (force : (ℝ × ℝ) → ℝ),
      (∀ t : ℝ, HasDerivAt γ (planarSecondOrderField f (γ t) + (0, force (γ t))) t) →
      Tendsto γ atTop (𝓝 (z_plus, 0)) → IntegrableOn (fun t ↦ (γ t).2 * force (γ t)) (Ioi 0) →
      (∫ t in Ioi (0 : ℝ), (γ t).2 * force (γ t)) = -planarEnergy f z_minus (γ 0) :=
    fun γ force hsol htend hint ↦ by
      have ht : Tendsto (fun t ↦ planarEnergy f z_minus (γ t)) atTop (𝓝 0) := by
        change Tendsto (planarEnergy f z_minus ∘ γ) atTop (𝓝 0)
        simpa [hE_saddle] using hcont_E.continuousAt.tendsto.comp htend
      linarith [integral_Ioi_of_hasDerivAt_of_tendsto'
        (f := fun t ↦ planarEnergy f z_minus (γ t)) (f' := fun t ↦ (γ t).2 * force (γ t))
        (fun t _ ↦ hasDerivAt_planarEnergy_comp hf z_minus (force := fun s ↦ force (γ s)) (hsol t))
        hint ht]
  have hEu : ∀ (γ : ℝ → ℝ × ℝ) (force : (ℝ × ℝ) → ℝ),
      (∀ t : ℝ, HasDerivAt γ (planarSecondOrderField f (γ t) + (0, force (γ t))) t) →
      Tendsto γ atBot (𝓝 (z_minus, 0)) → IntegrableOn (fun t ↦ (γ t).2 * force (γ t)) (Iic 0) →
      (∫ t in Iic (0 : ℝ), (γ t).2 * force (γ t)) = planarEnergy f z_minus (γ 0) :=
    fun γ force hsol htend hint ↦ by
      have ht : Tendsto (fun t ↦ planarEnergy f z_minus (γ t)) atBot (𝓝 0) := by
        change Tendsto (planarEnergy f z_minus ∘ γ) atBot (𝓝 0)
        simpa [hE_m] using hcont_E.continuousAt.tendsto.comp htend
      linarith [integral_Iic_of_hasDerivAt_of_tendsto'
        (f := fun t ↦ planarEnergy f z_minus (γ t)) (f' := fun t ↦ (γ t).2 * force (γ t))
        (fun t _ ↦ hasDerivAt_planarEnergy_comp hf z_minus (force := fun s ↦ force (γ s)) (hsol t))
        hint ht]
  have hgap_split : ∀ (γ_s γ_u : ℝ → ℝ × ℝ) (force g : (ℝ × ℝ) → ℝ),
      IntegrableOn (fun t ↦ (γ_s t).2 * force (γ_s t)) (Ioi 0) →
      IntegrableOn (fun t ↦ (γ_u t).2 * force (γ_u t)) (Iic 0) →
      Integrable (fun t ↦ (Γ t).2 * g (Γ t)) →
      (∫ t in Ioi (0 : ℝ), (γ_s t).2 * force (γ_s t)) = -planarEnergy f z_minus (γ_s 0) →
      (∫ t in Iic (0 : ℝ), (γ_u t).2 * force (γ_u t)) = planarEnergy f z_minus (γ_u 0) →
      energyGap f z_minus γ_u γ_s - ε * ∫ t : ℝ, (Γ t).2 * g (Γ t) =
        (∫ t in Iic (0 : ℝ), ((γ_u t).2 * force (γ_u t) - ε * ((Γ t).2 * g (Γ t)))) +
          (∫ t in Ioi (0 : ℝ), ((γ_s t).2 * force (γ_s t) - ε * ((Γ t).2 * g (Γ t)))) :=
    fun γ_s γ_u force g his hiu hig hes heu ↦ by
      have h1 := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hig
      rw [compl_Iic] at h1
      rw [integral_sub hiu (hig.integrableOn.const_mul ε),
        integral_sub his (hig.integrableOn.const_mul ε), integral_const_mul, integral_const_mul,
        heu, hes, ← h1]
      dsimp [energyGap]; ring
  have hg1_d := hgap_split γ_s1 γ_u1 force₁ g₁ hint_s1 hint_u1 hg₁_int
    (hEs γ_s1 force₁ hs₁_sol hs₁_tend hint_s1) (hEu γ_u1 force₁ hu₁_sol hu₁_tend hint_u1)
  have hg2_d := hgap_split γ_s2 γ_u2 force₂ g₂ hint_s2 hint_u2 hg₂_int
    (hEs γ_s2 force₂ hs₂_sol hs₂_tend hint_s2) (hEu γ_u2 force₂ hu₂_sol hu₂_tend hint_u2)
  have hIoi_diff :
      (∫ t in Ioi (0 : ℝ), ((γ_s1 t).2 * force₁ (γ_s1 t) - ε * ((Γ t).2 * g₁ (Γ t)))) -
        (∫ t in Ioi (0 : ℝ), ((γ_s2 t).2 * force₂ (γ_s2 t) - ε * ((Γ t).2 * g₂ (Γ t)))) =
      ∫ t in Ioi (0 : ℝ), (((γ_s1 t).2 * force₁ (γ_s1 t) - ε * ((Γ t).2 * g₁ (Γ t))) -
        ((γ_s2 t).2 * force₂ (γ_s2 t) - ε * ((Γ t).2 * g₂ (Γ t)))) :=
    (integral_sub (hint_s1.sub (hg₁_int.integrableOn.const_mul ε))
      (hint_s2.sub (hg₂_int.integrableOn.const_mul ε))).symm
  have hIic_diff :
      (∫ t in Iic (0 : ℝ), ((γ_u1 t).2 * force₁ (γ_u1 t) - ε * ((Γ t).2 * g₁ (Γ t)))) -
        (∫ t in Iic (0 : ℝ), ((γ_u2 t).2 * force₂ (γ_u2 t) - ε * ((Γ t).2 * g₂ (Γ t)))) =
      ∫ t in Iic (0 : ℝ), (((γ_u1 t).2 * force₁ (γ_u1 t) - ε * ((Γ t).2 * g₁ (Γ t))) -
        ((γ_u2 t).2 * force₂ (γ_u2 t) - ε * ((Γ t).2 * g₂ (Γ t)))) :=
    (integral_sub (hint_u1.sub (hg₁_int.integrableOn.const_mul ε))
      (hint_u2.sub (hg₂_int.integrableOn.const_mul ε))).symm
  have hIoi_bd := tail_param_lipschitz_Ioi_le hω_p hC_dec hC_err hC_lip hC₂ hC₃ hC₅ hC₆ hε hε_le
    hdc hΓ_cont hs₁_cont hs₂_cont hf₁_cont hf₂_cont hg₁_cont hg₂_cont hΓ_top hs₁_dec hs₂_dec
    hs₂_err hs_lip hf₁_lip hg₁_zero_p hg₂_zero_p hg₁_lip hg₂_lip hg_param_lip
    (fun u ↦ (hrem₁_bd u).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)))
    hrem_param
  have hIic_bd :
      |∫ t in Iic (0 : ℝ), (((γ_u1 t).2 * force₁ (γ_u1 t) - ε * ((Γ t).2 * g₁ (Γ t))) -
          ((γ_u2 t).2 * force₂ (γ_u2 t) - ε * ((Γ t).2 * g₂ (Γ t))))| ≤
      (2 * C_dec / ω_minus *
        (C_lip * C₃ * ε_max + 6 * C₂ * C_lip + C₅ + 2 * C₆ * C_err)) * ε ^ 2 * dc := by
    have hrev := integral_comp_neg_Ioi (0 : ℝ) (fun t ↦
      ((γ_u1 t).2 * force₁ (γ_u1 t) - ε * ((Γ t).2 * g₁ (Γ t))) -
        ((γ_u2 t).2 * force₂ (γ_u2 t) - ε * ((Γ t).2 * g₂ (Γ t))))
    rw [neg_zero] at hrev
    rw [← hrev]
    exact tail_param_lipschitz_Ioi_le hω_m hC_dec hC_err hC_lip hC₂ hC₃ hC₅ hC₆ hε hε_le hdc
      (hΓ_cont.comp continuous_neg) (hu₁_cont.comp continuous_neg) (hu₂_cont.comp continuous_neg)
      hf₁_cont hf₂_cont hg₁_cont hg₂_cont
      (fun t ht ↦ (hΓ_bot (-t) (neg_nonpos.2 ht)).trans_eq (by ring_nf))
      (fun t ht ↦ (hu₁_dec (-t) (neg_nonpos.2 ht)).trans_eq (by ring_nf))
      (fun t ht ↦ (hu₂_dec (-t) (neg_nonpos.2 ht)).trans_eq (by ring_nf))
      (fun t ht ↦ hu₂_err (-t) (neg_nonpos.2 ht))
      (fun t ht ↦ hu_lip (-t) (neg_nonpos.2 ht))
      hf₁_lip hg₁_zero_m hg₂_zero_m hg₁_lip hg₂_lip hg_param_lip
      (fun u ↦ (hrem₁_bd u).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))
      hrem_param
  have hdiff_split :
      (energyGap f z_minus γ_u1 γ_s1 - ε * ∫ t : ℝ, (Γ t).2 * g₁ (Γ t)) -
        (energyGap f z_minus γ_u2 γ_s2 - ε * ∫ t : ℝ, (Γ t).2 * g₂ (Γ t)) =
      (∫ t in Iic (0 : ℝ),
        (((γ_u1 t).2 * force₁ (γ_u1 t) - ε * ((Γ t).2 * g₁ (Γ t))) -
          ((γ_u2 t).2 * force₂ (γ_u2 t) - ε * ((Γ t).2 * g₂ (Γ t))))) +
      (∫ t in Ioi (0 : ℝ),
        (((γ_s1 t).2 * force₁ (γ_s1 t) - ε * ((Γ t).2 * g₁ (Γ t))) -
          ((γ_s2 t).2 * force₂ (γ_s2 t) - ε * ((Γ t).2 * g₂ (Γ t))))) := by
    rw [hg1_d, hg2_d, ← hIic_diff, ← hIoi_diff]; ring
  rw [hdiff_split]
  exact ((abs_add_le _ _).trans (add_le_add hIic_bd hIoi_bd)).trans_eq (by ring)

end SplittingEstimate

end Dynamics
