/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FullyNonlinear.ConvexOperator
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.EllipticLiouville
public import PaperLib.Analysis.PDE.FullyNonlinear.ViscosityKrylovSafonov
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.PDE.FullyNonlinear.IncrementRegularity
import PaperLib.Analysis.PDE.FullyNonlinear.ViscosityABP
import PaperLib.Analysis.PDE.FullyNonlinear.ViscosityIncrements
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Viscosity `C^{1,\overline{\alpha}}` Interior Regularity for `F(D²u) = 0`

Caffarelli–Cabré Chapter 5 interior `C^{1,\overline{\alpha}}` regularity for continuous viscosity
solutions of autonomous uniformly elliptic equations `F(D²u) = 0` with `F(0) = 0` on balls in
`EuclideanSpace ℝ ι`:

1. **Canonical exponent & interior `C^{1,\overline{\alpha}}` regularity**: combining finite-step
   translation increments (`ViscosityIncrements`), the Krylov–Safonov interior Hölder estimate
   (`ViscosityKrylovSafonov`), and dyadic incremental regularity (`IncrementRegularity`) yields the
   universal exponent `c1AlphaExponent ι lam Lam ∈ (0, 1)` and interior `C^{1, c1AlphaExponent}`
   estimates on `B(0, r)` for `0 < r < 1`.
2. **Non-vacuity & sharpness witnesses** on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `FullyNonlinearElliptic.c1AlphaExponent`, `FullyNonlinearElliptic.c1AlphaExponent_def`,
  `FullyNonlinearElliptic.c1AlphaExponent_pos`, `FullyNonlinearElliptic.c1AlphaExponent_lt_one`:
  canonical interior `C^{1,\overline{\alpha}}` exponent.
* `FullyNonlinearElliptic.exists_viscosity_c1alpha_ball`: universal interior
  `C^{1,\overline{\alpha}}` regularity for continuous viscosity solutions of `F(D²u) = 0`.
* `FullyNonlinearElliptic.witness_viscosity_c1alpha_harmonic_fin2`,
  `FullyNonlinearElliptic.witness_viscosity_c1alpha_abs_fin2`: `Fin 2` non-vacuity and sharpness
  witnesses.
-/

public section

noncomputable section

namespace FullyNonlinearElliptic

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped Gradient MatrixOrder RealInnerProductSpace

/-! ### Section 3: Canonical Exponent and Main Interior `C^{1,\overline{\alpha}}` Theorem -/

section MainRegularity

/-- Canonical interior `C^{1,\overline{\alpha}}` Hölder exponent for `(λ, Λ)`-uniformly elliptic
equations on `EuclideanSpace ℝ ι`, obtained by iterating the Krylov–Safonov exponent `α₀`
`⌈1 / α₀⌉₊` times to reach `1 / (2 ⌈1 / α₀⌉₊ + 1) ∈ (0, 1)`. -/
def c1AlphaExponent (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (lam Lam : ℝ) : ℝ :=
  if h : 0 < lam ∧ lam ≤ Lam then
    let α₀ := Classical.choose (exists_viscosity_pucci_holder (ι := ι) h.1 h.2)
    1 / (2 * (Nat.ceil (1 / α₀) : ℝ) + 1)
  else
    1 / 2

/-- Definitional unfolding of `FullyNonlinearElliptic.c1AlphaExponent`. -/
theorem c1AlphaExponent_def (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (lam Lam : ℝ) :
    c1AlphaExponent ι lam Lam =
      if h : 0 < lam ∧ lam ≤ Lam then
        let α₀ := Classical.choose (exists_viscosity_pucci_holder (ι := ι) h.1 h.2)
        1 / (2 * (Nat.ceil (1 / α₀) : ℝ) + 1)
      else
        1 / 2 := by
  unfold c1AlphaExponent; rfl

/-- Positivity of `FullyNonlinearElliptic.c1AlphaExponent` for `0 < lam ≤ Lam`. -/
theorem c1AlphaExponent_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    0 < c1AlphaExponent ι lam Lam := by
  rw [c1AlphaExponent_def, dite_eq_left ⟨hlam, hlamLam⟩]
  positivity

/-- Upper bound `c1AlphaExponent ι lam Lam < 1` for `0 < lam ≤ Lam`. -/
theorem c1AlphaExponent_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    c1AlphaExponent ι lam Lam < 1 := by
  rw [c1AlphaExponent_def, dite_eq_left ⟨hlam, hlamLam⟩]
  obtain ⟨_, hα₀, _⟩ :=
    Classical.choose_spec (exists_viscosity_pucci_holder (ι := ι) hlam hlamLam)
  set α₀ := Classical.choose (exists_viscosity_pucci_holder (ι := ι) hlam hlamLam)
  have hk_pos : 1 ≤ Nat.ceil (1 / α₀) := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (div_pos zero_lt_one hα₀)).ne'
  have hk_r : (1 : ℝ) ≤ (Nat.ceil (1 / α₀) : ℝ) := by exact_mod_cast hk_pos
  change 1 / (2 * (Nat.ceil (1 / α₀) : ℝ) + 1) < 1
  rw [div_lt_one (by positivity)]; linarith

private lemma pucci_holder_subball
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam Lam α₀ C₀ r₁ r₂ M : ℝ}
    (hα₀ : 0 < α₀) (hr12 : r₁ < r₂) (hM : 0 ≤ M)
    (hKS : ∀ ⦃c : EuclideanSpace ℝ ι⦄ ⦃R M₀ : ℝ⦄ ⦃w : EuclideanSpace ℝ ι → ℝ⦄,
      0 < R → 0 ≤ M₀ → ContinuousOn w (Metric.ball c R) →
      (∀ x ∈ Metric.ball c R, |w x| ≤ M₀) →
      TauCeti.PDE.IsEllipticViscositySupersolutionOn (Metric.ball c R)
        (pucciSuperOp lam Lam 0) w →
      TauCeti.PDE.IsEllipticViscositySubsolutionOn (Metric.ball c R) (pucciSubOp lam Lam 0) w →
      ∀ x ∈ Metric.ball c (R / 2), ∀ y ∈ Metric.ball c (R / 2),
        |w x - w y| ≤ C₀ * M₀ * (‖x - y‖ / R) ^ α₀)
    {w : EuclideanSpace ℝ ι → ℝ}
    (hw_cont : ContinuousOn w (Metric.ball (0 : EuclideanSpace ℝ ι) r₂))
    (hw_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) r₂, |w x| ≤ M)
    (hw_sup : TauCeti.PDE.IsEllipticViscositySupersolutionOn
      (Metric.ball (0 : EuclideanSpace ℝ ι) r₂) (pucciSuperOp lam Lam 0) w)
    (hw_sub : TauCeti.PDE.IsEllipticViscositySubsolutionOn
      (Metric.ball (0 : EuclideanSpace ℝ ι) r₂) (pucciSubOp lam Lam 0) w) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) r₁,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ ι) r₁,
        |w x - w y| ≤
          max (2 / ((r₂ - r₁) / 2) ^ α₀) (C₀ / (r₂ - r₁) ^ α₀) * M * ‖x - y‖ ^ α₀ := by
  set δ := r₂ - r₁
  have hδ : 0 < δ := sub_pos.mpr hr12
  set K := max (2 / (δ / 2) ^ α₀) (C₀ / δ ^ α₀)
  intro x hx y hy
  by_cases hxy : δ / 2 ≤ ‖x - y‖
  · have h1 := hw_bdd x (ball_subset_ball hr12.le hx)
    have h2 := hw_bdd y (ball_subset_ball hr12.le hy)
    have hdiff : |w x - w y| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
    have hpow : (δ / 2) ^ α₀ ≤ ‖x - y‖ ^ α₀ := Real.rpow_le_rpow (by positivity) hxy hα₀.le
    have hfar : 2 * M ≤ (2 / (δ / 2) ^ α₀) * M * ‖x - y‖ ^ α₀ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
      nlinarith
    exact hdiff.trans (hfar.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) (Real.rpow_nonneg (norm_nonneg _) _)))
  · push Not at hxy
    have hx_norm : ‖x‖ < r₁ := by simpa [mem_ball] using hx
    have hball_sub : ball x δ ⊆ ball (0 : EuclideanSpace ℝ ι) r₂ := fun z hz ↦ by
      rw [mem_ball, dist_zero_right]; rw [mem_ball, dist_eq_norm] at hz
      have htri := norm_add_le (z - x) x; rw [sub_add_cancel] at htri
      dsimp [δ] at hz ⊢; linarith
    have hy_half : y ∈ ball x (δ / 2) := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hxy
    have hks := hKS hδ hM (hw_cont.mono hball_sub) (fun z hz ↦ hw_bdd z (hball_sub hz))
      (hw_sup.mono isOpen_ball hball_sub) (hw_sub.mono isOpen_ball hball_sub)
      x (mem_ball_self (by positivity)) y hy_half
    rw [Real.div_rpow (norm_nonneg _) hδ.le] at hks
    have hK_le : C₀ / δ ^ α₀ ≤ K := le_max_right _ _
    calc |w x - w y| ≤ C₀ * M * (‖x - y‖ ^ α₀ / δ ^ α₀) := hks
      _ = (C₀ / δ ^ α₀) * M * ‖x - y‖ ^ α₀ := by ring
      _ ≤ K * M * ‖x - y‖ ^ α₀ := by gcongr

/-- **Interior `C^{1,\overline{\alpha}}` regularity for autonomous uniformly elliptic equations**
(Caffarelli–Cabré, Chapter 5, Corollary 5.7): if `F` is `(λ, Λ)`-uniformly elliptic with
`F(0) = 0`, `0 < r < 1`, and `u` is a continuous viscosity solution of `-F(D²u) = 0` on the
unit ball `B(0, 1)` bounded by `M`, then `u ∈ C^1(B(0, r))` with
`‖u‖_{C^{1,\overline{\alpha}}(B(0, r))} ≤ C M`. -/
theorem exists_viscosity_c1alpha_ball
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {lam Lam r : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃F : Matrix ι ι ℝ → ℝ⦄ ⦃M : ℝ⦄ ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
        PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic lam Lam F → F 0 = 0 → 0 ≤ M →
        ContinuousOn u (Metric.ball (0 : EuclideanSpace ℝ ι) 1) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) 1, |u x| ≤ M) →
        TauCeti.PDE.IsEllipticViscositySolutionOn (Metric.ball (0 : EuclideanSpace ℝ ι) 1)
          (fun _ _ _ A ↦ -F A) u →
        ContDiffOn ℝ 1 u (Metric.ball (0 : EuclideanSpace ℝ ι) r) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) r, DifferentiableAt ℝ u x) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) r, |u x| ≤ C * M) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) r, ‖gradient u x‖ ≤ C * M) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) r,
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ ι) r,
            ‖gradient u x - gradient u y‖ ≤ C * M * ‖x - y‖ ^ c1AlphaExponent ι lam Lam) := by
  have hex_spec := Classical.choose_spec (exists_viscosity_pucci_holder (ι := ι) hlam hlamLam)
  set α₀ := Classical.choose (exists_viscosity_pucci_holder (ι := ι) hlam hlamLam)
  obtain ⟨C₀, hα₀_pos, hα₀_lt1, _hC₀_pos, hKS⟩ := hex_spec
  set k : ℕ := Nat.ceil (1 / α₀)
  have hk_ge_inv : 1 / α₀ ≤ (k : ℝ) := Nat.le_ceil (1 / α₀)
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (div_pos zero_lt_one hα₀_pos)).ne'
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  set α₁ : ℝ := 1 / ((k : ℝ) + 1 / 2)
  have hα₁_pos : 0 < α₁ := by dsimp [α₁]; positivity
  have hα₁_lt_α₀ : α₁ < α₀ := by
    dsimp [α₁]; rw [div_lt_iff₀ (by linarith)]
    have h1 : 1 ≤ (k : ℝ) * α₀ := (div_le_iff₀ hα₀_pos).mp hk_ge_inv
    nlinarith
  let rad : ℕ → ℝ := fun m ↦ r + (1 - r) * ((k + 1 - m : ℕ) : ℝ) / ((k : ℝ) + 2)
  have hrad_bounds : ∀ m : ℕ, m ≤ k + 1 → r ≤ rad m ∧ rad m < 1 := fun m hm ↦ by
    dsimp [rad]
    have hnum_lt : ((k + 1 - m : ℕ) : ℝ) < (k : ℝ) + 2 := by
      have h2 : ((k + 1 - m : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (Nat.sub_le (k + 1) m)
      linarith
    refine ⟨by linarith [show 0 ≤ (1 - r) * ((k + 1 - m : ℕ) : ℝ) / ((k : ℝ) + 2) by positivity],
      ?_⟩
    rw [← lt_sub_iff_add_lt']
    calc (1 - r) * ((k + 1 - m : ℕ) : ℝ) / ((k : ℝ) + 2)
        < (1 - r) * ((k : ℝ) + 2) / ((k : ℝ) + 2) := by gcongr
      _ = 1 - r := mul_div_cancel_right₀ _ (by positivity)
  have hrad_step : ∀ m : ℕ, m < k + 1 → rad (m + 1) < rad m := fun m hm ↦ by
    dsimp [rad]
    have hlt : ((k + 1 - (m + 1) : ℕ) : ℝ) < ((k + 1 - m : ℕ) : ℝ) := by
      exact_mod_cast (show k + 1 - (m + 1) < k + 1 - m by omega)
    gcongr
  have hrad_k : rad k = r + (1 - r) / ((k : ℝ) + 2) := by
    dsimp [rad]; rw [show k + 1 - k = 1 by omega, Nat.cast_one, mul_one]
  have hrad_k_gt : r < rad k := by
    rw [hrad_k]; linarith [show 0 < (1 - r) / ((k : ℝ) + 2) by positivity]
  have hrpow_drop : ∀ {x y : EuclideanSpace ℝ ι},
      x ∈ ball (0 : EuclideanSpace ℝ ι) 1 → y ∈ ball (0 : EuclideanSpace ℝ ι) 1 →
      ‖x - y‖ ^ α₀ ≤ max 1 (2 ^ (α₀ - α₁)) * ‖x - y‖ ^ α₁ := fun {x y} hx1 hy1 ↦ by
    have hxy_lt2 : ‖x - y‖ ≤ 2 := by
      have hx' : ‖x‖ < 1 := by simpa [mem_ball] using hx1
      have hy' : ‖y‖ < 1 := by simpa [mem_ball] using hy1
      linarith [norm_sub_le x y]
    rcases eq_or_ne (x - y) 0 with h0 | hne
    · rw [h0, norm_zero, Real.zero_rpow hα₀_pos.ne', Real.zero_rpow hα₁_pos.ne', mul_zero]
    · rw [show ‖x - y‖ ^ α₀ = ‖x - y‖ ^ (α₀ - α₁) * ‖x - y‖ ^ α₁ by
        rw [← Real.rpow_add (norm_pos_iff.mpr hne), sub_add_cancel]]
      gcongr
      rcases le_total ‖x - y‖ 1 with hle1 | hge1
      · exact (Real.rpow_le_one (norm_nonneg _) hle1 (by linarith)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (norm_nonneg _) hxy_lt2 (by linarith)).trans (le_max_right _ _)
  have hstep_mixed : ∀ {r_hi r_lo C_prev β_prev : ℝ},
      0 < r_lo → r_lo < r_hi → r_hi < 1 → 0 < C_prev → 0 < β_prev →
      ∃ K_step : ℝ, 0 < K_step ∧
        ∀ ⦃F : Matrix ι ι ℝ → ℝ⦄ ⦃M : ℝ⦄ ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
          PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic lam Lam F → 0 ≤ M →
          ContinuousOn u (Metric.ball (0 : EuclideanSpace ℝ ι) 1) →
          TauCeti.PDE.IsEllipticViscositySolutionOn (Metric.ball (0 : EuclideanSpace ℝ ι) 1)
            (fun _ _ _ A ↦ -F A) u →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) r_hi,
            ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ ι) r_hi,
              |u x - u y| ≤ C_prev * M * ‖x - y‖ ^ β_prev) →
          ∀ h : EuclideanSpace ℝ ι, 0 < ‖h‖ → ‖h‖ < ((r_hi + r_lo) / 2 - r_lo) / 2 →
            ∀ x' ∈ Metric.ball (0 : EuclideanSpace ℝ ι) (((r_hi + r_lo) / 2 + r_lo) / 2),
            ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ ι) (((r_hi + r_lo) / 2 + r_lo) / 2),
              |u (x' + h) - u x' - (u (y' + h) - u y')| ≤
                K_step * M * ‖h‖ ^ β_prev * ‖x' - y'‖ ^ α₁ := by
    intro r_hi r_lo C_prev β_prev hr_lo hr_step hr_hi1 hCprev hβprev
    set r_mid := ((r_hi + r_lo) / 2 + r_lo) / 2
    set r_dom := (3 * r_hi + r_lo) / 4
    set δ_h := r_dom - r_mid
    have hr_mid_lt_dom : r_mid < r_dom := by dsimp [r_mid, r_dom]; linarith
    have hKraw_pos : 0 < max (2 / (δ_h / 2) ^ α₀) (C₀ / δ_h ^ α₀) :=
      lt_max_of_lt_left (div_pos zero_lt_two
        (Real.rpow_pos_of_pos (by dsimp [δ_h, r_mid, r_dom]; linarith) _))
    set K_raw := max (2 / (δ_h / 2) ^ α₀) (C₀ / δ_h ^ α₀)
    set K_step := K_raw * C_prev * max 1 (2 ^ (α₀ - α₁)) + 1
    refine ⟨K_step, by positivity,
      fun F M u hF hM hu_cont hu_sol hu_hold h hh_pos hh_lt x' hx' y' hy' ↦ ?_⟩
    set v : EuclideanSpace ℝ ι → ℝ := fun z ↦ u (z + h) - u z
    have hzh_hi : ∀ z ∈ ball (0 : EuclideanSpace ℝ ι) r_dom,
        z + h ∈ ball (0 : EuclideanSpace ℝ ι) r_hi :=
      fun z hz ↦ by
        rw [mem_ball, dist_zero_right] at hz ⊢
        calc ‖z + h‖ ≤ ‖z‖ + ‖h‖ := norm_add_le z h
          _ < r_dom + ((r_hi + r_lo) / 2 - r_lo) / 2 := add_lt_add hz hh_lt
          _ = r_hi := by dsimp [r_dom]; ring
    have hr_dom_le_hi : r_dom ≤ r_hi := by dsimp [r_dom]; linarith
    have hr_dom_le_sub : r_dom ≤ 1 - ‖h‖ := by dsimp [r_dom]; linarith
    have hv_sub := (isEllipticViscositySubsolutionOn_translate_sub hF h hu_cont hu_sol).mono
      isOpen_ball (ball_subset_ball hr_dom_le_sub)
    have hv_sup := (isEllipticViscositySupersolutionOn_translate_sub hF h hu_cont hu_sol).mono
      isOpen_ball (ball_subset_ball hr_dom_le_sub)
    have hv_cont : ContinuousOn v (ball (0 : EuclideanSpace ℝ ι) r_dom) :=
      ((hu_cont.comp (continuous_id.add continuous_const).continuousOn)
        fun z hz ↦ ball_subset_ball hr_hi1.le (hzh_hi z hz)).sub
        (hu_cont.mono (ball_subset_ball (hr_dom_le_hi.trans hr_hi1.le)))
    have hv_bdd : ∀ z ∈ ball (0 : EuclideanSpace ℝ ι) r_dom,
        |v z| ≤ C_prev * M * ‖h‖ ^ β_prev := fun z hz ↦ by
      simpa [v, add_sub_cancel_left] using
        hu_hold (z + h) (hzh_hi z hz) z (ball_subset_ball hr_dom_le_hi hz)
    have hsub_v := pucci_holder_subball hα₀_pos hr_mid_lt_dom
      (mul_nonneg (mul_nonneg hCprev.le hM) (Real.rpow_nonneg hh_pos.le _))
      hKS hv_cont hv_bdd hv_sup hv_sub x' hx' y' hy'
    have hdrop := hrpow_drop (ball_subset_ball (by dsimp [r_mid]; linarith) hx')
      (ball_subset_ball (by dsimp [r_mid]; linarith) hy')
    have hK_le : K_raw * C_prev * max 1 (2 ^ (α₀ - α₁)) ≤ K_step := by dsimp [K_step]; linarith
    calc |u (x' + h) - u x' - (u (y' + h) - u y')|
        ≤ K_raw * (C_prev * M * ‖h‖ ^ β_prev) * ‖x' - y'‖ ^ α₀ := hsub_v
      _ ≤ K_raw * (C_prev * M * ‖h‖ ^ β_prev) * (max 1 (2 ^ (α₀ - α₁)) * ‖x' - y'‖ ^ α₁) := by
          gcongr
      _ = (K_raw * C_prev * max 1 (2 ^ (α₀ - α₁))) * M * ‖h‖ ^ β_prev * ‖x' - y'‖ ^ α₁ := by ring
      _ ≤ K_step * M * ‖h‖ ^ β_prev * ‖x' - y'‖ ^ α₁ := by gcongr
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      ∃ C_m : ℝ, 0 < C_m ∧
        ∀ ⦃F : Matrix ι ι ℝ → ℝ⦄ ⦃M : ℝ⦄ ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
          PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic lam Lam F → F 0 = 0 → 0 ≤ M →
          ContinuousOn u (Metric.ball (0 : EuclideanSpace ℝ ι) 1) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) 1, |u x| ≤ M) →
          TauCeti.PDE.IsEllipticViscositySolutionOn (Metric.ball (0 : EuclideanSpace ℝ ι) 1)
            (fun _ _ _ A ↦ -F A) u →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) (rad m),
            ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ ι) (rad m),
              |u x - u y| ≤ C_m * M * ‖x - y‖ ^ ((m : ℝ) * α₁) := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ hmk
      rcases eq_or_ne m 0 with rfl | hm_ne
      · have hrad1_lt1 : rad 1 < 1 := (hrad_bounds 1 (by omega)).2
        set K₁ := max (2 / ((1 - rad 1) / 2) ^ α₀) (C₀ / (1 - rad 1) ^ α₀)
        have hK₁_pos : 0 < K₁ := lt_max_of_lt_left (div_pos zero_lt_two
          (Real.rpow_pos_of_pos (by linarith) _))
        set C₁_base : ℝ := K₁ * max 1 (2 ^ (α₀ - α₁)) + 1
        refine ⟨C₁_base, by positivity,
          fun F M u hF hF0 hM hu_cont hu_bdd hu_sol x hx y hy ↦ ?_⟩
        rw [Nat.cast_one, one_mul]
        have hsub := pucci_holder_subball hα₀_pos hrad1_lt1 hM hKS hu_cont hu_bdd
          (isEllipticViscositySupersolutionOn_pucci_of_homog hF hF0
            (TauCeti.PDE.isEllipticViscositySolutionOn_iff.mp hu_sol).2)
          (isEllipticViscositySubsolutionOn_pucci_of_homog hF hF0
            (TauCeti.PDE.isEllipticViscositySolutionOn_iff.mp hu_sol).1)
          x hx y hy
        have hdrop := hrpow_drop (ball_subset_ball hrad1_lt1.le hx)
          (ball_subset_ball hrad1_lt1.le hy)
        have hC_le : K₁ * max 1 (2 ^ (α₀ - α₁)) ≤ C₁_base := by dsimp [C₁_base]; linarith
        calc |u x - u y| ≤ K₁ * M * ‖x - y‖ ^ α₀ := hsub
          _ ≤ K₁ * M * (max 1 (2 ^ (α₀ - α₁)) * ‖x - y‖ ^ α₁) := by gcongr
          _ = (K₁ * max 1 (2 ^ (α₀ - α₁))) * M * ‖x - y‖ ^ α₁ := by ring
          _ ≤ C₁_base * M * ‖x - y‖ ^ α₁ := by gcongr
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
        obtain ⟨C_m, hCm_pos, hCm⟩ := ih hm1 (by omega)
        set r_hi := rad m; set r_lo := rad (m + 1)
        have hr_lo_pos : 0 < r_lo := hr0.trans_le (hrad_bounds (m + 1) (by omega)).1
        have hr_step : r_lo < r_hi := hrad_step m (by omega)
        have hr_outer_gt : r_lo < (r_hi + r_lo) / 2 := by linarith
        have hr_outer_lt1 : (r_hi + r_lo) / 2 < 1 := by
          linarith [(hrad_bounds m (by omega)).2]
        have hmα₁_pos : 0 < (m : ℝ) * α₁ := mul_pos (by exact_mod_cast hm1) hα₁_pos
        have hsum_lt1 : (m : ℝ) * α₁ + α₁ < 1 := by
          have h2 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
          dsimp [α₁]; rw [mul_one_div, ← add_div, div_lt_one (by linarith)]; linarith
        obtain ⟨K_step, hKstep_pos, hKstep⟩ := hstep_mixed
          hr_lo_pos hr_step (hrad_bounds m (by omega)).2 hCm_pos hmα₁_pos
        obtain ⟨C_lift, hClift_pos, hClift⟩ := holder_of_increment_holder (ι := ι)
          hmα₁_pos hα₁_pos hsum_lt1 hr_outer_gt
        refine ⟨C_lift * (1 + K_step), by positivity,
          fun F M u hF hF0 hM hu_cont hu_bdd hu_sol x hx y hy ↦ ?_⟩
        have h1 := hClift (c := 0) (M := (1 + K_step) * M) (g := u) (by positivity)
          (fun z hz ↦ (hu_bdd z (ball_subset_ball hr_outer_lt1.le hz)).trans
            (le_mul_of_one_le_left hM (by linarith)))
          (fun h hh0 hhlt x' hx' y' hy' ↦ by
            have h2 := hKstep hF hM hu_cont hu_sol (hCm hF hF0 hM hu_cont hu_bdd hu_sol)
              h hh0 hhlt x' hx' y' hy'
            have hK_le : K_step * M ≤ (1 + K_step) * M := by nlinarith
            exact h2.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hh0.le _))
              (Real.rpow_nonneg (norm_nonneg _) _)))
          x hx y hy
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact h1.trans_eq (by ring)
  obtain ⟨C_k, hCk_pos, hCk⟩ := hind k hk_pos le_rfl
  have hkα₁_pos : 0 < (k : ℝ) * α₁ := mul_pos (by exact_mod_cast hk_pos) hα₁_pos
  have hsum_gt1 : 1 < (k : ℝ) * α₁ + α₁ := by
    dsimp [α₁]; rw [mul_one_div, ← add_div, one_lt_div (by linarith)]; linarith
  have hr_fin_gt : r < (rad k + r) / 2 := by linarith
  have hr_fin_lt1 : (rad k + r) / 2 < 1 := by linarith [(hrad_bounds k (by omega)).2]
  obtain ⟨K_fin, hKfin_pos, hKfin⟩ := hstep_mixed
    hr0 hrad_k_gt (hrad_bounds k (by omega)).2 hCk_pos hkα₁_pos
  obtain ⟨C_c1, hCc1_pos, hCc1⟩ := c1alpha_of_increment_holder (ι := ι)
    hsum_gt1 hr_fin_gt
  set C_tot := max 1 (C_c1 * (1 + K_fin))
  have hexp_eq : (k : ℝ) * α₁ + α₁ - 1 = c1AlphaExponent ι lam Lam := by
    rw [c1AlphaExponent_def, dite_eq_left ⟨hlam, hlamLam⟩]
    change (k : ℝ) * α₁ + α₁ - 1 = 1 / (2 * (k : ℝ) + 1)
    dsimp [α₁]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    have hpos2 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    field_simp; ring
  refine ⟨C_tot, by positivity, fun F M u hF hF0 hM hu_cont hu_bdd hu_sol ↦ ?_⟩
  have hres := hCc1 (c := 0) (M := (1 + K_fin) * M) (g := u) (by positivity)
    (hu_cont.mono (ball_subset_ball hr_fin_lt1.le))
    (fun z hz ↦ (hu_bdd z (ball_subset_ball hr_fin_lt1.le hz)).trans
      (le_mul_of_one_le_left hM (by linarith)))
    (fun h hh0 hhlt x' hx' y' hy' ↦ by
      have h2 := hKfin hF hM hu_cont hu_sol (hCk hF hF0 hM hu_cont hu_bdd hu_sol)
        h hh0 hhlt x' hx' y' hy'
      have hK_le : K_fin * M ≤ (1 + K_fin) * M := by nlinarith
      exact h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hh0.le _))
        (Real.rpow_nonneg (norm_nonneg _) _)))
  refine ⟨hres.1, hres.2.1, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · exact (hu_bdd x (ball_subset_ball hr1.le hx)).trans
      (le_mul_of_one_le_left hM (le_max_left _ _))
  · exact (hres.2.2.1 x hx).trans (by
      calc C_c1 * ((1 + K_fin) * M) = (C_c1 * (1 + K_fin)) * M := by ring
        _ ≤ C_tot * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM)
  · rw [← hexp_eq]
    exact (hres.2.2.2 x hx y hy).trans (by
      calc C_c1 * ((1 + K_fin) * M) * ‖x - y‖ ^ ((k : ℝ) * α₁ + α₁ - 1)
          = (C_c1 * (1 + K_fin)) * M * ‖x - y‖ ^ ((k : ℝ) * α₁ + α₁ - 1) := by ring
        _ ≤ C_tot * M * ‖x - y‖ ^ ((k : ℝ) * α₁ + α₁ - 1) := by gcongr; exact le_max_right _ _)

end MainRegularity

/-! ### Section 4: Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma contDiff_quad_and_hessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hT : T.IsSymmetric)
    (a : ℝ) (p x₀ : EuclideanSpace ℝ ι) :
    ContDiff ℝ 2 (fun y ↦ a + ⟪p, y - x₀⟫_ℝ + ⟪T (y - x₀), y - x₀⟫_ℝ / 2) ∧
      ∀ y, TauCeti.PDE.ellipticHessianMatrix
          (fun z ↦ a + ⟪p, z - x₀⟫_ℝ + ⟪T (z - x₀), z - x₀⟫_ℝ / 2) y =
        Matrix.of fun i j ↦ (T (EuclideanSpace.single j 1)).ofLp i := by
  set φ : EuclideanSpace ℝ ι → ℝ := fun y ↦ a + ⟪p, y - x₀⟫_ℝ + ⟪T (y - x₀), y - x₀⟫_ℝ / 2
  have hc2 : ContDiff ℝ 2 φ :=
    (contDiff_const.add (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))).add
      (((T.contDiff.comp (contDiff_id.sub contDiff_const)).inner ℝ
        (contDiff_id.sub contDiff_const)).div_const 2)
  have hfderiv : ∀ y, fderiv ℝ φ y =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (p + T (y - x₀)) := fun y ↦ by
    have hsub : HasFDerivAt (fun z ↦ z - x₀) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) y :=
      (hasFDerivAt_id y).sub_const x₀
    have hlin : HasFDerivAt (fun z ↦ ⟪p, z - x₀⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) p) y :=
      ((innerSL ℝ p).hasFDerivAt.comp y hsub).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply])
    have hquad : HasFDerivAt (fun z ↦ ⟪T (z - x₀), z - x₀⟫_ℝ / 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (T (y - x₀))) y := by
      have h2 := ((T.hasFDerivAt.comp y hsub).inner ℝ hsub).const_mul (1 / 2 : ℝ)
      rw [show (fun z ↦ (1 / 2 : ℝ) * ⟪(⇑T ∘ fun z ↦ z - x₀) z, z - x₀⟫_ℝ) =
          fun z ↦ ⟪T (z - x₀), z - x₀⟫_ℝ / 2 from funext fun z ↦ by dsimp; ring] at h2
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, InnerProductSpace.toDual_apply_apply, Function.comp_apply]
      have hTv : ⟪T v, y - x₀⟫_ℝ = ⟪T (y - x₀), v⟫_ℝ :=
        (hT v (y - x₀)).trans (real_inner_comm _ _)
      rw [hTv]; ring
    exact (((hasFDerivAt_const a y).add hlin).add hquad).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply]) |>.fderiv
  refine ⟨hc2, fun y ↦ ?_⟩
  have h2 : HasFDerivAt (fderiv ℝ φ) ((innerSL ℝ (E := EuclideanSpace ℝ ι)).comp T) y := by
    rw [show fderiv ℝ φ = (fun _ ↦ innerSL ℝ (p - T x₀)) +
        ⇑((innerSL ℝ (E := EuclideanSpace ℝ ι)).comp T) from by
      ext z v; rw [hfderiv z]
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, map_sub]; ring]
    simpa only [zero_add] using (hasFDerivAt_const (innerSL ℝ (p - T x₀)) y).add
      (((innerSL ℝ (E := EuclideanSpace ℝ ι)).comp T).hasFDerivAt (x := y))
  ext i j
  rw [TauCeti.PDE.ellipticHessianMatrix_apply, h2.fderiv, Matrix.of_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hsym : ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      ⟪EuclideanSpace.single i 1, T (EuclideanSpace.single j 1)⟫_ℝ :=
    hT (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [hsym]
  simpa using EuclideanSpace.inner_single_left i (1 : ℝ) (T (EuclideanSpace.single j 1))

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: the harmonic quadratic
`u(x) = (x 0)^2 - (x 1)^2` solves `-trace(D²u) = 0` (`λ = 1, Λ = 1`) on `B(0, 1)`, is bounded by
`1` on `B(0, 1)`, and satisfies `C^1` regularity on `B(0, 1/2)`. -/
theorem witness_viscosity_c1alpha_harmonic_fin2 :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 - (x 1) ^ 2
    PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic 1 1
        (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.trace) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 ∧
      ContinuousOn u (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |u x| ≤ 1) ∧
      TauCeti.PDE.IsEllipticViscositySolutionOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun _ _ _ M ↦ -M.trace) u ∧
      ContDiffOn ℝ 1 u (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := by
  intro u
  have hu_cd : ContDiff ℝ 2 u :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hu_hess : ∀ x : EuclideanSpace ℝ (Fin 2),
      (TauCeti.PDE.ellipticHessianMatrix u x).trace = 0 := by
    intro x
    set T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 * v 0 else -2 * v 1)
          map_add' := fun v w ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
    have hT_symm : T.IsSymmetric := fun a b ↦ by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial]
      dsimp [T]; simp; ring
    have hu_eq : u = fun y ↦ 0 + ⟪(0 : EuclideanSpace ℝ (Fin 2)), y - 0⟫_ℝ +
        ⟪T (y - 0), y - 0⟫_ℝ / 2 := by
      ext y
      simp only [u, inner_zero_left, add_zero, sub_zero, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two, star_trivial]
      dsimp [T]; simp; ring
    obtain ⟨_, hhess⟩ := contDiff_quad_and_hessian T hT_symm 0 0 0
    rw [hu_eq, hhess x, Matrix.trace, Fin.sum_univ_two]
    dsimp [T]; simp
  have hF_ell : PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic 1 1
      (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.trace) :=
    PaperLib.FullyNonlinearElliptic.isUniformlyElliptic_trace zero_lt_one le_rfl le_rfl
  have hF_anti : ∀ ⦃y : EuclideanSpace ℝ (Fin 2)⦄, y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      ∀ (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) ⦃M N : Matrix (Fin 2) (Fin 2) ℝ⦄,
        M.IsSymm → N.IsSymm → M ≤ N → -N.trace ≤ -M.trace :=
    fun _ _ _ _ _ _ _ _ hMN ↦ by
      have htr := (Matrix.le_iff.mp hMN).trace_nonneg
      rw [Matrix.trace_sub] at htr; linarith
  refine ⟨hF_ell, Matrix.trace_zero (Fin 2) ℝ,
    hu_cd.continuous.continuousOn, fun x hx ↦ ?_,
    (TauCeti.PDE.isEllipticViscositySolutionOn_iff_classical isOpen_ball hF_anti
      (fun _ _ ↦ hu_cd.contDiffAt)).mpr fun x _ ↦ by simp [hu_hess x],
    (hu_cd.of_le one_le_two).contDiffOn⟩
  have hnorm : ‖x‖ < 1 := by simpa [mem_ball] using hx
  have hsq : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := by
    have h1 : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [sq]
    nlinarith [norm_nonneg x]
  dsimp [u]; rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- **Sharpness witness on `EuclideanSpace ℝ (Fin 2)`**: `u(x) = |x 0|` is continuous and bounded
by `1` on `B(0, 1)`, but is not differentiable at `0` (hence not a viscosity solution of
`-trace(D²u) = 0`, since `C^{1,\overline{\alpha}}` regularity would force differentiability). -/
theorem witness_viscosity_c1alpha_abs_fin2 :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0|
    ContinuousOn u (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |u x| ≤ 1) ∧
      ¬ DifferentiableAt ℝ u 0 ∧
      ¬ TauCeti.PDE.IsEllipticViscositySolutionOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun _ _ _ M ↦ -M.trace) u := by
  intro u
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hnot_diff : ¬ DifferentiableAt ℝ u 0 := by
    intro hdiff
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hline : DifferentiableAt ℝ (fun t : ℝ ↦ t • e₀) 0 := differentiableAt_id.smul_const e₀
    have hcomp : DifferentiableAt ℝ (u ∘ fun t : ℝ ↦ t • e₀) 0 :=
      DifferentiableAt.comp (0 : ℝ) (by simpa only [zero_smul] using hdiff) hline
    have hfun : (u ∘ fun t : ℝ ↦ t • e₀) = abs := by
      ext t; simp [u, e₀, EuclideanSpace.single]
    rw [hfun] at hcomp
    exact not_differentiableAt_abs_zero hcomp
  have hbdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |u x| ≤ 1 := fun x hx ↦ by
    have hnorm : ‖x‖ < 1 := by simpa [mem_ball] using hx
    have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
    dsimp [u]; rw [abs_abs]; linarith
  refine ⟨hc0.abs.continuousOn, hbdd, hnot_diff, fun hsol ↦ ?_⟩
  obtain ⟨_, _, hreg⟩ := exists_viscosity_c1alpha_ball (ι := Fin 2)
    zero_lt_one le_rfl (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hdiff0 := (hreg
    (PaperLib.FullyNonlinearElliptic.isUniformlyElliptic_trace zero_lt_one le_rfl le_rfl)
    (Matrix.trace_zero (Fin 2) ℝ) zero_le_one hc0.abs.continuousOn hbdd hsol).2.1
    0 (mem_ball_self (by norm_num))
  exact hnot_diff hdiff0

end Witnesses


end FullyNonlinearElliptic
