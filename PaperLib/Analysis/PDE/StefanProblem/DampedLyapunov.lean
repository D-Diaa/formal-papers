/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StefanProblem.DampedBackstepping

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge

/-!
# Target $L^2$ Lyapunov Dissipation for Damped Moving-Boundary Backstepping

Canonical target $L^2([0, s]) \times \mathbb{R}$ Lyapunov functional, exact moving-boundary
dissipation identity, general moving-boundary exponential comparison, and small-$\varepsilon$
target dissipation for the damped-oscillatory backstepping transformation of the one-phase Stefan
problem with boundary heat-flux actuator dynamics, proved under standard Lean axioms.

## Main definitions

- `PaperLib.StefanProblem.dampedLyapunovV`: target $L^2([0, s]) \times \mathbb{R}$ Lyapunov
  functional `(1 / (2 * α)) * ∫₀ˢ w(x)^2 dx + (ε / (2 * β)) * Z^2`.

## Main results

- `PaperLib.StefanProblem.dampedLyapunovV_def`, `PaperLib.StefanProblem.dampedLyapunovV_nonneg`:
  defining formula and nonnegativity of the target Lyapunov functional.
- `PaperLib.StefanProblem.hasDerivWithinAt_dampedLyapunovV`: exact moving-boundary temporal
  derivative identity along target trajectories `w_t = α w_{xx} + R`.
- `PaperLib.StefanProblem.dampedLyapunovV_exp_decay_of_le`: exponential decay via moving-boundary
  Lyapunov comparison for arbitrary growth/decay parameters `0 ≤ a` and `b`.
- `PaperLib.StefanProblem.exists_dampedLyapunovV_dissipation`: existence of a uniform
  small-`ε` threshold `ε* ∈ (0, 2 √(α c₁) / β]` and decay rate `b > 0` yielding disturbed and
  disturbance-free target $L^2$ dissipation inequalities for every `ε ∈ (0, ε*)`.

## References

- S. Koga, M. Diagne, and M. Krstic, "Control and State Estimation of the One-Phase Stefan
  Problem via Backstepping Design," *IEEE Transactions on Automatic Control* (2018),
  doi:10.1109/tac.2018.2836018.
- M. Krstic and A. Smyshlyaev, *Boundary Control of PDEs*, SIAM, 2008,
  ISBN 978-0-89871-650-4.
-/

public section

open MeasureTheory Set Filter Topology intervalIntegral

namespace PaperLib.StefanProblem

/-! ### Canonical Target $L^2$ Lyapunov Functional and Moving-Boundary Derivative -/

section TargetLyapunov

/-- Target $L^2([0, s]) \times \mathbb{R}$ Lyapunov functional
`V = (1 / (2 * α)) * ∫₀ˢ w(x)^2 dx + (ε / (2 * β)) * Z^2`. -/
@[expose] noncomputable def dampedLyapunovV (α β ε s : ℝ) (w : ℝ → ℝ) (Z : ℝ) : ℝ :=
  (1 / (2 * α)) * (∫ x in (0 : ℝ)..s, w x ^ 2) + (ε / (2 * β)) * Z ^ 2

/-- Defining formula for `dampedLyapunovV`. -/
theorem dampedLyapunovV_def (α β ε s : ℝ) (w : ℝ → ℝ) (Z : ℝ) :
    dampedLyapunovV α β ε s w Z =
      (1 / (2 * α)) * (∫ x in (0 : ℝ)..s, w x ^ 2) + (ε / (2 * β)) * Z ^ 2 := rfl

private lemma integral_sq_nonneg' {s : ℝ} (hs : 0 ≤ s) (f : ℝ → ℝ) :
    0 ≤ ∫ x in (0 : ℝ)..s, f x ^ 2 :=
  intervalIntegral.integral_nonneg hs fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `dampedLyapunovV` for `0 < α`, `0 < β`, `0 ≤ ε`, and `0 ≤ s`. -/
theorem dampedLyapunovV_nonneg {α β ε s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 ≤ ε)
    (hs : 0 ≤ s) (w : ℝ → ℝ) (Z : ℝ) : 0 ≤ dampedLyapunovV α β ε s w Z := by
  rw [dampedLyapunovV_def]
  have h1 : 0 ≤ (1 / (2 * α)) * (∫ x in (0 : ℝ)..s, w x ^ 2) :=
    mul_nonneg (by positivity) (integral_sq_nonneg' hs w)
  have h2 : 0 ≤ (ε / (2 * β)) * Z ^ 2 := mul_nonneg (by positivity) (sq_nonneg Z)
  linarith

/-- Exact temporal derivative of `dampedLyapunovV` along a target trajectory `(w, Z)` on
`[t₁, t₂]`. -/
theorem hasDerivWithinAt_dampedLyapunovV {α β ε B t₁ t₂ t₀ s' Z' : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w wx wxx wt R : ℝ → ℝ → ℝ} {s Z : ℝ → ℝ}
    (hw : ContinuousOn (Function.uncurry w) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hwx : ContinuousOn (Function.uncurry wx) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hwt : ContinuousOn (Function.uncurry wt) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hdx : ∀ y ∈ Ioo 0 (s t₀), HasDerivAt (fun r ↦ w r t₀) (wx y t₀) y)
    (hdx' : ∀ y ∈ Ioo 0 (s t₀), HasDerivAt (fun r ↦ wx r t₀) (wxx y t₀) y)
    (hdt : ∀ y ∈ Icc 0 B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ w y τ) (wt y t) (Icc t₁ t₂) t)
    (ht₀ : t₀ ∈ Icc t₁ t₂) (hs0 : 0 ≤ s t₀) (hsB : s t₀ ≤ B)
    (hs_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, s t ∈ Icc 0 B)
    (hs : HasDerivWithinAt s s' (Icc t₁ t₂) t₀)
    (hZ : HasDerivWithinAt Z Z' (Icc t₁ t₂) t₀)
    (hwxx_int : IntervalIntegrable (fun y ↦ wxx y t₀) volume 0 (s t₀))
    (hpde : ∀ y ∈ Icc 0 (s t₀), wt y t₀ = α * wxx y t₀ + R y t₀)
    (hR_int : IntervalIntegrable (fun y ↦ w y t₀ * R y t₀) volume 0 (s t₀)) :
    HasDerivWithinAt (fun t ↦ dampedLyapunovV α β ε (s t) (fun y ↦ w y t) (Z t))
      ((1 / (2 * α)) * w (s t₀) t₀ ^ 2 * s' +
        w (s t₀) t₀ * wx (s t₀) t₀ - w 0 t₀ * wx 0 t₀ -
        (∫ y in (0 : ℝ)..(s t₀), wx y t₀ ^ 2) +
        (1 / α) * (∫ y in (0 : ℝ)..(s t₀), w y t₀ * R y t₀) +
        (ε / β) * Z t₀ * Z') (Icc t₁ t₂) t₀ := by
  have hB0 : (0 : ℝ) ∈ Icc 0 B := ⟨le_rfl, hs0.trans hsB⟩
  have hL2 := hasDerivWithinAt_half_integral_sq hw hwt hdt hB0 ht₀ hs_mem hs
  have hV_w : HasDerivWithinAt (fun t ↦ (1 / (2 * α)) * ∫ x in (0 : ℝ)..(s t), w x t ^ 2)
      ((1 / α) * ((1 / 2 : ℝ) * w (s t₀) t₀ ^ 2 * s' +
        ∫ x in (0 : ℝ)..(s t₀), w x t₀ * wt x t₀)) (Icc t₁ t₂) t₀ := by
    have hmul := hL2.const_mul (1 / α)
    refine (hmul.congr (fun t _ ↦ by ring) (by ring)).congr_deriv (by rfl)
  have hV_Z : HasDerivWithinAt (fun t ↦ (ε / (2 * β)) * Z t ^ 2) ((ε / β) * Z t₀ * Z')
      (Icc t₁ t₂) t₀ := by
    have hsq := (hZ.pow 2).const_mul (ε / (2 * β))
    exact hsq.congr_deriv (by field_simp [hβ]; ring)
  have hwt_eq : (∫ x in (0 : ℝ)..(s t₀), w x t₀ * wt x t₀) =
      α * (∫ x in (0 : ℝ)..(s t₀), w x t₀ * wxx x t₀) +
        ∫ x in (0 : ℝ)..(s t₀), w x t₀ * R x t₀ := by
    have hsub : Icc 0 (s t₀) ⊆ Icc 0 B := Icc_subset_Icc_right hsB
    have hw_s : ContinuousOn (fun y ↦ w y t₀) (Icc 0 (s t₀)) :=
      (continuousOn_slice_left hw ht₀).mono hsub
    have h1 : IntervalIntegrable (fun y ↦ α * (w y t₀ * wxx y t₀)) volume 0 (s t₀) := by
      have hi : IntervalIntegrable (fun y ↦ wxx y t₀ * w y t₀) volume 0 (s t₀) :=
        IntervalIntegrable.mul_continuousOn hwxx_int (uIcc_of_le hs0 ▸ hw_s)
      exact (hi.congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)).const_mul α
    have hcongr : (∫ x in (0 : ℝ)..(s t₀), w x t₀ * wt x t₀) =
        ∫ x in (0 : ℝ)..(s t₀), (α * (w x t₀ * wxx x t₀) + w x t₀ * R x t₀) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        have hy' : y ∈ Icc 0 (s t₀) := uIcc_of_le hs0 ▸ hy
        rw [hpde y hy']; ring
    rw [hcongr, intervalIntegral.integral_add h1 hR_int, intervalIntegral.integral_const_mul]
  have hibp : (∫ x in (0 : ℝ)..(s t₀), w x t₀ * wxx x t₀) =
      w (s t₀) t₀ * wx (s t₀) t₀ - w 0 t₀ * wx 0 t₀ - ∫ x in (0 : ℝ)..(s t₀), wx x t₀ ^ 2 := by
    have hsub : Icc 0 (s t₀) ⊆ Icc 0 B := Icc_subset_Icc_right hsB
    exact integral_mul_deriv2_eq_of_nonneg hs0 ((continuousOn_slice_left hw ht₀).mono hsub)
      ((continuousOn_slice_left hwx ht₀).mono hsub) hdx hdx' hwxx_int
  have hsum := hV_w.add hV_Z
  refine (hsum.congr (fun t _ ↦ by simp only [Pi.add_apply, dampedLyapunovV_def])
    (by simp only [Pi.add_apply, dampedLyapunovV_def])).congr_deriv ?_
  rw [hwt_eq, hibp]
  field_simp [hα]
  ring

/-- Exponential decay of `dampedLyapunovV` via moving-boundary Lyapunov comparison
`ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc` whenever `0 ≤ s(t) ≤ s_r` and
`V'(t) ≤ (-b + a * s'(t)) * V(t)` on `[t₁, t₂)`. -/
theorem dampedLyapunovV_exp_decay_of_le {α β ε s_r a b t₁ t₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 ≤ ε) (ha : 0 ≤ a)
    {s s_d Z : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hV_cont : ContinuousOn (fun t ↦ dampedLyapunovV α β ε (s t) (fun y ↦ w y t) (Z t))
      (Icc t₁ t₂))
    (hs_d : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt s (s_d t) (Icc t₁ t₂) t)
    (hs_nonneg : ∀ t ∈ Icc t₁ t₂, 0 ≤ s t) (hs_le : ∀ t ∈ Icc t₁ t₂, s t ≤ s_r)
    (hVd : ∀ t ∈ Ico t₁ t₂, ∃ V' : ℝ,
      HasDerivWithinAt (fun τ ↦ dampedLyapunovV α β ε (s τ) (fun y ↦ w y τ) (Z τ))
        V' (Icc t₁ t₂) t ∧
      V' ≤ -b * dampedLyapunovV α β ε (s t) (fun y ↦ w y t) (Z t) +
        a * s_d t * dampedLyapunovV α β ε (s t) (fun y ↦ w y t) (Z t))
    {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    dampedLyapunovV α β ε (s t) (fun y ↦ w y t) (Z t) ≤
      Real.exp (a * s_r) *
        dampedLyapunovV α β ε (s t₁) (fun y ↦ w y t₁) (Z t₁) *
        Real.exp (-b * (t - t₁)) := by
  let V : ℝ → ℝ := fun τ ↦ dampedLyapunovV α β ε (s τ) (fun y ↦ w y τ) (Z τ)
  let W : ℝ → ℝ := fun τ ↦ Real.exp (-a * s τ) * V τ
  have hs_cont : ContinuousOn s (Icc t₁ t₂) := fun τ hτ ↦ (hs_d τ hτ).continuousWithinAt
  have hW_cont : ContinuousOn W (Icc t₁ t₂) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.comp
      hs_cont fun _ _ ↦ Set.mem_univ _).mul hV_cont
  have hW_sub : ∀ τ ∈ Ico t₁ t₂, Ico τ t₂ ⊆ Icc t₁ t₂ := fun τ hτ _ hr ↦
    ⟨hτ.1.trans hr.1, hr.2.le⟩
  have hW_nhds : ∀ τ ∈ Ico t₁ t₂, Ico τ t₂ ∈ 𝓝[Ici τ] τ := fun τ hτ ↦ by
    rw [mem_nhdsWithin]
    exact ⟨Iio t₂, isOpen_Iio, hτ.2, fun r hr ↦ ⟨hr.2, hr.1⟩⟩
  choose V' hVd_has hVd_le using fun τ hτ ↦ hVd τ hτ
  let W' : ℝ → ℝ := fun τ ↦
    if hτ : τ ∈ Ico t₁ t₂ then Real.exp (-a * s τ) * (V' τ hτ - a * s_d τ * V τ) else 0
  have hW_deriv : ∀ τ ∈ Ico t₁ t₂, HasDerivWithinAt W (W' τ) (Ici τ) τ := fun τ hτ ↦ by
    have hτ_icc := Ico_subset_Icc_self hτ
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-a * s r))
        (-a * s_d τ * Real.exp (-a * s τ)) (Icc t₁ t₂) τ := by
      have h1 := ((hs_d τ hτ_icc).const_mul (-a)).exp
      exact h1.congr_deriv (by ring)
    have hprod := hexp.mul (hVd_has τ hτ)
    have h_eq : Real.exp (-a * s τ) * (V' τ hτ - a * s_d τ * V τ) = W' τ := by
      dsimp only [W']; simp only [hτ, ↓reduceDIte]
    have hmono : HasDerivWithinAt W (W' τ) (Ico τ t₂) τ :=
      (hprod.congr_deriv (by rw [← h_eq]; ring)).mono (hW_sub τ hτ)
    exact hmono.mono_of_mem_nhdsWithin (hW_nhds τ hτ)
  have hW_le : ∀ τ ∈ Ico t₁ t₂, W' τ ≤ -b * W τ := fun τ hτ ↦ by
    have h_eq : W' τ = Real.exp (-a * s τ) * (V' τ hτ - a * s_d τ * V τ) := by
      dsimp only [W']; simp only [hτ, ↓reduceDIte]
    rw [h_eq]
    have hle := hVd_le τ hτ
    have hexp_nn : 0 ≤ Real.exp (-a * s τ) := (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left (show V' τ hτ - a * s_d τ * V τ ≤ -b * V τ by
      linarith) hexp_nn
    linarith [show Real.exp (-a * s τ) * (-b * V τ) = -b * W τ by dsimp only [W]; ring]
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hW_deriv hW_le ht
  have ht₁_icc : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, ht.1.trans ht.2⟩
  have h_pos : 0 < Real.exp (a * s t) := Real.exp_pos _
  have h_mul := mul_le_mul_of_nonneg_left hcomp h_pos.le
  have h_cancel : Real.exp (a * s t) * W t = V t := by
    dsimp only [W]
    rw [← mul_assoc, ← Real.exp_add, show a * s t + -a * s t = 0 by ring, Real.exp_zero, one_mul]
  have h_rhs : Real.exp (a * s t) * (W t₁ * Real.exp (-(b * (t - t₁)))) =
      Real.exp (a * (s t - s t₁)) * V t₁ * Real.exp (-b * (t - t₁)) := by
    dsimp only [W]
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
    congr 2
    · congr 1; ring
    · ring
  have h_exp_sr : Real.exp (a * (s t - s t₁)) ≤ Real.exp (a * s_r) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith [hs_le t ht, hs_nonneg t₁ ht₁_icc]) ha
  have hV_nn : 0 ≤ V t₁ := dampedLyapunovV_nonneg hα hβ hε (hs_nonneg t₁ ht₁_icc) _ _
  have h_exp_nn : 0 ≤ Real.exp (-b * (t - t₁)) := (Real.exp_pos _).le
  rw [h_cancel, h_rhs] at h_mul
  calc V t ≤ Real.exp (a * (s t - s t₁)) * V t₁ * Real.exp (-b * (t - t₁)) := h_mul
    _ ≤ Real.exp (a * s_r) * V t₁ * Real.exp (-b * (t - t₁)) := by gcongr

end TargetLyapunov

/-! ### Small-$\varepsilon$ Target $L^2$ Dissipation -/

section SmallEpsilonDissipation

private noncomputable def dampedGrowthRate (α β c₁ ε s_r : ℝ) : ℝ :=
  (2 * β * ε / α) * max 1 (α * c₁ ^ 2 * s_r / (2 * β ^ 3 * ε ^ 3))

private lemma dampedGrowthRate_def (α β c₁ ε s_r : ℝ) : dampedGrowthRate α β c₁ ε s_r =
    (2 * β * ε / α) * max 1 (α * c₁ ^ 2 * s_r / (2 * β ^ 3 * ε ^ 3)) := rfl

private lemma dampedGrowthRate_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (c₁ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (s_r : ℝ) : 0 < dampedGrowthRate α β c₁ ε s_r := by
  rw [dampedGrowthRate_def]
  exact mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

private noncomputable def dampedDecayRate (α c₁ s_r : ℝ) : ℝ :=
  (1 / 8 : ℝ) * min (α / s_r ^ 2) c₁

private lemma dampedDecayRate_def (α c₁ s_r : ℝ) :
    dampedDecayRate α c₁ s_r = (1 / 8 : ℝ) * min (α / s_r ^ 2) c₁ := rfl

private lemma dampedDecayRate_pos {α c₁ s_r : ℝ} (hα : 0 < α) (hc₁ : 0 < c₁) (hs_r : 0 < s_r) :
    0 < dampedDecayRate α c₁ s_r := by
  rw [dampedDecayRate_def]
  exact mul_pos (by positivity) (lt_min (by positivity) hc₁)

private noncomputable def dampedEpsStar (α β c₁ s_r : ℝ) : ℝ :=
  let M_ψ := 3 * Real.sqrt (α * c₁) / β
  let L := 1 + 3 * Real.sqrt (α * c₁) * s_r / α
  min 1
    (min (Real.sqrt (α * c₁) / β)
      (min (α / (64 * β * s_r * L))
        ((15 * c₁ / (16 * β)) /
          (3 / (8 * s_r) + 6 * (β / α) * M_ψ * L +
            104 * (β / α) ^ 2 * s_r * M_ψ ^ 2 * L ^ 2))))

private lemma dampedEpsStar_pos {α β c₁ s_r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hs_r : 0 < s_r) : 0 < dampedEpsStar α β c₁ s_r := by
  dsimp only [dampedEpsStar]
  have hL : 0 < 1 + 3 * Real.sqrt (α * c₁) * s_r / α := by positivity
  have hM : 0 < 3 * Real.sqrt (α * c₁) / β := by positivity
  refine lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (div_pos (by positivity) (by positivity))))

private lemma dampedEpsStar_le_subcritical {α β c₁ s_r : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) :
    dampedEpsStar α β c₁ s_r ≤ 2 * Real.sqrt (α * c₁) / β := by
  have h1 : dampedEpsStar α β c₁ s_r ≤ Real.sqrt (α * c₁) / β :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h3 : 0 ≤ Real.sqrt (α * c₁) / β := div_nonneg (Real.sqrt_nonneg _) hβ.le
  have h4 : 0 < α * c₁ := mul_pos hα hc₁
  calc dampedEpsStar α β c₁ s_r ≤ Real.sqrt (α * c₁) / β := h1
    _ ≤ 2 * (Real.sqrt (α * c₁) / β) := by linarith
    _ = 2 * Real.sqrt (α * c₁) / β := by ring

private noncomputable def dampedDisturbanceConst (α β c₁ ε s_r : ℝ) : ℝ :=
  let b := dampedDecayRate α c₁ s_r
  (s_r * (c₁ * β⁻¹ * s_r + ε) ^ 2) / (α * b) + ε / (β * b)

private lemma dampedDisturbanceConst_def (α β c₁ ε s_r : ℝ) : dampedDisturbanceConst α β c₁ ε s_r =
    (s_r * (c₁ * β⁻¹ * s_r + ε) ^ 2) / (α * dampedDecayRate α c₁ s_r) +
      ε / (β * dampedDecayRate α c₁ s_r) := rfl

private lemma dampedDisturbanceConst_pos {α β c₁ ε s_r : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc₁ : 0 < c₁) (hε : 0 < ε) (hs_r : 0 < s_r) :
    0 < dampedDisturbanceConst α β c₁ ε s_r := by
  rw [dampedDisturbanceConst_def]
  have hb := dampedDecayRate_pos hα hc₁ hs_r
  positivity

private lemma abs_dampedP1_add_eps_le {α β c₁ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hε : 0 < ε) (hε_ub : ε ≤ Real.sqrt (α * c₁) / β) :
    |dampedP1 α β c₁ ε| + ε ≤ 3 * Real.sqrt (α * c₁) / β := by
  have hrt_pos : 0 < Real.sqrt (α * c₁) := Real.sqrt_pos.mpr (mul_pos hα hc₁)
  have hlt : ε < 2 * Real.sqrt (α * c₁) / β := by
    have h0 : 0 < Real.sqrt (α * c₁) / β := div_pos hrt_pos hβ
    have h1 : 2 * Real.sqrt (α * c₁) / β = 2 * (Real.sqrt (α * c₁) / β) := by ring
    linarith
  have hsq : (ε * β) ^ 2 ≤ α * c₁ := by
    have hle : ε * β ≤ Real.sqrt (α * c₁) := (le_div_iff₀ hβ).mp hε_ub
    calc (ε * β) ^ 2 ≤ Real.sqrt (α * c₁) ^ 2 :=
          sq_le_sq' (by linarith [mul_pos hε hβ, Real.sqrt_nonneg (α * c₁)]) hle
      _ = α * c₁ := Real.sq_sqrt (by positivity)
  have hω_sq : α * c₁ / (4 * α ^ 2) ≤ dampedOmega α β c₁ ε ^ 2 := by
    rw [dampedOmega_sq hα hβ hc₁ hε hlt]
    exact div_le_div_of_nonneg_right (by linarith [mul_pos hα hc₁]) (by positivity)
  have hω_lo : Real.sqrt (α * c₁) / (2 * α) ≤ dampedOmega α β c₁ ε := by
    have hrt := Real.sqrt_le_sqrt hω_sq
    rw [Real.sqrt_div (by positivity),
      show 4 * α ^ 2 = (2 * α) ^ 2 by ring, Real.sqrt_sq (by positivity),
      Real.sqrt_sq (dampedOmega_pos hα hβ hc₁ hε hlt).le] at hrt
    exact hrt
  have hω : 0 < dampedOmega α β c₁ ε := dampedOmega_pos hα hβ hc₁ hε hlt
  have hnum : |2 * α * c₁ - (ε * β) ^ 2| ≤ 2 * α * c₁ := by
    rw [abs_of_nonneg (by linarith [mul_pos hα hc₁])]; linarith [sq_nonneg (ε * β)]
  have hp1_bd : |dampedP1 α β c₁ ε| ≤ 2 * Real.sqrt (α * c₁) / β := by
    rw [dampedP1_def, neg_mul, abs_neg, abs_mul, one_div, abs_inv,
      abs_of_pos (by positivity : 0 < 2 * α * β * dampedOmega α β c₁ ε)]
    have hinv : (2 * α * β * dampedOmega α β c₁ ε)⁻¹ ≤
        (2 * α * β * (Real.sqrt (α * c₁) / (2 * α)))⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr)
    calc (2 * α * β * dampedOmega α β c₁ ε)⁻¹ * |2 * α * c₁ - (ε * β) ^ 2|
        ≤ (2 * α * β * (Real.sqrt (α * c₁) / (2 * α)))⁻¹ * (2 * α * c₁) :=
          mul_le_mul hinv hnum (abs_nonneg _) (by positivity)
      _ = 2 * (α * c₁ / Real.sqrt (α * c₁)) / β := by
          field_simp [hα.ne', hβ.ne', hrt_pos.ne']
      _ = 2 * Real.sqrt (α * c₁) / β := by
          have hmul : α * c₁ / Real.sqrt (α * c₁) = Real.sqrt (α * c₁) :=
            (div_eq_iff hrt_pos.ne').mpr (Real.mul_self_sqrt (by positivity)).symm
          rw [hmul]
  have h_sum : 2 * Real.sqrt (α * c₁) / β + Real.sqrt (α * c₁) / β =
      3 * Real.sqrt (α * c₁) / β := by ring
  linarith

private lemma dampedBackstepInv_zero_abs_le {α β c₁ ε s s_r : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hε : 0 < ε) (hs0 : 0 ≤ s) (hsr : s ≤ s_r) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 s)) (Z : ℝ) :
    |dampedBackstepInv α β c₁ ε s w Z 0| ≤
      |w 0| + (β / α) * (|dampedP1 α β c₁ ε| + ε) * Real.sqrt s_r *
        Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2) + (|dampedP1 α β c₁ ε| + ε) * |Z| := by
  have hpsi_bd : ∀ z : ℝ, z ≤ 0 → |dampedPsi α β c₁ ε z| ≤ |dampedP1 α β c₁ ε| + ε := fun z hz ↦ by
    rw [dampedPsi_apply, abs_mul]
    have hexp : |Real.exp (dampedLambda α β ε * z)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      have hlam : 0 ≤ dampedLambda α β ε := by rw [dampedLambda_def]; positivity
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam hz)
    have htrig : |dampedP1 α β c₁ ε * Real.sin (dampedOmega α β c₁ ε * z) +
        ε * Real.cos (dampedOmega α β c₁ ε * z)| ≤ |dampedP1 α β c₁ ε| + ε := by
      calc |dampedP1 α β c₁ ε * Real.sin (dampedOmega α β c₁ ε * z) +
              ε * Real.cos (dampedOmega α β c₁ ε * z)|
          ≤ |dampedP1 α β c₁ ε * Real.sin (dampedOmega α β c₁ ε * z)| +
              |ε * Real.cos (dampedOmega α β c₁ ε * z)| := abs_add_le _ _
        _ = |dampedP1 α β c₁ ε| * |Real.sin _| + |ε| * |Real.cos _| := by rw [abs_mul, abs_mul]
        _ ≤ |dampedP1 α β c₁ ε| * 1 + ε * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · rw [abs_of_pos hε]
            · exact Real.abs_cos_le_one _
        _ = |dampedP1 α β c₁ ε| + ε := by ring
    exact (mul_le_mul hexp htrig (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
  have hM : 0 ≤ |dampedP1 α β c₁ ε| + ε := by positivity
  have hint_bd : |∫ y in (0 : ℝ)..s, dampedPsi α β c₁ ε (0 - y) * w y| ≤
      (|dampedP1 α β c₁ ε| + ε) * Real.sqrt s_r * Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2) := by
    have hi : IntervalIntegrable (fun y ↦ dampedPsi α β c₁ ε (0 - y) * w y) volume 0 s :=
      (((continuous_dampedPsi α β c₁ ε).comp (continuous_const.sub continuous_id)).continuousOn.mul
        hw).intervalIntegrable_of_Icc hs0
    have hi_sq : IntervalIntegrable (fun y ↦ (dampedPsi α β c₁ ε (0 - y) * w y) ^ 2) volume 0 s :=
      ((((continuous_dampedPsi α β c₁ ε).comp
        (continuous_const.sub continuous_id)).continuousOn.mul hw).pow 2).intervalIntegrable_of_Icc
        hs0
    have hcs := sq_integral_zero_le_max_mul_integral_sq hs0 hsr hi hi_sq
    have hmono : (∫ y in (0 : ℝ)..s, (dampedPsi α β c₁ ε (0 - y) * w y) ^ 2) ≤
        (|dampedP1 α β c₁ ε| + ε) ^ 2 * ∫ y in (0 : ℝ)..s, w y ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hs0 hi_sq
        (((hw.pow 2).intervalIntegrable_of_Icc hs0).const_mul _) fun y hy ↦ ?_
      rw [mul_pow, ← sq_abs (dampedPsi α β c₁ ε (0 - y))]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hpsi_bd (0 - y) (by linarith [hy.1])) 2) (sq_nonneg _)
    have hsq_le : (∫ y in (0 : ℝ)..s, dampedPsi α β c₁ ε (0 - y) * w y) ^ 2 ≤
        ((|dampedP1 α β c₁ ε| + ε) * Real.sqrt s_r *
          Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2)) ^ 2 := by
      have hs_r_nn : 0 ≤ s_r := hs0.trans hsr
      have hw2_nn : 0 ≤ ∫ y in (0 : ℝ)..s, w y ^ 2 := integral_sq_nonneg' hs0 w
      calc (∫ y in (0 : ℝ)..s, dampedPsi α β c₁ ε (0 - y) * w y) ^ 2
          ≤ s_r * ∫ y in (0 : ℝ)..s, (dampedPsi α β c₁ ε (0 - y) * w y) ^ 2 := hcs
        _ ≤ s_r * ((|dampedP1 α β c₁ ε| + ε) ^ 2 * ∫ y in (0 : ℝ)..s, w y ^ 2) :=
            mul_le_mul_of_nonneg_left hmono hs_r_nn
        _ = ((|dampedP1 α β c₁ ε| + ε) * Real.sqrt s_r *
              Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hs_r_nn, Real.sq_sqrt hw2_nn]; ring
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))
  rw [dampedBackstepInv_apply]
  have htri1 := abs_sub (w 0 - (β / α) * ∫ y in (0 : ℝ)..s, dampedPsi α β c₁ ε (0 - y) * w y)
    (dampedPsi α β c₁ ε (0 - s) * Z)
  have htri2 := abs_sub (w 0) ((β / α) * ∫ y in (0 : ℝ)..s, dampedPsi α β c₁ ε (0 - y) * w y)
  have h1 : |(β / α) * ∫ y in (0 : ℝ)..s, dampedPsi α β c₁ ε (0 - y) * w y| ≤
      (β / α) * (|dampedP1 α β c₁ ε| + ε) * Real.sqrt s_r *
        Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2) := by
    rw [abs_mul, abs_of_pos (div_pos hβ hα), mul_assoc (β / α)]
    exact (mul_le_mul_of_nonneg_left hint_bd (div_pos hβ hα).le).trans_eq (by ring)
  have h2 : |dampedPsi α β c₁ ε (0 - s) * Z| ≤ (|dampedP1 α β c₁ ε| + ε) * |Z| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hpsi_bd (0 - s) (by linarith)) (abs_nonneg Z)
  linarith

private lemma target_w_bounds_of_right {w wx : ℝ → ℝ} {ε Z s s_r : ℝ} (hs0 : 0 ≤ s)
    (hsr : s ≤ s_r) (hw : ContinuousOn w (Icc 0 s)) (hwx : ContinuousOn wx (Icc 0 s))
    (hdx : ∀ y ∈ Ioo 0 s, HasDerivAt w (wx y) y) (hws : w s = ε * Z) :
    w 0 ^ 2 ≤ 2 * ε ^ 2 * Z ^ 2 + 2 * s_r * ∫ y in (0 : ℝ)..s, wx y ^ 2 ∧
      (∫ y in (0 : ℝ)..s, w y ^ 2) ≤
        2 * s_r * ε ^ 2 * Z ^ 2 + s_r ^ 2 * ∫ y in (0 : ℝ)..s, wx y ^ 2 := by
  let g : ℝ → ℝ := fun y ↦ w (s - y)
  let gx : ℝ → ℝ := fun y ↦ -wx (s - y)
  have hg_c : ContinuousOn g (Icc 0 s) :=
    hw.comp (continuous_const.sub continuous_id).continuousOn fun y (hy : y ∈ Icc 0 s) ↦
      ⟨by change 0 ≤ s - y; linarith [hy.2], by change s - y ≤ s; linarith [hy.1]⟩
  have hgx_c : ContinuousOn gx (Icc 0 s) :=
    (hwx.comp (continuous_const.sub continuous_id).continuousOn fun y (hy : y ∈ Icc 0 s) ↦
      ⟨by change 0 ≤ s - y; linarith [hy.2], by change s - y ≤ s; linarith [hy.1]⟩).neg
  have hdg : ∀ y ∈ Ioo 0 s, HasDerivAt g (gx y) y := fun y hy ↦ by
    have hcomp := (hdx (s - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).comp y
      ((hasDerivAt_id' y).const_sub s)
    exact hcomp.congr_deriv (by dsimp only [gx]; ring)
  have hi1 : IntervalIntegrable gx volume 0 s := hgx_c.intervalIntegrable_of_Icc hs0
  have hi2 : IntervalIntegrable (fun y ↦ gx y ^ 2) volume 0 s :=
    (hgx_c.pow 2).intervalIntegrable_of_Icc hs0
  have hgx_sq : (∫ y in (0 : ℝ)..s, gx y ^ 2) = ∫ y in (0 : ℝ)..s, wx y ^ 2 := by
    have hsym := intervalIntegral.integral_comp_sub_left (fun y ↦ wx y ^ 2) s (a := 0) (b := s)
    simp only [sub_zero, sub_self] at hsym
    rw [← hsym]
    exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only [gx]; ring
  have hw0_sq : w 0 ^ 2 ≤ 2 * ε ^ 2 * Z ^ 2 + 2 * s_r * ∫ y in (0 : ℝ)..s, wx y ^ 2 := by
    have hinc := sq_right_le_two_mul_left_add_two_mul_integral_deriv_sq hs0 hg_c hdg hi1 hi2
    simp only [g, sub_self, sub_zero, hws, mul_pow] at hinc
    have hle : s * ∫ y in (0 : ℝ)..s, wx y ^ 2 ≤ s_r * ∫ y in (0 : ℝ)..s, wx y ^ 2 :=
      mul_le_mul_of_nonneg_right hsr (integral_sq_nonneg' hs0 wx)
    rw [hgx_sq] at hinc
    linarith
  have hw_L2 : (∫ y in (0 : ℝ)..s, w y ^ 2) ≤
      2 * s_r * ε ^ 2 * Z ^ 2 + s_r ^ 2 * ∫ y in (0 : ℝ)..s, wx y ^ 2 := by
    have hint := integral_sq_le_two_mul_left_add_sq_mul_integral_deriv_sq hs0 hg_c hdg hi1 hi2
    have hsym : (∫ y in (0 : ℝ)..s, g y ^ 2) = ∫ y in (0 : ℝ)..s, w y ^ 2 := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun y ↦ w y ^ 2) s (a := 0) (b := s)
      simp only [sub_zero, sub_self] at h1
      exact h1
    simp only [g, sub_zero, hws, mul_pow] at hint
    rw [hsym, hgx_sq] at hint
    have hs2 : s ^ 2 ≤ s_r ^ 2 := pow_le_pow_left₀ hs0 hsr 2
    have hZ2 : 0 ≤ 2 * ε ^ 2 * Z ^ 2 := by positivity
    have hI2 := integral_sq_nonneg' hs0 wx
    nlinarith
  exact ⟨hw0_sq, hw_L2⟩

private lemma target_growth_ineq {α β c₁ ε s s_r : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc₁ : 0 < c₁) (hε : 0 < ε) (hs0 : 0 ≤ s) (hsr : s ≤ s_r) (w : ℝ → ℝ) (Z s' : ℝ)
    (hw_int : IntervalIntegrable (fun y ↦ w y ^ 2) volume 0 s)
    (hw1_int : IntervalIntegrable w volume 0 s) :
    (ε ^ 2 / (2 * α)) * Z ^ 2 * s' + (c₁ / (α * β)) * s' * Z * (∫ y in (0 : ℝ)..s, w y) ≤
      dampedGrowthRate α β c₁ ε s_r * |s'| * dampedLyapunovV α β ε s w Z := by
  set a := dampedGrowthRate α β c₁ ε s_r
  set M := max 1 (α * c₁ ^ 2 * s_r / (2 * β ^ 3 * ε ^ 3))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : α * c₁ ^ 2 * s_r / (2 * β ^ 3 * ε ^ 3) ≤ M := le_max_right _ _
  have ha_eq : a = (2 * β * ε / α) * M := dampedGrowthRate_def α β c₁ ε s_r
  have hW_nn : 0 ≤ ∫ y in (0 : ℝ)..s, w y ^ 2 := integral_sq_nonneg' hs0 w
  have hcs : |∫ y in (0 : ℝ)..s, w y| ≤ Real.sqrt s_r * Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2) := by
    have hsq := sq_integral_zero_le_max_mul_integral_sq hs0 hsr hw1_int hw_int
    have hsq2 : (∫ y in (0 : ℝ)..s, w y) ^ 2 ≤
        (Real.sqrt s_r * Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hs0.trans hsr), Real.sq_sqrt hW_nn]
      exact hsq
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq2 (by positivity))
  have hZ_cross : |Z * ∫ y in (0 : ℝ)..s, w y| ≤
      |Z| * (Real.sqrt s_r * Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg Z)
  have hmain : (ε ^ 2 / (2 * α)) * Z ^ 2 + (c₁ / (α * β)) * |Z * ∫ y in (0 : ℝ)..s, w y| ≤
      a * dampedLyapunovV α β ε s w Z := by
    have hcw : a / (2 * α) = (β * ε / α ^ 2) * M := by rw [ha_eq]; field_simp [hα.ne']
    have hquad : (a / (2 * α)) * (∫ y in (0 : ℝ)..s, w y ^ 2) +
        (a * ε / (2 * β) - ε ^ 2 / (2 * α)) * Z ^ 2 -
        (c₁ / (α * β)) * Real.sqrt s_r * |Z| * Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2) ≥ 0 := by
      have hcZ : a * ε / (2 * β) - ε ^ 2 / (2 * α) ≥ (M * ε ^ 2 / (2 * α)) := by
        rw [ha_eq]; field_simp [hα.ne', hβ.ne']; nlinarith [sq_nonneg ε]
      have hdisc : ((c₁ / (α * β)) * Real.sqrt s_r) ^ 2 ≤
          4 * ((β * ε / α ^ 2) * M) * (M * ε ^ 2 / (2 * α)) := by
        have hM_sq : M ≤ M ^ 2 := by nlinarith
        have hM_bound : α * c₁ ^ 2 * s_r / (2 * β ^ 3 * ε ^ 3) ≤ M ^ 2 := hM2.trans hM_sq
        have hmul : α * c₁ ^ 2 * s_r ≤ 2 * β ^ 3 * ε ^ 3 * M ^ 2 := by
          have := mul_le_mul_of_nonneg_left hM_bound (by positivity : 0 ≤ 2 * β ^ 3 * ε ^ 3)
          rwa [mul_div_cancel₀ _ (by positivity)] at this
        rw [mul_pow, Real.sq_sqrt (hs0.trans hsr)]
        have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ α ^ 3 * β ^ 2)
        have hl : (c₁ / (α * β)) ^ 2 * s_r = (α * c₁ ^ 2 * s_r) / (α ^ 3 * β ^ 2) := by
          field_simp [hα.ne', hβ.ne']
        have hr : 4 * ((β * ε / α ^ 2) * M) * (M * ε ^ 2 / (2 * α)) =
            (2 * β ^ 3 * ε ^ 3 * M ^ 2) / (α ^ 3 * β ^ 2) := by
          field_simp [hα.ne', hβ.ne']; ring
        rw [hl, hr]; exact hdiv
      have hsq_nonneg : 0 ≤ (Real.sqrt ((β * ε / α ^ 2) * M) *
          Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2) - Real.sqrt (M * ε ^ 2 / (2 * α)) * |Z|) ^ 2 :=
        sq_nonneg _
      have h1 : (c₁ / (α * β)) * Real.sqrt s_r ≤
          2 * Real.sqrt ((β * ε / α ^ 2) * M) * Real.sqrt (M * ε ^ 2 / (2 * α)) := by
        have hle := Real.sqrt_le_sqrt hdisc
        have hlhs : Real.sqrt (4 * ((β * ε / α ^ 2) * M) * (M * ε ^ 2 / (2 * α))) =
            2 * Real.sqrt ((β * ε / α ^ 2) * M) * Real.sqrt (M * ε ^ 2 / (2 * α)) := by
          rw [show 4 * ((β * ε / α ^ 2) * M) * (M * ε ^ 2 / (2 * α)) =
              2 ^ 2 * (((β * ε / α ^ 2) * M) * (M * ε ^ 2 / (2 * α))) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
          ring
        rw [hlhs, Real.sqrt_sq (by positivity)] at hle
        exact hle
      have h2 : (c₁ / (α * β)) * Real.sqrt s_r * |Z| * Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2) ≤
          2 * Real.sqrt ((β * ε / α ^ 2) * M) * Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2) *
            (Real.sqrt (M * ε ^ 2 / (2 * α)) * |Z|) := by
        have hnn : 0 ≤ |Z| * Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h1 hnn]
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hW_nn,
        Real.sq_sqrt (by positivity), sq_abs Z] at hsq_nonneg
      rw [hcw]
      have h_lin : 0 ≤ (β * ε / α ^ 2 * M) * (∫ y in (0 : ℝ)..s, w y ^ 2) +
          (M * ε ^ 2 / (2 * α)) * Z ^ 2 -
          2 * Real.sqrt (β * ε / α ^ 2 * M) * Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2) *
            (Real.sqrt (M * ε ^ 2 / (2 * α)) * |Z|) := by
        linarith only [hsq_nonneg, show 2 * (Real.sqrt (β * ε / α ^ 2 * M) *
            Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2)) * (Real.sqrt (M * ε ^ 2 / (2 * α)) * |Z|) =
            2 * Real.sqrt (β * ε / α ^ 2 * M) * Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2) *
              (Real.sqrt (M * ε ^ 2 / (2 * α)) * |Z|) by ring]
      have h_z2 : (M * ε ^ 2 / (2 * α)) * Z ^ 2 ≤ (a * ε / (2 * β) - ε ^ 2 / (2 * α)) * Z ^ 2 :=
        mul_le_mul_of_nonneg_right hcZ (sq_nonneg Z)
      linarith only [h_lin, h_z2, h2]
    have hZ_step : (c₁ / (α * β)) * |Z * ∫ y in (0 : ℝ)..s, w y| ≤
        (c₁ / (α * β)) * Real.sqrt s_r * |Z| * Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2) := by
      have hnn : 0 ≤ c₁ / (α * β) := by positivity
      calc (c₁ / (α * β)) * |Z * ∫ y in (0 : ℝ)..s, w y|
          ≤ (c₁ / (α * β)) * (|Z| * (Real.sqrt s_r * Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2))) :=
            mul_le_mul_of_nonneg_left hZ_cross hnn
        _ = (c₁ / (α * β)) * Real.sqrt s_r * |Z| * Real.sqrt (∫ y in (0 : ℝ)..s, w y ^ 2) := by
            ring
    rw [dampedLyapunovV_def]
    have h_split : a * ((1 / (2 * α)) * (∫ y in (0 : ℝ)..s, w y ^ 2) + (ε / (2 * β)) * Z ^ 2) =
        (a / (2 * α)) * (∫ y in (0 : ℝ)..s, w y ^ 2) + (a * ε / (2 * β)) * Z ^ 2 := by ring
    linarith
  have hs_1 : (ε ^ 2 / (2 * α)) * Z ^ 2 * s' ≤ (ε ^ 2 / (2 * α)) * Z ^ 2 * |s'| :=
    mul_le_mul_of_nonneg_left (le_abs_self s') (by positivity)
  have hs_2 : (c₁ / (α * β)) * s' * Z * (∫ y in (0 : ℝ)..s, w y) ≤
      |s'| * ((c₁ / (α * β)) * |Z * ∫ y in (0 : ℝ)..s, w y|) := by
    have h_eq : (c₁ / (α * β)) * s' * Z * (∫ y in (0 : ℝ)..s, w y) ≤
        |(c₁ / (α * β)) * s' * Z * (∫ y in (0 : ℝ)..s, w y)| := le_abs_self _
    have h_abs : |(c₁ / (α * β)) * s' * Z * (∫ y in (0 : ℝ)..s, w y)| =
        |s'| * ((c₁ / (α * β)) * |Z * ∫ y in (0 : ℝ)..s, w y|) := by
      rw [mul_assoc (c₁ / (α * β)), mul_assoc (c₁ / (α * β)), abs_mul,
        abs_of_pos (by positivity : 0 < c₁ / (α * β)), mul_assoc s', abs_mul s']
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hmain (abs_nonneg s')
  linarith

private lemma target_dissipation_pointwise_core {α β c₁ ε s s_r k h₃ Z : ℝ} {w wx : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hs_r : 0 < s_r)
    (hε : 0 < ε) (hε_star : ε < dampedEpsStar α β c₁ s_r)
    (hs0 : 0 ≤ s) (hsr : s ≤ s_r)
    (hw : ContinuousOn w (Icc 0 s)) (hwx : ContinuousOn wx (Icc 0 s))
    (hdx : ∀ y ∈ Ioo 0 s, HasDerivAt w (wx y) y)
    (hws : w s = ε * Z) (hwx0 : wx 0 = h₃ / k - (β * ε / α) * dampedBackstepInv α β c₁ ε s w Z 0) :
    -w 0 * wx 0 - (∫ y in (0 : ℝ)..s, wx y ^ 2) - (c₁ * ε / β) * Z ^ 2 ≤
      -dampedDecayRate α c₁ s_r * dampedLyapunovV α β ε s w Z + (2 * s_r / k ^ 2) * h₃ ^ 2 := by
  set M_ψ := 3 * Real.sqrt (α * c₁) / β
  set L := 1 + 3 * Real.sqrt (α * c₁) * s_r / α
  set J := ∫ y in (0 : ℝ)..s, wx y ^ 2
  set W := ∫ y in (0 : ℝ)..s, w y ^ 2
  have hJ : 0 ≤ J := integral_sq_nonneg' hs0 wx
  have hW : 0 ≤ W := integral_sq_nonneg' hs0 w
  have hMψ : 0 < M_ψ := by positivity
  have hL : 1 ≤ L := by
    have hnn : 0 ≤ 3 * Real.sqrt (α * c₁) * s_r / α := by positivity
    dsimp only [L]; linarith
  have hε1 : ε ≤ Real.sqrt (α * c₁) / β :=
    hε_star.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ α / (64 * β * s_r * L) :=
    hε_star.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε3 : ε ≤ (15 * c₁ / (16 * β)) /
      (3 / (8 * s_r) + 6 * (β / α) * M_ψ * L + 104 * (β / α) ^ 2 * s_r * M_ψ ^ 2 * L ^ 2) :=
    hε_star.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hw0_sq, hw_L2⟩ := target_w_bounds_of_right hs0 hsr hw hwx hdx hws
  have hpsi_bd : |dampedP1 α β c₁ ε| + ε ≤ M_ψ := abs_dampedP1_add_eps_le hα hβ hc₁ hε hε1
  have hinv_bd : |dampedBackstepInv α β c₁ ε s w Z 0| ≤
      |w 0| + (β / α) * M_ψ * Real.sqrt s_r * Real.sqrt W + M_ψ * |Z| := by
    have h0 := dampedBackstepInv_zero_abs_le (c₁ := c₁) hα hβ hε hs0 hsr hw Z
    have h1 : (β / α) * (|dampedP1 α β c₁ ε| + ε) * Real.sqrt s_r * Real.sqrt W ≤
        (β / α) * M_ψ * Real.sqrt s_r * Real.sqrt W := by gcongr
    have h2 : (|dampedP1 α β c₁ ε| + ε) * |Z| ≤ M_ψ * |Z| := by gcongr
    linarith
  have hw0_abs : |w 0| ≤ 2 * ε * |Z| + 2 * Real.sqrt s_r * Real.sqrt J := by
    have hsq : w 0 ^ 2 ≤ (2 * ε * |Z| + 2 * Real.sqrt s_r * Real.sqrt J) ^ 2 := by
      have h_z : (2 * ε * |Z|) ^ 2 = 4 * ε ^ 2 * Z ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; norm_num
      have h_j : (2 * Real.sqrt s_r * Real.sqrt J) ^ 2 = 4 * s_r * J := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hs_r.le, Real.sq_sqrt hJ]; ring
      have hcross : 0 ≤ 2 * (2 * ε * |Z|) * (2 * Real.sqrt s_r * Real.sqrt J) := by positivity
      have hadd : (2 * ε * |Z| + 2 * Real.sqrt s_r * Real.sqrt J) ^ 2 =
          (2 * ε * |Z|) ^ 2 + 2 * (2 * ε * |Z|) * (2 * Real.sqrt s_r * Real.sqrt J) +
          (2 * Real.sqrt s_r * Real.sqrt J) ^ 2 := add_sq _ _
      have hw0_sq' : w 0 ^ 2 ≤ 2 * ε ^ 2 * Z ^ 2 + 2 * s_r * J := hw0_sq
      have h_ez : 0 ≤ 2 * ε ^ 2 * Z ^ 2 := by positivity
      have h_sj : 0 ≤ 2 * s_r * J := by positivity
      linarith only [hw0_sq', h_z, h_j, hcross, hadd, h_ez, h_sj]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
  have hW_rt : Real.sqrt W ≤ Real.sqrt (2 * s_r) * ε * |Z| + s_r * Real.sqrt J := by
    have hsq : W ≤ (Real.sqrt (2 * s_r) * ε * |Z| + s_r * Real.sqrt J) ^ 2 := by
      calc W ≤ 2 * s_r * ε ^ 2 * Z ^ 2 + s_r ^ 2 * J := hw_L2
        _ = (Real.sqrt (2 * s_r) * ε * |Z|) ^ 2 + (s_r * Real.sqrt J) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hJ, sq_abs]
        _ ≤ (Real.sqrt (2 * s_r) * ε * |Z| + s_r * Real.sqrt J) ^ 2 := by
            rw [add_sq]
            have hcross : 0 ≤ 2 * (Real.sqrt (2 * s_r) * ε * |Z|) * (s_r * Real.sqrt J) := by
              positivity
            linarith only [hcross]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrt2 : Real.sqrt (2 * s_r) ≤ 2 * Real.sqrt s_r := by
    rw [Real.sqrt_mul zero_le_two]
    have hrt2 : Real.sqrt 2 ≤ 2 := by
      have h4 : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt h4).trans_eq (Real.sqrt_sq zero_le_two)
    exact mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg s_r)
  have hinv_bd2 : |dampedBackstepInv α β c₁ ε s w Z 0| ≤
      2 * Real.sqrt s_r * L * Real.sqrt J + 3 * M_ψ * L * |Z| := by
    have hεM : ε ≤ M_ψ := by linarith only [abs_nonneg (dampedP1 α β c₁ ε), hpsi_bd]
    have hW_rt2 : Real.sqrt W ≤ 2 * Real.sqrt s_r * ε * |Z| + s_r * Real.sqrt J := by
      have hm : Real.sqrt (2 * s_r) * ε * |Z| ≤ 2 * Real.sqrt s_r * ε * |Z| := by gcongr
      linarith only [hW_rt, hm]
    have hW1 : (β / α) * M_ψ * Real.sqrt s_r * Real.sqrt W ≤
        (β / α) * M_ψ * Real.sqrt s_r * (2 * Real.sqrt s_r * ε * |Z| + s_r * Real.sqrt J) :=
      mul_le_mul_of_nonneg_left hW_rt2 (by positivity)
    have hsr_sq : Real.sqrt s_r * Real.sqrt s_r = s_r := Real.mul_self_sqrt hs_r.le
    have hterm_J : (2 + (β / α) * M_ψ * s_r) * Real.sqrt s_r * Real.sqrt J ≤
        2 * Real.sqrt s_r * L * Real.sqrt J := by
      have hcoef : 2 + (β / α) * M_ψ * s_r ≤ 2 * L := by
        have hM_eq : (β / α) * M_ψ * s_r = 3 * Real.sqrt (α * c₁) * s_r / α := by
          dsimp only [M_ψ]; field_simp [hα.ne', hβ.ne']
        dsimp only [L]; linarith only [hM_eq, hL]
      have h1 : (2 + (β / α) * M_ψ * s_r) * (Real.sqrt s_r * Real.sqrt J) ≤
          (2 * L) * (Real.sqrt s_r * Real.sqrt J) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      linarith only [h1]
    have hterm_Z : (2 * ε + 2 * (β / α) * M_ψ * s_r * ε + M_ψ) * |Z| ≤ 3 * M_ψ * L * |Z| := by
      have h_a : (β / α) * M_ψ * s_r = L - 1 := by
        dsimp only [M_ψ, L]; field_simp [hα.ne', hβ.ne']; ring
      have h_ez : 2 * (β / α) * M_ψ * s_r * ε = 2 * (L - 1) * ε := by
        rw [show 2 * (β / α) * M_ψ * s_r * ε = 2 * ((β / α) * M_ψ * s_r) * ε by ring, h_a]
      have h_bound : 2 * (L - 1) * ε ≤ 2 * (L - 1) * M_ψ :=
        mul_le_mul_of_nonneg_left hεM (by linarith only [hL])
      have h_exp : 2 * M_ψ + 2 * (L - 1) * M_ψ + M_ψ = 2 * M_ψ * L + M_ψ := by ring
      have hc : 2 * ε + 2 * (β / α) * M_ψ * s_r * ε + M_ψ ≤ 3 * M_ψ * L := by
        have h_l : M_ψ * 1 ≤ M_ψ * L := mul_le_mul_of_nonneg_left hL hMψ.le
        linarith only [hεM, h_ez, h_bound, h_exp, h_l]
      exact mul_le_mul_of_nonneg_right hc (abs_nonneg Z)
    have h_mid : (2 * ε * |Z| + 2 * Real.sqrt s_r * Real.sqrt J) +
          (β / α) * M_ψ * Real.sqrt s_r * (2 * Real.sqrt s_r * ε * |Z| + s_r * Real.sqrt J) +
          M_ψ * |Z| =
        (2 + (β / α) * M_ψ * s_r) * Real.sqrt s_r * Real.sqrt J +
          (2 * ε + 2 * (β / α) * M_ψ * s_r * ε + M_ψ) * |Z| := by
      have h1 : (β / α) * M_ψ * Real.sqrt s_r * (2 * Real.sqrt s_r * ε * |Z| + s_r * Real.sqrt J) =
          (β / α) * M_ψ * (Real.sqrt s_r * Real.sqrt s_r) * (2 * ε * |Z|) +
          (β / α) * M_ψ * s_r * Real.sqrt s_r * Real.sqrt J := by ring
      rw [h1, hsr_sq]; ring
    linarith only [hinv_bd, hw0_abs, hW1, hterm_J, hterm_Z, h_mid]
  have h1_w0h3 : -w 0 * (h₃ / k) ≤ (1 / (8 * s_r)) * w 0 ^ 2 + (2 * s_r / k ^ 2) * h₃ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt (1 / (4 * s_r)) * w 0 + Real.sqrt (4 * s_r) * (h₃ / k)) ^ 2 :=
      sq_nonneg _
    rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hm : 2 * (Real.sqrt (1 / (4 * s_r)) * w 0) * (Real.sqrt (4 * s_r) * (h₃ / k)) =
        2 * w 0 * (h₃ / k) := by
      have hrt : Real.sqrt (1 / (4 * s_r)) * Real.sqrt (4 * s_r) = 1 := by
        rw [← Real.sqrt_mul (by positivity), one_div_mul_cancel (by positivity), Real.sqrt_one]
      calc 2 * (Real.sqrt (1 / (4 * s_r)) * w 0) * (Real.sqrt (4 * s_r) * (h₃ / k))
          = 2 * (Real.sqrt (1 / (4 * s_r)) * Real.sqrt (4 * s_r)) * w 0 * (h₃ / k) := by ring
        _ = 2 * 1 * w 0 * (h₃ / k) := by rw [hrt]
        _ = 2 * w 0 * (h₃ / k) := by ring
    rw [hm] at hsq
    have hdiv : (4 * s_r) * (h₃ / k) ^ 2 = (4 * s_r / k ^ 2) * h₃ ^ 2 := by rw [div_pow]; ring
    have h_half : 2 * (-w 0 * (h₃ / k)) ≤ 1 / (4 * s_r) * w 0 ^ 2 + 4 * s_r / k ^ 2 * h₃ ^ 2 := by
      linarith only [hsq, hdiv]
    have h_mul : (1 / 2 : ℝ) * (2 * (-w 0 * (h₃ / k))) ≤
        (1 / 2 : ℝ) * (1 / (4 * s_r) * w 0 ^ 2 + 4 * s_r / k ^ 2 * h₃ ^ 2) :=
      mul_le_mul_of_nonneg_left h_half (by norm_num)
    exact h_mul.trans_eq' (by ring) |>.trans_eq (by ring)
  have h2_w0_sq : (1 / (8 * s_r)) * w 0 ^ 2 ≤ (1 / 4 : ℝ) * J + (ε ^ 2 / (4 * s_r)) * Z ^ 2 := by
    have hle := mul_le_mul_of_nonneg_left hw0_sq (by positivity : 0 ≤ 1 / (8 * s_r))
    refine hle.trans_eq ?_; field_simp [hs_r.ne']; ring
  have h_inv_prod : (β * ε / α) * |w 0| * |dampedBackstepInv α β c₁ ε s w Z 0| ≤
      (1 / 4 : ℝ) * J +
        ε ^ 2 * (6 * (β / α) * M_ψ * L + 104 * (β / α) ^ 2 * s_r * M_ψ ^ 2 * L ^ 2) * Z ^ 2 +
        4 * (β * ε / α) * s_r * L * J := by
    set A := 2 * Real.sqrt s_r * L * Real.sqrt J
    set B := 3 * M_ψ * L * |Z|
    have h_p1 : (β * ε / α) * (2 * ε * |Z|) * A ≤
        (1 / 8 : ℝ) * J + 32 * (β * ε / α) ^ 2 * ε ^ 2 * s_r * L ^ 2 * Z ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (1 / 4 : ℝ) * Real.sqrt J -
          8 * (β * ε / α) * ε * Real.sqrt s_r * L * |Z|) ^ 2 := sq_nonneg _
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hJ] at hsq
      have hrt2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hrt2, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hs_r.le, sq_abs Z] at hsq
      have hA_eq : (β * ε / α) * (2 * ε * |Z|) * A =
          2 * ((1 / 2) * Real.sqrt J) * (8 * (β * ε / α) * ε * Real.sqrt s_r * L * |Z|) / 2 := by
        dsimp only [A]; ring
      linarith only [hsq, hA_eq]
    have h_p2 : (β * ε / α) * (2 * ε * |Z|) * B = ε ^ 2 * (6 * (β / α) * M_ψ * L) * Z ^ 2 := by
      dsimp only [B]; rw [← sq_abs Z]; ring
    have h_p3 : (β * ε / α) * (2 * Real.sqrt s_r * Real.sqrt J) * A =
        4 * (β * ε / α) * s_r * L * J := by
      have hsr_sq : Real.sqrt s_r * Real.sqrt s_r = s_r := Real.mul_self_sqrt hs_r.le
      have hJ_sq : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJ
      calc (β * ε / α) * (2 * Real.sqrt s_r * Real.sqrt J) * (2 * Real.sqrt s_r * L * Real.sqrt J)
          = 4 * (β * ε / α) * (Real.sqrt s_r * Real.sqrt s_r) * L *
              (Real.sqrt J * Real.sqrt J) := by ring
        _ = 4 * (β * ε / α) * s_r * L * J := by rw [hsr_sq, hJ_sq]
    have h_p4 : (β * ε / α) * (2 * Real.sqrt s_r * Real.sqrt J) * B ≤
        (1 / 8 : ℝ) * J + 72 * (β / α) ^ 2 * ε ^ 2 * s_r * M_ψ ^ 2 * L ^ 2 * Z ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (1 / 4 : ℝ) * Real.sqrt J -
          12 * (β / α) * ε * Real.sqrt s_r * M_ψ * L * |Z|) ^ 2 := sq_nonneg _
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hJ] at hsq
      have hrt2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hrt2, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hs_r.le,
        sq_abs Z] at hsq
      have hB_eq : (β * ε / α) * (2 * Real.sqrt s_r * Real.sqrt J) * B =
          2 * ((1 / 2) * Real.sqrt J) *
            (12 * (β / α) * ε * Real.sqrt s_r * M_ψ * L * |Z|) / 2 := by
        dsimp only [B]; ring
      linarith only [hsq, hB_eq]
    have h_104 : 32 * (β * ε / α) ^ 2 * ε ^ 2 * s_r * L ^ 2 * Z ^ 2 +
        72 * (β / α) ^ 2 * ε ^ 2 * s_r * M_ψ ^ 2 * L ^ 2 * Z ^ 2 ≤
        ε ^ 2 * (104 * (β / α) ^ 2 * s_r * M_ψ ^ 2 * L ^ 2) * Z ^ 2 := by
      have hεM_sq : ε ^ 2 ≤ M_ψ ^ 2 :=
        pow_le_pow_left₀ hε.le (by linarith only [abs_nonneg (dampedP1 α β c₁ ε), hpsi_bd]) 2
      have h1 : 32 * (β * ε / α) ^ 2 * ε ^ 2 * s_r * L ^ 2 * Z ^ 2 ≤
          32 * (β / α) ^ 2 * ε ^ 2 * s_r * M_ψ ^ 2 * L ^ 2 * Z ^ 2 := by
        have h_eq1 : 32 * (β * ε / α) ^ 2 * ε ^ 2 * s_r * L ^ 2 * Z ^ 2 =
            (32 * (β / α) ^ 2 * ε ^ 2 * s_r * L ^ 2 * Z ^ 2) * ε ^ 2 := by ring
        have h_eq2 : 32 * (β / α) ^ 2 * ε ^ 2 * s_r * M_ψ ^ 2 * L ^ 2 * Z ^ 2 =
            (32 * (β / α) ^ 2 * ε ^ 2 * s_r * L ^ 2 * Z ^ 2) * M_ψ ^ 2 := by ring
        rw [h_eq1, h_eq2]; exact mul_le_mul_of_nonneg_left hεM_sq (by positivity)
      have h_id : 32 * (β / α) ^ 2 * ε ^ 2 * s_r * M_ψ ^ 2 * L ^ 2 * Z ^ 2 +
          72 * (β / α) ^ 2 * ε ^ 2 * s_r * M_ψ ^ 2 * L ^ 2 * Z ^ 2 =
          ε ^ 2 * (104 * (β / α) ^ 2 * s_r * M_ψ ^ 2 * L ^ 2) * Z ^ 2 := by ring
      linarith only [h1, h_id]
    have hprod_expand : (β * ε / α) * |w 0| * |dampedBackstepInv α β c₁ ε s w Z 0| ≤
        (β * ε / α) * (2 * ε * |Z| + 2 * Real.sqrt s_r * Real.sqrt J) * (A + B) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hw0_abs (by positivity)) hinv_bd2 (abs_nonneg _)
        (by positivity)
    have h_exp : (β * ε / α) * (2 * ε * |Z| + 2 * Real.sqrt s_r * Real.sqrt J) * (A + B) =
        (β * ε / α) * (2 * ε * |Z|) * A + (β * ε / α) * (2 * ε * |Z|) * B +
          (β * ε / α) * (2 * Real.sqrt s_r * Real.sqrt J) * A +
          (β * ε / α) * (2 * Real.sqrt s_r * Real.sqrt J) * B := by ring
    linarith only [hprod_expand, h_exp, h_p1, h_p2, h_p3, h_p4, h_104]
  have h_inv_signed : w 0 * ((β * ε / α) * dampedBackstepInv α β c₁ ε s w Z 0) ≤
      (β * ε / α) * |w 0| * |dampedBackstepInv α β c₁ ε s w Z 0| := by
    have h1 := le_abs_self (w 0 * ((β * ε / α) * dampedBackstepInv α β c₁ ε s w Z 0))
    have h2 : |w 0 * ((β * ε / α) * dampedBackstepInv α β c₁ ε s w Z 0)| =
        (β * ε / α) * |w 0| * |dampedBackstepInv α β c₁ ε s w Z 0| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < β * ε / α)]; ring
    linarith only [h1, h2]
  have hJ_small : 4 * (β * ε / α) * s_r * L ≤ (1 / 4 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hε2 (by positivity : 0 ≤ 64 * β * s_r * L)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    have hdiv : (64 * β * s_r * L * ε) / α ≤ 1 := (div_le_one hα).mpr hmul
    have h_eq : 4 * (β * ε / α) * s_r * L = ((64 * β * s_r * L * ε) / α) / 16 := by ring
    linarith only [hdiv, h_eq]
  have h_wx0_eq : -w 0 * wx 0 = -w 0 * (h₃ / k) +
      w 0 * ((β * ε / α) * dampedBackstepInv α β c₁ ε s w Z 0) := by rw [hwx0]; ring
  have hZ_small : ε ^ 2 * (3 / (8 * s_r) + 6 * (β / α) * M_ψ * L +
      104 * (β / α) ^ 2 * s_r * M_ψ ^ 2 * L ^ 2) ≤ (15 * c₁ / (16 * β)) * ε := by
    set D := 3 / (8 * s_r) + 6 * (β / α) * M_ψ * L + 104 * (β / α) ^ 2 * s_r * M_ψ ^ 2 * L ^ 2
    have hD : 0 < D := by positivity
    have hmul := mul_le_mul_of_nonneg_left hε3 hD.le
    rw [mul_div_cancel₀ _ hD.ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul hε.le
    linarith only [hmul2, show ε * D * ε = ε ^ 2 * D by ring]
  have hV_bound : dampedDecayRate α c₁ s_r * dampedLyapunovV α β ε s w Z ≤
      (1 / 4 : ℝ) * J + (ε ^ 2 / (8 * s_r) + c₁ * ε / (16 * β)) * Z ^ 2 := by
    set b := dampedDecayRate α c₁ s_r
    have hb1 : b ≤ α / (8 * s_r ^ 2) := by
      change (1 / 8 : ℝ) * min (α / s_r ^ 2) c₁ ≤ α / (8 * s_r ^ 2)
      have hm := min_le_left (α / s_r ^ 2) c₁
      have hm2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 1 / 8)
      exact hm2.trans_eq (by ring)
    have hb2 : b ≤ c₁ / 8 := by
      change (1 / 8 : ℝ) * min (α / s_r ^ 2) c₁ ≤ c₁ / 8
      have hm := min_le_right (α / s_r ^ 2) c₁
      have hm2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 1 / 8)
      exact hm2.trans_eq (by ring)
    have hW_bd : (b / (2 * α)) * W ≤ (1 / 4 : ℝ) * J + (ε ^ 2 / (8 * s_r)) * Z ^ 2 := by
      have hb_nn : 0 ≤ b := (dampedDecayRate_pos hα hc₁ hs_r).le
      have hW_mul :=
        mul_le_mul_of_nonneg_left hw_L2 (div_nonneg hb_nn (mul_nonneg zero_le_two hα.le))
      have h1 : (b / (2 * α)) * s_r ^ 2 ≤ 1 / 16 := by
        have h_s := mul_le_mul_of_nonneg_right hb1 (sq_nonneg s_r)
        have h_eq : α / (8 * s_r ^ 2) * s_r ^ 2 = α / 8 := by field_simp [hs_r.ne']
        rw [h_eq] at h_s
        have h_eq2 : α / 8 * (1 / (2 * α)) = 1 / 16 := by field_simp [hα.ne']; ring_nf
        have h_eq3 : (b / (2 * α)) * s_r ^ 2 = b * s_r ^ 2 * (1 / (2 * α)) := by ring
        have h_s3 : (b * s_r ^ 2) * (1 / (2 * α)) ≤ (α / 8) * (1 / (2 * α)) :=
          mul_le_mul_of_nonneg_right h_s (div_nonneg zero_le_one (mul_nonneg zero_le_two hα.le))
        linarith only [h_s3, h_eq2, h_eq3]
      have h2 : (b / (2 * α)) * (2 * s_r) ≤ 1 / (8 * s_r) := by
        have h_eq : (b / (2 * α)) * (2 * s_r) * s_r = 2 * ((b / (2 * α)) * s_r ^ 2) := by ring
        have h3 : (b / (2 * α)) * (2 * s_r) * s_r ≤ 1 / 8 := by linarith only [h1, h_eq]
        have h4 : (1 / (8 * s_r)) * s_r = 1 / 8 := by field_simp [hs_r.ne']
        rw [← h4] at h3
        exact le_of_mul_le_mul_right h3 hs_r
      have h3 : (b / (2 * α)) * (2 * s_r * ε ^ 2 * Z ^ 2 + s_r ^ 2 * J) =
          ((b / (2 * α)) * (2 * s_r)) * (ε ^ 2 * Z ^ 2) + ((b / (2 * α)) * s_r ^ 2) * J := by ring
      have h_a :
          ((b / (2 * α)) * (2 * s_r)) * (ε ^ 2 * Z ^ 2) ≤ (1 / (8 * s_r)) * (ε ^ 2 * Z ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h_b : ((b / (2 * α)) * s_r ^ 2) * J ≤ (1 / 16) * J := mul_le_mul_of_nonneg_right h1 hJ
      have h_w_eq : (b / (2 * α)) * W = (b / (2 * α)) * ∫ y in (0 : ℝ)..s, w y ^ 2 := rfl
      have h_j_eq :
          (b / (2 * α)) * (2 * s_r * ε ^ 2 * Z ^ 2 + s_r ^ 2 * ∫ y in (0 : ℝ)..s, wx y ^ 2) =
            (b / (2 * α)) * (2 * s_r * ε ^ 2 * Z ^ 2 + s_r ^ 2 * J) := rfl
      have h_e_eq : (1 / (8 * s_r)) * (ε ^ 2 * Z ^ 2) = (ε ^ 2 / (8 * s_r)) * Z ^ 2 := by ring
      linarith only [hW_mul, h3, h_a, h_b, hJ, h_w_eq, h_j_eq, h_e_eq]
    have hZ_bd : b * (ε / (2 * β)) * Z ^ 2 ≤ (c₁ * ε / (16 * β)) * Z ^ 2 := by
      have h1 : b * (ε / (2 * β)) ≤ c₁ * ε / (16 * β) :=
        (mul_le_mul_of_nonneg_right hb2 (by positivity)).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg Z)
    change b * ((1 / (2 * α)) * (∫ x in (0 : ℝ)..s, w x ^ 2) + (ε / (2 * β)) * Z ^ 2) ≤ _
    have h_ex : b * ((1 / (2 * α)) * (∫ x in (0 : ℝ)..s, w x ^ 2) + (ε / (2 * β)) * Z ^ 2) =
        (b / (2 * α)) * W + b * (ε / (2 * β)) * Z ^ 2 := by
      have hw_def : W = ∫ x in (0 : ℝ)..s, w x ^ 2 := rfl
      rw [← hw_def]; ring
    linarith only [h_ex, hW_bd, hZ_bd]
  have hJ_comb : 4 * (β * ε / α) * s_r * L * J ≤ (1 / 4 : ℝ) * J :=
    mul_le_mul_of_nonneg_right hJ_small hJ
  have hZ_comb : ε ^ 2 * (3 / (8 * s_r) + 6 * (β / α) * M_ψ * L +
      104 * (β / α) ^ 2 * s_r * M_ψ ^ 2 * L ^ 2) * Z ^ 2 ≤ (15 * c₁ / (16 * β)) * ε * Z ^ 2 :=
    mul_le_mul_of_nonneg_right hZ_small (sq_nonneg Z)
  have hZ_eq : (ε ^ 2 / (4 * s_r)) * Z ^ 2 +
      ε ^ 2 * (6 * (β / α) * M_ψ * L + 104 * (β / α) ^ 2 * s_r * M_ψ ^ 2 * L ^ 2) * Z ^ 2 +
      (ε ^ 2 / (8 * s_r) + c₁ * ε / (16 * β)) * Z ^ 2 =
      ε ^ 2 * (3 / (8 * s_r) + 6 * (β / α) * M_ψ * L +
        104 * (β / α) ^ 2 * s_r * M_ψ ^ 2 * L ^ 2) * Z ^ 2 + (c₁ * ε / (16 * β)) * Z ^ 2 := by
    field_simp [hs_r.ne']; ring
  have hJ_def : J = ∫ y in (0 : ℝ)..s, wx y ^ 2 := rfl
  have hZ_coeff : (c₁ * ε / β) * Z ^ 2 = (15 * c₁ / (16 * β)) * ε * Z ^ 2 +
      (c₁ * ε / (16 * β)) * Z ^ 2 := by ring
  linarith only [h_wx0_eq, h1_w0h3, h2_w0_sq, h_inv_signed, h_inv_prod, hJ_comb, hZ_comb, hZ_eq,
    hV_bound, hJ_def, hZ_coeff]

private lemma target_disturbance_young {α β c₁ ε s s_r d Z : ℝ} {w : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hε : 0 < ε) (hs_r : 0 < s_r)
    (hs0 : 0 ≤ s) (hsr : s ≤ s_r) (hw : ContinuousOn w (Icc 0 s)) :
    -(1 / α) * d * (∫ y in (0 : ℝ)..s, dampedPhi β c₁ ε (y - s) * w y) + (ε / β) * Z * d ≤
      (1 / 2 : ℝ) * dampedDecayRate α c₁ s_r * dampedLyapunovV α β ε s w Z +
        dampedDisturbanceConst α β c₁ ε s_r * d ^ 2 := by
  set b := dampedDecayRate α c₁ s_r
  have hb : 0 < b := dampedDecayRate_pos hα hc₁ hs_r
  set K₀ := c₁ * β⁻¹ * s_r + ε
  have hK₀ : 0 < K₀ := by positivity
  have hphi_bd : ∀ y ∈ Icc 0 s, |dampedPhi β c₁ ε (y - s)| ≤ K₀ := fun y hy ↦ by
    rw [dampedPhi_apply]
    have h1 : |c₁ * β⁻¹ * (y - s)| ≤ c₁ * β⁻¹ * s_r := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < c₁ * β⁻¹)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hy.1, hsr], by linarith [hy.2]⟩)
        (by positivity)
    linarith [abs_sub (c₁ * β⁻¹ * (y - s)) ε, abs_of_pos hε]
  set W := ∫ y in (0 : ℝ)..s, w y ^ 2
  have hW : 0 ≤ W := integral_sq_nonneg' hs0 w
  have hint_bd : |∫ y in (0 : ℝ)..s, dampedPhi β c₁ ε (y - s) * w y| ≤
      K₀ * Real.sqrt s_r * Real.sqrt W := by
    have hKc : ContinuousOn (fun y ↦ dampedPhi β c₁ ε (y - s)) (Icc 0 s) :=
      ((continuous_dampedPhi β c₁ ε).comp (continuous_id.sub continuous_const)).continuousOn
    have hi : IntervalIntegrable (fun y ↦ dampedPhi β c₁ ε (y - s) * w y) volume 0 s :=
      (hKc.mul hw).intervalIntegrable_of_Icc hs0
    have hi_sq : IntervalIntegrable (fun y ↦ (dampedPhi β c₁ ε (y - s) * w y) ^ 2) volume 0 s :=
      ((hKc.mul hw).pow 2).intervalIntegrable_of_Icc hs0
    have hcs := sq_integral_zero_le_max_mul_integral_sq hs0 hsr hi hi_sq
    have hmono : (∫ y in (0 : ℝ)..s, (dampedPhi β c₁ ε (y - s) * w y) ^ 2) ≤ K₀ ^ 2 * W := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hs0 hi_sq
        (((hw.pow 2).intervalIntegrable_of_Icc hs0).const_mul _) fun y hy ↦ ?_
      rw [mul_pow, ← sq_abs (dampedPhi β c₁ ε (y - s))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hphi_bd y hy) 2)
        (sq_nonneg _)
    have hsq_le : (∫ y in (0 : ℝ)..s, dampedPhi β c₁ ε (y - s) * w y) ^ 2 ≤
        (K₀ * Real.sqrt s_r * Real.sqrt W) ^ 2 := by
      calc (∫ y in (0 : ℝ)..s, dampedPhi β c₁ ε (y - s) * w y) ^ 2
          ≤ s_r * ∫ y in (0 : ℝ)..s, (dampedPhi β c₁ ε (y - s) * w y) ^ 2 := hcs
        _ ≤ s_r * (K₀ ^ 2 * W) := mul_le_mul_of_nonneg_left hmono hs_r.le
        _ = (K₀ * Real.sqrt s_r * Real.sqrt W) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hs_r.le, Real.sq_sqrt hW]; ring
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))
  have h1 : -(1 / α) * d * (∫ y in (0 : ℝ)..s, dampedPhi β c₁ ε (y - s) * w y) ≤
      (b / (4 * α)) * W + (s_r * K₀ ^ 2 / (α * b)) * d ^ 2 := by
    have h_abs : -(1 / α) * d * (∫ y in (0 : ℝ)..s, dampedPhi β c₁ ε (y - s) * w y) ≤
        (1 / α) * |d| * (K₀ * Real.sqrt s_r * Real.sqrt W) := by
      have h_le := le_abs_self (-(1 / α) * d * (∫ y in (0 : ℝ)..s, dampedPhi β c₁ ε (y - s) * w y))
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hα)] at h_le
      have h_mul := mul_le_mul_of_nonneg_left hint_bd (by positivity : 0 ≤ (1 / α) * |d|)
      linarith
    have hsq : 0 ≤ (Real.sqrt (b / (4 * α)) * Real.sqrt W -
        Real.sqrt (s_r * K₀ ^ 2 / (α * b)) * |d|) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hW,
      Real.sq_sqrt (by positivity), sq_abs] at hsq
    have hrt : 2 * (Real.sqrt (b / (4 * α)) * Real.sqrt W) *
        (Real.sqrt (s_r * K₀ ^ 2 / (α * b)) * |d|) =
        (1 / α) * |d| * (K₀ * Real.sqrt s_r * Real.sqrt W) := by
      have h_prod : Real.sqrt (b / (4 * α)) * Real.sqrt (s_r * K₀ ^ 2 / (α * b)) =
          (K₀ * Real.sqrt s_r) / (2 * α) := by
        rw [← Real.sqrt_mul (by positivity),
          show (b / (4 * α)) * (s_r * K₀ ^ 2 / (α * b)) = (K₀ / (2 * α)) ^ 2 * s_r by
            field_simp [hα.ne', hb.ne']; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring
      calc 2 * (Real.sqrt (b / (4 * α)) * Real.sqrt W) *
            (Real.sqrt (s_r * K₀ ^ 2 / (α * b)) * |d|)
          = 2 * (Real.sqrt (b / (4 * α)) * Real.sqrt (s_r * K₀ ^ 2 / (α * b))) *
              Real.sqrt W * |d| := by ring
        _ = 2 * ((K₀ * Real.sqrt s_r) / (2 * α)) * Real.sqrt W * |d| := by rw [h_prod]
        _ = (1 / α) * |d| * (K₀ * Real.sqrt s_r * Real.sqrt W) := by ring
    linarith
  have h2 : (ε / β) * Z * d ≤ (b * ε / (4 * β)) * Z ^ 2 + (ε / (β * b)) * d ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt (b * ε / (4 * β)) * Z - Real.sqrt (ε / (β * b)) * d) ^ 2 :=
      sq_nonneg _
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hrt : 2 * (Real.sqrt (b * ε / (4 * β)) * Z) * (Real.sqrt (ε / (β * b)) * d) =
        (ε / β) * Z * d := by
      have h_prod : Real.sqrt (b * ε / (4 * β)) * Real.sqrt (ε / (β * b)) = ε / (2 * β) := by
        rw [← Real.sqrt_mul (by positivity),
          show (b * ε / (4 * β)) * (ε / (β * b)) = (ε / (2 * β)) ^ 2 by
            field_simp [hβ.ne', hb.ne']; ring,
          Real.sqrt_sq (by positivity)]
      calc 2 * (Real.sqrt (b * ε / (4 * β)) * Z) * (Real.sqrt (ε / (β * b)) * d)
          = 2 * (Real.sqrt (b * ε / (4 * β)) * Real.sqrt (ε / (β * b))) * Z * d := by ring
        _ = 2 * (ε / (2 * β)) * Z * d := by rw [h_prod]
        _ = (ε / β) * Z * d := by ring
    linarith
  rw [dampedLyapunovV_def, dampedDisturbanceConst_def]
  have h_half : (1 / 2 : ℝ) * b * ((1 / (2 * α)) * W + (ε / (2 * β)) * Z ^ 2) =
      (b / (4 * α)) * W + (b * ε / (4 * β)) * Z ^ 2 := by ring
  linarith

private lemma hasDerivWithinAt_dampedLyapunovV_of_traj {α β c₁ ε B t₁ t₂ t₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {h hx hxx ht : ℝ → ℝ → ℝ} {s s_d Z d : ℝ → ℝ}
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hhx : ContinuousOn (Function.uncurry hx) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hhxx : ContinuousOn (Function.uncurry hxx) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hht : ContinuousOn (Function.uncurry ht) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hdx : ∀ y ∈ Ioo 0 (s t₀), HasDerivAt (fun r ↦ h r t₀) (hx y t₀) y)
    (hdhx : ∀ y ∈ Ioo 0 (s t₀), HasDerivAt (fun r ↦ hx r t₀) (hxx y t₀) y)
    (hdt : ∀ y ∈ Icc 0 B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ h y τ) (ht y t) (Icc t₁ t₂) t)
    (hs_mem : MapsTo s (Icc t₁ t₂) (Icc 0 B))
    (hs_d : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt s (s_d t) (Icc t₁ t₂) t)
    (hs_d_cont : ContinuousOn s_d (Icc t₁ t₂))
    (hZ_d : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt Z (-β * hx (s t) t + d t) (Icc t₁ t₂) t)
    (hd_cont : ContinuousOn d (Icc t₁ t₂))
    (ht₀ : t₀ ∈ Icc t₁ t₂) (hs0 : 0 < s t₀) (hhs : h (s t₀) t₀ = 0)
    (hpde : ∀ y ∈ Icc 0 (s t₀), ht y t₀ = α * hxx y t₀) :
    let w : ℝ → ℝ → ℝ := fun y t ↦ dampedBackstepFwd α β c₁ ε (s t) (fun r ↦ h r t) (Z t) y
    let wx : ℝ → ℝ → ℝ := fun y t ↦
      dampedBackstepFwdX α β c₁ ε (s t) (fun r ↦ h r t) (fun r ↦ hx r t) (Z t) y
    HasDerivWithinAt (fun t ↦ dampedLyapunovV α β ε (s t) (fun y ↦ w y t) (Z t))
      ((1 / (2 * α)) * w (s t₀) t₀ ^ 2 * s_d t₀ +
        w (s t₀) t₀ * wx (s t₀) t₀ - w 0 t₀ * wx 0 t₀ -
        (∫ y in (0 : ℝ)..(s t₀), wx y t₀ ^ 2) +
        (c₁ / (α * β)) * s_d t₀ * Z t₀ * (∫ y in (0 : ℝ)..(s t₀), w y t₀) -
        (1 / α) * d t₀ * (∫ y in (0 : ℝ)..(s t₀), dampedPhi β c₁ ε (y - s t₀) * w y t₀) +
        (ε / β) * Z t₀ * (-β * hx (s t₀) t₀ + d t₀)) (Icc t₁ t₂) t₀ := by
  intro w wx
  have hs_cont : ContinuousOn s (Icc t₁ t₂) := fun t ht ↦ (hs_d t ht).continuousWithinAt
  have hZ_cont : ContinuousOn Z (Icc t₁ t₂) := fun t ht ↦ (hZ_d t ht).continuousWithinAt
  let Z_d : ℝ → ℝ := fun t ↦ -β * hx (s t) t + d t
  have hZd_cont : ContinuousOn Z_d (Icc t₁ t₂) :=
    (continuousOn_const.mul
      (hhx.comp (hs_cont.prodMk continuousOn_id) fun _ ht ↦ ⟨hs_mem ht, ht⟩)).add hd_cont
  let wxx : ℝ → ℝ → ℝ := fun y t ↦
    dampedBackstepFwdXX α β c₁ ε (fun r ↦ h r t) (fun r ↦ hx r t) (fun r ↦ hxx r t) y
  let wt_raw : ℝ → ℝ → ℝ := fun y t ↦
    ht y t - (β / α) * (dampedPhi β c₁ ε (y - s t) * h (s t) t * s_d t +
        ∫ σ_1 in y..(s t), dampedPhi β c₁ ε (y - σ_1) * ht σ_1 t) +
      (c₁ * β⁻¹) * s_d t * Z t - dampedPhi β c₁ ε (y - s t) * Z_d t
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 B ×ˢ Icc t₁ t₂) := by
    have hK_c : ContinuousOn (dampedPhi β c₁ ε) (Icc (0 - B) (B - 0)) :=
      (continuous_dampedPhi β c₁ ε).continuousOn
    have hint_c := continuousOn_volterra_shift_prod hK_c hh hs_cont hs_mem
    have hbd_c : ContinuousOn (fun p : ℝ × ℝ ↦ dampedPhi β c₁ ε (p.1 - s p.2) * Z p.2)
        (Icc 0 B ×ˢ Icc t₁ t₂) :=
      ((continuous_dampedPhi β c₁ ε).comp_continuousOn
        (continuousOn_fst.sub (hs_cont.comp continuousOn_snd
          fun _ (hp : _ ∈ Icc 0 B ×ˢ Icc t₁ t₂) ↦ hp.2))).mul
        (hZ_cont.comp continuousOn_snd fun _ (hp : _ ∈ Icc 0 B ×ˢ Icc t₁ t₂) ↦ hp.2)
    have heq : Function.uncurry w = fun p : ℝ × ℝ ↦
        h p.1 p.2 - (β / α) * (∫ σ_1 in p.1..(s p.2), dampedPhi β c₁ ε (p.1 - σ_1) * h σ_1 p.2) -
          dampedPhi β c₁ ε (p.1 - s p.2) * Z p.2 :=
      funext fun p ↦ dampedBackstepFwd_apply α β c₁ ε (s p.2) (fun r ↦ h r p.2) (Z p.2) p.1
    rw [heq]
    exact (hh.sub (continuousOn_const.mul hint_c)).sub hbd_c
  have hwx_cont : ContinuousOn (Function.uncurry wx) (Icc 0 B ×ˢ Icc t₁ t₂) := by
    have hK_c : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (0 - B) (B - 0)) := continuousOn_const
    have hint_c := continuousOn_volterra_shift_prod hK_c hh hs_cont hs_mem
    have heq : Function.uncurry wx = fun p : ℝ × ℝ ↦
        hx p.1 p.2 - (β * ε / α) * h p.1 p.2 -
          (c₁ / α) * (∫ σ_1 in p.1..(s p.2), (1 : ℝ) * h σ_1 p.2) - (c₁ / β) * Z p.2 :=
      funext fun p ↦ by simp only [wx, dampedBackstepFwdX_apply, one_mul]; rfl
    rw [heq]
    exact ((hhx.sub (continuousOn_const.mul hh)).sub (continuousOn_const.mul hint_c)).sub
      (continuousOn_const.mul (hZ_cont.comp continuousOn_snd
        fun _ (hp : _ ∈ Icc 0 B ×ˢ Icc t₁ t₂) ↦ hp.2))
  have hwt_cont : ContinuousOn (Function.uncurry wt_raw) (Icc 0 B ×ˢ Icc t₁ t₂) := by
    have hK_c : ContinuousOn (dampedPhi β c₁ ε) (Icc (0 - B) (B - 0)) :=
      (continuous_dampedPhi β c₁ ε).continuousOn
    have hint_c := continuousOn_volterra_shift_prod hK_c hht hs_cont hs_mem
    have hphi_s : ContinuousOn (fun p : ℝ × ℝ ↦ dampedPhi β c₁ ε (p.1 - s p.2))
        (Icc 0 B ×ˢ Icc t₁ t₂) :=
      (continuous_dampedPhi β c₁ ε).comp_continuousOn
        (continuousOn_fst.sub (hs_cont.comp continuousOn_snd
          fun _ (hp : _ ∈ Icc 0 B ×ˢ Icc t₁ t₂) ↦ hp.2))
    have h_hs : ContinuousOn (fun p : ℝ × ℝ ↦ h (s p.2) p.2) (Icc 0 B ×ˢ Icc t₁ t₂) :=
      hh.comp ((hs_cont.comp continuousOn_snd fun _ (hp : _ ∈ Icc 0 B ×ˢ Icc t₁ t₂) ↦
        hp.2).prodMk continuousOn_snd) fun _ (hp : _ ∈ Icc 0 B ×ˢ Icc t₁ t₂) ↦ ⟨hs_mem hp.2, hp.2⟩
    have h_sd : ContinuousOn (fun p : ℝ × ℝ ↦ s_d p.2) (Icc 0 B ×ˢ Icc t₁ t₂) :=
      hs_d_cont.comp continuousOn_snd fun _ (hp : _ ∈ Icc 0 B ×ˢ Icc t₁ t₂) ↦ hp.2
    have h_Z : ContinuousOn (fun p : ℝ × ℝ ↦ Z p.2) (Icc 0 B ×ˢ Icc t₁ t₂) :=
      hZ_cont.comp continuousOn_snd fun _ (hp : _ ∈ Icc 0 B ×ˢ Icc t₁ t₂) ↦ hp.2
    have h_Zd : ContinuousOn (fun p : ℝ × ℝ ↦ Z_d p.2) (Icc 0 B ×ˢ Icc t₁ t₂) :=
      hZd_cont.comp continuousOn_snd fun _ (hp : _ ∈ Icc 0 B ×ˢ Icc t₁ t₂) ↦ hp.2
    have heq : Function.uncurry wt_raw = fun p : ℝ × ℝ ↦
        ht p.1 p.2 - (β / α) * (dampedPhi β c₁ ε (p.1 - s p.2) * h (s p.2) p.2 * s_d p.2 +
            ∫ σ_1 in p.1..(s p.2), dampedPhi β c₁ ε (p.1 - σ_1) * ht σ_1 p.2) +
          (c₁ * β⁻¹) * s_d p.2 * Z p.2 - dampedPhi β c₁ ε (p.1 - s p.2) * Z_d p.2 := rfl
    rw [heq]
    exact ((hht.sub (continuousOn_const.mul (((hphi_s.mul h_hs).mul h_sd).add hint_c))).add
      ((continuousOn_const.mul h_sd).mul h_Z)).sub (hphi_s.mul h_Zd)
  have hw_dt : ∀ y ∈ Icc 0 B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ w y τ) (wt_raw y t) (Icc t₁ t₂) t := fun y hy t ht_mem ↦
    hasDerivWithinAt_dampedBackstepFwd_time hh hht hdt hy ht_mem
      (eventually_mem_nhdsWithin.mono fun _ hτ ↦ hs_mem hτ) (hs_d t ht_mem) (hZ_d t ht_mem)
  have hst₀ : s t₀ ∈ Icc 0 B := hs_mem ht₀
  have hsub : Icc 0 (s t₀) ⊆ Icc 0 B := Icc_subset_Icc_right hst₀.2
  have hh_s : ContinuousOn (fun y ↦ h y t₀) (Icc 0 (s t₀)) :=
    (continuousOn_slice_left hh ht₀).mono hsub
  have hhx_s : ContinuousOn (fun y ↦ hx y t₀) (Icc 0 (s t₀)) :=
    (continuousOn_slice_left hhx ht₀).mono hsub
  have hhxx_int : IntervalIntegrable (fun y ↦ hxx y t₀) volume 0 (s t₀) :=
    intervalIntegrable_slice_left hhxx ⟨le_rfl, hst₀.1.trans hst₀.2⟩ hst₀ ht₀
  have hw_s : ContinuousOn (fun y ↦ w y t₀) (Icc 0 (s t₀)) :=
    (continuousOn_slice_left hw_cont ht₀).mono hsub
  have hw_dx : ∀ y ∈ Ioo 0 (s t₀), HasDerivAt (fun r ↦ w r t₀) (wx y t₀) y := fun y hy ↦ by
    have hdx_y : HasDerivWithinAt (fun r ↦ h r t₀) (hx y t₀) (Icc 0 (s t₀)) y :=
      (hdx y hy).hasDerivWithinAt
    have hwd := hasDerivWithinAt_dampedBackstepFwd (α := α) (β := β) (c₁ := c₁) (ε := ε)
      (hx := fun r ↦ hx r t₀) hβ.ne' hh_s (Ioo_subset_Icc_self hy) hdx_y (Z := Z t₀)
    exact hwd.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hwx_dx : ∀ y ∈ Ioo 0 (s t₀), HasDerivAt (fun r ↦ wx r t₀) (wxx y t₀) y := fun y hy ↦ by
    have hdx_y : HasDerivWithinAt (fun r ↦ h r t₀) (hx y t₀) (Icc 0 (s t₀)) y :=
      (hdx y hy).hasDerivWithinAt
    have hdhx_y : HasDerivWithinAt (fun r ↦ hx r t₀) (hxx y t₀) (Icc 0 (s t₀)) y :=
      (hdhx y hy).hasDerivWithinAt
    have hwxd := hasDerivWithinAt_dampedBackstepFwdX (α := α) (β := β) (c₁ := c₁) (ε := ε)
      (hx := fun r ↦ hx r t₀) (hxx := fun r ↦ hxx r t₀) hh_s (Ioo_subset_Icc_self hy)
      hdx_y hdhx_y (Z := Z t₀)
    exact hwxd.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  let R : ℝ → ℝ → ℝ := fun y t ↦ s_d t * (c₁ / β) * Z t - dampedPhi β c₁ ε (y - s t) * d t
  have hpde_w : ∀ y ∈ Icc 0 (s t₀), wt_raw y t₀ = α * wxx y t₀ + R y t₀ := fun y hy ↦ by
    have hibp := integral_dampedPhi_mul_deriv2 (β := β) (c₁ := c₁) (ε := ε) hy.2 hy.1
      hh_s hhx_s hdx hdhx hhxx_int hhs
    have ht_eq : (∫ r in y..(s t₀), dampedPhi β c₁ ε (y - r) * ht r t₀) =
        α * ∫ r in y..(s t₀), dampedPhi β c₁ ε (y - r) * hxx r t₀ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr' : r ∈ Icc 0 (s t₀) :=
        (uIcc_subset_Icc ⟨hy.1, hy.2⟩ ⟨hst₀.1, le_rfl⟩) hr
      rw [hpde r hr']; ring
    dsimp only [wt_raw, wxx, R, Z_d]
    rw [hhs, mul_zero, zero_mul, zero_add, ht_eq, hibp, hpde y hy, dampedBackstepFwdXX_apply]
    field_simp [hα.ne', hβ.ne']
    ring
  have hwxx_int : IntervalIntegrable (fun y ↦ wxx y t₀) volume 0 (s t₀) := by
    have hwxx_c : ContinuousOn (fun y ↦ wxx y t₀) (Icc 0 (s t₀)) := by
      have heq : (fun y ↦ wxx y t₀) =
          fun y ↦ hxx y t₀ - (β * ε / α) * hx y t₀ + (c₁ / α) * h y t₀ :=
        funext fun y ↦ dampedBackstepFwdXX_apply α β c₁ ε (fun r ↦ h r t₀) (fun r ↦ hx r t₀)
          (fun r ↦ hxx r t₀) y
      rw [heq]
      exact ((continuousOn_slice_left hhxx ht₀).mono hsub |>.sub
        (continuousOn_const.mul hhx_s)).add (continuousOn_const.mul hh_s)
    exact hwxx_c.intervalIntegrable_of_Icc hs0.le
  have hR_int : IntervalIntegrable (fun y ↦ w y t₀ * R y t₀) volume 0 (s t₀) := by
    have hR_c : ContinuousOn (fun y ↦ R y t₀) (Icc 0 (s t₀)) :=
      continuousOn_const.sub (((continuous_dampedPhi β c₁ ε).comp
        (continuous_id.sub continuous_const)).continuousOn.mul continuousOn_const)
    exact (hw_s.mul hR_c).intervalIntegrable_of_Icc hs0.le
  have hV_deriv := hasDerivWithinAt_dampedLyapunovV (ε := ε) hα.ne' hβ.ne' hw_cont hwx_cont hwt_cont
    hw_dx hwx_dx hw_dt ht₀ hs0.le hst₀.2 (eventually_mem_nhdsWithin.mono fun _ hτ ↦ hs_mem hτ)
    (hs_d t₀ ht₀) (hZ_d t₀ ht₀) hwxx_int hpde_w hR_int
  have hR_split : (1 / α) * (∫ y in (0 : ℝ)..(s t₀), w y t₀ * R y t₀) =
      (c₁ / (α * β)) * s_d t₀ * Z t₀ * (∫ y in (0 : ℝ)..(s t₀), w y t₀) -
      (1 / α) * d t₀ * (∫ y in (0 : ℝ)..(s t₀), dampedPhi β c₁ ε (y - s t₀) * w y t₀) := by
    have h1_c : ContinuousOn (fun y ↦ w y t₀ * (s_d t₀ * (c₁ / β) * Z t₀)) (Icc 0 (s t₀)) :=
      hw_s.mul continuousOn_const
    have h2_c : ContinuousOn (fun y ↦ w y t₀ * (dampedPhi β c₁ ε (y - s t₀) * d t₀))
        (Icc 0 (s t₀)) :=
      hw_s.mul (((continuous_dampedPhi β c₁ ε).comp
        (continuous_id.sub continuous_const)).continuousOn.mul continuousOn_const)
    have hcongr : (∫ y in (0 : ℝ)..(s t₀), w y t₀ * R y t₀) =
        ∫ y in (0 : ℝ)..(s t₀), (w y t₀ * (s_d t₀ * (c₁ / β) * Z t₀) -
          w y t₀ * (dampedPhi β c₁ ε (y - s t₀) * d t₀)) :=
      intervalIntegral.integral_congr fun y _ ↦ by dsimp only [R]; ring
    rw [hcongr, intervalIntegral.integral_sub (h1_c.intervalIntegrable_of_Icc hs0.le)
        (h2_c.intervalIntegrable_of_Icc hs0.le)]
    have ha1 : (∫ y in (0 : ℝ)..(s t₀), w y t₀ * (s_d t₀ * (c₁ / β) * Z t₀)) =
        (s_d t₀ * (c₁ / β) * Z t₀) * ∫ y in (0 : ℝ)..(s t₀), w y t₀ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have ha2 : (∫ y in (0 : ℝ)..(s t₀), w y t₀ * (dampedPhi β c₁ ε (y - s t₀) * d t₀)) =
        d t₀ * ∫ y in (0 : ℝ)..(s t₀), dampedPhi β c₁ ε (y - s t₀) * w y t₀ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [ha1, ha2]; ring
  exact hV_deriv.congr_deriv (by rw [hR_split]; ring)

private lemma target_spatial_bounds_of_traj {α β c₁ ε k s_r B t₁ t₂ t₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hk : 0 < k) (hs_r : 0 < s_r)
    (hε : 0 < ε) (hε_star : ε < dampedEpsStar α β c₁ s_r)
    {h hx : ℝ → ℝ → ℝ} {s s_d Z : ℝ → ℝ} {q_c : ℝ}
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hhx : ContinuousOn (Function.uncurry hx) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hdx : ∀ y ∈ Ioo 0 (s t₀), HasDerivAt (fun r ↦ h r t₀) (hx y t₀) y)
    (hs_mem : MapsTo s (Icc t₁ t₂) (Icc 0 B))
    (ht₀ : t₀ ∈ Icc t₁ t₂) (hs0 : 0 < s t₀) (hsr : s t₀ ≤ s_r)
    (hhs : h (s t₀) t₀ = 0) (hhx0 : hx 0 t₀ = -q_c / k) :
    let w : ℝ → ℝ := fun y ↦ dampedBackstepFwd α β c₁ ε (s t₀) (fun r ↦ h r t₀) (Z t₀) y
    let wx : ℝ → ℝ := fun y ↦
      dampedBackstepFwdX α β c₁ ε (s t₀) (fun r ↦ h r t₀) (fun r ↦ hx r t₀) (Z t₀) y
    let σ := -((k / α) * (∫ y in (0 : ℝ)..(s t₀), h y t₀) + (k / β) * Z t₀)
    let h₃ := -q_c + c₁ * σ
    ContinuousOn w (Icc 0 (s t₀)) ∧
      (-w 0 * wx 0 - (∫ y in (0 : ℝ)..(s t₀), wx y ^ 2) - (c₁ * ε / β) * Z t₀ ^ 2 ≤
        -dampedDecayRate α c₁ s_r * dampedLyapunovV α β ε (s t₀) w (Z t₀) +
          (2 * s_r / k ^ 2) * h₃ ^ 2) ∧
      ((ε ^ 2 / (2 * α)) * Z t₀ ^ 2 * s_d t₀ +
          (c₁ / (α * β)) * s_d t₀ * Z t₀ * (∫ y in (0 : ℝ)..(s t₀), w y) ≤
        dampedGrowthRate α β c₁ ε s_r * |s_d t₀| * dampedLyapunovV α β ε (s t₀) w (Z t₀)) ∧
      ((1 / (2 * α)) * w (s t₀) ^ 2 * s_d t₀ + w (s t₀) * wx (s t₀) +
          (ε / β) * Z t₀ * (-β * hx (s t₀) t₀) =
        (ε ^ 2 / (2 * α)) * Z t₀ ^ 2 * s_d t₀ - (c₁ * ε / β) * Z t₀ ^ 2) := by
  intro w wx σ h₃
  have hε_sub : ε < 2 * Real.sqrt (α * c₁) / β :=
    hε_star.trans_le (dampedEpsStar_le_subcritical hα hβ hc₁)
  have hst₀ : s t₀ ∈ Icc 0 B := hs_mem ht₀
  have hsub : Icc 0 (s t₀) ⊆ Icc 0 B := Icc_subset_Icc_right hst₀.2
  have hh_s : ContinuousOn (fun y ↦ h y t₀) (Icc 0 (s t₀)) :=
    (continuousOn_slice_left hh ht₀).mono hsub
  have hhx_s : ContinuousOn (fun y ↦ hx y t₀) (Icc 0 (s t₀)) :=
    (continuousOn_slice_left hhx ht₀).mono hsub
  have hw_s : ContinuousOn w (Icc 0 (s t₀)) := by
    have heq : w = fun y ↦ h y t₀ - (β / α) *
        (∫ r in y..(s t₀), dampedPhi β c₁ ε (y - r) * h r t₀) -
        dampedPhi β c₁ ε (y - s t₀) * Z t₀ :=
      funext fun y ↦ dampedBackstepFwd_apply α β c₁ ε (s t₀) (fun r ↦ h r t₀) (Z t₀) y
    have hK_c := continuousOn_integral_of_continuousOn
      (F := fun r y ↦ dampedPhi β c₁ ε (y - r) * h r t₀)
      (((continuous_dampedPhi β c₁ ε).comp (continuous_snd.sub continuous_fst)).continuousOn.mul
        (hh_s.comp continuousOn_fst fun _ (hp : _ ∈ Icc 0 (s t₀) ×ˢ Icc 0 (s t₀)) ↦ hp.1))
      continuousOn_id continuousOn_const (mapsTo_id _) fun _ _ ↦ ⟨hs0.le, le_rfl⟩
    rw [heq]
    exact (hh_s.sub (continuousOn_const.mul hK_c)).sub
      (((continuous_dampedPhi β c₁ ε).comp (continuous_id.sub continuous_const)).continuousOn.mul
        continuousOn_const)
  have hwx_s : ContinuousOn wx (Icc 0 (s t₀)) := by
    have heq : wx = fun y ↦ hx y t₀ - (β * ε / α) * h y t₀ -
        (c₁ / α) * (∫ r in y..(s t₀), (1 : ℝ) * h r t₀) - (c₁ / β) * Z t₀ :=
      funext fun y ↦ by simp only [wx, dampedBackstepFwdX_apply, one_mul]
    have hK_c := continuousOn_integral_of_continuousOn (F := fun r (_ : ℝ) ↦ (1 : ℝ) * h r t₀)
      (continuousOn_const.mul (hh_s.comp continuousOn_fst fun _
        (hp : _ ∈ Icc 0 (s t₀) ×ˢ Icc 0 (s t₀)) ↦ hp.1))
      continuousOn_id continuousOn_const (mapsTo_id _) fun _ _ ↦ ⟨hs0.le, le_rfl⟩
    rw [heq]
    exact ((hhx_s.sub (continuousOn_const.mul hh_s)).sub (continuousOn_const.mul hK_c)).sub
      continuousOn_const
  have hw_dx : ∀ y ∈ Ioo 0 (s t₀), HasDerivAt w (wx y) y := fun y hy ↦ by
    have hdx_y : HasDerivWithinAt (fun r ↦ h r t₀) (hx y t₀) (Icc 0 (s t₀)) y :=
      (hdx y hy).hasDerivWithinAt
    exact (hasDerivWithinAt_dampedBackstepFwd (α := α) (β := β) (c₁ := c₁) (ε := ε)
      (hx := fun r ↦ hx r t₀) hβ.ne' hh_s (Ioo_subset_Icc_self hy) hdx_y (Z := Z t₀)).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)
  have hws : w (s t₀) = ε * Z t₀ := dampedBackstepFwd_self_of_eq_zero α β c₁ ε (s t₀) hhs (Z t₀)
  have hwxs : wx (s t₀) = hx (s t₀) t₀ - (c₁ / β) * Z t₀ :=
    dampedBackstepFwdX_self_of_eq_zero α β c₁ ε (s t₀) (fun r ↦ hx r t₀) hhs (Z t₀)
  have hwx0 : wx 0 = h₃ / k - (β * ε / α) * dampedBackstepInv α β c₁ ε (s t₀) w (Z t₀) 0 := by
    have h0 := dampedBackstepFwdX_zero_eq_h3_div (α := α) (β := β) (c₁ := c₁) (ε := ε)
      (s := s t₀) hk.ne' (fun r ↦ h r t₀) (fun r ↦ hx r t₀) (Z t₀) hhx0
    have hinv : dampedBackstepInv α β c₁ ε (s t₀) w (Z t₀) 0 = h 0 t₀ :=
      dampedBackstepInv_dampedBackstepFwd hα hβ hc₁ hε hε_sub hs0.le hh_s (Z t₀) ⟨le_rfl, hs0.le⟩
    rw [hinv]; exact h0
  refine ⟨hw_s, target_dissipation_pointwise_core hα hβ hc₁ hs_r hε hε_star hs0.le hsr
    hw_s hwx_s hw_dx hws hwx0,
    target_growth_ineq hα hβ hc₁ hε hs0.le hsr w (Z t₀) (s_d t₀)
      ((hw_s.pow 2).intervalIntegrable_of_Icc hs0.le) (hw_s.intervalIntegrable_of_Icc hs0.le), ?_⟩
  rw [hws, hwxs]; field_simp [hα.ne', hβ.ne']; ring

/-- Existence of a uniform small-`ε` threshold `ε* ∈ (0, 2 * √(α * c₁) / β]` and decay rate
`b > 0` such that for every `ε ∈ (0, ε*)` there exist a moving-boundary growth coefficient `a > 0`
and disturbance gain `C_d > 0` yielding both the disturbed and (`d t₀ = 0`) disturbance-free
target $L^2$ Lyapunov dissipation inequalities along every classical trajectory `(h, s, Z)` on
`[0, B] × [t₁, t₂]` with `0 < s(t₀) ≤ s_r`, `h(s(t₀), t₀) = 0`, `h_x(0, t₀) = -q_c / k`,
`h_t(·, t₀) = α h_{xx}(·, t₀)`, and `Z' = -β h_x(s(·), ·) + d`. -/
theorem exists_dampedLyapunovV_dissipation {α β c₁ s_r : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hs_r : 0 < s_r) :
    ∃ εStar > 0, εStar ≤ 2 * Real.sqrt (α * c₁) / β ∧
      ∃ b > 0, ∀ {ε : ℝ}, 0 < ε → ε < εStar →
        ∃ a > 0, ∃ C_d > 0,
          ∀ {k B t₁ t₂ t₀ : ℝ} {h hx hxx ht : ℝ → ℝ → ℝ} {s s_d Z d : ℝ → ℝ} {q_c : ℝ},
            0 < k →
            ContinuousOn (Function.uncurry h) (Icc 0 B ×ˢ Icc t₁ t₂) →
            ContinuousOn (Function.uncurry hx) (Icc 0 B ×ˢ Icc t₁ t₂) →
            ContinuousOn (Function.uncurry hxx) (Icc 0 B ×ˢ Icc t₁ t₂) →
            ContinuousOn (Function.uncurry ht) (Icc 0 B ×ˢ Icc t₁ t₂) →
            (∀ y ∈ Ioo 0 (s t₀), HasDerivAt (fun r ↦ h r t₀) (hx y t₀) y) →
            (∀ y ∈ Ioo 0 (s t₀), HasDerivAt (fun r ↦ hx r t₀) (hxx y t₀) y) →
            (∀ y ∈ Icc 0 B, ∀ t ∈ Icc t₁ t₂,
              HasDerivWithinAt (fun τ ↦ h y τ) (ht y t) (Icc t₁ t₂) t) →
            MapsTo s (Icc t₁ t₂) (Icc 0 B) →
            (∀ t ∈ Icc t₁ t₂, HasDerivWithinAt s (s_d t) (Icc t₁ t₂) t) →
            ContinuousOn s_d (Icc t₁ t₂) →
            (∀ t ∈ Icc t₁ t₂, HasDerivWithinAt Z (-β * hx (s t) t + d t) (Icc t₁ t₂) t) →
            ContinuousOn d (Icc t₁ t₂) →
            t₀ ∈ Icc t₁ t₂ → 0 < s t₀ → s t₀ ≤ s_r →
            h (s t₀) t₀ = 0 → hx 0 t₀ = -q_c / k →
            (∀ y ∈ Icc 0 (s t₀), ht y t₀ = α * hxx y t₀) →
            let w : ℝ → ℝ → ℝ := fun y t ↦
              dampedBackstepFwd α β c₁ ε (s t) (fun r ↦ h r t) (Z t) y
            let σ := -((k / α) * (∫ y in (0 : ℝ)..(s t₀), h y t₀) + (k / β) * Z t₀)
            let h₃ := -q_c + c₁ * σ
            ∃ V' : ℝ,
              HasDerivWithinAt (fun t ↦ dampedLyapunovV α β ε (s t) (fun y ↦ w y t) (Z t))
                V' (Icc t₁ t₂) t₀ ∧
              V' ≤ -(1 / 2 : ℝ) * b * dampedLyapunovV α β ε (s t₀) (fun y ↦ w y t₀) (Z t₀) +
                (2 * s_r / k ^ 2) * h₃ ^ 2 + C_d * d t₀ ^ 2 +
                a * |s_d t₀| * dampedLyapunovV α β ε (s t₀) (fun y ↦ w y t₀) (Z t₀) ∧
              (d t₀ = 0 →
                V' ≤ -b * dampedLyapunovV α β ε (s t₀) (fun y ↦ w y t₀) (Z t₀) +
                  (2 * s_r / k ^ 2) * h₃ ^ 2 +
                  a * |s_d t₀| * dampedLyapunovV α β ε (s t₀) (fun y ↦ w y t₀) (Z t₀)) := by
  refine ⟨dampedEpsStar α β c₁ s_r, dampedEpsStar_pos hα hβ hc₁ hs_r,
    dampedEpsStar_le_subcritical hα hβ hc₁,
    dampedDecayRate α c₁ s_r, dampedDecayRate_pos hα hc₁ hs_r, ?_⟩
  intro ε hε hε_star
  refine ⟨dampedGrowthRate α β c₁ ε s_r, dampedGrowthRate_pos hα hβ c₁ hε s_r,
    dampedDisturbanceConst α β c₁ ε s_r,
    dampedDisturbanceConst_pos hα hβ hc₁ hε hs_r, ?_⟩
  intro k B t₁ t₂ t₀ h hx hxx ht s s_d Z d q_c hk hh hhx hhxx hht hdx hdhx hdt hs_mem hs_d
    hs_d_cont hZ_d hd_cont ht₀ hs0 hsr hhs hhx0 hpde w σ h₃
  have hV_deriv := hasDerivWithinAt_dampedLyapunovV_of_traj (c₁ := c₁) (ε := ε) hα hβ hh hhx hhxx
    hht hdx hdhx hdt hs_mem hs_d hs_d_cont hZ_d hd_cont ht₀ hs0 hhs hpde
  obtain ⟨hw_s, h_core, h_grow, h_bdy⟩ := target_spatial_bounds_of_traj (s_d := s_d) (Z := Z) hα hβ
    hc₁ hk hs_r hε hε_star hh hhx hdx hs_mem ht₀ hs0 hsr hhs hhx0
  have h_dist := target_disturbance_young (Z := Z t₀) (d := d t₀) hα hβ hc₁ hε hs_r hs0.le hsr hw_s
  refine ⟨_, hV_deriv, ?_, ?_⟩
  · have h_eq : (ε / β) * Z t₀ * (-β * hx (s t₀) t₀ + d t₀) =
        (ε / β) * Z t₀ * (-β * hx (s t₀) t₀) + (ε / β) * Z t₀ * d t₀ := by ring
    linarith only [h_core, h_grow, h_bdy, h_dist, h_eq]
  · intro hd0
    have h_eq0 : -(1 / α) * d t₀ * (∫ y in (0 : ℝ)..(s t₀), dampedPhi β c₁ ε (y - s t₀) * w y t₀) +
        (ε / β) * Z t₀ * (-β * hx (s t₀) t₀ + d t₀) =
        (ε / β) * Z t₀ * (-β * hx (s t₀) t₀) := by
      rw [hd0]; ring
    linarith only [h_core, h_grow, h_bdy, h_eq0]

-- Non-vacuity check for `exists_dampedLyapunovV_dissipation` on an explicit parabolic trajectory.
example :
    ∃ ε > 0, ∃ b > 0,
      let h : ℝ → ℝ → ℝ := fun x t ↦ (1 - x) ^ 2 + 2 * t
      let w : ℝ → ℝ → ℝ := fun x t ↦ dampedBackstepFwd 1 1 1 ε 1 (fun r ↦ h r t) (-(7 / 3)) x
      0 < dampedLyapunovV 1 1 ε 1 (fun x ↦ w x 0) (-(7 / 3)) ∧
        ∃ V' : ℝ,
          HasDerivWithinAt (fun t ↦ dampedLyapunovV 1 1 ε 1 (fun x ↦ w x t) (-(7 / 3)))
            V' (Icc 0 1) 0 ∧
          V' ≤ -b * dampedLyapunovV 1 1 ε 1 (fun x ↦ w x 0) (-(7 / 3)) ∧
          V' < 0 := by
  obtain ⟨εStar, hεStar_pos, _, b, hb_pos, h_diss⟩ :=
    exists_dampedLyapunovV_dissipation zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  let ε := εStar / 2
  have hε : 0 < ε := half_pos hεStar_pos
  have hε_star : ε < εStar := half_lt_self hεStar_pos
  obtain ⟨a, _, C_d, _, h_traj⟩ := h_diss hε hε_star
  let h : ℝ → ℝ → ℝ := fun x t ↦ (1 - x) ^ 2 + 2 * t
  let hx : ℝ → ℝ → ℝ := fun x _ ↦ -2 * (1 - x)
  let w : ℝ → ℝ → ℝ := fun x t ↦ dampedBackstepFwd 1 1 1 ε 1 (fun r ↦ h r t) (-(7 / 3)) x
  have hh_c : ContinuousOn (Function.uncurry h) (Icc 0 1 ×ˢ Icc 0 1) :=
    ((continuous_const.sub continuous_fst).pow 2 |>.add
      (continuous_const.mul continuous_snd)).continuousOn
  have hhx_c : ContinuousOn (Function.uncurry hx) (Icc 0 1 ×ˢ Icc 0 1) :=
    (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn
  have hhxx_c : ContinuousOn (Function.uncurry fun (_ _ : ℝ) ↦ (2 : ℝ))
      (Icc 0 1 ×ˢ Icc 0 1) := continuousOn_const
  have hht_c : ContinuousOn (Function.uncurry fun (_ _ : ℝ) ↦ (2 : ℝ))
      (Icc 0 1 ×ˢ Icc 0 1) := continuousOn_const
  have hdx : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r ↦ h r 0) (hx y 0) y := fun y _ ↦ by
    have h1 := ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).pow 2
    exact (h1.add_const (2 * (0 : ℝ))).congr_deriv (by dsimp only [hx, Pi.sub_apply]; ring)
  have hdhx : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r ↦ hx r 0) 2 y := fun y _ ↦ by
    have h1 := ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).const_mul (-2 : ℝ)
    exact h1.congr_deriv (by ring)
  have hdt : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ h y τ) 2 (Icc 0 1) t := fun y _ t _ ↦ by
    have h1 := ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add ((1 - y) ^ 2)
    exact (h1.congr_deriv (by ring)).hasDerivWithinAt
  have hZ_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun _ : ℝ ↦ -(7 / 3 : ℝ)) (-1 * hx 1 t + (0 : ℝ)) (Icc 0 1) t :=
    fun t _ ↦ by simpa [hx] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (-(7 / 3 : ℝ))
  obtain ⟨V', hV', _, hV'_free⟩ := h_traj (k := 1) (B := 1) (t₁ := 0) (t₂ := 1) (t₀ := 0)
    (hx := hx) (hxx := fun _ _ ↦ 2) (ht := fun _ _ ↦ 2)
    (s := fun _ ↦ 1) (s_d := fun _ ↦ 0) (Z := fun _ ↦ -(7 / 3)) (d := fun _ ↦ 0) (q_c := 2)
    zero_lt_one hh_c hhx_c hhxx_c hht_c hdx hdhx hdt
    (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun t _ ↦ hasDerivWithinAt_const t (Icc 0 1) (1 : ℝ))
    continuousOn_const hZ_d continuousOn_const ⟨le_rfl, zero_le_one⟩ zero_lt_one le_rfl
    (by simp [h]) (by simp [hx]) (fun _ _ ↦ by norm_num)
  have hint_h : (∫ y in (0 : ℝ)..1, h y 0) = 1 / 3 := by
    have hanti : ∀ y : ℝ, HasDerivAt (fun r ↦ -((1 - r) ^ 3 / 3)) (h y 0) y := fun y ↦ by
      have h1 := (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).pow 3).div_const 3 |>.neg
      exact h1.congr_deriv (by dsimp only [h, Pi.pow_apply, Pi.sub_apply]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hanti y)
      ((continuousOn_slice_left hh_c ⟨le_rfl, zero_le_one⟩).mono
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Subset.rfl)).intervalIntegrable]
    norm_num
  have hh3_zero : -(2 : ℝ) + 1 * -((1 / 1) * (∫ y in (0 : ℝ)..1, h y 0) + (1 / 1) * -(7 / 3)) =
      0 := by
    rw [hint_h]; norm_num
  have hV_pos : 0 < dampedLyapunovV 1 1 ε 1 (fun x ↦ w x 0) (-(7 / 3)) := by
    rw [dampedLyapunovV_def]
    have h1 : 0 ≤ (1 / (2 * 1)) * ∫ x in (0 : ℝ)..1, w x 0 ^ 2 :=
      mul_nonneg (by norm_num) (integral_sq_nonneg' zero_le_one _)
    have h2 : 0 < (ε / (2 * 1)) * (-(7 / 3 : ℝ)) ^ 2 := by positivity
    linarith
  have hV'_le : V' ≤ -b * dampedLyapunovV 1 1 ε 1 (fun x ↦ w x 0) (-(7 / 3)) := by
    have h0 := hV'_free rfl
    rw [hh3_zero, abs_zero, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, mul_zero,
      add_zero] at h0
    exact h0
  exact ⟨ε, hε, b, hb_pos, hV_pos, V', hV', hV'_le, lt_of_le_of_lt hV'_le (by nlinarith)⟩

end SmallEpsilonDissipation

end PaperLib.StefanProblem
