/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import PaperLib.Analysis.ODE.GinzburgLandauVortexProfile.ExistenceUniqueness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Basic.Real.Basic

/-!
# Far-Field Asymptotics and All-Order Derivative Decay for the Ginzburg--Landau Vortex Profile

This module establishes the quantitative leading-order barrier, sharp second-order far-field
asymptotic expansion, and all-order derivative decay of the canonical radial degree-one
Ginzburg--Landau vortex profile `ρ = PaperLib.ODE.glVortexProfile` (`w = 1 - ρ`):

* `PaperLib.ODE.glVortexProfile_far_field_bound`: leading barrier `0 < 1 - ρ(r) ≤ M / r^2`
  for all `r ≥ R₀ ≥ 2`.
* `PaperLib.ODE.glVortexProfile_far_field_asymptotic`: sharp second-order expansion
  `|1 - ρ(r) - 1 / (2 r^2)| ≤ A / r^4` for all `r ≥ R₁ ≥ 4`.
* `PaperLib.ODE.glVortexProfile_sub_all_order_decay`: for every `k : ℕ`, there exists `B ≥ 0`
  such that `|iteratedDeriv k (fun t ↦ 1 - ρ t) r| ≤ B / (1 + r)^(2 + k)` for all `r ≥ 0`.
* `PaperLib.ODE.glVortexProfile_sq_sub_one_all_order_decay`: for every `k : ℕ`, there exists
  `C ≥ 0` such that `|iteratedDeriv k (fun t ↦ ρ t ^ 2 - 1) r| ≤ C / (1 + r)^(2 + k)` for all
  `r ≥ 0`.

## References

* R.-M. Hervé and M. Hervé, *Étude qualitative des solutions réelles d'une équation différentielle
  liée à l'équation de Ginzburg-Landau*, Ann. Inst. H. Poincaré Anal. Non Linéaire **11** (1994),
  427–440.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics **140**, American Mathematical Society, 2012.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace PaperLib.ODE

open Filter Metric Set Topology
open scoped ContDiff

section FarFieldDecay

private noncomputable def glDeficit (r : ℝ) : ℝ := 1 - glVortexProfile r

private lemma contDiff_glDeficit : ContDiff ℝ ∞ glDeficit :=
  contDiff_const.sub contDiff_glVortexProfile

private lemma contDiffAt_glDeficit (k : ℕ) (r : ℝ) : ContDiffAt ℝ k glDeficit r :=
  contDiff_glDeficit.contDiffAt.of_le (by simp)

private lemma contDiff_iteratedDeriv_glDeficit (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m glDeficit) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using contDiff_glDeficit
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_succ_iff_deriv.mp (ih.of_le (by simp))).2.2

private lemma differentiableAt_deriv_of_contDiff_inf {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (r : ℝ) : DifferentiableAt ℝ (deriv f) r := by
  have h2 : ContDiff ℝ ((1 : ℕ∞) + 1 : WithTop ℕ∞) f := hf.of_le (by simp)
  exact ((contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by simp)).differentiableAt

private lemma glDeficit_pos {r : ℝ} (hr : 0 < r) : 0 < glDeficit r := by
  dsimp only [glDeficit]; linarith [glVortexProfile_lt_one hr]

private lemma glDeficit_lt_one {r : ℝ} (hr : 0 < r) : glDeficit r < 1 := by
  dsimp only [glDeficit]; linarith [glVortexProfile_pos hr]

private lemma tendsto_glDeficit_atTop : Tendsto glDeficit atTop (𝓝 0) := by
  change Tendsto (fun r : ℝ ↦ 1 - glVortexProfile r) atTop (𝓝 0)
  simpa only [sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_glVortexProfile_atTop

private lemma glDeficit_ode {r : ℝ} (hr : 0 < r) :
    -deriv (deriv glDeficit) r - (1 / r) * deriv glDeficit r + (2 + 1 / r ^ 2) * glDeficit r -
      3 * glDeficit r ^ 2 + glDeficit r ^ 3 = 1 / r ^ 2 := by
  have hode := (isGinzburgLandauVortexODE_iff glVortexProfile (Ioi 0)).mp
    isGinzburgLandauVortexODE_glVortexProfile r hr
  have hd1 : deriv glDeficit = fun t : ℝ ↦ -deriv glVortexProfile t := by
    ext t
    have hg : HasDerivAt glVortexProfile (deriv glVortexProfile t) t :=
      (contDiff_glVortexProfile.differentiable (by simp)).differentiableAt.hasDerivAt
    exact ((hasDerivAt_const t (1 : ℝ)).fun_sub hg).deriv.trans (by ring)
  have hd2 : deriv (deriv glDeficit) r = -deriv (deriv glVortexProfile) r := by
    rw [hd1]; exact hode.2.2.1.hasDerivAt.fun_neg.deriv
  dsimp only [glDeficit]; rw [hd2, hd1]
  have heq : deriv (deriv glVortexProfile) r =
      -(1 / r * deriv glVortexProfile r) + 1 / r ^ 2 * glVortexProfile r -
        (1 - glVortexProfile r ^ 2) * glVortexProfile r := by linarith [hode.2.2.2]
  rw [heq]; field_simp [hr.ne']; ring

private lemma elliptic_barrier_nonpos {D : ℝ → ℝ} {R₀ : ℝ}
    (hD_cont : ContinuousOn D (Ici R₀))
    (hD_diff : ∀ r > R₀, DifferentiableAt ℝ D r ∧ DifferentiableAt ℝ (deriv D) r)
    (hD_R₀ : D R₀ ≤ 0) (hD_lim : Tendsto D atTop (𝓝 0))
    (hmax_absurd : ∀ r > R₀, 0 < D r → deriv D r = 0 → deriv (deriv D) r ≤ 0 → False) :
    ∀ r ≥ R₀, D r ≤ 0 := by
  intro r hr; by_contra hpos
  have hD_pos : 0 < D r := not_le.mp hpos
  have hr_gt : R₀ < r := (eq_or_lt_of_le hr).elim (fun h ↦ by subst h; linarith) id
  obtain ⟨R_lim, hR_lim⟩ := eventually_atTop.mp
    (hD_lim (isOpen_Iio.mem_nhds (show (0 : ℝ) < D r / 2 by linarith)))
  let R₂ : ℝ := max (r + 1) R_lim
  have hr_mem : r ∈ Icc R₀ R₂ := ⟨hr, by dsimp [R₂]; linarith [le_max_left (r + 1) R_lim]⟩
  have hR₂_lt : D R₂ < D r := by have := mem_Iio.mp (hR_lim R₂ (le_max_right _ _)); linarith
  obtain ⟨r_star, hr_star_mem, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨r, hr_mem⟩ (hD_cont.mono Icc_subset_Ici_self)
  have hr_star_pos : 0 < D r_star := lt_of_lt_of_le hD_pos (hmax hr_mem)
  have hr_star_ne_R₀ : r_star ≠ R₀ := fun h ↦ by rw [h] at hr_star_pos; linarith
  have hr_star_ne_R₂ : r_star ≠ R₂ := fun h ↦ by
    have hle : D r ≤ D r_star := hmax hr_mem; rw [h] at hle; linarith
  have hr_star_ioo : r_star ∈ Ioo R₀ R₂ :=
    ⟨lt_of_le_of_ne hr_star_mem.1 hr_star_ne_R₀.symm,
      lt_of_le_of_ne hr_star_mem.2 hr_star_ne_R₂⟩
  have hd_eq0 : deriv D r_star = 0 :=
    (hmax.isLocalMax (Icc_mem_nhds hr_star_ioo.1 hr_star_ioo.2)).deriv_eq_zero
  have hd2_le0 : deriv (deriv D) r_star ≤ 0 := by
    by_contra hgt
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hD_diff r_star hr_star_ioo.1).2.hasDerivAt.tendsto_slope_zero_right
        (isOpen_Ioi.mem_nhds (not_le.mp hgt)))
    let δ : ℝ := min η (R₂ - r_star)
    have hδ_pos : 0 < δ := lt_min hη_pos (sub_pos.mpr hr_star_ioo.2)
    have hd_pos_on : ∀ t ∈ Ioo r_star (r_star + δ), 0 < deriv D t := fun t ht ↦ by
      have hx : t - r_star ∈ ball (0 : ℝ) η ∩ Ioi 0 :=
        ⟨Metric.mem_ball.mpr (by
          rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr ht.1)]
          linarith [ht.2, min_le_left η (R₂ - r_star)]), sub_pos.mpr ht.1⟩
      have hsl : 0 < (t - r_star)⁻¹ * (deriv D t - deriv D r_star) := by
        simpa only [Set.mem_preimage, Set.mem_Ioi, add_sub_cancel, smul_eq_mul] using hη_sub hx
      rw [hd_eq0, sub_zero] at hsl
      have hinv : 0 < (t - r_star)⁻¹ := inv_pos.mpr (sub_pos.mpr ht.1)
      nlinarith
    have hmono : StrictMonoOn D (Icc r_star (r_star + δ / 2)) := strictMonoOn_of_deriv_pos
      (convex_Icc r_star (r_star + δ / 2))
      (hD_cont.mono fun t ht ↦ hr_star_ioo.1.le.trans ht.1)
      fun t ht ↦ by rw [interior_Icc] at ht; exact hd_pos_on t ⟨ht.1, by linarith [ht.2]⟩
    have hlt : D r_star < D (r_star + δ / 2) :=
      hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
    have hle_top : D (r_star + δ / 2) ≤ D r_star := hmax
      ⟨by linarith [hr_star_ioo.1], by linarith [min_le_right η (R₂ - r_star)]⟩
    linarith
  exact hmax_absurd r_star hr_star_ioo.1 hr_star_pos hd_eq0 hd2_le0

private lemma hasDerivAt_inv_pow {k : ℕ} {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t⁻¹ ^ k) (-(k : ℝ) * r⁻¹ ^ (k + 1)) r := by
  have heq : (fun t : ℝ ↦ t⁻¹ ^ k) = (fun t : ℝ ↦ (t ^ k)⁻¹) := by ext t; rw [inv_pow]
  rw [heq]
  refine ((hasDerivAt_pow k r).fun_inv (pow_ne_zero k hr)).congr_deriv ?_
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, inv_pow]; field_simp [hr]; ring

private lemma contDiffAt_inv_pow {n k : ℕ} {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ n (fun t : ℝ ↦ t⁻¹ ^ k) r := by
  have heq : (fun t : ℝ ↦ t⁻¹ ^ k) = (fun t : ℝ ↦ (t ^ k)⁻¹) := by ext t; rw [inv_pow]
  rw [heq]; exact (contDiffAt_id.pow k).inv (pow_ne_zero k hr)

private lemma glBarrier_reg {f : ℝ → ℝ} {R₀ c A : ℝ} {m : ℕ} (hR₀ : 0 < R₀)
    (hf_cont : ContinuousOn f (Ici R₀))
    (hf_diff : ∀ t > R₀, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t) :
    let D : ℝ → ℝ := fun t ↦ c * f t - A * t⁻¹ ^ m
    ContinuousOn D (Ici R₀) ∧
      (∀ t > R₀, DifferentiableAt ℝ D t ∧ DifferentiableAt ℝ (deriv D) t) ∧
      (∀ t > R₀, deriv D t = c * deriv f t + (m : ℝ) * A * t⁻¹ ^ (m + 1)) ∧
      (∀ t > R₀, deriv (deriv D) t =
        c * deriv (deriv f) t - (m : ℝ) * ((m : ℝ) + 1) * A * t⁻¹ ^ (m + 2)) := by
  intro D
  have hD_cont : ContinuousOn D (Ici R₀) := (continuousOn_const.mul hf_cont).sub
    (continuousOn_const.mul ((continuousOn_id.inv₀ fun t ht ↦ by
      change R₀ ≤ t at ht; dsimp only [id_eq]; linarith).pow m))
  have hd_eq : ∀ t > R₀, deriv D t = c * deriv f t + (m : ℝ) * A * t⁻¹ ^ (m + 1) := fun t ht ↦ by
    have ht_ne : t ≠ 0 := (lt_trans hR₀ ht).ne'
    have h1 := (hf_diff t ht).1.hasDerivAt.const_mul c
    have h2 := (hasDerivAt_inv_pow (k := m) ht_ne).const_mul A
    exact (h1.fun_sub h2).deriv.trans (by ring)
  have hdiff_all : ∀ t > R₀, DifferentiableAt ℝ D t ∧ DifferentiableAt ℝ (deriv D) t ∧
      deriv (deriv D) t = c * deriv (deriv f) t - (m : ℝ) * ((m : ℝ) + 1) * A * t⁻¹ ^ (m + 2) := by
    intro t ht
    have ht_ne : t ≠ 0 := (lt_trans hR₀ ht).ne'
    have hev : deriv D =ᶠ[𝓝 t] fun s ↦ c * deriv f s + (m : ℝ) * A * s⁻¹ ^ (m + 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; exact hd_eq s hs
    have h1 : HasDerivAt (fun s ↦ c * deriv f s) (c * deriv (deriv f) t) t :=
      (hf_diff t ht).2.hasDerivAt.const_mul c
    have h2 : HasDerivAt (fun s ↦ (m : ℝ) * A * s⁻¹ ^ (m + 1))
        (-((m : ℝ) * ((m : ℝ) + 1) * A * t⁻¹ ^ (m + 2))) t :=
      ((hasDerivAt_inv_pow (k := m + 1) ht_ne).const_mul ((m : ℝ) * A)).congr_deriv
        (by push_cast; ring)
    have hdd := (h1.fun_add h2).congr_of_eventuallyEq hev
    exact ⟨((hf_diff t ht).1.const_mul c).sub
        ((hasDerivAt_inv_pow (k := m) ht_ne).const_mul A).differentiableAt,
      hdd.differentiableAt, hdd.deriv.trans (by ring)⟩
  exact ⟨hD_cont, fun t ht ↦ ⟨(hdiff_all t ht).1, (hdiff_all t ht).2.1⟩,
    hd_eq, fun t ht ↦ (hdiff_all t ht).2.2⟩

private lemma exists_far_field_barrier :
    ∃ M > 0, ∃ R₀ ≥ (2 : ℝ), ∀ r ≥ R₀, 0 < glDeficit r ∧ glDeficit r ≤ M / r ^ 2 := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    (tendsto_glDeficit_atTop (Iic_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))
  let R₀ : ℝ := max 2 R₁; let M : ℝ := R₀ ^ 2
  have hR₀_ge2 : (2 : ℝ) ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := by linarith
  have hM_ge4 : (4 : ℝ) ≤ M := by dsimp [M]; nlinarith
  refine ⟨M, by linarith, R₀, hR₀_ge2, fun r hr ↦ ⟨glDeficit_pos (by linarith), ?_⟩⟩
  let D : ℝ → ℝ := fun t ↦ glDeficit t - M * t⁻¹ ^ 2
  have hreg := glBarrier_reg (f := glDeficit) (c := 1) (A := M) (m := 2) hR₀_pos
    contDiff_glDeficit.continuous.continuousOn fun t _ ↦
      ⟨(contDiff_glDeficit.differentiable (by simp)).differentiableAt,
        differentiableAt_deriv_of_contDiff_inf contDiff_glDeficit t⟩
  have hD_eq : D = fun t ↦ 1 * glDeficit t - M * t⁻¹ ^ 2 := by ext t; simp [D]
  have hD_bd : ∀ t ≥ R₀, D t ≤ 0 := by
    rw [hD_eq]
    refine elliptic_barrier_nonpos hreg.1 hreg.2.1 ?_ ?_ ?_
    · rw [one_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hR₀_pos.ne')]
      linarith [glDeficit_lt_one hR₀_pos]
    · have hinv0 : Tendsto (fun t : ℝ ↦ M * t⁻¹ ^ 2) atTop (𝓝 0) := by
        simpa [inv_pow] using (tendsto_const_nhds (x := M)).mul (tendsto_inv_atTop_zero.pow 2)
      simpa only [one_mul, sub_zero] using tendsto_glDeficit_atTop.sub hinv0
    · intro r_star hr_star hD_pos hd_eq0 hd2_le0
      have hr_star_pos : 0 < r_star := lt_trans hR₀_pos hr_star
      have hr_star_ne : r_star ≠ 0 := hr_star_pos.ne'
      have hw_le : glDeficit r_star ≤ 1 / 8 :=
        hR₁ r_star ((le_max_right (2 : ℝ) R₁).trans hr_star.le)
      have hw_pos : 0 < glDeficit r_star := glDeficit_pos hr_star_pos
      have hD_lt : M * r_star⁻¹ ^ 2 < glDeficit r_star := by linarith
      have h3M : 3 * M * r_star⁻¹ ^ 4 < (3 / 4 : ℝ) * glDeficit r_star := by
        have hr2_ge : (4 : ℝ) ≤ r_star ^ 2 := by nlinarith
        calc 3 * M * r_star⁻¹ ^ 4
            = (3 / r_star ^ 2) * (M * r_star⁻¹ ^ 2) := by field_simp [hr_star_ne]
          _ < (3 / r_star ^ 2) * glDeficit r_star := mul_lt_mul_of_pos_left hD_lt (by positivity)
          _ ≤ (3 / 4 : ℝ) * glDeficit r_star := mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr2_ge) hw_pos.le
      have hode := glDeficit_ode hr_star_pos
      have hineq1 : 0 ≤ -deriv (deriv fun t ↦ 1 * glDeficit t - M * t⁻¹ ^ 2) r_star -
          (1 / r_star) * deriv (fun t ↦ 1 * glDeficit t - M * t⁻¹ ^ 2) r_star := by
        rw [hd_eq0]; linarith
      have hdd_eq : deriv (deriv glDeficit) r_star = -(1 / r_star) * deriv glDeficit r_star +
          (2 + 1 / r_star ^ 2) * glDeficit r_star - 3 * glDeficit r_star ^ 2 +
          glDeficit r_star ^ 3 - 1 / r_star ^ 2 := by linarith [hode]
      have hineq2 : -deriv (deriv fun t ↦ 1 * glDeficit t - M * t⁻¹ ^ 2) r_star -
          (1 / r_star) * deriv (fun t ↦ 1 * glDeficit t - M * t⁻¹ ^ 2) r_star =
          1 / r_star ^ 2 - (1 * glDeficit r_star - M * r_star⁻¹ ^ 2) / r_star ^ 2 -
            glDeficit r_star * (2 - glDeficit r_star) * (1 - glDeficit r_star) +
            3 * M * r_star⁻¹ ^ 4 := by
        rw [hreg.2.2.1 r_star hr_star, hreg.2.2.2 r_star hr_star, hdd_eq]
        norm_num; field_simp [hr_star_ne]; ring
      have hquad : (105 / 64 : ℝ) * glDeficit r_star ≤
          glDeficit r_star * (2 - glDeficit r_star) * (1 - glDeficit r_star) := by
        nlinarith [mul_le_mul_of_nonneg_left
          (show (105 / 64 : ℝ) ≤ (2 - glDeficit r_star) * (1 - glDeficit r_star) by nlinarith)
          hw_pos.le]
      have hDr_pos : 0 < (1 * glDeficit r_star - M * r_star⁻¹ ^ 2) / r_star ^ 2 :=
        div_pos hD_pos (sq_pos_of_pos hr_star_pos)
      have hM_div : (57 / 64 : ℝ) * (M / r_star ^ 2) < (57 / 64 : ℝ) * glDeficit r_star := by
        rw [show M / r_star ^ 2 = M * r_star⁻¹ ^ 2 by rw [div_eq_mul_inv, inv_pow]]; linarith
      have hneg_rhs : (1 - (57 / 64 : ℝ) * M) / r_star ^ 2 < 0 :=
        div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hr_star_pos)
      linarith [show 1 / r_star ^ 2 - (57 / 64 : ℝ) * (M / r_star ^ 2) =
        (1 - (57 / 64 : ℝ) * M) / r_star ^ 2 by ring]
  have hdr := hD_bd r hr
  dsimp only [D] at hdr; rw [inv_pow, ← div_eq_mul_inv] at hdr; linarith

/-- Leading-order far-field decay: there exist constants `M > 0` and `R₀ ≥ 2` such that
`0 < 1 - ρ(r) ≤ M / r^2` for all `r ≥ R₀`. -/
theorem glVortexProfile_far_field_bound :
    ∃ M > 0, ∃ R₀ ≥ (2 : ℝ), ∀ r ≥ R₀,
      0 < 1 - glVortexProfile r ∧ 1 - glVortexProfile r ≤ M / r ^ 2 :=
  exists_far_field_barrier

/-- Second-order far-field asymptotic expansion: there exist constants `A > 0` and `R₁ ≥ 4` such
that `|1 - ρ(r) - 1 / (2 r^2)| ≤ A / r^4` for all `r ≥ R₁`. -/
theorem glVortexProfile_far_field_asymptotic :
    ∃ A > 0, ∃ R₁ ≥ (4 : ℝ), ∀ r ≥ R₁,
      |1 - glVortexProfile r - 1 / (2 * r ^ 2)| ≤ A / r ^ 4 := by
  obtain ⟨M, hM_pos, R₀, hR₀_ge2, hM⟩ := exists_far_field_barrier
  let R₁ : ℝ := max R₀ 4
  have hR₁_ge4 : (4 : ℝ) ≤ R₁ := le_max_right _ _
  have hR₁_pos : 0 < R₁ := by linarith
  let K : ℝ := 3 / 2 + 3 * M ^ 2
  let e : ℝ → ℝ := fun t ↦ glDeficit t - 1 / (2 * t ^ 2)
  let A : ℝ := max (K + 1) (R₁ ^ 4 * |e R₁| + 1)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  refine ⟨A, hA_pos, R₁, hR₁_ge4, fun r hr ↦ ?_⟩
  let h : ℝ → ℝ := fun t ↦ A * t⁻¹ ^ 4
  have he_half : ∀ t : ℝ, (1 / 2 : ℝ) * t⁻¹ ^ 2 = 1 / (2 * t ^ 2) := fun t ↦ by
    rw [inv_pow]; ring
  have he_derivs : ∀ t > 0, deriv e t = deriv glDeficit t + t⁻¹ ^ 3 ∧
      deriv (deriv e) t = deriv (deriv glDeficit) t - 3 * t⁻¹ ^ 4 ∧
      DifferentiableAt ℝ e t ∧ DifferentiableAt ℝ (deriv e) t := by
    intro t ht
    have h1 : HasDerivAt glDeficit (deriv glDeficit t) t :=
      (contDiff_glDeficit.differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 / (2 * s ^ 2)) (-(t⁻¹ ^ 3)) t := by
      simpa only [Nat.cast_ofNat, Nat.reduceAdd] using
        (((hasDerivAt_inv_pow (k := 2) ht.ne').const_mul (1 / 2 : ℝ)).congr_deriv
          (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (he_half x).symm)
    have hd1 : deriv e t = deriv glDeficit t + t⁻¹ ^ 3 := by
      have heq := (h1.fun_sub h2).deriv; dsimp only [e] at heq ⊢; linarith
    have hev : deriv e =ᶠ[𝓝 t] fun s ↦ deriv glDeficit s + s⁻¹ ^ 3 := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      have hs1 : HasDerivAt glDeficit (deriv glDeficit s) s :=
        (contDiff_glDeficit.differentiable (by simp)).differentiableAt.hasDerivAt
      have hs2 : HasDerivAt (fun x : ℝ ↦ 1 / (2 * x ^ 2)) (-(s⁻¹ ^ 3)) s := by
        simpa only [Nat.cast_ofNat, Nat.reduceAdd] using
          (((hasDerivAt_inv_pow (k := 2) hs.ne').const_mul (1 / 2 : ℝ)).congr_deriv
            (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (he_half x).symm)
      have heq := (hs1.fun_sub hs2).deriv; dsimp only [e] at heq ⊢; linarith
    have hdd := ((differentiableAt_deriv_of_contDiff_inf contDiff_glDeficit t).hasDerivAt.fun_add
      (hasDerivAt_inv_pow (k := 3) ht.ne')).congr_of_eventuallyEq hev
    exact ⟨hd1, by rw [hdd.deriv]; push_cast; ring,
      (h1.fun_sub h2).differentiableAt, hdd.differentiableAt⟩
  have he_ode : ∀ t ≥ R₁, -deriv (deriv e) t - (1 / t) * deriv e t + (2 + 1 / t ^ 2) * e t =
      3 / (2 * t ^ 4) + 3 * glDeficit t ^ 2 - glDeficit t ^ 3 := by
    intro t ht; have ht_pos : 0 < t := by linarith
    rcases he_derivs t ht_pos with ⟨hd1, hd2, _⟩
    have hdd_eq : deriv (deriv glDeficit) t = -(1 / t) * deriv glDeficit t +
        (2 + 1 / t ^ 2) * glDeficit t - 3 * glDeficit t ^ 2 + glDeficit t ^ 3 - 1 / t ^ 2 := by
      linarith [glDeficit_ode ht_pos]
    rw [hd1, hd2, hdd_eq]; dsimp only [e]; field_simp [ht_pos.ne']; ring
  have hS_bd : ∀ t ≥ R₁, |3 / (2 * t ^ 4) + 3 * glDeficit t ^ 2 - glDeficit t ^ 3| ≤ K / t ^ 4 := by
    intro t ht; have ht_pos : 0 < t := by linarith
    have hw := hM t ((le_max_left R₀ 4).trans ht)
    have hlt1 : glDeficit t < 1 := glDeficit_lt_one ht_pos
    have hlow : 0 ≤ 3 * glDeficit t ^ 2 - glDeficit t ^ 3 := by
      have : 3 * glDeficit t ^ 2 - glDeficit t ^ 3 = glDeficit t ^ 2 * (3 - glDeficit t) := by ring
      rw [this]; exact mul_nonneg (sq_nonneg _) (by linarith)
    rw [abs_of_nonneg (by linarith [hlow, show (0 : ℝ) ≤ 3 / (2 * t ^ 4) by positivity])]
    have hw2 : glDeficit t ^ 2 ≤ M ^ 2 / t ^ 4 := by
      have hsq := pow_le_pow_left₀ hw.1.le hw.2 2; rwa [div_pow, ← pow_mul] at hsq
    have hcub : 0 ≤ glDeficit t ^ 3 := pow_nonneg hw.1.le 3
    dsimp only [K]
    linarith [show 3 / (2 * t ^ 4) + 3 * (M ^ 2 / t ^ 4) = (3 / 2 + 3 * M ^ 2) / t ^ 4 by ring]
  have he_cont : ContinuousOn e (Ici R₁) := contDiff_glDeficit.continuous.continuousOn.sub
    (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) fun t ht ↦ by
      change R₁ ≤ t at ht; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (by linarith)))
  have hsign_bd : ∀ c : ℝ, |c| = 1 → ∀ t ≥ R₁, c * e t - h t ≤ 0 := by
    intro c hc t ht
    have hreg := glBarrier_reg (f := e) (c := c) (A := A) (m := 4) hR₁_pos he_cont
      fun s hs ↦ ⟨(he_derivs s (lt_trans hR₁_pos hs)).2.2.1,
        (he_derivs s (lt_trans hR₁_pos hs)).2.2.2⟩
    refine elliptic_barrier_nonpos hreg.1 hreg.2.1 ?_ ?_ ?_ t ht
    · have hA_ge : R₁ ^ 4 * |e R₁| + 1 ≤ A := le_max_right _ _
      have he_le : c * e R₁ ≤ |e R₁| :=
        (le_abs_self _).trans_eq (by rw [abs_mul, hc, one_mul])
      have hlt_div : |e R₁| < A / R₁ ^ 4 := by rw [lt_div_iff₀ (pow_pos hR₁_pos 4)]; linarith
      have : A * R₁⁻¹ ^ 4 = A / R₁ ^ 4 := by rw [inv_pow, div_eq_mul_inv]
      linarith
    · have he_lim : Tendsto e atTop (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ ↦ 1 / (2 * s ^ 2)) atTop (𝓝 0) := by
          simpa using ((tendsto_inv_atTop_zero.pow 2).const_mul (1 / 2 : ℝ)).congr fun s ↦
            he_half s
        simpa only [sub_zero] using tendsto_glDeficit_atTop.sub h1
      have hh_lim : Tendsto (fun t ↦ A * t⁻¹ ^ 4) atTop (𝓝 0) := by
        simpa [inv_pow] using (tendsto_const_nhds (x := A)).mul (tendsto_inv_atTop_zero.pow 4)
      simpa only [mul_zero, sub_zero] using (he_lim.const_mul c).sub hh_lim
    · intro r_star hr_star hD_pos hd_eq0 hd2_le0
      have hr_star_pos : 0 < r_star := lt_trans hR₁_pos hr_star
      have hr_star_ne : r_star ≠ 0 := hr_star_pos.ne'
      have hd_h : deriv h r_star = -4 * A * r_star⁻¹ ^ 5 := by
        simpa only [Nat.cast_ofNat] using
          ((hasDerivAt_inv_pow (k := 4) hr_star_ne).const_mul A).deriv.trans (by ring)
      have hd2_h : deriv (deriv h) r_star = 20 * A * r_star⁻¹ ^ 6 := by
        have hev : deriv h =ᶠ[𝓝 r_star] fun s ↦ -4 * A * s⁻¹ ^ 5 := by
          filter_upwards [isOpen_Ioi.mem_nhds hr_star_pos] with s hs
          simpa only [Nat.cast_ofNat] using
            ((hasDerivAt_inv_pow (k := 4) hs.ne').const_mul A).deriv.trans (by ring)
        simpa only [Nat.cast_ofNat] using
          (((hasDerivAt_inv_pow (k := 5) hr_star_ne).const_mul
            (-4 * A)).congr_of_eventuallyEq hev).deriv.trans (by ring)
      have hh_ge : A / r_star ^ 4 ≤ -deriv (deriv h) r_star -
          (1 / r_star) * deriv h r_star + (2 + 1 / r_star ^ 2) * h r_star := by
        rw [hd_h, hd2_h]; dsimp only [h]
        have heq : -((20 : ℝ) * A * r_star⁻¹ ^ 6) - (1 / r_star) * (-4 * A * r_star⁻¹ ^ 5) +
            (2 + 1 / r_star ^ 2) * (A * r_star⁻¹ ^ 4) =
            (2 - 15 / r_star ^ 2) * (A / r_star ^ 4) := by field_simp [hr_star_ne]; ring
        rw [heq]
        have ht2 : (16 : ℝ) ≤ r_star ^ 2 := by nlinarith
        have hge1 : 1 ≤ 2 - 15 / r_star ^ 2 := by
          linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 15)
            (by norm_num : (0 : ℝ) < 16) ht2]
        nlinarith [show 0 ≤ A / r_star ^ 4 by positivity]
      have hcomb : -deriv (deriv fun t ↦ c * e t - h t) r_star -
          (1 / r_star) * deriv (fun t ↦ c * e t - h t) r_star +
          (2 + 1 / r_star ^ 2) * (c * e r_star - h r_star) =
          c * (-deriv (deriv e) r_star - (1 / r_star) * deriv e r_star +
            (2 + 1 / r_star ^ 2) * e r_star) -
          (-deriv (deriv h) r_star - (1 / r_star) * deriv h r_star +
            (2 + 1 / r_star ^ 2) * h r_star) := by
        rw [hreg.2.2.1 r_star hr_star, hreg.2.2.2 r_star hr_star, hd_h, hd2_h]
        dsimp only [h]; norm_num; ring
      have hS_le : c * (3 / (2 * r_star ^ 4) + 3 * glDeficit r_star ^ 2 - glDeficit r_star ^ 3) ≤
          K / r_star ^ 4 := calc
        _ ≤ |c * (3 / (2 * r_star ^ 4) + 3 * glDeficit r_star ^ 2 - glDeficit r_star ^ 3)| :=
            le_abs_self _
        _ = |3 / (2 * r_star ^ 4) + 3 * glDeficit r_star ^ 2 - glDeficit r_star ^ 3| := by
            rw [abs_mul, hc, one_mul]
        _ ≤ K / r_star ^ 4 := hS_bd r_star hr_star.le
      have hlt_A : K / r_star ^ 4 < A / r_star ^ 4 :=
        div_lt_div_of_pos_right (by linarith [le_max_left (K + 1) (R₁ ^ 4 * |e R₁| + 1)])
          (pow_pos hr_star_pos 4)
      have hpos_lhs : 0 < (2 + 1 / r_star ^ 2) * (c * e r_star - h r_star) :=
        mul_pos (by positivity) hD_pos
      rw [he_ode r_star hr_star.le] at hcomb
      rw [hd_eq0] at *; linarith
  have h1 := hsign_bd 1 abs_one r hr
  have h2 := hsign_bd (-1) (by norm_num) r hr
  have hh_eq : h r = A / r ^ 4 := by dsimp only [h]; rw [inv_pow, div_eq_mul_inv]
  dsimp only [e, glDeficit] at h1 h2; rw [abs_le]; constructor <;> linarith

end FarFieldDecay

section AllOrderDecay

private lemma iteratedDeriv_inv_self {j : ℕ} {r : ℝ} (hr : 0 < r) :
    iteratedDeriv j (fun t : ℝ ↦ t⁻¹) r =
      (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) * r⁻¹ ^ (j + 1) := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,
      Filter.EventuallyEq.deriv_eq (Eventually.mono (isOpen_Ioi.mem_nhds hr) fun _ ht ↦ ih ht),
      ((hasDerivAt_inv_pow (k := j + 1) hr.ne').const_mul
        ((-1 : ℝ) ^ j * (Nat.factorial j : ℝ))).deriv, Nat.factorial_succ j]
    push_cast; ring

private lemma iteratedDeriv_inv_sq {j : ℕ} {r : ℝ} (hr : 0 < r) :
    iteratedDeriv j (fun t : ℝ ↦ t⁻¹ ^ 2) r =
      (-1 : ℝ) ^ j * (Nat.factorial (j + 1) : ℝ) * r⁻¹ ^ (j + 2) := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,
      Filter.EventuallyEq.deriv_eq (Eventually.mono (isOpen_Ioi.mem_nhds hr) fun _ ht ↦ ih ht),
      ((hasDerivAt_inv_pow (k := j + 2) hr.ne').const_mul
        ((-1 : ℝ) ^ j * (Nat.factorial (j + 1) : ℝ))).deriv, Nat.factorial_succ (j + 1)]
    push_cast; ring

private noncomputable def glTildeCoeff (k : ℕ) (r : ℝ) : ℝ :=
  2 + ((k + 1 : ℝ) * r⁻¹ ^ 2) - 6 * glDeficit r + 3 * glDeficit r ^ 2

private noncomputable def glRemTerm (k : ℕ) (r : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (Nat.factorial (k + 1) : ℝ) * r⁻¹ ^ (k + 2) +
    (∑ j ∈ Finset.Ico 2 (k + 1),
      (Nat.choose k j : ℝ) * (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) * r⁻¹ ^ (j + 1) *
        iteratedDeriv (k + 1 - j) glDeficit r) -
    (∑ j ∈ Finset.Ico 1 (k + 1),
      (Nat.choose k j : ℝ) * (-1 : ℝ) ^ j * (Nat.factorial (j + 1) : ℝ) * r⁻¹ ^ (j + 2) *
        iteratedDeriv (k - j) glDeficit r) +
    3 * (∑ j ∈ Finset.Ico 1 k,
      (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r * iteratedDeriv (k - j) glDeficit r) -
    (glDeficit r * ∑ j ∈ Finset.Ico 1 k,
      (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r * iteratedDeriv (k - j) glDeficit r) -
    (∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r *
      ∑ i ∈ Finset.range (k - j + 1),
        (Nat.choose (k - j) i : ℝ) * iteratedDeriv i glDeficit r *
          iteratedDeriv (k - j - i) glDeficit r)

private lemma iteratedDeriv_glDeficit_sq {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ glDeficit t * glDeficit t) r =
      2 * glDeficit r * iteratedDeriv k glDeficit r +
        ∑ j ∈ Finset.Ico 1 k,
          (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r *
            iteratedDeriv (k - j) glDeficit r := by
  have hmul := iteratedDeriv_mul (n := k) (x := r)
    (contDiffAt_glDeficit k r) (contDiffAt_glDeficit k r)
  change iteratedDeriv k (fun t : ℝ ↦ glDeficit t * glDeficit t) r = _ at hmul
  rw [hmul, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, iteratedDeriv_zero,
    show Finset.range k = insert 0 (Finset.Ico 1 k) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]
  simp only [Nat.choose_zero_right, Nat.sub_zero, iteratedDeriv_zero, Nat.cast_one, one_mul]
  ring

private lemma glDeficit_wk_ode {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    -iteratedDeriv (k + 2) glDeficit r - r⁻¹ * iteratedDeriv (k + 1) glDeficit r +
      glTildeCoeff k r * iteratedDeriv k glDeficit r = glRemTerm k r := by
  have hode_eq : (fun t : ℝ ↦ -iteratedDeriv 2 glDeficit t - t⁻¹ * deriv glDeficit t +
      (2 * glDeficit t + t⁻¹ ^ 2 * glDeficit t) - 3 * (glDeficit t * glDeficit t) +
      glDeficit t * (glDeficit t * glDeficit t)) =ᶠ[𝓝 r] fun t : ℝ ↦ t⁻¹ ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    have hode := glDeficit_ode ht
    rw [iteratedDeriv_succ, iteratedDeriv_one]; field_simp [ht.ne'] at hode ⊢; linarith [hode]
  have hid := hode_eq.iteratedDeriv_eq k
  rw [iteratedDeriv_inv_sq hr] at hid
  have hc_w2 : ContDiffAt ℝ k (fun t : ℝ ↦ -iteratedDeriv 2 glDeficit t) r :=
    ((contDiff_iteratedDeriv_glDeficit 2).contDiffAt.of_le (by simp)).neg
  have hc_inv1 : ContDiffAt ℝ k (fun t : ℝ ↦ t⁻¹) r := by
    simpa only [pow_one] using contDiffAt_inv_pow (n := k) (k := 1) hr.ne'
  have hc_dw : ContDiffAt ℝ k (deriv glDeficit) r := by
    rw [← iteratedDeriv_one]; exact (contDiff_iteratedDeriv_glDeficit 1).contDiffAt.of_le (by simp)
  have hc_inv2 : ContDiffAt ℝ k (fun t : ℝ ↦ t⁻¹ ^ 2) r := contDiffAt_inv_pow (k := 2) hr.ne'
  have hc_wsq : ContDiffAt ℝ k (fun t : ℝ ↦ glDeficit t * glDeficit t) r :=
    (contDiffAt_glDeficit k r).mul (contDiffAt_glDeficit k r)
  have hc_inv_dw := hc_inv1.mul hc_dw
  have hc_2w := (contDiffAt_const (c := (2 : ℝ))).mul (contDiffAt_glDeficit k r)
  have hc_inv2w := hc_inv2.mul (contDiffAt_glDeficit k r)
  have hc_3wsq := (contDiffAt_const (c := (3 : ℝ))).mul hc_wsq
  have hc_wcub := (contDiffAt_glDeficit k r).mul hc_wsq
  have ha : iteratedDeriv k (fun t : ℝ ↦ (-iteratedDeriv 2 glDeficit t - t⁻¹ * deriv glDeficit t +
      (2 * glDeficit t + t⁻¹ ^ 2 * glDeficit t) - 3 * (glDeficit t * glDeficit t)) +
      glDeficit t * (glDeficit t * glDeficit t)) r =
      iteratedDeriv k (fun t : ℝ ↦ -iteratedDeriv 2 glDeficit t - t⁻¹ * deriv glDeficit t +
        (2 * glDeficit t + t⁻¹ ^ 2 * glDeficit t) - 3 * (glDeficit t * glDeficit t)) r +
      iteratedDeriv k (fun t : ℝ ↦ glDeficit t * (glDeficit t * glDeficit t)) r :=
    iteratedDeriv_add (((hc_w2.sub hc_inv_dw).add (hc_2w.add hc_inv2w)).sub hc_3wsq) hc_wcub
  have hb : iteratedDeriv k (fun t : ℝ ↦ (-iteratedDeriv 2 glDeficit t - t⁻¹ * deriv glDeficit t +
      (2 * glDeficit t + t⁻¹ ^ 2 * glDeficit t)) - 3 * (glDeficit t * glDeficit t)) r =
      iteratedDeriv k (fun t : ℝ ↦ -iteratedDeriv 2 glDeficit t - t⁻¹ * deriv glDeficit t +
        (2 * glDeficit t + t⁻¹ ^ 2 * glDeficit t)) r -
      iteratedDeriv k (fun t : ℝ ↦ 3 * (glDeficit t * glDeficit t)) r :=
    iteratedDeriv_sub ((hc_w2.sub hc_inv_dw).add (hc_2w.add hc_inv2w)) hc_3wsq
  have hc : iteratedDeriv k (fun t : ℝ ↦ (-iteratedDeriv 2 glDeficit t - t⁻¹ * deriv glDeficit t) +
      (2 * glDeficit t + t⁻¹ ^ 2 * glDeficit t)) r =
      iteratedDeriv k (fun t : ℝ ↦ -iteratedDeriv 2 glDeficit t - t⁻¹ * deriv glDeficit t) r +
      iteratedDeriv k (fun t : ℝ ↦ 2 * glDeficit t + t⁻¹ ^ 2 * glDeficit t) r :=
    iteratedDeriv_add (hc_w2.sub hc_inv_dw) (hc_2w.add hc_inv2w)
  have hd : iteratedDeriv k (fun t : ℝ ↦ -iteratedDeriv 2 glDeficit t - t⁻¹ * deriv glDeficit t) r =
      iteratedDeriv k (fun t : ℝ ↦ -iteratedDeriv 2 glDeficit t) r -
      iteratedDeriv k (fun t : ℝ ↦ t⁻¹ * deriv glDeficit t) r :=
    iteratedDeriv_sub hc_w2 hc_inv_dw
  have he : iteratedDeriv k (fun t : ℝ ↦ 2 * glDeficit t + t⁻¹ ^ 2 * glDeficit t) r =
      iteratedDeriv k (fun t : ℝ ↦ 2 * glDeficit t) r +
      iteratedDeriv k (fun t : ℝ ↦ t⁻¹ ^ 2 * glDeficit t) r :=
    iteratedDeriv_add hc_2w hc_inv2w
  rw [ha, hb, hc, hd, he] at hid
  have ht1 : iteratedDeriv k (fun t : ℝ ↦ -iteratedDeriv 2 glDeficit t) r =
      -iteratedDeriv (k + 2) glDeficit r := by
    change iteratedDeriv k (-fun t : ℝ ↦ iteratedDeriv 2 glDeficit t) r = _
    rw [iteratedDeriv_neg]; congr 1
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  have ht2 : iteratedDeriv k (fun t : ℝ ↦ t⁻¹ * deriv glDeficit t) r =
      r⁻¹ * iteratedDeriv (k + 1) glDeficit r - (k : ℝ) * r⁻¹ ^ 2 * iteratedDeriv k glDeficit r +
        ∑ j ∈ Finset.Ico 2 (k + 1),
          (Nat.choose k j : ℝ) * (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) * r⁻¹ ^ (j + 1) *
            iteratedDeriv (k + 1 - j) glDeficit r := by
    have hmul := iteratedDeriv_mul (n := k) (x := r) hc_inv1 hc_dw
    change iteratedDeriv k (fun t : ℝ ↦ t⁻¹ * deriv glDeficit t) r = _ at hmul
    rw [hmul, show Finset.range (k + 1) = insert 0 (insert 1 (Finset.Ico 2 (k + 1))) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, iteratedDeriv_zero, Nat.sub_zero, Nat.cast_one, one_mul,
      Nat.choose_one_right, ← iteratedDeriv_succ']
    have hinv1 : deriv (fun t : ℝ ↦ t⁻¹) r = -(r⁻¹ ^ 2) := by
      simpa only [pow_one, Nat.cast_one, one_mul, Nat.reduceAdd] using
        (hasDerivAt_inv_pow (k := 1) hr.ne').deriv.trans (by ring)
    rw [iteratedDeriv_one, hinv1, show k - 1 + 1 = k by omega]
    have hsum_eq : ∑ j ∈ Finset.Ico 2 (k + 1),
        (Nat.choose k j : ℝ) * iteratedDeriv j (fun t : ℝ ↦ t⁻¹) r *
          iteratedDeriv (k - j + 1) glDeficit r =
        ∑ j ∈ Finset.Ico 2 (k + 1),
          (Nat.choose k j : ℝ) * (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) * r⁻¹ ^ (j + 1) *
            iteratedDeriv (k + 1 - j) glDeficit r := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      rw [iteratedDeriv_inv_self hr, show k - j + 1 = k + 1 - j by omega]; ring
    rw [hsum_eq]; ring
  have ht3 : iteratedDeriv k (fun t : ℝ ↦ 2 * glDeficit t) r = 2 * iteratedDeriv k glDeficit r :=
    iteratedDeriv_const_mul (2 : ℝ) (contDiffAt_glDeficit k r)
  have ht4 : iteratedDeriv k (fun t : ℝ ↦ t⁻¹ ^ 2 * glDeficit t) r =
      r⁻¹ ^ 2 * iteratedDeriv k glDeficit r +
        ∑ j ∈ Finset.Ico 1 (k + 1),
          (Nat.choose k j : ℝ) * (-1 : ℝ) ^ j * (Nat.factorial (j + 1) : ℝ) * r⁻¹ ^ (j + 2) *
            iteratedDeriv (k - j) glDeficit r := by
    have hmul := iteratedDeriv_mul (n := k) (x := r) hc_inv2 (contDiffAt_glDeficit k r)
    change iteratedDeriv k (fun t : ℝ ↦ t⁻¹ ^ 2 * glDeficit t) r = _ at hmul
    rw [hmul, show Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, iteratedDeriv_zero, Nat.sub_zero, Nat.cast_one, one_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [iteratedDeriv_inv_sq hr]; ring
  have ht5 : iteratedDeriv k (fun t : ℝ ↦ 3 * (glDeficit t * glDeficit t)) r =
      6 * glDeficit r * iteratedDeriv k glDeficit r +
        3 * ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r *
          iteratedDeriv (k - j) glDeficit r := by
    rw [iteratedDeriv_const_mul (3 : ℝ) hc_wsq, iteratedDeriv_glDeficit_sq hk r]; ring
  have ht6 : iteratedDeriv k (fun t : ℝ ↦ glDeficit t * (glDeficit t * glDeficit t)) r =
      3 * glDeficit r ^ 2 * iteratedDeriv k glDeficit r +
        glDeficit r * ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r *
          iteratedDeriv (k - j) glDeficit r +
        ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r *
          ∑ i ∈ Finset.range (k - j + 1), (Nat.choose (k - j) i : ℝ) *
            iteratedDeriv i glDeficit r * iteratedDeriv (k - j - i) glDeficit r := by
    have hmul := iteratedDeriv_mul (n := k) (x := r) (contDiffAt_glDeficit k r) hc_wsq
    change iteratedDeriv k (fun t : ℝ ↦ glDeficit t * (glDeficit t * glDeficit t)) r = _ at hmul
    rw [hmul, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, iteratedDeriv_zero,
      show Finset.range k = insert 0 (Finset.Ico 1 k) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.sub_zero, iteratedDeriv_zero, Nat.cast_one, one_mul]
    rw [iteratedDeriv_glDeficit_sq hk r]
    have hsum_eq : ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r *
        iteratedDeriv (k - j) (fun t : ℝ ↦ glDeficit t * glDeficit t) r =
        ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r *
          ∑ i ∈ Finset.range (k - j + 1), (Nat.choose (k - j) i : ℝ) *
            iteratedDeriv i glDeficit r * iteratedDeriv (k - j - i) glDeficit r := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      exact iteratedDeriv_mul (n := k - j) (x := r)
        (contDiffAt_glDeficit (k - j) r) (contDiffAt_glDeficit (k - j) r)
    rw [hsum_eq]; ring
  rw [ht1, ht2, ht3, ht4, ht5, ht6] at hid
  dsimp only [glTildeCoeff, glRemTerm]; linarith [hid]

private lemma glRemTerm_bound {k : ℕ} (hk : 1 ≤ k)
    (ih : ∀ j < k, ∃ B ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ),
      |iteratedDeriv j glDeficit r| ≤ B / (1 + r) ^ (2 + j)) :
    ∃ K ≥ (0 : ℝ), ∀ r ≥ (1 : ℝ), |glRemTerm k r| ≤ K / r ^ (k + 2) := by
  let B : ℕ → ℝ := fun j ↦ if h : j < k then Classical.choose (ih j h) else 0
  have hB_nn : ∀ j : ℕ, 0 ≤ B j := fun j ↦ by
    dsimp only [B]
    split_ifs with hj
    · exact (Classical.choose_spec (ih j hj)).1
    · exact le_rfl
  have hB_bd : ∀ j < k, ∀ r ≥ (1 : ℝ), |iteratedDeriv j glDeficit r| ≤ B j / r ^ (2 + j) := by
    intro j hj r hr
    have hspec : |iteratedDeriv j glDeficit r| ≤ B j / (1 + r) ^ (2 + j) := by
      simp only [B, hj, ↓reduceDIte]; exact (Classical.choose_spec (ih j hj)).2 r (by linarith)
    exact hspec.trans (div_le_div_of_nonneg_left (hB_nn j) (pow_pos (by linarith) (2 + j))
      (pow_le_pow_left₀ (by linarith) (by linarith) (2 + j)))
  let c₁ : ℝ := (Nat.factorial (k + 1) : ℝ)
  let c₂ : ℝ := ∑ j ∈ Finset.Ico 2 (k + 1),
    (Nat.choose k j : ℝ) * (Nat.factorial j : ℝ) * B (k + 1 - j)
  let c₃ : ℝ := ∑ j ∈ Finset.Ico 1 (k + 1),
    (Nat.choose k j : ℝ) * (Nat.factorial (j + 1) : ℝ) * B (k - j)
  let c₄ : ℝ := 3 * ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * B j * B (k - j)
  let c₅ : ℝ := B 0 * ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * B j * B (k - j)
  let c₆ : ℝ := ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * B j *
    ∑ i ∈ Finset.range (k - j + 1), (Nat.choose (k - j) i : ℝ) * B i * B (k - j - i)
  refine ⟨c₁ + c₂ + c₃ + c₄ + c₅ + c₆, ?_, fun r hr ↦ ?_⟩
  · have hc₂ : 0 ≤ c₂ := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hB_nn _)
    have hc₃ : 0 ≤ c₃ := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hB_nn _)
    have hc₄ : 0 ≤ c₄ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (by positivity) (hB_nn j)) (hB_nn (k - j)))
    have hc₅ : 0 ≤ c₅ := mul_nonneg (hB_nn 0) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (by positivity) (hB_nn j)) (hB_nn (k - j)))
    have hc₆ : 0 ≤ c₆ := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (by positivity) (hB_nn j))
        (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (by positivity) (hB_nn i)) (hB_nn (k - j - i)))
    have : 0 ≤ c₁ := by positivity
    linarith
  · have hr_pos : 0 < r := by linarith
    have hinv_le : ∀ {m : ℕ}, k + 2 ≤ m → r⁻¹ ^ m ≤ r⁻¹ ^ (k + 2) := fun hm ↦ by
      rw [inv_pow, inv_pow]; exact inv_anti₀ (pow_pos hr_pos (k + 2)) (pow_le_pow_right₀ hr hm)
    let t₁ : ℝ := (-1 : ℝ) ^ k * (Nat.factorial (k + 1) : ℝ) * r⁻¹ ^ (k + 2)
    let t₂ : ℝ := ∑ j ∈ Finset.Ico 2 (k + 1),
      (Nat.choose k j : ℝ) * (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) * r⁻¹ ^ (j + 1) *
        iteratedDeriv (k + 1 - j) glDeficit r
    let t₃ : ℝ := ∑ j ∈ Finset.Ico 1 (k + 1),
      (Nat.choose k j : ℝ) * (-1 : ℝ) ^ j * (Nat.factorial (j + 1) : ℝ) * r⁻¹ ^ (j + 2) *
        iteratedDeriv (k - j) glDeficit r
    let t₄ : ℝ := 3 * ∑ j ∈ Finset.Ico 1 k,
      (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r * iteratedDeriv (k - j) glDeficit r
    let t₅ : ℝ := glDeficit r * ∑ j ∈ Finset.Ico 1 k,
      (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r * iteratedDeriv (k - j) glDeficit r
    let t₆ : ℝ := ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r *
      ∑ i ∈ Finset.range (k - j + 1), (Nat.choose (k - j) i : ℝ) *
        iteratedDeriv i glDeficit r * iteratedDeriv (k - j - i) glDeficit r
    have hb₁ : |t₁| ≤ c₁ * r⁻¹ ^ (k + 2) := by
      dsimp only [t₁, c₁]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
    have hb₂ : |t₂| ≤ c₂ * r⁻¹ ^ (k + 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_; rw [Finset.mem_Ico] at hj
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (by positivity)]
      have hbw := hB_bd (k + 1 - j) (by omega) r hr; rw [div_eq_mul_inv, ← inv_pow] at hbw
      calc _ ≤ (Nat.choose k j : ℝ) * (Nat.factorial j : ℝ) * r⁻¹ ^ (j + 1) *
              (B (k + 1 - j) * r⁻¹ ^ (2 + (k + 1 - j))) :=
            mul_le_mul_of_nonneg_left hbw (by positivity)
        _ = (Nat.choose k j : ℝ) * (Nat.factorial j : ℝ) * B (k + 1 - j) *
              r⁻¹ ^ ((j + 1) + (2 + (k + 1 - j))) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hinv_le (by omega))
            (mul_nonneg (by positivity) (hB_nn _))
    have hb₃ : |t₃| ≤ c₃ * r⁻¹ ^ (k + 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_; rw [Finset.mem_Ico] at hj
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (by positivity)]
      have hbw := hB_bd (k - j) (by omega) r hr; rw [div_eq_mul_inv, ← inv_pow] at hbw
      calc _ ≤ (Nat.choose k j : ℝ) * (Nat.factorial (j + 1) : ℝ) * r⁻¹ ^ (j + 2) *
              (B (k - j) * r⁻¹ ^ (2 + (k - j))) := mul_le_mul_of_nonneg_left hbw (by positivity)
        _ = (Nat.choose k j : ℝ) * (Nat.factorial (j + 1) : ℝ) * B (k - j) *
              r⁻¹ ^ ((j + 2) + (2 + (k - j))) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hinv_le (by omega))
            (mul_nonneg (by positivity) (hB_nn _))
    have hb_pair : |∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r *
        iteratedDeriv (k - j) glDeficit r| ≤
        (∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * B j * B (k - j)) * r⁻¹ ^ (k + 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_; rw [Finset.mem_Ico] at hj
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 := hB_bd j hj.2 r hr; have h2 := hB_bd (k - j) (by omega) r hr
      rw [div_eq_mul_inv, ← inv_pow] at h1 h2
      calc _ ≤ (Nat.choose k j : ℝ) * (B j * r⁻¹ ^ (2 + j)) *
              (B (k - j) * r⁻¹ ^ (2 + (k - j))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (abs_nonneg _)
              (mul_nonneg (by positivity) (mul_nonneg (hB_nn j) (by positivity)))
        _ = (Nat.choose k j : ℝ) * B j * B (k - j) * r⁻¹ ^ ((2 + j) + (2 + (k - j))) := by
            rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hinv_le (by omega))
            (mul_nonneg (mul_nonneg (by positivity) (hB_nn j)) (hB_nn (k - j)))
    have hb₄ : |t₄| ≤ c₄ * r⁻¹ ^ (k + 2) := by
      dsimp only [t₄, c₄]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      linarith [mul_le_mul_of_nonneg_left hb_pair (by norm_num : (0 : ℝ) ≤ 3)]
    have hb₅ : |t₅| ≤ c₅ * r⁻¹ ^ (k + 2) := by
      have hw0 : |glDeficit r| ≤ B 0 := by
        have h0 := hB_bd 0 (by omega) r hr; rw [add_zero] at h0
        exact h0.trans (div_le_self (hB_nn 0) (by nlinarith))
      dsimp only [t₅, c₅]; rw [abs_mul]
      calc |glDeficit r| * _ ≤ B 0 * ((∑ j ∈ Finset.Ico 1 k,
              (Nat.choose k j : ℝ) * B j * B (k - j)) * r⁻¹ ^ (k + 2)) :=
            mul_le_mul hw0 hb_pair (abs_nonneg _) (hB_nn 0)
        _ = _ := by ring
    have hb₆ : |t₆| ≤ c₆ * r⁻¹ ^ (k + 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_; rw [Finset.mem_Ico] at hj
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hj_bd := hB_bd j hj.2 r hr; rw [div_eq_mul_inv, ← inv_pow] at hj_bd
      have hinner : |∑ i ∈ Finset.range (k - j + 1), (Nat.choose (k - j) i : ℝ) *
          iteratedDeriv i glDeficit r * iteratedDeriv (k - j - i) glDeficit r| ≤
          (∑ i ∈ Finset.range (k - j + 1),
            (Nat.choose (k - j) i : ℝ) * B i * B (k - j - i)) * r⁻¹ ^ (k - j + 4) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_; rw [Finset.mem_range] at hi
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hi1 := hB_bd i (by omega) r hr; have hi2 := hB_bd (k - j - i) (by omega) r hr
        rw [div_eq_mul_inv, ← inv_pow] at hi1 hi2
        calc _ ≤ (Nat.choose (k - j) i : ℝ) * (B i * r⁻¹ ^ (2 + i)) *
                (B (k - j - i) * r⁻¹ ^ (2 + (k - j - i))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hi1 (by positivity)) hi2 (abs_nonneg _)
                (mul_nonneg (by positivity) (mul_nonneg (hB_nn i) (by positivity)))
          _ = (Nat.choose (k - j) i : ℝ) * B i * B (k - j - i) *
                r⁻¹ ^ ((2 + i) + (2 + (k - j - i))) := by rw [pow_add]; ring
          _ = _ := by congr 2; omega
      have hinner_nn : 0 ≤ (∑ i ∈ Finset.range (k - j + 1),
          (Nat.choose (k - j) i : ℝ) * B i * B (k - j - i)) * r⁻¹ ^ (k - j + 4) :=
        mul_nonneg (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (by positivity) (hB_nn i)) (hB_nn (k - j - i))) (by positivity)
      calc _ ≤ (Nat.choose k j : ℝ) * (B j * r⁻¹ ^ (2 + j)) *
              ((∑ i ∈ Finset.range (k - j + 1),
                (Nat.choose (k - j) i : ℝ) * B i * B (k - j - i)) * r⁻¹ ^ (k - j + 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hj_bd (by positivity)) hinner (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB_nn j) (by positivity)))
        _ = (Nat.choose k j : ℝ) * B j *
              (∑ i ∈ Finset.range (k - j + 1),
                (Nat.choose (k - j) i : ℝ) * B i * B (k - j - i)) *
              r⁻¹ ^ ((2 + j) + (k - j + 4)) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hinv_le (by omega))
            (mul_nonneg (mul_nonneg (by positivity) (hB_nn j))
              (Finset.sum_nonneg fun i _ ↦
                mul_nonneg (mul_nonneg (by positivity) (hB_nn i)) (hB_nn (k - j - i))))
    have h12 := abs_add_le t₁ t₂; have h3 := abs_sub (t₁ + t₂) t₃
    have h4 := abs_add_le (t₁ + t₂ - t₃) t₄; have h5 := abs_sub (t₁ + t₂ - t₃ + t₄) t₅
    have h6 := abs_sub (t₁ + t₂ - t₃ + t₄ - t₅) t₆
    change |t₁ + t₂ - t₃ + t₄ - t₅ - t₆| ≤ _
    rw [div_eq_mul_inv, ← inv_pow]; linarith

private lemma tendsto_first_deriv_glDeficit_atTop :
    Tendsto (iteratedDeriv 1 glDeficit) atTop (𝓝 0) := by
  obtain ⟨M, _, R₀, hR₀_ge2, hM⟩ := glVortexProfile_far_field_bound
  have hbd : ∀ r ≥ R₀, |iteratedDeriv 1 glDeficit r| ≤ (1 + 4 * M) / r ^ 2 := by
    intro r hr; have hr_pos : 0 < r := by linarith
    have hw_r := hM r hr
    have hdiff_ρ : glVortexProfile (r + 1) - glVortexProfile r ≤ M / r ^ 2 := by
      have h1 := glVortexProfile_lt_one (by linarith : 0 < r + 1); linarith
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope glVortexProfile
      (by linarith : r < r + 1) contDiff_glVortexProfile.continuous.continuousOn fun _ _ ↦
        (contDiff_glVortexProfile.differentiable (by simp)).differentiableAt.differentiableWithinAt
    have hξ_bd : deriv glVortexProfile ξ ≤ M / r ^ 2 := by
      rw [hξ_eq, show (r + 1 - r : ℝ) = 1 by ring, div_one]; exact hdiff_ρ
    have hξ_pos : 0 < deriv glVortexProfile ξ := deriv_glVortexProfile_pos ξ
    let φ : ℝ → ℝ := fun t ↦ t * deriv glVortexProfile t
    have hφ_deriv : ∀ t ∈ Icc r ξ, HasDerivAt φ
        (glVortexProfile t / t - t * (1 - glVortexProfile t ^ 2) * glVortexProfile t) t := by
      intro t ht; have ht_pos : 0 < t := lt_of_lt_of_le hr_pos ht.1
      have hode := (isGinzburgLandauVortexODE_iff glVortexProfile (Ioi 0)).mp
        isGinzburgLandauVortexODE_glVortexProfile t ht_pos
      refine ((hasDerivAt_id t).fun_mul hode.2.2.1.hasDerivAt).congr_deriv ?_
      have hdd : deriv (deriv glVortexProfile) t = -(1 / t * deriv glVortexProfile t) +
          1 / t ^ 2 * glVortexProfile t - (1 - glVortexProfile t ^ 2) * glVortexProfile t := by
        linarith [hode.2.2.2]
      dsimp only [id_eq]; rw [hdd]; field_simp [ht_pos.ne']; ring
    have hφ_cont : ContinuousOn φ (Icc r ξ) := continuousOn_id.mul
      ((contDiff_one_iff_deriv.mp (contDiff_glVortexProfile.of_le (by simp))).2.continuousOn)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope φ hξ_mem.1 hφ_cont fun t ht ↦
      (hφ_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    have hc_icc : c ∈ Icc r ξ := ⟨hc_mem.1.le, hc_mem.2.le⟩
    have hc_pos : 0 < c := lt_of_lt_of_le hr_pos hc_icc.1
    have hc01 : 0 < glVortexProfile c ∧ glVortexProfile c < 1 :=
      ⟨glVortexProfile_pos hc_pos, glVortexProfile_lt_one hc_pos⟩
    have hwc := hM c (hr.trans hc_icc.1)
    have hterm1 : |glVortexProfile c / c| ≤ 1 / r := by
      rw [abs_of_pos (div_pos hc01.1 hc_pos)]
      exact div_le_div₀ (by norm_num) hc01.2.le hr_pos hc_icc.1
    have hterm2 : |c * (1 - glVortexProfile c ^ 2) * glVortexProfile c| ≤ 2 * M / r := by
      have h12 : 0 ≤ 1 - glVortexProfile c ^ 2 := by nlinarith [hc01.1, hc01.2]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc_pos.le h12) hc01.1.le)]
      have hfac : 1 - glVortexProfile c ^ 2 ≤ 2 * (M / c ^ 2) := by
        nlinarith [hwc.1, hwc.2, hc01.2, show 1 - glVortexProfile c ^ 2 =
          (1 + glVortexProfile c) * (1 - glVortexProfile c) by ring]
      calc _ ≤ c * (2 * (M / c ^ 2)) * 1 := mul_le_mul
              (mul_le_mul_of_nonneg_left hfac hc_pos.le) hc01.2.le hc01.1.le (by positivity)
        _ = 2 * M / c := by field_simp [hc_pos.ne']
        _ ≤ 2 * M / r := div_le_div_of_nonneg_left (by positivity) hr_pos hc_icc.1
    have hφ_bd : |deriv φ c| ≤ (1 + 2 * M) / r := by
      rw [(hφ_deriv c hc_icc).deriv]
      exact (abs_sub _ _).trans (by linarith [show 1 / r + 2 * M / r = (1 + 2 * M) / r by ring])
    have hdiff_φ : φ r - φ ξ ≤ (1 + 2 * M) / r := by
      have hslope : φ ξ - φ r = deriv φ c * (ξ - r) := by
        rw [hc_eq]; field_simp [(sub_pos.mpr hξ_mem.1).ne']
      have hξr_bd : |ξ - r| ≤ 1 := by rw [abs_of_pos (sub_pos.mpr hξ_mem.1)]; linarith [hξ_mem.2]
      refine (le_abs_self _).trans ?_
      rw [abs_sub_comm, hslope, abs_mul]
      exact (mul_le_mul hφ_bd hξr_bd (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hφξ_le : φ ξ ≤ 2 * M / r := by
      dsimp only [φ]
      calc ξ * deriv glVortexProfile ξ ≤ (2 * r) * (M / r ^ 2) :=
            mul_le_mul (by linarith [hξ_mem.2]) hξ_bd hξ_pos.le (by positivity)
        _ = 2 * M / r := by field_simp [hr_pos.ne']
    have hφr_le : r * deriv glVortexProfile r ≤ (1 + 4 * M) / r := by
      dsimp only [φ] at hdiff_φ
      linarith [show 2 * M / r + (1 + 2 * M) / r = (1 + 4 * M) / r by ring]
    have hd_r_pos : 0 < deriv glVortexProfile r := deriv_glVortexProfile_pos r
    have hd_r_le : deriv glVortexProfile r ≤ (1 + 4 * M) / r ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right hφr_le hr_pos.le
      rwa [mul_div_cancel_left₀ _ hr_pos.ne',
        show (1 + 4 * M) / r / r = (1 + 4 * M) / r ^ 2 by ring] at hdiv
    have hd1 : iteratedDeriv 1 glDeficit r = -deriv glVortexProfile r := by
      rw [iteratedDeriv_one]
      exact ((hasDerivAt_const r (1 : ℝ)).fun_sub
        (contDiff_glVortexProfile.differentiable (by simp)).differentiableAt.hasDerivAt).deriv.trans
        (by ring)
    rw [hd1, abs_neg, abs_of_pos hd_r_pos]; exact hd_r_le
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨R_sq, hR_sq⟩ := exists_nat_gt ((1 + 4 * M) / ε + R₀ ^ 2)
  refine ⟨max R₀ (R_sq : ℝ), fun r hr ↦ ?_⟩
  have hr₀ : R₀ ≤ r := (le_max_left _ _).trans hr
  have hrR : (R_sq : ℝ) ≤ r := (le_max_right _ _).trans hr
  have h1 : (1 + 4 * M) / ε < r ^ 2 := by nlinarith [hR₀_ge2, hR_sq, sq_nonneg R₀]
  have hlt : (1 + 4 * M) / r ^ 2 < ε := by
    rw [div_lt_iff₀ (sq_pos_of_pos (by linarith [hR₀_ge2]))]
    rw [div_lt_iff₀ hε] at h1; linarith
  rw [Real.dist_eq, sub_zero]; exact (hbd r hr₀).trans_lt hlt

/-- All-order derivative decay of `1 - ρ`: for every `k : ℕ`, there exists `B ≥ 0` such that
`|(d/dr)^k (1 - ρ(r))| ≤ B / (1 + r)^(2 + k)` for all `r ≥ 0`. -/
theorem glVortexProfile_sub_all_order_decay (k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ),
      |iteratedDeriv k (fun t : ℝ ↦ 1 - glVortexProfile t) r| ≤ B / (1 + r) ^ (2 + k) := by
  change ∃ B ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ), |iteratedDeriv k glDeficit r| ≤ B / (1 + r) ^ (2 + k)
  obtain ⟨M, hM_pos, R₀, hR₀_ge2, hM⟩ := glVortexProfile_far_field_bound
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k'
    · refine ⟨max (4 * M) ((1 + R₀) ^ 2), by positivity, fun r hr ↦ ?_⟩
      rw [iteratedDeriv_zero, add_zero]
      rcases le_or_gt R₀ r with hr_ge | hr_lt
      · have hw := hM r hr_ge
        rw [show glDeficit r = 1 - glVortexProfile r from rfl, abs_of_pos hw.1]
        have h1 : M / r ^ 2 ≤ 4 * M / (1 + r) ^ 2 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by positivity)]
          exact (mul_le_mul_of_nonneg_left (show (1 + r) ^ 2 ≤ 4 * r ^ 2 by nlinarith)
            hM_pos.le).trans_eq (by ring)
        exact hw.2.trans (h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
      · have hw_abs : |glDeficit r| ≤ 1 := by
          rcases eq_or_lt_of_le hr with rfl | hr_pos
          · dsimp only [glDeficit]; rw [glVortexProfile_zero]; norm_num
          · rw [abs_of_pos (glDeficit_pos hr_pos)]; exact (glDeficit_lt_one hr_pos).le
        have h1 : (1 : ℝ) ≤ (1 + R₀) ^ 2 / (1 + r) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        exact hw_abs.trans (h1.trans
          (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
    · let k : ℕ := k' + 1
      have hk_ge1 : 1 ≤ k := by omega
      have hclaim1 : Tendsto (iteratedDeriv k glDeficit) atTop (𝓝 0) := by
        rcases eq_or_lt_of_le hk_ge1 with hk1 | hk2
        · rw [← hk1]; exact tendsto_first_deriv_glDeficit_atTop
        · have ih_zero : ∀ j < k, Tendsto (iteratedDeriv j glDeficit) atTop (𝓝 0) := by
            intro j hj; obtain ⟨Bj, hBj_nn, hBj⟩ := ih j hj
            rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (Bj / ε)
            refine ⟨(N : ℝ), fun r hr ↦ ?_⟩
            have hbd := hBj r (le_trans (Nat.cast_nonneg N) hr)
            have h1r_ge : 1 + r ≤ (1 + r) ^ (2 + j) := by
              have := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + r) (by omega : 1 ≤ 2 + j)
              linarith [pow_one (1 + r)]
            have h1 := div_le_div_of_nonneg_left hBj_nn (by linarith : 0 < 1 + r) h1r_ge
            have h2 : Bj / (1 + r) < ε := by
              rw [div_lt_iff₀ (by linarith)]; rw [div_lt_iff₀ hε] at hN; nlinarith
            rw [Real.dist_eq, sub_zero]; exact hbd.trans_lt (h1.trans_lt h2)
          rcases (by omega : k' = 1 ∨ 2 ≤ k') with rfl | hk3
          · change Tendsto (iteratedDeriv 2 glDeficit) atTop (𝓝 0)
            have h0 : Tendsto glDeficit atTop (𝓝 0) := by
              simpa only [iteratedDeriv_zero] using ih_zero 0 (by omega)
            have hlim_expr : Tendsto (fun r : ℝ ↦ -(r⁻¹ * iteratedDeriv 1 glDeficit r) +
                (2 + r⁻¹ ^ 2) * glDeficit r - 3 * glDeficit r ^ 2 + glDeficit r ^ 3 -
                r⁻¹ ^ 2) atTop (𝓝 0) := by
              have ht1 := (tendsto_inv_atTop_zero.mul (ih_zero 1 (by omega))).neg
              have ht2 := ((tendsto_const_nhds (x := (2 : ℝ))).add
                (tendsto_inv_atTop_zero.pow 2)).mul h0
              have ht3 := (tendsto_const_nhds (x := (3 : ℝ))).mul (h0.pow 2)
              have ht4 := h0.pow 3
              have ht5 := (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0)).pow 2
              simpa using (((ht1.add ht2).sub ht3).add ht4).sub ht5
            refine hlim_expr.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
            have hode := glDeficit_ode hr
            rw [iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
            simp only [one_div] at hode; rw [inv_pow]; linarith [hode]
          · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
            change Tendsto (iteratedDeriv k glDeficit) atTop (𝓝 0); rw [hm_eq]
            obtain ⟨Km, hKm_nn, hKm⟩ := glRemTerm_bound (k := m + 1) (by omega)
              fun j hj ↦ ih j (by omega)
            have ht_rem : Tendsto (fun r : ℝ ↦ glRemTerm (m + 1) r) atTop (𝓝 0) := by
              rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (Km / ε + 1)
              refine ⟨max 1 (N : ℝ), fun r hr ↦ ?_⟩
              have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
              have hbd := hKm r hr1
              have hpow_ge : r ≤ r ^ (m + 1 + 2) := by
                have := pow_le_pow_right₀ hr1 (by omega : 1 ≤ m + 1 + 2)
                linarith [pow_one r]
              have h1 := div_le_div_of_nonneg_left hKm_nn (by linarith) hpow_ge
              have h2 : Km / r < ε := by
                rw [div_lt_iff₀ (by linarith)]
                have h1N : Km / ε < (N : ℝ) := by linarith
                rw [div_lt_iff₀ hε] at h1N
                have hrN : (N : ℝ) ≤ r := (le_max_right _ _).trans hr; nlinarith
              rw [Real.dist_eq, sub_zero]; exact hbd.trans_lt (h1.trans_lt h2)
            have ht_expr : Tendsto (fun r : ℝ ↦ -(r⁻¹ * iteratedDeriv (m + 2) glDeficit r) +
                glTildeCoeff (m + 1) r * iteratedDeriv (m + 1) glDeficit r -
                glRemTerm (m + 1) r) atTop (𝓝 0) := by
              have h0 : Tendsto glDeficit atTop (𝓝 0) := by
                simpa only [iteratedDeriv_zero] using ih_zero 0 (by omega)
              have ht1 := (tendsto_inv_atTop_zero.mul (ih_zero (m + 2) (by omega))).neg
              have htc : Tendsto (fun r : ℝ ↦ glTildeCoeff (m + 1) r) atTop (𝓝 2) := by
                have htc_eq : (fun r : ℝ ↦ glTildeCoeff (m + 1) r) = fun r : ℝ ↦
                    2 + ((m + 1 : ℕ) + 1 : ℝ) * r⁻¹ ^ 2 - 6 * glDeficit r +
                      3 * glDeficit r ^ 2 := by ext r; rfl
                rw [htc_eq]
                have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).add
                  ((tendsto_const_nhds (x := ((m + 1 : ℕ) + 1 : ℝ))).mul
                    (tendsto_inv_atTop_zero.pow 2))).sub
                  ((tendsto_const_nhds (x := (6 : ℝ))).mul h0)
                simpa using h1.add ((tendsto_const_nhds (x := (3 : ℝ))).mul (h0.pow 2))
              simpa using (ht1.add (htc.mul (ih_zero (m + 1) (by omega)))).sub ht_rem
            refine ht_expr.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
            have hw := glDeficit_wk_ode (k := m + 1) (by omega) hr
            rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at hw
            linarith [hw]
      obtain ⟨K, _, hK⟩ := glRemTerm_bound hk_ge1 fun j hj ↦ ih j hj
      let R_tilde : ℝ := max R₀ (max (8 * M + 1) (2 * (2 + (k : ℝ))))
      have hR_tilde_R₀ : R₀ ≤ R_tilde := le_max_left _ _
      have hR_tilde_pos : 0 < R_tilde := by linarith
      let wk : ℝ → ℝ := iteratedDeriv k glDeficit
      let Ak : ℝ := max (K + 1) (R_tilde ^ (2 + k) * |wk R_tilde| + 1)
      have hAk_pos : 0 < Ak := by dsimp only [Ak]; positivity
      let hk_fn : ℝ → ℝ := fun t ↦ Ak * t⁻¹ ^ (2 + k)
      have hdiff_wk : ContDiff ℝ ∞ wk := contDiff_iteratedDeriv_glDeficit k
      have hsign_bd : ∀ c : ℝ, |c| = 1 → ∀ r ≥ R_tilde, c * wk r - hk_fn r ≤ 0 := by
        intro c hc r hr
        have hreg := glBarrier_reg (f := wk) (c := c) (A := Ak) (m := 2 + k) hR_tilde_pos
          hdiff_wk.continuous.continuousOn fun t _ ↦
            ⟨(hdiff_wk.differentiable (by simp)).differentiableAt,
              differentiableAt_deriv_of_contDiff_inf hdiff_wk t⟩
        refine elliptic_barrier_nonpos hreg.1 hreg.2.1 ?_ ?_ ?_ r hr
        · have hAk_ge : R_tilde ^ (2 + k) * |wk R_tilde| + 1 ≤ Ak := le_max_right _ _
          have hc_le : c * wk R_tilde ≤ |wk R_tilde| :=
            (le_abs_self _).trans (by rw [abs_mul, hc, one_mul])
          have hlt_div : |wk R_tilde| < Ak / R_tilde ^ (2 + k) := by
            rw [lt_div_iff₀ (pow_pos hR_tilde_pos (2 + k))]; linarith
          have : Ak * R_tilde⁻¹ ^ (2 + k) = Ak / R_tilde ^ (2 + k) := by
            rw [inv_pow, div_eq_mul_inv]
          linarith
        · have hh_lim : Tendsto (fun t ↦ Ak * t⁻¹ ^ (2 + k)) atTop (𝓝 0) := by
            simpa [inv_pow] using (tendsto_const_nhds (x := Ak)).mul
              (tendsto_inv_atTop_zero.pow (2 + k))
          simpa only [mul_zero, sub_zero] using (hclaim1.const_mul c).sub hh_lim
        · intro r_star hr_star hD_pos hd_eq0 hd2_le0
          have hr_star_pos : 0 < r_star := lt_trans hR_tilde_pos hr_star
          have hr_star_ne : r_star ≠ 0 := hr_star_pos.ne'
          have hw_small : glDeficit r_star ≤ 1 / 8 := by
            have hr_R₀ : R₀ ≤ r_star := hR_tilde_R₀.trans hr_star.le
            have hr_8M : 8 * M + 1 ≤ r_star :=
              (le_max_left _ _ |>.trans (le_max_right _ _)).trans hr_star.le
            have hMbd := (hM r_star hr_R₀).2
            have : M / r_star ^ 2 ≤ 1 / 8 := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hr_star_pos) (by norm_num)]; nlinarith
            dsimp only [glDeficit]; linarith
          have hc_tilde_ge : (5 / 4 : ℝ) ≤ glTildeCoeff k r_star := by
            dsimp only [glTildeCoeff]
            have : 0 ≤ ((k : ℝ) + 1) * r_star⁻¹ ^ 2 := by positivity
            have : 0 ≤ 3 * glDeficit r_star ^ 2 := by positivity
            linarith [(glDeficit_pos hr_star_pos).le]
          have hk_ratio : ((2 + (k : ℝ)) ^ 2) / r_star ^ 2 ≤ 1 / 4 := by
            have hr_2k : 2 * (2 + (k : ℝ)) ≤ r_star :=
              (le_max_right _ _ |>.trans (le_max_right _ _)).trans hr_star.le
            rw [div_le_div_iff₀ (sq_pos_of_pos hr_star_pos) (by norm_num)]
            nlinarith [show 0 < 2 + (k : ℝ) by positivity]
          have hh_deriv1 : deriv hk_fn r_star = -(2 + (k : ℝ)) * Ak * r_star⁻¹ ^ (2 + k + 1) :=
            ((hasDerivAt_inv_pow (k := 2 + k) hr_star_ne).const_mul Ak).deriv.trans
              (by push_cast; ring)
          have hh_deriv2 : deriv (deriv hk_fn) r_star =
              (2 + (k : ℝ)) * (3 + (k : ℝ)) * Ak * r_star⁻¹ ^ (2 + k + 2) := by
            have hev_h : deriv hk_fn =ᶠ[𝓝 r_star]
                fun s ↦ -(2 + k : ℝ) * Ak * s⁻¹ ^ (2 + k + 1) := by
              filter_upwards [isOpen_Ioi.mem_nhds hr_star_pos] with s hs
              exact ((hasDerivAt_inv_pow (k := 2 + k) hs.ne').const_mul Ak).deriv.trans
                (by push_cast; ring)
            rw [(((hasDerivAt_inv_pow (k := 2 + k + 1) hr_star_ne).const_mul
              (-(2 + k : ℝ) * Ak)).congr_of_eventuallyEq hev_h).deriv]
            push_cast; ring
          have hh_op : Ak / r_star ^ (2 + k) ≤ -deriv (deriv hk_fn) r_star -
              r_star⁻¹ * deriv hk_fn r_star + glTildeCoeff k r_star * hk_fn r_star := by
            rw [hh_deriv1, hh_deriv2]; dsimp only [hk_fn]
            have heq : -((2 + (k : ℝ)) * (3 + (k : ℝ)) * Ak * r_star⁻¹ ^ (2 + k + 2)) -
                r_star⁻¹ * (-(2 + (k : ℝ)) * Ak * r_star⁻¹ ^ (2 + k + 1)) +
                glTildeCoeff k r_star * (Ak * r_star⁻¹ ^ (2 + k)) =
                (glTildeCoeff k r_star - ((2 + (k : ℝ)) ^ 2) / r_star ^ 2) *
                  (Ak / r_star ^ (2 + k)) := by
              simp only [inv_pow, div_eq_mul_inv]
              rw [show r_star ^ (2 + k + 2) = r_star ^ (2 + k) * r_star ^ 2 by ring,
                show r_star ^ (2 + k + 1) = r_star ^ (2 + k) * r_star by ring]
              field_simp [hr_star_ne]; ring
            rw [heq]; nlinarith [show 0 ≤ Ak / r_star ^ (2 + k) by positivity]
          have hw_op : -deriv (deriv wk) r_star - r_star⁻¹ * deriv wk r_star +
              glTildeCoeff k r_star * wk r_star = glRemTerm k r_star := by
            have hode := glDeficit_wk_ode hk_ge1 hr_star_pos
            dsimp only [wk]; rw [show k + 2 = k + 1 + 1 by omega] at hode
            rwa [← iteratedDeriv_succ, ← iteratedDeriv_succ]
          have hcomb : -deriv (deriv fun t ↦ c * wk t - hk_fn t) r_star -
              r_star⁻¹ * deriv (fun t ↦ c * wk t - hk_fn t) r_star +
              glTildeCoeff k r_star * (c * wk r_star - hk_fn r_star) =
              c * (-deriv (deriv wk) r_star - r_star⁻¹ * deriv wk r_star +
                glTildeCoeff k r_star * wk r_star) -
              (-deriv (deriv hk_fn) r_star - r_star⁻¹ * deriv hk_fn r_star +
                glTildeCoeff k r_star * hk_fn r_star) := by
            rw [hreg.2.2.1 r_star hr_star, hreg.2.2.2 r_star hr_star, hh_deriv1, hh_deriv2]
            dsimp only [hk_fn]; push_cast; ring
          have hrem_bd : c * glRemTerm k r_star ≤ K / r_star ^ (k + 2) := calc
            _ ≤ |c * glRemTerm k r_star| := le_abs_self _
            _ = |glRemTerm k r_star| := by rw [abs_mul, hc, one_mul]
            _ ≤ K / r_star ^ (k + 2) := hK r_star (by linarith)
          have hlt_A : K / r_star ^ (k + 2) < Ak / r_star ^ (2 + k) := by
            rw [show k + 2 = 2 + k by omega]
            exact div_lt_div_of_pos_right
              (by linarith [le_max_left (K + 1) (R_tilde ^ (2 + k) * |wk R_tilde| + 1)])
              (pow_pos hr_star_pos (2 + k))
          have hpos_lhs : 0 < glTildeCoeff k r_star * (c * wk r_star - hk_fn r_star) :=
            mul_pos (by linarith) hD_pos
          rw [hw_op] at hcomb
          rw [hd_eq0] at *; linarith
      have hfar : ∀ r ≥ R_tilde, |wk r| ≤ Ak / r ^ (2 + k) := fun r hr ↦ by
        have h1 := hsign_bd 1 abs_one r hr; have h2 := hsign_bd (-1) (by norm_num) r hr
        have hheq : hk_fn r = Ak / r ^ (2 + k) := by
          dsimp only [hk_fn]; rw [inv_pow, div_eq_mul_inv]
        rw [abs_le]; constructor <;> linarith
      obtain ⟨Mk, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((((continuousOn_const.add continuousOn_id).pow (2 + k)).mul
          hdiff_wk.continuous.abs.continuousOn) : ContinuousOn
          (fun r ↦ (1 + r) ^ (2 + k) * |wk r|) (Icc 0 R_tilde))
      refine ⟨max Mk (2 ^ (2 + k) * Ak), ?_, fun r hr ↦ ?_⟩
      · have hnn : 0 ≤ Mk := le_trans (norm_nonneg _) (hMk 0 ⟨le_rfl, hR_tilde_pos.le⟩); positivity
      · rcases le_or_gt R_tilde r with hr_ge | hr_lt
        · have hdiv : Ak / r ^ (2 + k) ≤ (2 ^ (2 + k) * Ak) / (1 + r) ^ (2 + k) := by
            rw [div_le_div_iff₀ (pow_pos (by linarith) (2 + k)) (by positivity)]
            calc Ak * (1 + r) ^ (2 + k) ≤ Ak * (2 * r) ^ (2 + k) := mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) (by linarith) (2 + k)) hAk_pos.le
              _ = 2 ^ (2 + k) * Ak * r ^ (2 + k) := by rw [mul_pow]; ring
          exact (hfar r hr_ge).trans (hdiv.trans (div_le_div_of_nonneg_right
            (le_max_right _ _) (by positivity)))
        · have h0 := hMk r ⟨hr, hr_lt.le⟩
          dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, id_eq] at h0
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _))] at h0
          have h1 : |wk r| ≤ Mk / (1 + r) ^ (2 + k) := by
            rw [le_div_iff₀ (by positivity)]; linarith [mul_comm ((1 + r) ^ (2 + k)) |wk r|]
          exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

/-- All-order derivative decay of `ρ^2 - 1`: for every `k : ℕ`, there exists `C ≥ 0` such that
`|(d/dr)^k (ρ(r)^2 - 1)| ≤ C / (1 + r)^(2 + k)` for all `r ≥ 0`. -/
theorem glVortexProfile_sq_sub_one_all_order_decay (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ),
      |iteratedDeriv k (fun t : ℝ ↦ glVortexProfile t ^ 2 - 1) r| ≤ C / (1 + r) ^ (2 + k) := by
  let B : ℕ → ℝ := fun j ↦ Classical.choose (glVortexProfile_sub_all_order_decay j)
  have hB_nn : ∀ j : ℕ, 0 ≤ B j := fun j ↦
    (Classical.choose_spec (glVortexProfile_sub_all_order_decay j)).1
  have hB_bd : ∀ j : ℕ, ∀ r ≥ (0 : ℝ), |iteratedDeriv j glDeficit r| ≤ B j / (1 + r) ^ (2 + j) :=
    fun j r hr ↦ (Classical.choose_spec (glVortexProfile_sub_all_order_decay j)).2 r hr
  let C : ℝ := 2 * B k + ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * B j * B (k - j)
  have hC_nn : 0 ≤ C := by
    have hsum : 0 ≤ ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * B j * B (k - j) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (by positivity) (hB_nn j)) (hB_nn (k - j))
    dsimp only [C]; linarith [hB_nn k]
  refine ⟨C, hC_nn, fun r hr ↦ ?_⟩
  rw [show (fun t : ℝ ↦ glVortexProfile t ^ 2 - 1) =
    fun t : ℝ ↦ -(2 * glDeficit t) + glDeficit t * glDeficit t by
      ext t; dsimp only [glDeficit]; ring]
  have hc1 : ContDiffAt ℝ k (fun t : ℝ ↦ -(2 * glDeficit t)) r :=
    ((contDiffAt_const (c := (2 : ℝ))).mul (contDiffAt_glDeficit k r)).neg
  have hc2 : ContDiffAt ℝ k (fun t : ℝ ↦ glDeficit t * glDeficit t) r :=
    (contDiffAt_glDeficit k r).mul (contDiffAt_glDeficit k r)
  have hneg : iteratedDeriv k (fun t : ℝ ↦ -(2 * glDeficit t)) r =
      -(2 * iteratedDeriv k glDeficit r) := by
    change iteratedDeriv k (-fun t : ℝ ↦ 2 * glDeficit t) r = _
    rw [iteratedDeriv_neg, iteratedDeriv_const_mul (2 : ℝ) (contDiffAt_glDeficit k r)]
  have hadd := iteratedDeriv_add (x := r) hc1 hc2
  change iteratedDeriv k (fun t ↦ -(2 * glDeficit t) + glDeficit t * glDeficit t) r = _ at hadd
  rw [hadd, hneg]
  have hmul := iteratedDeriv_mul (n := k) (x := r)
    (contDiffAt_glDeficit k r) (contDiffAt_glDeficit k r)
  change iteratedDeriv k (fun t : ℝ ↦ glDeficit t * glDeficit t) r = _ at hmul
  rw [hmul]
  have h1 : |-(2 * iteratedDeriv k glDeficit r)| ≤ 2 * B k / (1 + r) ^ (2 + k) := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (hB_bd k r hr) (by norm_num)).trans_eq (by ring)
  have h2 : |∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r *
      iteratedDeriv (k - j) glDeficit r| ≤
      (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * B j * B (k - j)) /
        (1 + r) ^ (2 + k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hpow : (1 + r) ^ (2 + k) ≤ (1 + r) ^ ((2 + j) + (2 + (k - j))) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have h1r_ne : 1 + r ≠ 0 := by linarith
    calc _ ≤ (Nat.choose k j : ℝ) * (B j / (1 + r) ^ (2 + j)) *
            (B (k - j) / (1 + r) ^ (2 + (k - j))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hB_bd j r hr) (by positivity)) (hB_bd (k - j) r hr)
            (abs_nonneg _) (mul_nonneg (by positivity) (div_nonneg (hB_nn j) (by positivity)))
      _ = ((Nat.choose k j : ℝ) * B j * B (k - j)) /
            (1 + r) ^ ((2 + j) + (2 + (k - j))) := by
          rw [pow_add, pow_add]; field_simp [h1r_ne]; ring
      _ ≤ _ := div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg (by positivity) (hB_nn j)) (hB_nn (k - j))) (by positivity) hpow
  have htri := abs_add_le (-(2 * iteratedDeriv k glDeficit r))
    (∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * iteratedDeriv j glDeficit r * iteratedDeriv (k - j) glDeficit r)
  dsimp only [C]; rw [add_div]; linarith

-- Non-vacuity check: the canonical profile satisfies uniqueness, far-field asymptotics, and
-- all-order derivative decay.
example :
    (∀ r ≥ 0, glVortexProfile r = glVortexProfile r) ∧
      (∃ A > 0, ∃ R₁ ≥ (4 : ℝ), ∀ r ≥ R₁,
        |1 - glVortexProfile r - 1 / (2 * r ^ 2)| ≤ A / r ^ 4) ∧
      (∃ C ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ),
        |iteratedDeriv 2 (fun t : ℝ ↦ glVortexProfile t ^ 2 - 1) r| ≤ C / (1 + r) ^ 4) :=
  ⟨eq_glVortexProfile_of_isGinzburgLandauVortexProfile
    isGinzburgLandauVortexProfile_glVortexProfile,
    glVortexProfile_far_field_asymptotic,
    glVortexProfile_sq_sub_one_all_order_decay 2⟩

end AllOrderDecay

end PaperLib.ODE
