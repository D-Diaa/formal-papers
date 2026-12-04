/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.NonlinearGoursat.CollarEstimates
public import PaperLib.Analysis.PDE.NonlinearGoursat.Existence
public import PaperLib.Analysis.PDE.NonlinearGoursat.GridContinuation

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Compactness.Normed

/-!
# Rectangular Continuation and Concrete Witnesses for Nonlinear Goursat

This module proves the finite-grid rectangular continuation theorem for the Banach-space-valued
planar nonlinear hyperbolic Goursat problem from an a priori compact enclosure, together with
concrete positive and negative `[Nontrivial]` witnesses on `ℝ × ℝ`.

## Main declarations

* `TauCeti.PDE.exists_isNonlinearGoursatSolOn_rect_of_compact_enclosure`: finite-grid rectangular
  continuation yielding a `C^m` (`2 ≤ m ≤ ∞`) nonlinear Goursat solution `u` on an open
  neighborhood `U ⊆ Ω` of `[a, b] ×ˢ [c, d]` matching `φ` on `[a, b] ×ˢ {l₀}` and `ψ` on
  `{r₀} ×ˢ [c, d]`, given a compact target `K_D ⊆ D` and an a priori enclosure on sub-rectangles.
* `TauCeti.PDE.isNonlinearGoursatSolOn_mul_witness`,
  `TauCeti.PDE.isNonlinearGoursatSolOn_riccati_witness`,
  `TauCeti.PDE.not_isNonlinearGoursatSolOn_riccati_witness`,
  `TauCeti.PDE.exists_isNonlinearGoursatSolOn_and_not`: concrete positive and negative witnesses.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

section NonlinearContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Rectangular continuation from an a priori compact enclosure for the planar nonlinear Goursat
problem**:
Suppose `H` is `C^m` (`2 ≤ m ≤ ∞`) on `Ω ×ˢ D` where `Ω` is open and contains `[a, b] ×ˢ [c, d]`
(`a < b`, `c < d`), `r₀ ∈ [a, b]`, `l₀ ∈ [c, d]`, `φ ∈ C^m(I₀)` (`[a, b] ⊆ I₀`), `ψ ∈ C^m(J₀)`
(`[c, d] ⊆ J₀`) with `φ r₀ = ψ l₀`, and `K_D ⊆ D` is compact. Assume that every local `C^m`
nonlinear Goursat solution `u_loc` on any open rectangle `Ioo a' b' ×ˢ Ioo c' d' ⊆ Ω` containing
`(r₀, l₀)` (`a' < b'`, `c' < d'`) that matches `φ` on `Ioo a' b' ×ˢ {l₀}` and `ψ` on
`{r₀} ×ˢ Ioo c' d'` satisfies the a priori compact enclosure
`(u_loc p, partialFst u_loc p, partialSnd u_loc p) ∈ K_D` for all
`p ∈ (Ioo a' b' ×ˢ Ioo c' d') ∩ (Icc a b ×ˢ Icc c d)` (and `(φ r₀, deriv φ r₀, deriv ψ l₀) ∈ K_D`).
Then there exists an open neighborhood `U` of `[a, b] ×ˢ [c, d]` with `U ⊆ Ω` and a `C^m`
nonlinear Goursat solution `u` on `U` matching `φ` on `[a, b] ×ˢ {l₀}` and `ψ` on `{r₀} ×ˢ [c, d]`.
-/
theorem exists_isNonlinearGoursatSolOn_rect_of_compact_enclosure [CompleteSpace E]
    {m : ℕ∞} (hm : 2 ≤ m) {a b c d r₀ l₀ : ℝ}
    (hab : a < b) (hcd : c < d) (hr₀ : r₀ ∈ Icc a b) (hl₀ : l₀ ∈ Icc c d)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hrect : Icc a b ×ˢ Icc c d ⊆ Ω)
    {D : Set (E × E × E)} (hD : IsOpen D)
    {K_D : Set (E × E × E)} (hK_comp : IsCompact K_D) (hK_sub : K_D ⊆ D)
    {H : ℝ × ℝ → E → E → E → E}
    (hH : ContDiffOn ℝ m (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2) (Ω ×ˢ D))
    {I₀ J₀ : Set ℝ} (hI₀ : IsOpen I₀) (hI_sub : Icc a b ⊆ I₀)
    (hJ₀ : IsOpen J₀) (hJ_sub : Icc c d ⊆ J₀)
    {φ ψ : ℝ → E} (hφ : ContDiffOn ℝ m φ I₀) (hψ : ContDiffOn ℝ m ψ J₀)
    (hcompat : φ r₀ = ψ l₀)
    (hinit_K : (φ r₀, deriv φ r₀, deriv ψ l₀) ∈ K_D)
    (hapriori : ∀ {a' b' c' d' : ℝ} {u_loc : ℝ × ℝ → E},
      r₀ ∈ Ioo a' b' → l₀ ∈ Ioo c' d' →
      Ioo a' b' ×ˢ Ioo c' d' ⊆ Ω → Ioo a' b' ⊆ I₀ → Ioo c' d' ⊆ J₀ →
      ContDiffOn ℝ m u_loc (Ioo a' b' ×ˢ Ioo c' d') →
      IsNonlinearGoursatSolOn H u_loc (Ioo a' b' ×ˢ Ioo c' d') →
      (∀ r ∈ Ioo a' b', u_loc (r, l₀) = φ r) →
      (∀ l ∈ Ioo c' d', u_loc (r₀, l) = ψ l) →
      ∀ p ∈ (Ioo a' b' ×ˢ Ioo c' d') ∩ (Icc a b ×ˢ Icc c d),
        (u_loc p, partialFst u_loc p, partialSnd u_loc p) ∈ K_D) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Icc a b ×ˢ Icc c d ⊆ U ∧ U ⊆ Ω ∧
      ∃ u : ℝ × ℝ → E, ContDiffOn ℝ m u U ∧ IsNonlinearGoursatSolOn H u U ∧
        (∀ r ∈ Icc a b, u (r, l₀) = φ r) ∧ (∀ l ∈ Icc c d, u (r₀, l) = ψ l) := by
  classical
  let H_pack : (ℝ × ℝ) × E × E × E → E := fun z ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2
  have hU_prod : IsOpen (Ω ×ˢ D) := hΩ.prod hD
  have h1m : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) hm
  have h12 : ((1 : WithTop ℕ∞) + 1) ≤ (m : WithTop ℕ∞) := by
    have h2m : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hm
    simpa [one_add_one_eq_two] using h2m
  have hH_fderiv : ContDiffOn ℝ 0 (fderiv ℝ H_pack) (Ω ×ˢ D) :=
    (hH.of_le h1m).fderiv_of_isOpen hU_prod le_rfl
  let R := Icc a b ×ˢ Icc c d
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hRK_comp : IsCompact (R ×ˢ K_D) := hR_comp.prod hK_comp
  have hRK_sub : R ×ˢ K_D ⊆ Ω ×ˢ D := Set.prod_mono hrect hK_sub
  -- Margin around compact `R ×ˢ K_D` inside `Ω ×ˢ D` with uniform bounds and Lipschitz constant.
  let Q_lip : ((ℝ × ℝ) × E × E × E) → ((ℝ × ℝ) × E × E × E) → Prop :=
    fun d z ↦ (z + d) ∈ Ω ×ˢ D ∧ ‖fderiv ℝ H_pack (z + d) - fderiv ℝ H_pack z‖ ≤ 1
  have hQ_lip : ∀ z ∈ R ×ˢ K_D,
      ∀ᶠ p : ((ℝ × ℝ) × E × E × E) × ((ℝ × ℝ) × E × E × E) in 𝓝 (0, z), Q_lip p.1 p.2 := by
    intro z hz
    have hzm : z ∈ Ω ×ˢ D := hRK_sub hz
    have hcont_at : ContinuousAt (fderiv ℝ H_pack) z :=
      hH_fderiv.continuousOn.continuousAt (hU_prod.mem_nhds hzm)
    have hadd : ContinuousAt (fun p : ((ℝ × ℝ) × E × E × E) × ((ℝ × ℝ) × E × E × E) ↦
        p.2 + p.1) (0, z) := continuous_snd.continuousAt.add continuous_fst.continuousAt
    have h1 := hadd.preimage_mem_nhds (by
      simpa only [add_zero] using hU_prod.mem_nhds hzm)
    have hcomp_add : ContinuousAt (fun p : ((ℝ × ℝ) × E × E × E) × ((ℝ × ℝ) × E × E × E) ↦
        fderiv ℝ H_pack (p.2 + p.1)) (0, z) :=
      ContinuousAt.comp (by simpa only [add_zero] using hcont_at) hadd
    have h2 : ∀ᶠ p : ((ℝ × ℝ) × E × E × E) × ((ℝ × ℝ) × E × E × E) in 𝓝 (0, z),
        ‖fderiv ℝ H_pack (p.2 + p.1) - fderiv ℝ H_pack p.2‖ < 1 :=
      (hcomp_add.sub (hcont_at.comp continuous_snd.continuousAt)).norm.eventually_lt_const
        (by norm_num)
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1, hp2.le⟩
  obtain ⟨ρ, hρ, hball_lip⟩ := hRK_comp.exists_pos_forall_norm_lt (Q := Q_lip) hQ_lip
  obtain ⟨M_H0, hMH0⟩ := hRK_comp.exists_bound_of_continuousOn (hH.continuousOn.mono hRK_sub)
  obtain ⟨M_DF0, hMDF0⟩ := hRK_comp.exists_bound_of_continuousOn
    (hH_fderiv.continuousOn.mono hRK_sub)
  let M_DF : ℝ := max M_DF0 0 + 1
  have hMDF : 0 ≤ M_DF := by dsimp [M_DF]; positivity
  let M_H : ℝ := max M_H0 0 + M_DF * ρ
  have hMH : 0 ≤ M_H := by dsimp [M_H]; positivity
  let L_H : ℝ := 3 * M_DF
  have hLH : 0 ≤ L_H := by dsimp [L_H]; positivity
  have hRK_ball : ∀ z₀ ∈ R ×ˢ K_D, ∀ z ∈ Metric.ball z₀ ρ,
      z ∈ Ω ×ˢ D ∧ ‖fderiv ℝ H_pack z‖ ≤ M_DF ∧ ‖H_pack z‖ ≤ M_H := by
    intro z₀ hz₀ z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    obtain ⟨hz_mem, hDF_diff⟩ := hball_lip hz z₀ hz₀
    rw [add_sub_cancel] at hz_mem hDF_diff
    have hDF_z : ‖fderiv ℝ H_pack z‖ ≤ M_DF := by
      have h1 : ‖fderiv ℝ H_pack z‖ ≤ ‖fderiv ℝ H_pack z - fderiv ℝ H_pack z₀‖ +
          ‖fderiv ℝ H_pack z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (fderiv ℝ H_pack z - fderiv ℝ H_pack z₀)
          (fderiv ℝ H_pack z₀)
      have h2 := hMDF0 z₀ hz₀
      dsimp [M_DF]; linarith [le_max_left M_DF0 0]
    have hH_lip_ball : ‖H_pack z - H_pack z₀‖ ≤ M_DF * ‖z - z₀‖ :=
      (convex_ball z₀ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y hy ↦ by
          rw [Metric.mem_ball, dist_eq_norm] at hy
          have hym := (hball_lip hy z₀ hz₀).1
          rw [add_sub_cancel] at hym
          exact ((hH.of_le h1m).contDiffAt (hU_prod.mem_nhds hym) |>.differentiableAt
            one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
        (fun y hy ↦ by
          rw [Metric.mem_ball, dist_eq_norm] at hy
          have hd := (hball_lip hy z₀ hz₀).2
          rw [add_sub_cancel] at hd
          have h1 : ‖fderiv ℝ H_pack y‖ ≤ ‖fderiv ℝ H_pack y - fderiv ℝ H_pack z₀‖ +
              ‖fderiv ℝ H_pack z₀‖ := by
            simpa [sub_add_cancel] using norm_add_le (fderiv ℝ H_pack y - fderiv ℝ H_pack z₀)
              (fderiv ℝ H_pack z₀)
          have h2 := hMDF0 z₀ hz₀
          dsimp [M_DF]; linarith [le_max_left M_DF0 0])
        (Metric.mem_ball_self hρ) (by rwa [Metric.mem_ball, dist_eq_norm])
    have hH_z : ‖H_pack z‖ ≤ M_H := by
      have h1 : ‖H_pack z‖ ≤ ‖H_pack z - H_pack z₀‖ + ‖H_pack z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (H_pack z - H_pack z₀) (H_pack z₀)
      have h2 := hMH0 z₀ hz₀
      have h3 : M_DF * ‖z - z₀‖ ≤ M_DF * ρ := mul_le_mul_of_nonneg_left hz.le hMDF
      dsimp [M_H]; linarith [le_max_left M_H0 0]
    exact ⟨hz_mem, hDF_z, hH_z⟩
  have hRK_lip_ball : ∀ z₀ ∈ R ×ˢ K_D,
      ∀ z₁ ∈ Metric.ball z₀ ρ, ∀ z₂ ∈ Metric.ball z₀ ρ,
        ‖H_pack z₁ - H_pack z₂‖ ≤ M_DF * ‖z₁ - z₂‖ := fun z₀ hz₀ z₁ hz₁ z₂ hz₂ ↦
    (convex_ball z₀ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ ((hH.of_le h1m).contDiffAt
        (hU_prod.mem_nhds (hRK_ball z₀ hz₀ y hy).1) |>.differentiableAt
          one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy ↦ (hRK_ball z₀ hz₀ y hy).2.1) hz₂ hz₁
  -- Global bounds on `K_D`, open domain margins, and Grönwall second-derivative bounds on collar.
  obtain ⟨M_K, hMK⟩ := hK_comp.exists_bound_of_continuousOn continuousOn_id
  have hMK_u : ∀ x ∈ K_D, ‖x.1‖ ≤ max M_K 0 := fun x hx ↦
    (norm_fst_le x).trans ((hMK x hx).trans (le_max_left _ _))
  have hMK_v : ∀ x ∈ K_D, ‖x.2.1‖ ≤ max M_K 0 := fun x hx ↦
    ((norm_fst_le x.2).trans (norm_snd_le x)).trans ((hMK x hx).trans (le_max_left _ _))
  have hMK_w : ∀ x ∈ K_D, ‖x.2.2‖ ≤ max M_K 0 := fun x hx ↦
    ((norm_snd_le x.2).trans (norm_snd_le x)).trans ((hMK x hx).trans (le_max_left _ _))
  let B_K : ℝ := max M_K 0
  have hBK : 0 ≤ B_K := le_max_right _ _
  let B_K' : ℝ := B_K + ρ
  have hBK' : 0 ≤ B_K' := by dsimp [B_K']; positivity
  let Q_I0 : ℝ → ℝ → Prop := fun d r ↦ r + d ∈ I₀
  obtain ⟨ρ_I0, hρI0, hball_I0⟩ := isCompact_Icc.exists_pos_forall_norm_lt (Q := Q_I0)
    fun r hr ↦ (continuous_snd.continuousAt.add continuous_fst.continuousAt).preimage_mem_nhds
      (by
        change I₀ ∈ 𝓝 ((0, r).2 + (0, r).1)
        simpa only [add_zero] using hI₀.mem_nhds (hI_sub hr))
  let Q_J0 : ℝ → ℝ → Prop := fun d l ↦ l + d ∈ J₀
  obtain ⟨ρ_J0, hρJ0, hball_J0⟩ := isCompact_Icc.exists_pos_forall_norm_lt (Q := Q_J0)
    fun l hl ↦ (continuous_snd.continuousAt.add continuous_fst.continuousAt).preimage_mem_nhds
      (by
        change J₀ ∈ 𝓝 ((0, l).2 + (0, l).1)
        simpa only [add_zero] using hJ₀.mem_nhds (hJ_sub hl))
  let Q_Om : (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun d p ↦ p + d ∈ Ω
  obtain ⟨ρ_Om, hρOm, hball_Om⟩ := hR_comp.exists_pos_forall_norm_lt (Q := Q_Om)
    fun p hp ↦ (continuous_snd.continuousAt.add continuous_fst.continuousAt).preimage_mem_nhds
      (by
        change Ω ∈ 𝓝 ((0, p).2 + (0, p).1)
        simpa only [add_zero] using hΩ.mem_nhds (hrect hp))
  let ρ_geo : ℝ := min ρ (min ρ_Om (min ρ_I0 ρ_J0))
  have hρ_geo : 0 < ρ_geo := lt_min hρ (lt_min hρOm (lt_min hρI0 hρJ0))
  let δ_00 : ℝ := min 1 (ρ_geo / 4)
  have hδ00 : 0 < δ_00 := lt_min zero_lt_one (by positivity)
  have hI_00 : Icc (a - 2 * δ_00) (b + 2 * δ_00) ⊆ I₀ := fun x hx ↦ by
    let r := max a (min b x)
    have hr : r ∈ Icc a b := ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
    have h1 : 2 * δ_00 ≤ ρ_I0 / 2 := by
      have h2 : δ_00 ≤ ρ_I0 / 4 := (min_le_right _ _).trans (div_le_div_of_nonneg_right
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num))
      linarith
    have hnorm : ‖x - r‖ < ρ_I0 := by
      rw [Real.norm_eq_abs, abs_lt]
      rcases le_total x a with hxa | hax
      · have hr_eq : r = a := by
          dsimp [r]; rw [min_eq_right (hxa.trans hab.le), max_eq_left hxa]
        rw [hr_eq]; constructor <;> linarith [hx.1, hρI0]
      · rcases le_total x b with hxb | hbx
        · have hr_eq : r = x := by
            dsimp [r]; rw [min_eq_right hxb, max_eq_right hax]
          rw [hr_eq, sub_self]; constructor <;> linarith [hρI0]
        · have hr_eq : r = b := by
            dsimp [r]; rw [min_eq_left hbx, max_eq_right hab.le]
          rw [hr_eq]; constructor <;> linarith [hx.2, hρI0]
    simpa [Q_I0, add_sub_cancel] using hball_I0 hnorm r hr
  have hJ_00 : Icc (c - 2 * δ_00) (d + 2 * δ_00) ⊆ J₀ := fun y hy ↦ by
    let l := max c (min d y)
    have hl : l ∈ Icc c d := ⟨le_max_left _ _, max_le hcd.le (min_le_left _ _)⟩
    have h1 : 2 * δ_00 ≤ ρ_J0 / 2 := by
      have h2 : δ_00 ≤ ρ_J0 / 4 := (min_le_right _ _).trans (div_le_div_of_nonneg_right
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num))
      linarith
    have hnorm : ‖y - l‖ < ρ_J0 := by
      rw [Real.norm_eq_abs, abs_lt]
      rcases le_total y c with hyc | hcy
      · have hl_eq : l = c := by
          dsimp [l]; rw [min_eq_right (hyc.trans hcd.le), max_eq_left hyc]
        rw [hl_eq]; constructor <;> linarith [hy.1, hρJ0]
      · rcases le_total y d with hyd | hdy
        · have hl_eq : l = y := by
            dsimp [l]; rw [min_eq_right hyd, max_eq_right hcy]
          rw [hl_eq, sub_self]; constructor <;> linarith [hρJ0]
        · have hl_eq : l = d := by
            dsimp [l]; rw [min_eq_left hdy, max_eq_right hcd.le]
          rw [hl_eq]; constructor <;> linarith [hy.2, hρJ0]
    simpa [Q_J0, add_sub_cancel] using hball_J0 hnorm l hl
  have hφ_cd1 : ContDiffOn ℝ 1 φ I₀ := hφ.of_le h1m
  have hψ_cd1 : ContDiffOn ℝ 1 ψ J₀ := hψ.of_le h1m
  have hφ'_cd : ContDiffOn ℝ 1 (deriv φ) I₀ :=
    (contDiffOn_succ_iff_deriv_of_isOpen hI₀).mp (hφ.of_le h12) |>.2.2
  have hψ'_cd : ContDiffOn ℝ 1 (deriv ψ) J₀ :=
    (contDiffOn_succ_iff_deriv_of_isOpen hJ₀).mp (hψ.of_le h12) |>.2.2
  have hφ''_cont : ContinuousOn (deriv (deriv φ)) I₀ :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hI₀).mp
      (by simpa using hφ'_cd : ContDiffOn ℝ (0 + 1) (deriv φ) I₀)).2.2.continuousOn
  have hψ''_cont : ContinuousOn (deriv (deriv ψ)) J₀ :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hJ₀).mp
      (by simpa using hψ'_cd : ContDiffOn ℝ (0 + 1) (deriv ψ) J₀)).2.2.continuousOn
  obtain ⟨M_φ2, hMφ2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ''_cont.mono hI_00)
  obtain ⟨M_ψ2, hMψ2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hψ''_cont.mono hJ_00)
  let B_2 : ℝ := max (max M_φ2 0) (max M_ψ2 0)
  have hB2 : 0 ≤ B_2 := le_trans (le_max_right _ _) (le_max_left _ _)
  let Len : ℝ := max (b - a) (d - c)
  have hLen : 0 ≤ Len := le_trans (sub_nonneg.mpr hab.le) (le_max_left _ _)
  let Len' : ℝ := Len + 2 * δ_00
  have hLen' : 0 ≤ Len' := by dsimp [Len']; positivity
  let C_0 : ℝ := M_DF * (1 + B_K' + M_H) * Len' + B_2
  have hC0 : 0 ≤ C_0 := by dsimp [C_0]; positivity
  let G_2 : ℝ := C_0 * Real.exp (M_DF * Len')
  have hG2 : 0 ≤ G_2 := by dsimp [G_2]; positivity
  let η : ℝ := ρ / 4
  have hη : 0 < η := by dsimp [η]; positivity
  let L_trace : ℝ := B_K' + M_H + G_2 + 1
  have hLtrace : 0 < L_trace := by dsimp [L_trace]; positivity
  let c_u : ℝ := B_K' + η / 4 + M_H + 1
  have hcu : 0 < c_u := by dsimp [c_u]; positivity
  let c_c : ℝ := 3 * L_H + 1
  have hcc : 0 < c_c := by dsimp [c_c]; positivity
  let δ : ℝ := min δ_00 (min (ρ / (16 * L_trace))
    (min (η / (4 * L_trace)) (min (η / (2 * c_u)) (min (η / (2 * (M_H + 1))) (1 / (4 * c_c))))))
  have hδ : 0 < δ := lt_min hδ00 (lt_min (div_pos hρ (by positivity))
    (lt_min (div_pos hη (by positivity)) (lt_min (div_pos hη (by positivity))
      (lt_min (div_pos hη (by positivity)) (div_pos zero_lt_one (by positivity))))))
  have hδ_le_00 : δ ≤ δ_00 := min_le_left _ _
  have hδ_le_1 : δ ≤ 1 := hδ_le_00.trans (min_le_left _ _)
  have hδ_le_geo : δ ≤ ρ_geo / 4 := hδ_le_00.trans (min_le_right _ _)
  have hδ_le_collar : L_trace * δ ≤ ρ / 16 := by
    have h1 : δ ≤ ρ / (16 * L_trace) := (min_le_right _ _).trans (min_le_left _ _)
    calc L_trace * δ ≤ L_trace * (ρ / (16 * L_trace)) := mul_le_mul_of_nonneg_left h1 hLtrace.le
      _ = ρ / 16 := by field_simp [hLtrace.ne']
  have hδ_le_trace : δ ≤ η / (4 * L_trace) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_cu : δ ≤ η / (2 * c_u) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_le_MH : δ ≤ η / (2 * (M_H + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hδ_le_cc : δ ≤ 1 / (4 * c_c) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hI_nbhd : ∀ r ∈ Icc a b, Icc (r - 2 * δ) (r + 2 * δ) ⊆ I₀ := fun r hr _ hx ↦
    hI_00 ⟨by linarith [hx.1, hr.1, hδ_le_00], by linarith [hx.2, hr.2, hδ_le_00]⟩
  have hJ_nbhd : ∀ l ∈ Icc c d, Icc (l - 2 * δ) (l + 2 * δ) ⊆ J₀ := fun l hl _ hy ↦
    hJ_00 ⟨by linarith [hy.1, hl.1, hδ_le_00], by linarith [hy.2, hl.2, hδ_le_00]⟩
  have hR_nbhd : ∀ p ∈ R, Icc (p.1 - 2 * δ) (p.1 + 2 * δ) ×ˢ
      Icc (p.2 - 2 * δ) (p.2 + 2 * δ) ⊆ Ω := fun p hp q hq ↦ by
    have hnorm : ‖q - p‖ < ρ_Om := by
      have h1 : 2 * δ ≤ ρ_Om / 2 := by
        have h2 : δ ≤ ρ_Om / 4 := hδ_le_geo.trans (div_le_div_of_nonneg_right
          ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num))
        linarith
      refine max_lt ?_ ?_ <;> rw [Real.norm_eq_abs, abs_lt]
      · change -ρ_Om < q.1 - p.1 ∧ q.1 - p.1 < ρ_Om
        constructor <;> linarith [hq.1.1, hq.1.2, hρOm]
      · change -ρ_Om < q.2 - p.2 ∧ q.2 - p.2 < ρ_Om
        constructor <;> linarith [hq.2.1, hq.2.2, hρOm]
    simpa [Q_Om, add_sub_cancel] using hball_Om hnorm p hp
  have hbox_at_center : ∀ (p₀ : ℝ × ℝ) (u₀ v₀ w₀ : E),
      (∃ z₀ ∈ R ×ˢ K_D, (p₀, u₀, v₀, w₀) ∈ Metric.ball z₀ (ρ / 2)) →
      (Metric.closedBall u₀ η ×ˢ (Metric.closedBall v₀ η ×ˢ Metric.closedBall w₀ η)) ⊆ D ∧
      (∀ p ∈ Icc (p₀.1 - δ) (p₀.1 + δ) ×ˢ Icc (p₀.2 - δ) (p₀.2 + δ),
        ∀ u ∈ Metric.closedBall u₀ η, ∀ v ∈ Metric.closedBall v₀ η,
        ∀ w ∈ Metric.closedBall w₀ η,
          ‖H p u v w‖ ≤ M_H) ∧
      (∀ p ∈ Icc (p₀.1 - δ) (p₀.1 + δ) ×ˢ Icc (p₀.2 - δ) (p₀.2 + δ),
        ∀ u₁ ∈ Metric.closedBall u₀ η, ∀ u₂ ∈ Metric.closedBall u₀ η,
        ∀ v₁ ∈ Metric.closedBall v₀ η, ∀ v₂ ∈ Metric.closedBall v₀ η,
        ∀ w₁ ∈ Metric.closedBall w₀ η, ∀ w₂ ∈ Metric.closedBall w₀ η,
          ‖H p u₁ v₁ w₁ - H p u₂ v₂ w₂‖ ≤ L_H * (‖u₁ - u₂‖ + ‖v₁ - v₂‖ + ‖w₁ - w₂‖)) := by
    rintro p₀ u₀ v₀ w₀ ⟨z₀, hz₀, hp0_ball⟩
    have hmem_ball : ∀ p ∈ Icc (p₀.1 - δ) (p₀.1 + δ) ×ˢ Icc (p₀.2 - δ) (p₀.2 + δ),
        ∀ u ∈ Metric.closedBall u₀ η, ∀ v ∈ Metric.closedBall v₀ η,
        ∀ w ∈ Metric.closedBall w₀ η, (p, u, v, w) ∈ Metric.ball z₀ ρ := by
      intro p hp u hu v hv w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hu hv hw
      rw [Metric.mem_ball] at hp0_ball ⊢
      have hη_lt : η < ρ / 2 := by dsimp [η]; linarith only [hρ]
      have hdist_p : ‖(p, u, v, w) - (p₀, u₀, v₀, w₀)‖ < ρ / 2 := by
        have hδ_ρ : δ ≤ ρ / 4 := hδ_le_geo.trans (div_le_div_of_nonneg_right (min_le_left _ _)
          (by norm_num))
        refine max_lt ?_ (max_lt (hu.trans_lt hη_lt)
          (max_lt (hv.trans_lt hη_lt) (hw.trans_lt hη_lt)))
        refine max_lt ?_ ?_ <;> rw [Real.norm_eq_abs, abs_lt]
        · change -(ρ / 2) < p.1 - p₀.1 ∧ p.1 - p₀.1 < ρ / 2
          constructor <;> linarith only [hp.1.1, hp.1.2, hδ_ρ, hρ]
        · change -(ρ / 2) < p.2 - p₀.2 ∧ p.2 - p₀.2 < ρ / 2
          constructor <;> linarith only [hp.2.1, hp.2.2, hδ_ρ, hρ]
      calc dist (p, u, v, w) z₀
          ≤ dist (p, u, v, w) (p₀, u₀, v₀, w₀) + dist (p₀, u₀, v₀, w₀) z₀ := dist_triangle _ _ _
        _ < ρ / 2 + ρ / 2 := by rw [dist_eq_norm]; exact add_lt_add hdist_p hp0_ball
        _ = ρ := by ring
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, v, w⟩ ⟨hu, hv, hw⟩
      exact (hRK_ball z₀ hz₀ (p₀, u, v, w)
        (hmem_ball p₀ ⟨⟨by linarith only [hδ], by linarith only [hδ]⟩,
          ⟨by linarith only [hδ], by linarith only [hδ]⟩⟩ u hu v hv w hw)).1.2
    · intro p hp u hu v hv w hw
      exact (hRK_ball z₀ hz₀ (p, u, v, w) (hmem_ball p hp u hu v hv w hw)).2.2
    · intro p hp u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ w₁ hw₁ w₂ hw₂
      have hlip := hRK_lip_ball z₀ hz₀ (p, u₁, v₁, w₁) (hmem_ball p hp u₁ hu₁ v₁ hv₁ w₁ hw₁)
        (p, u₂, v₂, w₂) (hmem_ball p hp u₂ hu₂ v₂ hv₂ w₂ hw₂)
      have hnorm : ‖((p, u₁, v₁, w₁) : (ℝ × ℝ) × E × E × E) - (p, u₂, v₂, w₂)‖ ≤
          ‖u₁ - u₂‖ + ‖v₁ - v₂‖ + ‖w₁ - w₂‖ := by
        refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
        · rw [show (((p, u₁, v₁, w₁) : (ℝ × ℝ) × E × E × E) - (p, u₂, v₂, w₂)).1 = 0 from
            sub_self p,
            norm_zero]; positivity
        · change ‖u₁ - u₂‖ ≤ _; linarith only [norm_nonneg (v₁ - v₂), norm_nonneg (w₁ - w₂)]
        · change ‖v₁ - v₂‖ ≤ _; linarith only [norm_nonneg (u₁ - u₂), norm_nonneg (w₁ - w₂)]
        · change ‖w₁ - w₂‖ ≤ _; linarith only [norm_nonneg (u₁ - u₂), norm_nonneg (v₁ - v₂)]
      calc ‖H p u₁ v₁ w₁ - H p u₂ v₂ w₂‖
          ≤ M_DF * ‖((p, u₁, v₁, w₁) : (ℝ × ℝ) × E × E × E) - (p, u₂, v₂, w₂)‖ := hlip
        _ ≤ M_DF * (‖u₁ - u₂‖ + ‖v₁ - v₂‖ + ‖w₁ - w₂‖) := mul_le_mul_of_nonneg_left hnorm hMDF
        _ ≤ L_H * (‖u₁ - u₂‖ + ‖v₁ - v₂‖ + ‖w₁ - w₂‖) :=
            mul_le_mul_of_nonneg_right (by dsimp [L_H]; linarith only [hMDF]) (by positivity)
  have hstep_H : M_H * δ ≤ η / 2 := by
    calc M_H * δ ≤ (M_H + 1) * (η / (2 * (M_H + 1))) :=
          mul_le_mul (by linarith only) hδ_le_MH hδ.le (by positivity)
      _ = η / 2 := by field_simp
  have hcontr_bd : 3 * L_H * δ * (1 + δ) ≤ 1 / 2 := by
    calc 3 * L_H * δ * (1 + δ)
        ≤ c_c * δ * 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp [c_c]; linarith only) hδ.le)
            (by linarith only [hδ_le_1]) (by positivity) (by positivity)
      _ ≤ c_c * (1 / (4 * c_c)) * 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le_cc hcc.le)
            (by norm_num : (0 : ℝ) ≤ 2)
      _ = 1 / 2 := by field_simp [hcc.ne']; ring
  have hstep_u_of_ball : ∀ {p₀ : ℝ × ℝ} {u₀ v₀ w₀ : E},
      (∃ z₀ ∈ R ×ˢ K_D, (p₀, u₀, v₀, w₀) ∈ Metric.ball z₀ ρ) →
      (‖w₀‖ + η / 4 + M_H * δ) * δ ≤ η / 2 := by
    rintro p₀ u₀ v₀ w₀ ⟨z₀, hz₀, hp0_ball⟩
    rw [Metric.mem_ball, dist_eq_norm] at hp0_ball
    have hw_le : ‖w₀‖ ≤ B_K' := by
      have hw_diff : ‖w₀ - z₀.2.2.2‖ ≤ ρ :=
        ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _))).trans hp0_ball.le
      have h1 : ‖w₀‖ ≤ ‖w₀ - z₀.2.2.2‖ + ‖z₀.2.2.2‖ := by
        simpa [sub_add_cancel] using norm_add_le (w₀ - z₀.2.2.2) z₀.2.2.2
      have h2 := hMK_w _ hz₀.2
      dsimp [B_K', B_K]; linarith only [h1, hw_diff, h2]
    have hle1 : ‖w₀‖ + η / 4 + M_H * δ ≤ c_u := by
      have : M_H * δ ≤ M_H * 1 := mul_le_mul_of_nonneg_left hδ_le_1 hMH
      dsimp [c_u]; linarith only [hw_le, this]
    calc (‖w₀‖ + η / 4 + M_H * δ) * δ
        ≤ c_u * (η / (2 * c_u)) := mul_le_mul hle1 hδ_le_cu hδ.le hcu.le
      _ = η / 2 := by field_simp [hcu.ne']
  have hbox_solve : ∀ {p₀ : ℝ × ℝ} {I_c J_c : Set ℝ} {φ_c ψ_c : ℝ → E} {r_box : ℝ},
      0 < r_box → r_box ≤ δ →
      Icc (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Icc (p₀.2 - r_box) (p₀.2 + r_box) ⊆ Ω →
      IsOpen I_c → p₀.1 ∈ I_c → Icc (p₀.1 - r_box) (p₀.1 + r_box) ⊆ I_c →
      IsOpen J_c → p₀.2 ∈ J_c → Icc (p₀.2 - r_box) (p₀.2 + r_box) ⊆ J_c →
      ContDiffOn ℝ m φ_c I_c → ContDiffOn ℝ m ψ_c J_c → φ_c p₀.1 = ψ_c p₀.2 →
      (∃ z₀ ∈ R ×ˢ K_D, (p₀, φ_c p₀.1, deriv φ_c p₀.1, deriv ψ_c p₀.2) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box), ‖deriv φ_c r‖ ≤ L_trace) →
      (∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box), ‖deriv (deriv φ_c) r‖ ≤ L_trace) →
      (∀ l ∈ Icc (p₀.2 - r_box) (p₀.2 + r_box), ‖deriv (deriv ψ_c) l‖ ≤ L_trace) →
      ∃ u : ℝ × ℝ → E,
        ContDiffOn ℝ m u (Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box)) ∧
        IsNonlinearGoursatSolOn H u
          (Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box)) ∧
        (∀ p ∈ Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box),
          ∃ z₀ ∈ R ×ˢ K_D, (p, u p, partialFst u p, partialSnd u p) ∈ Metric.ball z₀ ρ) ∧
        (∀ r ∈ Ioo (p₀.1 - r_box) (p₀.1 + r_box), u (r, p₀.2) = φ_c r) ∧
        (∀ l ∈ Ioo (p₀.2 - r_box) (p₀.2 + r_box), u (p₀.1, l) = ψ_c l) := by
    intro p₀ I_c J_c φ_c ψ_c r_box hr_box hr_le hR_sub_box
      hIc hp01 hI_c hJc hp02 hJ_c hφ_c hψ_c hcmp hz_ball hbd1 hbd2 hbd3
    have hz_ball_full : ∃ z₀ ∈ R ×ˢ K_D,
        (p₀, φ_c p₀.1, deriv φ_c p₀.1, deriv ψ_c p₀.2) ∈ Metric.ball z₀ ρ := by
      rcases hz_ball with ⟨z₀, hz0, hzb⟩
      exact ⟨z₀, hz0, Metric.ball_subset_ball (by linarith only [hρ]) hzb⟩
    obtain ⟨hB_sub, hH_bd_d, hH_lip_d⟩ := hbox_at_center p₀ (φ_c p₀.1) (deriv φ_c p₀.1)
      (deriv ψ_c p₀.2) hz_ball
    have hR_sub_delta :
        Icc (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Icc (p₀.2 - r_box) (p₀.2 + r_box) ⊆
          Icc (p₀.1 - δ) (p₀.1 + δ) ×ˢ Icc (p₀.2 - δ) (p₀.2 + δ) :=
      Set.prod_mono (Icc_subset_Icc (by linarith only [hr_le]) (by linarith only [hr_le]))
        (Icc_subset_Icc (by linarith only [hr_le]) (by linarith only [hr_le]))
    have hH_bd : ∀ p ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Icc (p₀.2 - r_box) (p₀.2 + r_box),
        ∀ u ∈ Metric.closedBall (φ_c p₀.1) η, ∀ v ∈ Metric.closedBall (deriv φ_c p₀.1) η,
        ∀ w ∈ Metric.closedBall (deriv ψ_c p₀.2) η, ‖H p u v w‖ ≤ M_H :=
      fun p hp ↦ hH_bd_d p (hR_sub_delta hp)
    have hH_lip : ∀ p ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Icc (p₀.2 - r_box) (p₀.2 + r_box),
        ∀ u₁ ∈ Metric.closedBall (φ_c p₀.1) η, ∀ u₂ ∈ Metric.closedBall (φ_c p₀.1) η,
        ∀ v₁ ∈ Metric.closedBall (deriv φ_c p₀.1) η, ∀ v₂ ∈ Metric.closedBall (deriv φ_c p₀.1) η,
        ∀ w₁ ∈ Metric.closedBall (deriv ψ_c p₀.2) η, ∀ w₂ ∈ Metric.closedBall (deriv ψ_c p₀.2) η,
          ‖H p u₁ v₁ w₁ - H p u₂ v₂ w₂‖ ≤ L_H * (‖u₁ - u₂‖ + ‖v₁ - v₂‖ + ‖w₁ - w₂‖) :=
      fun p hp ↦ hH_lip_d p (hR_sub_delta hp)
    have hstep_u_d : (‖deriv ψ_c p₀.2‖ + η / 4 + M_H * δ) * δ ≤ η / 2 :=
      hstep_u_of_ball hz_ball_full
    have hstep_u : (‖deriv ψ_c p₀.2‖ + η / 4 + M_H * r_box) * r_box ≤ η / 2 := by
      have h0 : M_H * r_box ≤ M_H * δ := mul_le_mul_of_nonneg_left hr_le hMH
      have h1 : ‖deriv ψ_c p₀.2‖ + η / 4 + M_H * r_box ≤ ‖deriv ψ_c p₀.2‖ + η / 4 + M_H * δ :=
        add_le_add_right h0 _
      have hnn : 0 ≤ ‖deriv ψ_c p₀.2‖ + η / 4 + M_H * δ :=
        add_nonneg (add_nonneg (norm_nonneg _) (div_nonneg hη.le (by norm_num)))
          (mul_nonneg hMH hδ.le)
      exact le_trans (mul_le_mul h1 hr_le hr_box.le hnn) hstep_u_d
    have hstep_H_r : M_H * r_box ≤ η / 2 :=
      le_trans (mul_le_mul_of_nonneg_left hr_le hMH) hstep_H
    have hcontr_r : 3 * L_H * r_box * (1 + r_box) ≤ 1 / 2 := by
      have h3LH : 0 ≤ 3 * L_H := mul_nonneg (by norm_num) hLH
      have h1 : 3 * L_H * r_box ≤ 3 * L_H * δ := mul_le_mul_of_nonneg_left hr_le h3LH
      have h2 : 1 + r_box ≤ 1 + δ := add_le_add_right hr_le 1
      have h3 : 0 ≤ 1 + r_box := add_nonneg zero_le_one hr_box.le
      have h4 : 0 ≤ 3 * L_H * δ := mul_nonneg h3LH hδ.le
      exact le_trans (mul_le_mul h1 h2 h3 h4) hcontr_bd
    have hmvt_bd : ∀ {g g' : ℝ → E} {z₀ : ℝ} {K_s : Set ℝ},
        K_s = Icc (z₀ - r_box) (z₀ + r_box) →
        (∀ z ∈ K_s, HasDerivAt g (g' z) z) → (∀ z ∈ K_s, ‖g' z‖ ≤ L_trace) →
        ∀ z ∈ K_s, ‖g z - g z₀‖ ≤ η / 4 := fun {g g' z₀ K_s} hKs hg hg' z hz ↦ by
      have hz₀K : z₀ ∈ K_s := by
        rw [hKs]; exact ⟨by linarith only [hr_box], by linarith only [hr_box]⟩
      have hconv : Convex ℝ K_s := by rw [hKs]; exact convex_Icc _ _
      have hle := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hg t ht).hasDerivWithinAt) hg' hz₀K hz
      have hdist : ‖z - z₀‖ ≤ r_box := by
        rw [hKs] at hz
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith only [hz.1, hz.2]
      calc ‖g z - g z₀‖ ≤ L_trace * ‖z - z₀‖ := hle
        _ ≤ L_trace * r_box := mul_le_mul_of_nonneg_left hdist hLtrace.le
        _ ≤ L_trace * δ := mul_le_mul_of_nonneg_left hr_le hLtrace.le
        _ ≤ L_trace * (η / (4 * L_trace)) := mul_le_mul_of_nonneg_left hδ_le_trace hLtrace.le
        _ = η / 4 := by field_simp [hLtrace.ne']
    have hφ_c1 : ContDiffOn ℝ 1 φ_c I_c := hφ_c.of_le h1m
    have hφ_c'_cd : ContDiffOn ℝ 1 (deriv φ_c) I_c :=
      (contDiffOn_succ_iff_deriv_of_isOpen hIc).mp (hφ_c.of_le h12) |>.2.2
    have hψ_c'_cd : ContDiffOn ℝ 1 (deriv ψ_c) J_c :=
      (contDiffOn_succ_iff_deriv_of_isOpen hJc).mp (hψ_c.of_le h12) |>.2.2
    have hφ_bd : ∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box), ‖φ_c r - φ_c p₀.1‖ ≤ η / 4 :=
      hmvt_bd rfl (fun r hr ↦ ((hφ_c1.contDiffAt (hIc.mem_nhds (hI_c hr))).differentiableAt
        one_ne_zero).hasDerivAt) hbd1
    have hφ'_bd : ∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box),
        ‖deriv φ_c r - deriv φ_c p₀.1‖ ≤ η / 4 :=
      hmvt_bd rfl (fun r hr ↦ ((hφ_c'_cd.contDiffAt (hIc.mem_nhds (hI_c hr))).differentiableAt
        one_ne_zero).hasDerivAt) hbd2
    have hψ'_bd : ∀ l ∈ Icc (p₀.2 - r_box) (p₀.2 + r_box),
        ‖deriv ψ_c l - deriv ψ_c p₀.2‖ ≤ η / 4 :=
      hmvt_bd rfl (fun l hl ↦ ((hψ_c'_cd.contDiffAt (hJc.mem_nhds (hJ_c hl))).differentiableAt
        one_ne_zero).hasDerivAt) hbd3
    obtain ⟨u, hucm, husol, hmem_eta, huh, huv⟩ :=
      exists_isNonlinearGoursatSolOn_box_of_contDiffOn hm
      hr_box hη hMH hLH hD hH hIc hJc hφ_c hψ_c hcmp hR_sub_box hI_c hJ_c hB_sub
      hφ_bd hφ'_bd hψ'_bd hH_bd hH_lip hstep_u hstep_H_r hcontr_r
    have hu_ball : ∀ p ∈ Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box),
        ∃ z₀ ∈ R ×ˢ K_D, (p, u p, partialFst u p, partialSnd u p) ∈ Metric.ball z₀ ρ := by
      intro p hp
      rcases hz_ball with ⟨z₀, hz0, hzb⟩
      obtain ⟨hu_b, hv_b, hw_b⟩ := hmem_eta p hp
      rw [Metric.mem_closedBall, dist_eq_norm] at hu_b hv_b hw_b
      rw [Metric.mem_ball] at hzb
      have hη_lt : η < ρ / 2 := by dsimp [η]; linarith only [hρ]
      have hδ_ρ : δ ≤ ρ / 4 :=
        hδ_le_geo.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have hdist_p : dist (p, u p, partialFst u p, partialSnd u p)
          (p₀, φ_c p₀.1, deriv φ_c p₀.1, deriv ψ_c p₀.2) < ρ / 2 := by
        rw [dist_eq_norm]
        refine max_lt ?_ (max_lt (hu_b.trans_lt hη_lt)
          (max_lt (hv_b.trans_lt hη_lt) (hw_b.trans_lt hη_lt)))
        refine max_lt ?_ ?_ <;> rw [Real.norm_eq_abs, abs_lt]
        · change -(ρ / 2) < p.1 - p₀.1 ∧ p.1 - p₀.1 < ρ / 2
          constructor <;> linarith only [hp.1.1, hp.1.2, hr_le, hδ_ρ, hρ]
        · change -(ρ / 2) < p.2 - p₀.2 ∧ p.2 - p₀.2 < ρ / 2
          constructor <;> linarith only [hp.2.1, hp.2.2, hr_le, hδ_ρ, hρ]
      refine ⟨z₀, hz0, ?_⟩
      rw [Metric.mem_ball]
      calc dist (p, u p, partialFst u p, partialSnd u p) z₀
          ≤ dist (p, u p, partialFst u p, partialSnd u p)
              (p₀, φ_c p₀.1, deriv φ_c p₀.1, deriv ψ_c p₀.2) +
            dist (p₀, φ_c p₀.1, deriv φ_c p₀.1, deriv ψ_c p₀.2) z₀ := dist_triangle _ _ _
        _ < ρ / 2 + ρ / 2 := add_lt_add hdist_p hzb
        _ = ρ := by ring
    exact ⟨u, hucm, husol, hu_ball, huh, huv⟩
  -- Uniqueness on overlapping open rectangles inside the `ρ / 2`-ball thickening of `R ×ˢ K_D`.
  let L_unif : ℝ := max L_H (4 * M_H / ρ)
  have hL_unif : 0 ≤ L_unif := le_max_of_le_left hLH
  have huniq_ball : ∀ {a₁ b₁ c₁ d₁ x₀ y₀ : ℝ} {u₁ u₂ : ℝ × ℝ → E} {U₁ U₂ : Set (ℝ × ℝ)},
      IsOpen U₁ → IsOpen U₂ → x₀ ∈ Icc a₁ b₁ → y₀ ∈ Icc c₁ d₁ →
      Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₁ → Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₂ →
      IsNonlinearGoursatSolOn H u₁ U₁ → IsNonlinearGoursatSolOn H u₂ U₂ →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₁ p, partialFst u₁ p, partialSnd u₁ p) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₂ p, partialFst u₂ p, partialSnd u₂ p) ∈ Metric.ball z₀ ρ) →
      (∀ r ∈ Icc a₁ b₁, u₁ (r, y₀) = u₂ (r, y₀)) →
      (∀ l ∈ Icc c₁ d₁, u₁ (x₀, l) = u₂ (x₀, l)) →
      EqOn u₁ u₂ (Icc a₁ b₁ ×ˢ Icc c₁ d₁) :=
    rectEnclosure_uniq_ball hρ hMH (by dsimp [L_H]; linarith only [hMDF]) hL_unif
      (le_max_left _ _) (le_max_right _ _) hRK_ball hRK_lip_ball
  -- Second-derivative a priori bounds `‖∂_r^2 u_loc‖ ≤ G_2`, `‖∂_l^2 u_loc‖ ≤ G_2` on `U' ∩ R`.
  -- Second-derivative Grönwall bounds along `ρ / 2`-ball segments inside the `δ`-collar.
  have hcollar_ball_and_G2 : ∀ {a' b' c' d' : ℝ} {u_loc : ℝ × ℝ → E},
      r₀ ∈ Ioo a' b' → l₀ ∈ Ioo c' d' →
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      Ioo a' b' ×ˢ Ioo c' d' ⊆ Ω → Ioo a' b' ⊆ I₀ → Ioo c' d' ⊆ J₀ →
      ContDiffOn ℝ m u_loc (Ioo a' b' ×ˢ Ioo c' d') →
      IsNonlinearGoursatSolOn H u_loc (Ioo a' b' ×ˢ Ioo c' d') →
      (∀ r ∈ Ioo a' b', u_loc (r, l₀) = φ r) →
      (∀ l ∈ Ioo c' d', u_loc (r₀, l) = ψ l) →
      ∀ q ∈ Ioo a' b' ×ˢ Ioo c' d',
        (∃ z₀ ∈ R ×ˢ K_D,
          (q, u_loc q, partialFst u_loc q, partialSnd u_loc q) ∈ Metric.ball z₀ (ρ / 2)) ∧
        ‖partialFst u_loc q‖ ≤ B_K' ∧ ‖partialSnd u_loc q‖ ≤ B_K' ∧
        ‖partialFst (partialFst u_loc) q‖ ≤ G_2 ∧ ‖partialSnd (partialSnd u_loc) q‖ ≤ G_2 := by
    intro a' b' c' d' u_loc hr0' hl0' ha' hb' hc' hd' hU_Om hU_I hU_J hu_cm hu_sol hu_h hu_v q₀ hq0
    exact rectEnclosure_collar_ball_and_G2 hm hab hcd hr₀ hl₀ rfl hρ hMDF hMH hBK' rfl
      hC0 rfl hG2 rfl rfl hLtrace rfl hδ hδ00 hδ_le_00 hδ_le_collar hΩ hD hH hI₀ hJ₀ hφ hψ
      hRK_ball hMK_v hMK_w
        (fun x hx ↦ (hMφ2 x hx).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (fun y hy ↦ (hMψ2 y hy).trans ((le_max_left _ _).trans (le_max_right _ _)))
      hapriori hr0' hl0' ha' hb' hc' hd' hU_Om hU_I hU_J hu_cm hu_sol hu_h hu_v hq0
  -- Basic collar inclusions and constant comparisons.
  have hB2_le_G2 : B_2 ≤ G_2 := by
    have hB2_C0 : B_2 ≤ C_0 := by
      dsimp [C_0]
      have hnn : 0 ≤ M_DF * (1 + B_K' + M_H) * Len' := by positivity
      linarith only [hnn]
    have hexp : 1 ≤ Real.exp (M_DF * Len') := Real.one_le_exp (mul_nonneg hMDF hLen')
    calc B_2 ≤ C_0 := hB2_C0
      _ = C_0 * 1 := (mul_one C_0).symm
      _ ≤ C_0 * Real.exp (M_DF * Len') := mul_le_mul_of_nonneg_left hexp hC0
  have hG2_le_Lt : G_2 ≤ L_trace := by dsimp [L_trace]; linarith only [hBK', hMH]
  have hBK'_le_Lt : B_K' ≤ L_trace := by dsimp [L_trace]; linarith only [hG2, hMH]
  have hcollar_Icc : ∀ {a' b' c' d' : ℝ},
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      Icc a' b' ×ˢ Icc c' d' ⊆ Ω ∧ Icc a' b' ⊆ I₀ ∧ Icc c' d' ⊆ J₀ := by
    intro a' b' c' d' ha' hb' hc' hd'
    have hclamp_x : ∀ x ∈ Icc a' b',
        ∃ xc ∈ Icc a b, x ∈ Icc (xc - 2 * δ) (xc + 2 * δ) := fun x hx ↦ by
      refine ⟨max a (min b x), ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩, ?_, ?_⟩
      · rcases le_total x a with hxa | hax
        · rw [min_eq_right (hxa.trans hab.le), max_eq_left hxa]; linarith only [hx.1, ha', hδ]
        · rcases le_total x b with hxb | hbx
          · rw [min_eq_right hxb, max_eq_right hax]; linarith only [hδ]
          · rw [min_eq_left hbx, max_eq_right hab.le]; linarith only [hbx, hδ]
      · rcases le_total x a with hxa | hax
        · rw [min_eq_right (hxa.trans hab.le), max_eq_left hxa]; linarith only [hxa, hδ]
        · rcases le_total x b with hxb | hbx
          · rw [min_eq_right hxb, max_eq_right hax]; linarith only [hδ]
          · rw [min_eq_left hbx, max_eq_right hab.le]; linarith only [hx.2, hb', hδ]
    have hclamp_y : ∀ y ∈ Icc c' d',
        ∃ yc ∈ Icc c d, y ∈ Icc (yc - 2 * δ) (yc + 2 * δ) := fun y hy ↦ by
      refine ⟨max c (min d y), ⟨le_max_left _ _, max_le hcd.le (min_le_left _ _)⟩, ?_, ?_⟩
      · rcases le_total y c with hyc | hcy
        · rw [min_eq_right (hyc.trans hcd.le), max_eq_left hyc]; linarith only [hy.1, hc', hδ]
        · rcases le_total y d with hyd | hdy
          · rw [min_eq_right hyd, max_eq_right hcy]; linarith only [hδ]
          · rw [min_eq_left hdy, max_eq_right hcd.le]; linarith only [hdy, hδ]
      · rcases le_total y c with hyc | hcy
        · rw [min_eq_right (hyc.trans hcd.le), max_eq_left hyc]; linarith only [hyc, hδ]
        · rcases le_total y d with hyd | hdy
          · rw [min_eq_right hyd, max_eq_right hcy]; linarith only [hδ]
          · rw [min_eq_left hdy, max_eq_right hcd.le]; linarith only [hy.2, hd', hδ]
    refine ⟨fun p hp ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨xc, hxc, hx_in⟩ := hclamp_x p.1 hp.1
      obtain ⟨yc, hyc, hy_in⟩ := hclamp_y p.2 hp.2
      exact hR_nbhd (xc, yc) ⟨hxc, hyc⟩ ⟨hx_in, hy_in⟩
    · obtain ⟨xc, hxc, hx_in⟩ := hclamp_x x hx
      exact hI_nbhd xc hxc hx_in
    · obtain ⟨yc, hyc, hy_in⟩ := hclamp_y y hy
      exact hJ_nbhd yc hyc hy_in
  have hφ_deriv_bds : ∀ {x₀ r_box : ℝ}, 0 < r_box → r_box ≤ δ →
      a - δ ≤ x₀ - r_box → x₀ + r_box ≤ b + δ → ‖deriv φ x₀‖ ≤ B_K' →
      (∀ r ∈ Icc (x₀ - r_box) (x₀ + r_box), ‖deriv φ r‖ ≤ L_trace) ∧
      (∀ r ∈ Icc (x₀ - r_box) (x₀ + r_box), ‖deriv (deriv φ) r‖ ≤ L_trace) := by
    intro x₀ r_box hr_pos hr_le hlo hhi hdx0
    have hsub00 : Icc (x₀ - r_box) (x₀ + r_box) ⊆ Icc (a - 2 * δ_00) (b + 2 * δ_00) :=
      Icc_subset_Icc (by linarith only [hlo, hδ_le_00, hδ]) (by linarith only [hhi, hδ_le_00, hδ])
    have hbd2 : ∀ r ∈ Icc (x₀ - r_box) (x₀ + r_box), ‖deriv (deriv φ) r‖ ≤ B_2 := fun r hr ↦
      (hMφ2 r (hsub00 hr)).trans ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ (hbd2 r hr).trans (hB2_le_G2.trans hG2_le_Lt)⟩
    have hle := (convex_Icc (x₀ - r_box) (x₀ + r_box)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ ((hφ'_cd.contDiffAt (hI₀.mem_nhds (hI_00 (hsub00 ht)))).differentiableAt
        one_ne_zero).hasDerivAt.hasDerivWithinAt)
      hbd2 ⟨by linarith only [hr_pos], by linarith only [hr_pos]⟩ hr
    have hdist : ‖r - x₀‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith only [hr.1, hr.2, hr_le, hδ_le_1]
    have hnorm : ‖deriv φ r‖ ≤ ‖deriv φ r - deriv φ x₀‖ + ‖deriv φ x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (deriv φ r - deriv φ x₀) (deriv φ x₀)
    have hmul : B_2 * ‖r - x₀‖ ≤ B_2 := by
      calc B_2 * ‖r - x₀‖ ≤ B_2 * 1 := mul_le_mul_of_nonneg_left hdist hB2
        _ = B_2 := mul_one B_2
    dsimp [L_trace]; linarith only [hnorm, hle, hmul, hdx0, hB2_le_G2, hMH]
  have hψ_deriv2_bd : ∀ {y₀ r_box : ℝ},
      c - δ ≤ y₀ - r_box → y₀ + r_box ≤ d + δ →
      ∀ l ∈ Icc (y₀ - r_box) (y₀ + r_box), ‖deriv (deriv ψ) l‖ ≤ L_trace := by
    intro y₀ r_box hlo hhi l hl
    have hl00 : l ∈ Icc (c - 2 * δ_00) (d + 2 * δ_00) :=
      ⟨by linarith only [hl.1, hlo, hδ_le_00, hδ], by linarith only [hl.2, hhi, hδ_le_00, hδ]⟩
    exact ((hMψ2 l hl00).trans ((le_max_left _ _).trans (le_max_right _ _))).trans
      (hB2_le_G2.trans hG2_le_Lt)
  have hgood_collar : ∀ {a' b' c' d' : ℝ} {u : ℝ × ℝ → E},
      r₀ ∈ Ioo a' b' → l₀ ∈ Ioo c' d' →
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      ContDiffOn ℝ m u (Ioo a' b' ×ˢ Ioo c' d') →
      IsNonlinearGoursatSolOn H u (Ioo a' b' ×ˢ Ioo c' d') →
      (∀ r ∈ Ioo a' b', u (r, l₀) = φ r) → (∀ l ∈ Ioo c' d', u (r₀, l) = ψ l) →
      ∀ q ∈ Ioo a' b' ×ˢ Ioo c' d',
        (∃ z₀ ∈ R ×ˢ K_D,
          (q, u q, partialFst u q, partialSnd u q) ∈ Metric.ball z₀ (ρ / 2)) ∧
        ‖partialFst u q‖ ≤ B_K' ∧ ‖partialSnd u q‖ ≤ B_K' ∧
        ‖partialFst (partialFst u) q‖ ≤ G_2 ∧ ‖partialSnd (partialSnd u) q‖ ≤ G_2 := by
    intro a' b' c' d' u hr' hl' ha' hb' hc' hd' hcm hsol hh hv q hq
    obtain ⟨hOm, hI, hJ⟩ := hcollar_Icc ha' hb' hc' hd'
    exact hcollar_ball_and_G2 hr' hl' ha' hb' hc' hd'
      ((Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hOm)
      (Ioo_subset_Icc_self.trans hI) (Ioo_subset_Icc_self.trans hJ) hcm hsol hh hv q hq
  have hdx0_init : ‖deriv φ r₀‖ ≤ B_K' :=
    (hMK_v _ hinit_K).trans (by dsimp [B_K', B_K]; linarith only [hρ])
  exact rectContinuation_extend_2d (R := R) hab hr₀ hl₀ hδ hρ hBK'_le_Lt hG2_le_Lt hI₀ hI_sub hJ₀
    hJ_sub hφ hψ hcompat ⟨⟨hr₀, hl₀⟩, hinit_K⟩ hdx0_init hcollar_Icc hφ_deriv_bds hψ_deriv2_bd
    hbox_solve huniq_ball hgood_collar

section Witnesses

/-- Concrete smooth witness: `u (r, l) = r * l` solves `∂_l ∂_r u = 1`
(`H = fun _ _ _ _ ↦ 1`) on `ℝ × ℝ`. -/
theorem isNonlinearGoursatSolOn_mul_witness :
    IsNonlinearGoursatSolOn (fun _ _ _ _ ↦ (1 : ℝ)) (fun p : ℝ × ℝ ↦ p.1 * p.2) Set.univ := by
  refine ⟨(contDiff_fst.mul contDiff_snd).contDiffOn, fun p _ ↦ ?_⟩
  have hfst : partialFst (fun q : ℝ × ℝ ↦ q.1 * q.2) = fun q : ℝ × ℝ ↦ q.2 := by
    ext q
    rw [partialFst_def]
    simp
  rw [hfst, partialSnd_def]
  simp

/-- Concrete Riccati-type nonlinear Goursat witness: `u (r, l) = r + l` solves
`∂_l ∂_r u = u ^ 2 - (r + l) ^ 2 + (∂_l u - ∂_r u)` on `ℝ × ℝ`. -/
theorem isNonlinearGoursatSolOn_riccati_witness :
    IsNonlinearGoursatSolOn
      (fun p u v w ↦ u ^ 2 - (p.1 + p.2) ^ 2 + (w - v))
      (fun p : ℝ × ℝ ↦ p.1 + p.2) Set.univ := by
  refine ⟨(contDiff_fst.add contDiff_snd).contDiffOn, fun p _ ↦ ?_⟩
  have hfst : partialFst (fun q : ℝ × ℝ ↦ q.1 + q.2) = fun _ ↦ (1 : ℝ) := by
    ext q
    rw [partialFst_def]
    simp
  have hsnd : partialSnd (fun q : ℝ × ℝ ↦ q.1 + q.2) p = 1 := by
    rw [partialSnd_def]
    simp
  rw [hfst, hsnd, partialSnd_const]
  ring

/-- Non-solution witness: `u (r, l) = r * l` does NOT solve `∂_l ∂_r u = 0` on `Set.univ`. -/
theorem not_isNonlinearGoursatSolOn_riccati_witness :
    ¬ IsNonlinearGoursatSolOn (fun _ _ _ _ ↦ (0 : ℝ)) (fun p : ℝ × ℝ ↦ p.1 * p.2) Set.univ := by
  intro hsol
  have h0 := hsol.2 (0, 0) (Set.mem_univ _)
  have hfst : partialFst (fun q : ℝ × ℝ ↦ q.1 * q.2) = fun q : ℝ × ℝ ↦ q.2 := by
    ext q
    rw [partialFst_def]
    simp
  rw [hfst, partialSnd_def] at h0
  have h1 : deriv (fun y : ℝ ↦ y) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
  linarith

/-- Non-vacuity conjunction witness on `ℝ × ℝ`: `IsNonlinearGoursatSolOn` is neither trivially true
nor trivially false. -/
theorem exists_isNonlinearGoursatSolOn_and_not :
    (∃ (H : ℝ × ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ × ℝ → ℝ),
      IsNonlinearGoursatSolOn H u (Set.univ : Set (ℝ × ℝ))) ∧
    (∃ (H : ℝ × ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ × ℝ → ℝ),
      ¬ IsNonlinearGoursatSolOn H u (Set.univ : Set (ℝ × ℝ))) :=
  ⟨⟨_, _, isNonlinearGoursatSolOn_mul_witness⟩,
   ⟨_, _, not_isNonlinearGoursatSolOn_riccati_witness⟩⟩

end Witnesses

end NonlinearContinuation

end TauCeti.PDE

end
