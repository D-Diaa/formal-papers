/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Bifurcation.LienardDulacHopf.LienardEnergyFlow

import PaperLib.Dynamics.Bifurcation.LienardDulacHopf.BendixsonDulacAnnulus
import PaperLib.Dynamics.Bifurcation.LienardDulacHopf.LienardPoincareBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Liénard–Filippov Limit-Cycle Existence, Uniqueness, and Global Orbital Attraction

This module proves the Liénard–Filippov limit-cycle existence, orbit-image uniqueness, and global
orbital attraction theorems on `ℝ × ℝ`, together with the Van der Pol specialization and
Bendixson–Dulac exclusion under strictly monotone damping, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Dynamics.Bifurcation.lienardSystem_filippovEnergy_uniqueLimitCycle`: Levinson–Smith
  trapping interval, nonconstant periodic orbit `γ_star` with half-period odd symmetry,
  uniqueness `Set.range γ = Set.range γ_star` among all nonconstant periodic orbits, and global
  orbital attraction for every initial state `p₀ ≠ (0, 0)`.
* `PaperLib.Dynamics.Bifurcation.vanDerPol_uniqueLimitCycle`: specialization to the Van der Pol
  oscillator $\dot{x} = y - \mu(x^3 / 3 - x)$, $\dot{y} = -x$ for every `μ > 0`.
* `PaperLib.Dynamics.Bifurcation.lienard_noPeriodicOrbit_of_damping_mono_pos`: Bendixson–Dulac
  nonexistence of periodic orbits on open convex planar domains when `F` is strictly monotone or
  strictly antitone.

## References

* I. Bendixson, *Sur les courbes définies par des équations différentielles* (1901), Acta
  Mathematica.
* A. Liénard, *Étude des oscillations entretenues* (1928), Revue Générale de l'Électricité.
* H. Dulac, *Recherche des cycles limites* (1937), Comptes Rendus Hebdomadaires des Séances de
  l'Académie des Sciences.
* N. Levinson and O. K. Smith, *A general equation for relaxation oscillations* (1942), Duke
  Mathematical Journal 9, 382-403.
* A. F. Filippov, *Sufficient conditions for the existence of stable limit cycles for second order
  equations* (1952), Matematicheskii Sbornik (N.S.).
* L. Perko, *Differential Equations and Dynamical Systems* (2001), Texts in Applied Mathematics 7,
  Chapter 3, Sections 3.8-3.9, ISBN 978-0-387-95116-4.
* C. Chicone, *Ordinary Differential Equations with Applications* (2006), Texts in Applied
  Mathematics 34, Chapter 1 and Chapter 2, ISBN 978-0-387-30769-5.

## Tags

Liénard system, limit cycle, Van der Pol oscillator, Poincaré return map, Bendixson–Dulac
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace PaperLib.Dynamics.Bifurcation

open _root_.Analysis.DelayKrasovskiiLienard
  (IsLienardLimitCycleSystem isLienardLimitCycleSystem_vanDerPol
   lienardPlaneVectorField lienardPlaneVectorField_neg
   hasFDerivAt_lienardPlaneVectorField contDiff_lienardPlaneVectorField
   lienardFlowMap lienardFlowMap_zero lienardFlowMap_add
   lienardFlowMap_neg_state lienardFlowMap_zero_state
   hasDerivAt_lienardFlowMap eqOn_lienardFlowMap_of_hasDerivWithinAt
   continuousOn_lienardFlowMap
   lienardHalfReturnTime lienardPoincareReturn lienardHalfReturnMaxX
   lienardHalfReturn_spec lienardHalfReturn_returnTime_exists
   lienardHalfReturn_turnTime_exists lienardPoincareReturn_pos
   continuousOn_lienardPoincareReturn continuousOn_lienardHalfReturnTime
   lt_lienardPoincareReturn_of_maxX_le lt_lienardPoincareReturn_of_lt_sqrt
   strictMonoOn_lienardPoincareReturn
   lienardPoincareReturn_energyDecrement_strictAnti
   lienardPoincareReturn_lt_of_large
   planarWeightedDiv planarWeightedDiv_eq_of_differentiableAt
   bendixsonDulac_noPeriodicOrbit_simplyConnected)

section UniqueLimitCycle

private lemma lienardFlowMap_neg_yAxis {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {y t : ℝ} (ht : 0 ≤ t) :
    lienardFlowMap F g t (0, -y) = -lienardFlowMap F g t (0, y) := by
  rw [show ((0 : ℝ), -y) = -(0, y) by ext <;> simp, lienardFlowMap_neg_state hsys _ ht]

private lemma periodic_add_nat_mul {α : Type*} {f : ℝ → α} {T : ℝ}
    (hf : Function.Periodic f T) (t : ℝ) (n : ℕ) :
    f (t + (n : ℝ) * T) = f t := by
  simpa [nsmul_eq_mul] using hf.nsmul n t

private lemma halfReturn_even_step {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    let t₂ := lienardHalfReturnTime F g y₀
    0 < t₂ ∧
      lienardFlowMap F g (t₂ + lienardHalfReturnTime F g (lienardPoincareReturn F g y₀)) (0, y₀) =
        (0, lienardPoincareReturn F g (lienardPoincareReturn F g y₀)) := by
  obtain ⟨_, ht₂_mem, _, _, _, _, _, _, _, _, hret, hP_pos⟩ :=
    lienardHalfReturn_spec hsys hy₀
  have ht₂_pos : 0 < lienardHalfReturnTime F g y₀ := ht₂_mem.1.trans ht₂_mem.2
  obtain ⟨_, ht₂'_mem, _, _, _, _, _, _, _, _, hret', _⟩ :=
    lienardHalfReturn_spec hsys hP_pos
  have ht₂'_pos : 0 < lienardHalfReturnTime F g (lienardPoincareReturn F g y₀) :=
    ht₂'_mem.1.trans ht₂'_mem.2
  refine ⟨ht₂_pos, ?_⟩
  rw [add_comm, lienardFlowMap_add hsys (0, y₀) ht₂'_pos.le ht₂_pos.le, hret,
    lienardFlowMap_neg_yAxis hsys ht₂'_pos.le, hret']
  ext <;> simp

private lemma hit_pos_y_axis_of_ne_zero {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ≠ (0, 0)) :
    ∃ t₀ ≥ 0, ∃ y₀ > 0, lienardFlowMap F g t₀ p₀ = (0, y₀) := by
  have hit_right_neg : ∀ {q : ℝ × ℝ}, 0 < q.1 →
      ∃ t > 0, ∃ y > 0, lienardFlowMap F g t q = (0, -y) := by
    intro q hqx
    have hneg_exit : ∀ {r : ℝ × ℝ}, 0 < r.1 → r.2 ≤ F r.1 →
        ∃ s > 0, ∃ y > 0, lienardFlowMap F g s r = (0, -y) := by
      intro r hrx hry
      obtain ⟨s, hs_pos, hx0, hy0, _⟩ := lienardHalfReturn_returnTime_exists hsys hrx hry
      exact ⟨s, hs_pos, -(lienardFlowMap F g s r).2, neg_pos.mpr hy0, Prod.ext hx0 (by ring)⟩
    rcases le_or_gt q.2 (F q.1) with hle | hgt
    · exact hneg_exit hqx hle
    · obtain ⟨t₁, ht₁, ht₁_eq, _, _, _, hx₁_pos⟩ :=
        lienardHalfReturn_turnTime_exists hsys hqx.le hgt
      obtain ⟨s, hs, y, hy, hpt⟩ := hneg_exit hx₁_pos ht₁_eq.le
      refine ⟨s + t₁, by positivity, y, hy, ?_⟩
      rw [lienardFlowMap_add hsys q hs.le ht₁.le, hpt]
  rcases lt_trichotomy 0 p₀.1 with hpos | hx0 | hneg
  · obtain ⟨s₁, hs₁, y₁, hy₁, hpt₁⟩ := hit_right_neg hpos
    obtain ⟨_, ht₂_mem, _, _, _, _, _, _, _, _, hret, hP_pos⟩ :=
      lienardHalfReturn_spec hsys hy₁
    have ht₂_pos : 0 < lienardHalfReturnTime F g y₁ := ht₂_mem.1.trans ht₂_mem.2
    refine ⟨lienardHalfReturnTime F g y₁ + s₁, by positivity, lienardPoincareReturn F g y₁,
      hP_pos, ?_⟩
    rw [lienardFlowMap_add hsys p₀ ht₂_pos.le hs₁.le, hpt₁,
      lienardFlowMap_neg_yAxis hsys ht₂_pos.le, hret]
    ext <;> simp
  · rcases lt_trichotomy 0 p₀.2 with hy_pos | hy0 | hy_neg
    · exact ⟨0, le_rfl, p₀.2, hy_pos, by rw [lienardFlowMap_zero]; exact Prod.ext hx0.symm rfl⟩
    · exact absurd (Prod.ext hx0.symm hy0.symm) hp₀
    · let y₀ : ℝ := -p₀.2
      have hy₀ : 0 < y₀ := neg_pos.mpr hy_neg
      obtain ⟨_, ht₂_mem, _, _, _, _, _, _, _, _, hret, hP_pos⟩ :=
        lienardHalfReturn_spec hsys hy₀
      have ht₂_pos : 0 < lienardHalfReturnTime F g y₀ := ht₂_mem.1.trans ht₂_mem.2
      refine ⟨lienardHalfReturnTime F g y₀, ht₂_pos.le, lienardPoincareReturn F g y₀, hP_pos, ?_⟩
      have hp₀_eq : p₀ = (0, -y₀) := Prod.ext (by simp [hx0.symm]) (by simp [y₀])
      rw [hp₀_eq, lienardFlowMap_neg_yAxis hsys ht₂_pos.le, hret]
      ext <;> simp
  · obtain ⟨t₁, ht₁, y₁, hy₁, hpt₁⟩ := hit_right_neg (q := -p₀) (neg_pos.mpr hneg)
    refine ⟨t₁, ht₁.le, y₁, hy₁, ?_⟩
    rw [show p₀ = -(-p₀) by simp, lienardFlowMap_neg_state hsys _ ht₁.le, hpt₁]
    ext <;> simp

private lemma periodic_orbit_of_poincare_fixed {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) {y_star : ℝ} (hy : 0 < y_star)
    (hfix : lienardPoincareReturn F g y_star = y_star) :
    let t₂ := lienardHalfReturnTime F g y_star
    let T := 2 * t₂
    let γ_star : ℝ → ℝ × ℝ := fun t ↦ lienardFlowMap F g (Int.fract (t / T) * T) (0, y_star)
    0 < T ∧ Function.Periodic γ_star T ∧ (¬ ∃ c, ∀ t, γ_star t = c) ∧
      (γ_star 0).1 = 0 ∧ 0 < (γ_star 0).2 ∧
      (∀ t, γ_star (t + T / 2) = -γ_star t) ∧
      (∀ t, HasDerivAt γ_star (lienardPlaneVectorField F g (γ_star t)) t) := by
  set t₂ := lienardHalfReturnTime F g y_star
  set T := 2 * t₂
  set γ_star : ℝ → ℝ × ℝ := fun t ↦ lienardFlowMap F g (Int.fract (t / T) * T) (0, y_star)
  obtain ⟨_, ht₂_mem, _, _, _, _, _, _, _, _, hret, _⟩ := lienardHalfReturn_spec hsys hy
  have ht₂_pos : 0 < t₂ := ht₂_mem.1.trans ht₂_mem.2
  have hT_pos : 0 < T := by dsimp [T]; linarith
  -- Step 1: Half-period flow reflection, periodicity, and initial point on the positive y-axis.
  have hhalf_flow : ∀ s ≥ 0,
      lienardFlowMap F g (s + t₂) (0, y_star) = -lienardFlowMap F g s (0, y_star) := by
    intro s hs
    rw [lienardFlowMap_add hsys (0, y_star) hs ht₂_pos.le, hret, hfix,
      lienardFlowMap_neg_yAxis hsys hs]
  have hper : Function.Periodic γ_star T := fun t ↦ by
    dsimp [γ_star]
    rw [add_div, div_self hT_pos.ne', Int.fract_add_one]
  have h0 : γ_star 0 = (0, y_star) := by
    dsimp [γ_star]; simp only [zero_div, Int.fract_zero, zero_mul, lienardFlowMap_zero]
  -- Step 2: Half-period odd symmetry and nonconstancy.
  have hsymm : ∀ t, γ_star (t + T / 2) = -γ_star t := fun t ↦ by
    have ht_eq : (t + T / 2) / T = t / T + 1 / 2 := by
      rw [add_div, show T / 2 / T = 1 / 2 by field_simp [hT_pos.ne']]
    rcases lt_or_ge (Int.fract (t / T)) (1 / 2) with hr | hr
    · have hf : Int.fract ((t + T / 2) / T) = Int.fract (t / T) + 1 / 2 := by
        rw [ht_eq, Int.fract_eq_iff]
        refine ⟨by linarith [Int.fract_nonneg (t / T)], by linarith,
          ⟨⌊t / T⌋, by linarith [Int.floor_add_fract (t / T)]⟩⟩
      have hs : 0 ≤ Int.fract (t / T) * T := mul_nonneg (Int.fract_nonneg _) hT_pos.le
      dsimp only [γ_star]; rw [hf]
      rw [show (Int.fract (t / T) + 1 / 2) * T = Int.fract (t / T) * T + t₂ by
        dsimp [T]; ring]
      exact hhalf_flow _ hs
    · have hf : Int.fract ((t + T / 2) / T) = Int.fract (t / T) - 1 / 2 := by
        rw [ht_eq, Int.fract_eq_iff]
        refine ⟨by linarith, by linarith [Int.fract_lt_one (t / T)],
          ⟨⌊t / T⌋ + 1, by push_cast; linarith [Int.floor_add_fract (t / T)]⟩⟩
      have hsub_nn : 0 ≤ Int.fract ((t + T / 2) / T) * T :=
        mul_nonneg (Int.fract_nonneg _) hT_pos.le
      have hrT : Int.fract (t / T) * T = Int.fract ((t + T / 2) / T) * T + t₂ := by
        rw [hf]; dsimp [T]; ring
      dsimp only [γ_star]; rw [hrT, hhalf_flow _ hsub_nn]; simp
  have hnc : ¬ ∃ c, ∀ t, γ_star t = c := fun ⟨c, hc⟩ ↦ by
    have h1 := hc 0; have h2 := hc (T / 2)
    rw [h0] at h1; rw [← zero_add (T / 2), hsymm 0, h0] at h2
    have hcy : c.2 = y_star := (Prod.mk.inj h1).2.symm
    have hcy' : (-((0 : ℝ), y_star)).2 = c.2 := (Prod.mk.inj h2).2
    dsimp at hcy'; linarith
  -- Step 3: Differentiability at boundary (`fract = 0`) and interior (`fract > 0`) times.
  have hderiv : ∀ t, HasDerivAt γ_star (lienardPlaneVectorField F g (γ_star t)) t := by
    intro t
    by_cases hr0 : Int.fract (t / T) = 0
    · have hfl : t = (⌊t / T⌋ : ℝ) * T := by
        have h := Int.floor_add_fract (t / T); rw [hr0, add_zero] at h
        rw [h]; field_simp [hT_pos.ne']
      have hopen : Ioo (t - t₂) (t + t₂) ∈ 𝓝 t :=
        Ioo_mem_nhds (by linarith) (by linarith)
      have hev : γ_star =ᶠ[𝓝 t] fun s ↦ -lienardFlowMap F g (s - t + t₂) (0, y_star) := by
        filter_upwards [hopen] with s hs
        rcases le_or_gt t s with hts | hst
        · have hfl_s : ⌊s / T⌋ = ⌊t / T⌋ := Int.floor_eq_iff.mpr
            ⟨by rw [le_div_iff₀ hT_pos, ← hfl]; exact hts,
             by rw [div_lt_iff₀ hT_pos]; linarith [hs.2, show T = 2 * t₂ from rfl]⟩
          have hfr_s : Int.fract (s / T) * T = s - t := by
            rw [Int.fract, hfl_s, sub_mul, div_mul_cancel₀ _ hT_pos.ne', ← hfl]
          have hs0 : 0 ≤ s - t := sub_nonneg.mpr hts
          dsimp only [γ_star]; rw [hfr_s, hhalf_flow _ hs0, neg_neg]
        · have hfl_s : ⌊s / T⌋ = ⌊t / T⌋ - 1 := Int.floor_eq_iff.mpr
            ⟨by rw [le_div_iff₀ hT_pos]; push_cast
                linarith [hs.1, hfl, show T = 2 * t₂ from rfl],
             by rw [div_lt_iff₀ hT_pos]; push_cast; linarith [hst, hfl]⟩
          have hfr_s : Int.fract (s / T) * T = (s - t + t₂) + t₂ := by
            rw [Int.fract, hfl_s]; push_cast
            rw [sub_mul, sub_mul, div_mul_cancel₀ _ hT_pos.ne', one_mul, ← hfl]; dsimp [T]; ring
          have hs0 : 0 ≤ s - t + t₂ := by linarith [hs.1]
          dsimp only [γ_star]; rw [hfr_s, hhalf_flow _ hs0]
      have hd_in : HasDerivAt (fun s ↦ s - t + t₂) 1 t := by
        simpa using ((hasDerivAt_id t).sub_const t).add_const t₂
      have hd_base := hasDerivAt_lienardFlowMap hsys (0, y_star) ht₂_pos
      rw [show t₂ = t - t + t₂ by ring] at hd_base
      have hd_flow : HasDerivAt (fun s ↦ lienardFlowMap F g (s - t + t₂) (0, y_star))
          (lienardPlaneVectorField F g (lienardFlowMap F g t₂ (0, y_star))) t := by
        simpa only [Function.comp_def, one_smul, sub_self, zero_add] using hd_base.scomp t hd_in
      have hd_neg := hd_flow.fun_neg.congr_of_eventuallyEq hev
      have h1 : γ_star t = -lienardFlowMap F g t₂ (0, y_star) := by
        simpa [sub_self, zero_add] using hev.eq_of_nhds
      have hval : lienardFlowMap F g t₂ (0, y_star) = -γ_star t := by rw [h1, neg_neg]
      rw [hval, lienardPlaneVectorField_neg hsys.odd_F hsys.odd_g, neg_neg] at hd_neg
      exact hd_neg
    · have hr_pos : 0 < Int.fract (t / T) := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hr0)
      have hr_lt : Int.fract (t / T) < 1 := Int.fract_lt_one _
      set k : ℤ := ⌊t / T⌋
      have hk1 : (k : ℝ) * T < t := by
        have := Int.floor_add_fract (t / T)
        rw [← lt_div_iff₀ hT_pos]; linarith
      have hk2 : t < ((k : ℝ) + 1) * T := by
        have := Int.floor_add_fract (t / T)
        rw [← div_lt_iff₀ hT_pos]; linarith
      have hopen : Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T) ∈ 𝓝 t := Ioo_mem_nhds hk1 hk2
      have hev : γ_star =ᶠ[𝓝 t] fun s ↦ lienardFlowMap F g (s - (k : ℝ) * T) (0, y_star) := by
        filter_upwards [hopen] with s hs
        have hfl_s : ⌊s / T⌋ = k := Int.floor_eq_iff.mpr
          ⟨by rw [le_div_iff₀ hT_pos]; exact hs.1.le,
           by rw [div_lt_iff₀ hT_pos]; exact hs.2⟩
        dsimp only [γ_star]
        rw [Int.fract, hfl_s]
        congr 1; field_simp [hT_pos.ne']
      have hd_in : HasDerivAt (fun s ↦ s - (k : ℝ) * T) 1 t := by
        simpa using (hasDerivAt_id t).sub_const ((k : ℝ) * T)
      have hd_flow : HasDerivAt (fun s ↦ lienardFlowMap F g (s - (k : ℝ) * T) (0, y_star))
          (lienardPlaneVectorField F g (lienardFlowMap F g (t - (k : ℝ) * T) (0, y_star))) t := by
        simpa only [Function.comp_def, one_smul] using
          (hasDerivAt_lienardFlowMap hsys (0, y_star) (sub_pos.mpr hk1)).scomp t hd_in
      have hval : γ_star t = lienardFlowMap F g (t - (k : ℝ) * T) (0, y_star) := hev.eq_of_nhds
      rw [← hval] at hd_flow
      exact hd_flow.congr_of_eventuallyEq hev
  exact ⟨hT_pos, hper, hnc, by simp, by simp [hy], hsymm, hderiv⟩

private lemma poincare_step_of_fixed {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {y_star : ℝ} (hy_star : 0 < y_star) (hfix : lienardPoincareReturn F g y_star = y_star) :
    (∀ y ∈ Ioo 0 y_star,
      y < lienardPoincareReturn F g y ∧ lienardPoincareReturn F g y < y_star) ∧
    (∀ y > y_star, y_star < lienardPoincareReturn F g y ∧ lienardPoincareReturn F g y < y) := by
  obtain ⟨a, ha, hneg, hpos, _⟩ := hsys.exists_damping_zero
  have hFa : F a = 0 := hsys.dampingZero_val ha hneg hpos
  have hmax_star : a < lienardHalfReturnMaxX F g y_star := by
    by_contra hle
    have := lt_lienardPoincareReturn_of_maxX_le hsys hneg hFa hy_star (not_lt.mp hle)
    linarith
  refine ⟨fun y hy ↦ ⟨?_, ?_⟩, fun y hy ↦ ⟨?_, ?_⟩⟩
  · rcases le_or_gt (lienardHalfReturnMaxX F g y) a with hle | hgt
    · exact lt_lienardPoincareReturn_of_maxX_le hsys hneg hFa hy.1 hle
    · have hdec := lienardPoincareReturn_energyDecrement_strictAnti hsys ha hFa hy.1 hgt hy.2
      have hsq : y ^ 2 < lienardPoincareReturn F g y ^ 2 := by rw [hfix] at hdec; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (lienardPoincareReturn_pos hsys hy.1).le
        (by simpa [sq] using hsq)
  · rw [← hfix]; exact strictMonoOn_lienardPoincareReturn hsys hy.1 hy_star hy.2
  · rw [← hfix]; exact strictMonoOn_lienardPoincareReturn hsys hy_star (hy_star.trans hy) hy
  · have hdec := lienardPoincareReturn_energyDecrement_strictAnti hsys ha hFa hy_star hmax_star hy
    have hsq : lienardPoincareReturn F g y ^ 2 < y ^ 2 := by rw [hfix] at hdec; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (hy_star.trans hy).le (by simpa [sq] using hsq)

private lemma poincare_iterate_tendsto {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {y_star y₀ : ℝ} (hy_star : 0 < y_star) (hfix : lienardPoincareReturn F g y_star = y_star)
    (hy₀ : 0 < y₀) :
    Tendsto (fun n : ℕ ↦ (lienardPoincareReturn F g)^[n] y₀) atTop (𝓝 y_star) := by
  set P := lienardPoincareReturn F g
  set u : ℕ → ℝ := fun n ↦ P^[n] y₀
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by
    induction n with
    | zero => exact hy₀
    | succ n ih => simpa [u, Function.iterate_succ_apply'] using lienardPoincareReturn_pos hsys ih
  obtain ⟨hlo, hhi⟩ := poincare_step_of_fixed hsys hy_star hfix
  have hlim_fixed : ∀ L > 0, Tendsto u atTop (𝓝 L) → L = y_star := fun L hL hlim ↦ by
    have hcont : ContinuousAt P L :=
      (continuousOn_lienardPoincareReturn hsys L hL).continuousAt (isOpen_Ioi.mem_nhds hL)
    have hlim' : Tendsto (fun n ↦ u (n + 1)) atTop (𝓝 L) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hlimP : Tendsto (fun n ↦ P (u n)) atTop (𝓝 (P L)) := hcont.tendsto.comp hlim
    have hPL : P L = L := tendsto_nhds_unique hlimP
      (by simpa [u, Function.iterate_succ_apply'] using hlim')
    rcases lt_trichotomy L y_star with hlt | rfl | hgt
    · linarith [(hlo L ⟨hL, hlt⟩).1]
    · rfl
    · linarith [(hhi L hgt).2]
  rcases lt_trichotomy y₀ y_star with hlt | rfl | hgt
  · have hstep : ∀ n : ℕ, u n < u (n + 1) ∧ u n < y_star := fun n ↦ by
      induction n with
      | zero => exact ⟨(hlo y₀ ⟨hy₀, hlt⟩).1, hlt⟩
      | succ n ih =>
        have h1 : u (n + 1) < y_star := by
          simpa [u, Function.iterate_succ_apply'] using (hlo (u n) ⟨hu_pos n, ih.2⟩).2
        have h2 := (hlo (u (n + 1)) ⟨hu_pos (n + 1), h1⟩).1
        exact ⟨by simpa [u, Function.iterate_succ_apply'] using h2, h1⟩
    have hmono : Monotone u := monotone_nat_of_le_succ fun n ↦ (hstep n).1.le
    have hbdd : BddAbove (Set.range u) := ⟨y_star, by rintro _ ⟨n, rfl⟩; exact (hstep n).2.le⟩
    have hconv := tendsto_atTop_ciSup hmono hbdd
    exact hlim_fixed (⨆ n, u n) (hy₀.trans_le (le_ciSup hbdd 0)) hconv ▸ hconv
  · have hu_eq : ∀ n : ℕ, P^[n] y₀ = y₀ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
    change Tendsto (fun n : ℕ ↦ P^[n] y₀) atTop (𝓝 y₀)
    simp_rw [hu_eq]; exact tendsto_const_nhds
  · have hstep : ∀ n : ℕ, u (n + 1) < u n ∧ y_star < u n := fun n ↦ by
      induction n with
      | zero => exact ⟨(hhi y₀ hgt).2, hgt⟩
      | succ n ih =>
        have h1 : y_star < u (n + 1) := by
          simpa [u, Function.iterate_succ_apply'] using (hhi (u n) ih.2).1
        have h2 := (hhi (u (n + 1)) h1).2
        exact ⟨by simpa [u, Function.iterate_succ_apply'] using h2, h1⟩
    have hanti : Antitone u := antitone_nat_of_succ_le fun n ↦ (hstep n).1.le
    have hbdd : BddBelow (Set.range u) := ⟨y_star, by rintro _ ⟨n, rfl⟩; exact (hstep n).2.le⟩
    have hconv := tendsto_atTop_ciInf hanti hbdd
    exact hlim_fixed (⨅ n, u n) (hy_star.trans_le (le_ciInf fun n ↦ (hstep n).2.le)) hconv ▸ hconv

private lemma crossing_times_seq {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ StrictMono τ ∧
      (∀ n : ℕ, lienardFlowMap F g (τ n) (0, y₀) =
        (0, (lienardPoincareReturn F g)^[2 * n] y₀)) ∧
      (∀ n : ℕ, τ (n + 1) - τ n =
        lienardHalfReturnTime F g ((lienardPoincareReturn F g)^[2 * n] y₀) +
        lienardHalfReturnTime F g (lienardPoincareReturn F g
          ((lienardPoincareReturn F g)^[2 * n] y₀))) := by
  let P := lienardPoincareReturn F g
  have hP_pos : ∀ n : ℕ, 0 < P^[n] y₀ := fun n ↦ by
    induction n with
    | zero => exact hy₀
    | succ n ih => simpa [Function.iterate_succ_apply'] using lienardPoincareReturn_pos hsys ih
  let step : ℕ → ℝ := fun n ↦
    lienardHalfReturnTime F g (P^[2 * n] y₀) +
    lienardHalfReturnTime F g (P (P^[2 * n] y₀))
  let τ : ℕ → ℝ := Nat.rec 0 (fun n acc ↦ acc + step n)
  have hstep_pos : ∀ n : ℕ, 0 < step n := fun n ↦ by
    have h1 := (halfReturn_even_step hsys (hP_pos (2 * n))).1
    have h2 := (halfReturn_even_step hsys
      (lienardPoincareReturn_pos hsys (hP_pos (2 * n)))).1
    exact add_pos h1 h2
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun n ↦ by
    change τ n < τ n + step n; linarith [hstep_pos n]
  have hτ_nn : ∀ n : ℕ, 0 ≤ τ n := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => change 0 ≤ τ n + step n; linarith [hstep_pos n]
  refine ⟨τ, rfl, hτ_mono, fun n ↦ ?_, fun n ↦ by change τ n + step n - τ n = step n; ring⟩
  induction n with
  | zero => simp [τ]
  | succ n ih =>
    change lienardFlowMap F g (τ n + step n) (0, y₀) = (0, P^[2 * (n + 1)] y₀)
    rw [add_comm (τ n) (step n), lienardFlowMap_add hsys (0, y₀) (hstep_pos n).le (hτ_nn n),
      ih]
    have h2 := (halfReturn_even_step hsys (hP_pos (2 * n))).2
    rwa [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private lemma periodic_orbit_range_eq_of_poincare_fixed {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) {y_star T_star : ℝ}
    (hy_star : 0 < y_star) (hfix : lienardPoincareReturn F g y_star = y_star)
    (hT_pos : 0 < T_star) {γ_star : ℝ → ℝ × ℝ}
    (hper_star : Function.Periodic γ_star T_star)
    (hγ_star_flow : ∀ t ≥ 0, γ_star t = lienardFlowMap F g t (0, y_star))
    {γ : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T)
    (hnc : ¬ ∃ c, ∀ t, γ t = c)
    (hderiv : ∀ t, HasDerivAt γ (lienardPlaneVectorField F g (γ t)) t) :
    Set.range γ = Set.range γ_star := by
  -- Step 1: Nonconstancy forces γ 0 ≠ (0, 0), so γ hits the positive y-axis at some (t₀, y₀).
  have hγ_ne0 : γ 0 ≠ (0, 0) := fun h0 ↦ hnc ⟨(0, 0), fun t ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (-t / T)
    have hpos_t : 0 ≤ t + (n : ℝ) * T := by
      have := (div_lt_iff₀ hT).mp hn; linarith
    have hshift : EqOn (fun s ↦ γ s) (fun s ↦ lienardFlowMap F g s (0, 0)) (Ici 0) :=
      eqOn_lienardFlowMap_of_hasDerivWithinAt hsys h0
        (fun s _ ↦ (hderiv s).hasDerivWithinAt)
    have heq := hshift hpos_t
    dsimp only at heq
    rw [lienardFlowMap_zero_state hsys hpos_t, periodic_add_nat_mul hper] at heq
    exact heq⟩
  obtain ⟨t₀, ht₀, y₀, hy₀, hhit⟩ := hit_pos_y_axis_of_ne_zero hsys hγ_ne0
  have hγ_flow0 : ∀ s ≥ 0, γ s = lienardFlowMap F g s (γ 0) :=
    fun s hs ↦ eqOn_lienardFlowMap_of_hasDerivWithinAt hsys rfl
      (fun u _ ↦ (hderiv u).hasDerivWithinAt) hs
  have hγ_flow_t₀ : ∀ s ≥ 0, γ (t₀ + s) = lienardFlowMap F g s (0, y₀) := fun s hs ↦ by
    rw [hγ_flow0 (t₀ + s) (by linarith), add_comm t₀ s,
      lienardFlowMap_add hsys (γ 0) hs ht₀, hhit]
  -- Step 2: Compactness of [0, T] and P^[2n](y₀) → y_star yield γ(s_star) = (0, y_star).
  obtain ⟨τ, hτ0, hτ_mono, hτ_pt, _⟩ := crossing_times_seq hsys hy₀
  let s : ℕ → ℝ := fun n ↦ Int.fract ((t₀ + τ n) / T) * T
  have hs_mem : ∀ n : ℕ, s n ∈ Icc 0 T := fun n ↦
    ⟨mul_nonneg (Int.fract_nonneg _) hT.le,
     mul_le_of_le_one_left hT.le (Int.fract_lt_one _).le⟩
  obtain ⟨s_star, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hs_mem
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hγ_lim1 : Tendsto (fun k ↦ γ (s (φ k))) atTop (𝓝 (γ s_star)) :=
    hγ_cont.continuousAt.tendsto.comp hφ_lim
  have hγ_sn : ∀ n : ℕ, γ (s n) = (0, (lienardPoincareReturn F g)^[2 * n] y₀) := fun n ↦ by
    have hdiv : (t₀ + τ n) / T - ⌊(t₀ + τ n) / T⌋ = s n / T := by
      dsimp [s]; rw [Int.fract]; field_simp [hT.ne']
    have hdiff : t₀ + τ n = s n + (⌊(t₀ + τ n) / T⌋ : ℝ) * T := by
      have h1 : (s n / T + (⌊(t₀ + τ n) / T⌋ : ℝ)) * T = t₀ + τ n :=
        (eq_div_iff hT.ne').mp (by rw [← hdiv]; ring)
      rw [add_mul, div_mul_cancel₀ _ hT.ne'] at h1
      exact h1.symm
    have hper_eq : γ (s n + (⌊(t₀ + τ n) / T⌋ : ℝ) * T) = γ (s n) := by
      simpa [zsmul_eq_mul] using hper.zsmul ⌊(t₀ + τ n) / T⌋ (s n)
    have hτn : 0 ≤ τ n := by rw [← hτ0]; exact hτ_mono.monotone (Nat.zero_le n)
    rw [← hper_eq, ← hdiff, hγ_flow_t₀ (τ n) hτn]
    exact hτ_pt n
  have htend2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hy_lim := (poincare_iterate_tendsto hsys hy_star hfix hy₀).comp
    (htend2.comp hφ_mono.tendsto_atTop)
  have hγ_lim2 : Tendsto (fun k ↦ γ (s (φ k))) atTop (𝓝 (0, y_star)) := by
    simp_rw [hγ_sn]; exact tendsto_const_nhds.prodMk_nhds hy_lim
  have hγ_sstar : γ s_star = (0, y_star) := tendsto_nhds_unique hγ_lim1 hγ_lim2
  -- Step 3: Forward ODE uniqueness identifies shifted trajectories γ(s_star + u) = γ_star u.
  have hagree : ∀ u ≥ 0, γ (s_star + u) = γ_star u := fun u hu ↦ by
    have h1 : EqOn (fun r ↦ γ (s_star + r))
        (fun r ↦ lienardFlowMap F g r (0, y_star)) (Ici 0) :=
      eqOn_lienardFlowMap_of_hasDerivWithinAt hsys (by simpa using hγ_sstar)
        fun r _ ↦ by
          simpa only [Function.comp_def, zero_add, one_smul] using
            ((hderiv (s_star + r)).scomp r
              ((hasDerivAt_id' r).const_add s_star)).hasDerivWithinAt
    exact (h1 hu).trans (hγ_star_flow u hu).symm
  ext p; constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((s_star - t) / T)
    have hu : 0 ≤ t + (n : ℝ) * T - s_star := by
      have := (div_lt_iff₀ hT).mp hn; linarith
    refine ⟨t + (n : ℝ) * T - s_star, ?_⟩
    rw [← hagree _ hu, show s_star + (t + (n : ℝ) * T - s_star) = t + (n : ℝ) * T by ring,
      periodic_add_nat_mul hper]
  · rintro ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-t / T_star)
    have hu : 0 ≤ t + (n : ℝ) * T_star := by
      have := (div_lt_iff₀ hT_pos).mp hn; linarith
    refine ⟨s_star + (t + (n : ℝ) * T_star), ?_⟩
    rw [hagree _ hu, periodic_add_nat_mul hper_star]

private lemma tendsto_infDist_range_of_poincare_fixed {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) {y_star : ℝ}
    (hy_star : 0 < y_star) (hfix : lienardPoincareReturn F g y_star = y_star)
    {γ_star : ℝ → ℝ × ℝ}
    (hγ_star_flow : ∀ t ≥ 0, γ_star t = lienardFlowMap F g t (0, y_star))
    {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} (hp₀ : p₀ ≠ (0, 0)) (hγ0 : γ 0 = p₀)
    (hγ_deriv : ∀ t ≥ 0, HasDerivWithinAt γ (lienardPlaneVectorField F g (γ t)) (Ici 0) t) :
    Tendsto (fun t ↦ Metric.infDist (γ t) (Set.range γ_star)) atTop (𝓝 0) := by
  set t₂_star := lienardHalfReturnTime F g y_star
  set T_star := 2 * t₂_star
  have hT_pos : 0 < T_star := by
    obtain ⟨_, ht₂_mem, _⟩ := lienardHalfReturn_spec hsys hy_star
    have ht₂_pos : 0 < t₂_star := ht₂_mem.1.trans ht₂_mem.2
    dsimp [T_star]; linarith
  -- Step 1: Track crossings of the positive y-axis and return-time step convergence to T_star.
  have hγ_eq : ∀ t ≥ 0, γ t = lienardFlowMap F g t p₀ := fun t ht ↦
    eqOn_lienardFlowMap_of_hasDerivWithinAt hsys hγ0 hγ_deriv ht
  obtain ⟨t₀, ht₀, y₀, hy₀, hhit⟩ := hit_pos_y_axis_of_ne_zero hsys hp₀
  obtain ⟨τ, _, hτ_mono, hτ_pt, hτ_step⟩ := crossing_times_seq hsys hy₀
  have htend2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hy2n := (poincare_iterate_tendsto hsys hy_star hfix hy₀).comp htend2
  have hP_cont : ContinuousAt (lienardPoincareReturn F g) y_star :=
    (continuousOn_lienardPoincareReturn hsys y_star hy_star).continuousAt
      (isOpen_Ioi.mem_nhds hy_star)
  have ht2_cont : ContinuousAt (lienardHalfReturnTime F g) y_star :=
    (continuousOn_lienardHalfReturnTime hsys y_star hy_star).continuousAt
      (isOpen_Ioi.mem_nhds hy_star)
  have hstep_lim : Tendsto (fun n : ℕ ↦ τ (n + 1) - τ n) atTop (𝓝 T_star) := by
    have h1 : Tendsto (fun n : ℕ ↦
        lienardHalfReturnTime F g ((lienardPoincareReturn F g)^[2 * n] y₀))
        atTop (𝓝 t₂_star) := ht2_cont.tendsto.comp hy2n
    have h2 : Tendsto (fun n ↦
        lienardHalfReturnTime F g (lienardPoincareReturn F g
          ((lienardPoincareReturn F g)^[2 * n] y₀))) atTop (𝓝 t₂_star) := by
      have ht2' : ContinuousAt (lienardHalfReturnTime F g)
          (lienardPoincareReturn F g y_star) := by
        simpa [hfix] using ht2_cont
      simpa [hfix, Function.comp_def] using (ht2'.comp hP_cont).tendsto.comp hy2n
    simp_rw [hτ_step]
    simpa [T_star, two_mul] using h1.add h2
  -- Step 2: Uniform continuity of the flow map on the compact time-axis cylinder.
  have hφ_uc : UniformContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ lienardFlowMap F g q.1 q.2)
      (Icc (0 : ℝ) (2 * T_star) ×ˢ ({0} ×ˢ Icc (y_star / 2) (2 * y_star))) :=
    (isCompact_Icc.prod
      (isCompact_singleton.prod isCompact_Icc)).uniformContinuousOn_of_continuous
      ((continuousOn_lienardFlowMap hsys).mono fun q hq ↦ ⟨hq.1.1, mem_univ _⟩)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hφ_uc ε hε
  obtain ⟨N₁, hN₁⟩ :=
    Metric.tendsto_atTop.mp hy2n (min (y_star / 2) δ) (lt_min (by positivity) hδ)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hstep_lim (T_star / 2) (by positivity)
  let N : ℕ := max N₁ N₂
  -- Step 3: Unboundedness of τ places every large t ≥ t₀ + τ N in some [τ n, τ(n+1)).
  have hτ_top : Tendsto τ atTop atTop := by
    have hmin : ∀ n ≥ N, T_star / 2 ≤ τ (n + 1) - τ n := fun n hn ↦ by
      have := abs_lt.mp (by simpa [Real.dist_eq] using hN₂ n ((le_max_right _ _).trans hn))
      linarith
    have hlin : ∀ k : ℕ, τ N + (k : ℝ) * (T_star / 2) ≤ τ (N + k) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := hmin (N + k) (Nat.le_add_right N k)
        push_cast; rw [← Nat.add_assoc]; linarith
    rw [tendsto_atTop_atTop]; intro B
    obtain ⟨k, hk⟩ := exists_nat_gt ((B - τ N) / (T_star / 2))
    refine ⟨N + k, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hkm_bd := hlin (k + m)
    rw [← Nat.add_assoc] at hkm_bd
    have hmul : B - τ N < (k : ℝ) * (T_star / 2) := (div_lt_iff₀ (by positivity)).mp hk
    have hkm : (k : ℝ) * (T_star / 2) ≤ ((k + m : ℕ) : ℝ) * (T_star / 2) := by
      gcongr; exact Nat.cast_le.mpr (Nat.le_add_right k m)
    linarith
  -- Step 4: Bound dist (γ t) (γ_star s) < ε for s = t - t₀ - τ n ∈ [0, 2 * T_star].
  refine ⟨t₀ + τ N, fun t ht ↦ ?_⟩
  have ht_ge : τ N ≤ t - t₀ := by linarith
  have hex : ∃ k : ℕ, t - t₀ < τ k := (tendsto_atTop_atTop.mp hτ_top (t - t₀ + 1)).imp
    fun k hk ↦ by linarith [hk k le_rfl]
  classical
  let k : ℕ := Nat.find hex
  have hk_gt : t - t₀ < τ k := Nat.find_spec hex
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
    have hk0 := hk_gt; rw [h0] at hk0
    have hτN : τ 0 ≤ τ N := hτ_mono.monotone (Nat.zero_le N)
    linarith
  let n : ℕ := k - 1
  have hn_succ : n + 1 = k := Nat.sub_add_cancel hk_pos
  have hn_le : τ n ≤ t - t₀ := by
    by_contra hlt
    exact Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos) (not_le.mp hlt)
  have hn_N : N ≤ n := by
    by_contra hlt
    have h1 : τ k ≤ τ N := hτ_mono.monotone (by omega)
    linarith
  let s : ℝ := t - t₀ - τ n
  have hs_mem : s ∈ Icc 0 (2 * T_star) := by
    have hs0 : 0 ≤ s := sub_nonneg.mpr hn_le
    have hs1 : τ (n + 1) - τ n < 3 * T_star / 2 := by
      have := abs_lt.mp (by
        simpa [Real.dist_eq] using hN₂ n ((le_max_right _ _).trans hn_N))
      linarith
    have hs2 : s < τ (n + 1) - τ n := by rw [hn_succ]; dsimp [s]; linarith
    exact ⟨hs0, by linarith⟩
  have hyn_dist := hN₁ n ((le_max_left _ _).trans hn_N)
  rw [Real.dist_eq, abs_lt] at hyn_dist
  dsimp only [Function.comp_def] at hyn_dist
  have hyn_mem : (lienardPoincareReturn F g)^[2 * n] y₀ ∈ Icc (y_star / 2) (2 * y_star) :=
    ⟨by linarith [min_le_left (y_star / 2) δ], by linarith [min_le_left (y_star / 2) δ]⟩
  have hy_star_mem' : y_star ∈ Icc (y_star / 2) (2 * y_star) := ⟨by linarith, by linarith⟩
  have hdist_q : dist (s, ((0 : ℝ), (lienardPoincareReturn F g)^[2 * n] y₀))
      (s, ((0 : ℝ), y_star)) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Prod.dist_eq, dist_self,
      max_eq_right dist_nonneg, Real.dist_eq, abs_lt]
    dsimp only
    exact ⟨by linarith [min_le_right (y_star / 2) δ], by linarith [min_le_right (y_star / 2) δ]⟩
  have hflow_dist := hδ_unif (s, ((0 : ℝ), (lienardPoincareReturn F g)^[2 * n] y₀))
    ⟨hs_mem, ⟨mem_singleton _, hyn_mem⟩⟩
    (s, ((0 : ℝ), y_star)) ⟨hs_mem, ⟨mem_singleton _, hy_star_mem'⟩⟩ hdist_q
  dsimp only at hflow_dist
  have hγ_s : γ t = lienardFlowMap F g s (0, (lienardPoincareReturn F g)^[2 * n] y₀) := by
    rw [hγ_eq t (by linarith [ht_ge, hτ_mono.monotone (Nat.zero_le N)]),
      show t = s + (τ n + t₀) by dsimp [s]; ring,
      lienardFlowMap_add hsys p₀ hs_mem.1 (by linarith [hτ_mono.monotone (Nat.zero_le n)]),
      lienardFlowMap_add hsys p₀ (by linarith [hτ_mono.monotone (Nat.zero_le n)]) ht₀,
      hhit, hτ_pt n]
  have hinf := Metric.infDist_le_dist_of_mem
    (x := γ t) (y := γ_star s) (Set.mem_range.mpr ⟨s, rfl⟩)
  rw [← hγ_s, ← hγ_star_flow s hs_mem.1] at hflow_dist
  rw [dist_zero_right, Real.norm_of_nonneg Metric.infDist_nonneg]
  exact hinf.trans_lt hflow_dist

/-- **Main Liénard–Filippov Uniqueness and Global Orbital Attraction Theorem:**
Every $C^1$ Liénard system satisfying `IsLienardLimitCycleSystem F g` admits:
1. a Levinson–Smith trapping interval $0 < y_{\mathrm{in}} < y_{\mathrm{out}}$ with
   $y_{\mathrm{in}} < P(y_{\mathrm{in}})$ and $P(y_{\mathrm{out}}) < y_{\mathrm{out}}$;
2. a nonconstant periodic orbit $\gamma_*$ of period $T_* > 0$ starting on the positive $y$-axis
   with half-period odd symmetry $\gamma_*(t + T_* / 2) = -\gamma_*(t)$;
3. orbit-image uniqueness $\mathrm{range}\,\gamma = \mathrm{range}\,\gamma_*$ for every
   nonconstant periodic orbit $\gamma$; and
4. global orbital attraction $\mathrm{dist}(\gamma(t), \mathrm{range}\,\gamma_*) \to 0$ as
   $t \to +\infty$ for every global forward solution with $p_0 \neq (0, 0)$. -/
theorem lienardSystem_filippovEnergy_uniqueLimitCycle {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) :
    (∃ y_in y_out : ℝ, 0 < y_in ∧ y_in < y_out ∧
      y_in < lienardPoincareReturn F g y_in ∧ lienardPoincareReturn F g y_out < y_out) ∧
    (∃ (γ_star : ℝ → ℝ × ℝ) (T_star : ℝ), 0 < T_star ∧ Function.Periodic γ_star T_star ∧
      (¬ ∃ c, ∀ t, γ_star t = c) ∧ (γ_star 0).1 = 0 ∧ 0 < (γ_star 0).2 ∧
      (∀ t, γ_star (t + T_star / 2) = -γ_star t) ∧
      (∀ t, HasDerivAt γ_star (lienardPlaneVectorField F g (γ_star t)) t) ∧
      (∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T → Function.Periodic γ T → (¬ ∃ c, ∀ t, γ t = c) →
        (∀ t, HasDerivAt γ (lienardPlaneVectorField F g (γ t)) t) →
        Set.range γ = Set.range γ_star) ∧
      (∀ (p₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ), p₀ ≠ (0, 0) → γ 0 = p₀ →
        (∀ t ≥ 0, HasDerivWithinAt γ (lienardPlaneVectorField F g (γ t)) (Ici 0) t) →
        Tendsto (fun t ↦ Metric.infDist (γ t) (Set.range γ_star)) atTop (𝓝 0))) := by
  -- Step 1: Construct the Levinson–Smith trapping interval [y_in, Y] and IVT fixed point y_star.
  obtain ⟨a, ha, hneg, hpos, _⟩ := hsys.exists_damping_zero
  have hFa : F a = 0 := hsys.dampingZero_val ha hneg hpos
  have hG_pos : 0 < 2 * ∫ s in (0 : ℝ)..a, g s := by
    have := intervalIntegral.integral_pos ha hsys.contDiff_g.continuous.continuousOn
      (fun s hs ↦ (hsys.g_pos s hs.1).le) ⟨a / 2, ⟨by linarith, by linarith⟩,
        hsys.g_pos _ (half_pos ha)⟩
    linarith
  obtain ⟨Y, hY_pos, hY_lt⟩ := lienardPoincareReturn_lt_of_large hsys
  let y_in : ℝ := min (Real.sqrt (2 * ∫ s in (0 : ℝ)..a, g s) / 2) (Y / 2)
  have hy_in_pos : 0 < y_in := lt_min (by positivity) (by positivity)
  have hy_in_lt_sqrt : y_in < Real.sqrt (2 * ∫ s in (0 : ℝ)..a, g s) :=
    (min_le_left _ _).trans_lt (half_lt_self (Real.sqrt_pos.mpr hG_pos))
  have hy_in_lt_Y : y_in < Y := (min_le_right _ _).trans_lt (half_lt_self hY_pos)
  have hy_in_P := lt_lienardPoincareReturn_of_lt_sqrt hsys ha hFa hy_in_pos hy_in_lt_sqrt
  have hY_P := hY_lt Y le_rfl
  obtain ⟨y_star, hy_star_mem, hfix⟩ := intermediate_value_Ioo' hy_in_lt_Y.le
    (((continuousOn_lienardPoincareReturn hsys).sub continuousOn_id).mono
      fun _ hx ↦ hy_in_pos.trans_le hx.1)
    ⟨by rw [Pi.sub_apply]; exact sub_neg.mpr hY_P,
     by rw [Pi.sub_apply]; exact sub_pos.mpr hy_in_P⟩
  rw [Pi.sub_apply, sub_eq_zero] at hfix
  dsimp only [id] at hfix
  have hy_star_pos : 0 < y_star := hy_in_pos.trans hy_star_mem.1
  -- Step 2: Build the periodic orbit γ_star from the Poincaré fixed point y_star.
  obtain ⟨hT_pos, hper_star, hnc_star, h01, h02, hsymm_star, hderiv_star⟩ :=
    periodic_orbit_of_poincare_fixed hsys hy_star_pos hfix
  set t₂_star := lienardHalfReturnTime F g y_star
  set T_star := 2 * t₂_star
  set γ_star : ℝ → ℝ × ℝ := fun t ↦ lienardFlowMap F g (Int.fract (t / T_star) * T_star) (0, y_star)
  have hγ_star_flow : ∀ t ≥ 0, γ_star t = lienardFlowMap F g t (0, y_star) := fun t ht ↦
    eqOn_lienardFlowMap_of_hasDerivWithinAt hsys
      (by simp [γ_star, lienardFlowMap_zero])
      (fun s _ ↦ (hderiv_star s).hasDerivWithinAt) ht
  -- Step 3: Assemble trapping interval, γ_star, uniqueness, and global orbital attraction.
  refine ⟨⟨y_in, Y, hy_in_pos, hy_in_lt_Y, hy_in_P, hY_P⟩,
    ⟨γ_star, T_star, hT_pos, hper_star, hnc_star, h01, h02, hsymm_star, hderiv_star,
      fun γ T hT hper hnc hderiv ↦
        periodic_orbit_range_eq_of_poincare_fixed hsys hy_star_pos hfix hT_pos hper_star
          hγ_star_flow hT hper hnc hderiv,
      fun p₀ γ hp₀ hγ0 hγ_deriv ↦
        tendsto_infDist_range_of_poincare_fixed hsys hy_star_pos hfix hγ_star_flow
          hp₀ hγ0 hγ_deriv⟩⟩

end UniqueLimitCycle

/-! ### Van der Pol Specialization and Bendixson–Dulac Exclusion -/

section Applications

/-- Van der Pol unique limit cycle and global orbital attraction theorem for every $\mu > 0$. -/
theorem vanDerPol_uniqueLimitCycle {μ : ℝ} (hμ : 0 < μ) :
    (∃ y_in y_out : ℝ, 0 < y_in ∧ y_in < y_out ∧
      y_in < lienardPoincareReturn (fun x ↦ μ * (x ^ 3 / 3 - x)) id y_in ∧
      lienardPoincareReturn (fun x ↦ μ * (x ^ 3 / 3 - x)) id y_out < y_out) ∧
    (∃ (γ_star : ℝ → ℝ × ℝ) (T_star : ℝ), 0 < T_star ∧ Function.Periodic γ_star T_star ∧
      (¬ ∃ c, ∀ t, γ_star t = c) ∧ (γ_star 0).1 = 0 ∧ 0 < (γ_star 0).2 ∧
      (∀ t, γ_star (t + T_star / 2) = -γ_star t) ∧
      (∀ t, HasDerivAt γ_star
        (lienardPlaneVectorField (fun x ↦ μ * (x ^ 3 / 3 - x)) id (γ_star t)) t) ∧
      (∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T → Function.Periodic γ T → (¬ ∃ c, ∀ t, γ t = c) →
        (∀ t, HasDerivAt γ
          (lienardPlaneVectorField (fun x ↦ μ * (x ^ 3 / 3 - x)) id (γ t)) t) →
        Set.range γ = Set.range γ_star) ∧
      (∀ (p₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ), p₀ ≠ (0, 0) → γ 0 = p₀ →
        (∀ t ≥ 0, HasDerivWithinAt γ
          (lienardPlaneVectorField (fun x ↦ μ * (x ^ 3 / 3 - x)) id (γ t)) (Ici 0) t) →
        Tendsto (fun t ↦ Metric.infDist (γ t) (Set.range γ_star)) atTop (𝓝 0))) :=
  lienardSystem_filippovEnergy_uniqueLimitCycle (isLienardLimitCycleSystem_vanDerPol hμ)

/-- Bendixson–Dulac periodic-orbit exclusion for $C^1$ planar Liénard systems with strictly
monotone damping $F$ on any open convex planar domain $U \subseteq \mathbb{R} \times \mathbb{R}$. -/
theorem lienard_noPeriodicOrbit_of_damping_mono_pos {F g : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hF_cd : ContDiff ℝ 1 F) (hg_cd : ContDiff ℝ 1 g)
    (hF_mono : StrictMono F ∨ StrictAnti F) :
    ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
      (¬ ∃ c, ∀ t, γ t = c) ∧ (∀ t, γ t ∈ U) ∧
      (∀ t, HasDerivAt γ (lienardPlaneVectorField F g (γ t)) t) := by
  let V := lienardPlaneVectorField F g
  let ρ : ℝ × ℝ → ℝ := fun _ ↦ 1
  have hF_diff := hF_cd.differentiable one_ne_zero
  have hg_diff := hg_cd.differentiable one_ne_zero
  -- Step 1: Compute weighted divergence div(1 · V)(x, y) = -F'(x).
  have hdiv_eq : ∀ p : ℝ × ℝ, planarWeightedDiv ρ V p = -deriv F p.1 := fun p ↦ by
    have hV := hasFDerivAt_lienardPlaneVectorField
      (hF_diff p.1).hasDerivAt (hg_diff p.1).hasDerivAt
    have hV1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (V q).1)
        (ContinuousLinearMap.snd ℝ ℝ ℝ - deriv F p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hV).congr_fderiv (by ext <;> simp)
    have hV2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (V q).2)
        (-deriv g p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hV).congr_fderiv (by ext <;> simp)
    rw [planarWeightedDiv_eq_of_differentiableAt (ρ := ρ) (V := V)
        (differentiableAt_const 1) hV.differentiableAt, hV1.fderiv, hV2.fderiv]
    simp [ρ]
  -- Step 2: Strict monotonicity of F prevents div(ρ V) from vanishing on any open ball in U.
  have hnz : ∀ p ∈ U, ∀ r > 0, ¬ ∀ q ∈ Metric.ball p r ∩ U, planarWeightedDiv ρ V q = 0 := by
    intro p hp r hr hall
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open p hp
    let ε := min (r / 2) (δ / 2)
    have hε : 0 < ε := lt_min (half_pos hr) (half_pos hδ_pos)
    have h0 : ∀ x ∈ Icc p.1 (p.1 + ε), deriv F x = 0 := fun x hx ↦ by
      have hd : dist (x, p.2) p < min r δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr hx.1)]
        exact lt_min (by linarith [hx.2, min_le_left (r / 2) (δ / 2)])
          (by linarith [hx.2, min_le_right (r / 2) (δ / 2)])
      have hz := hall (x, p.2)
        ⟨hd.trans_le (min_le_left _ _), hδ_sub (hd.trans_le (min_le_right _ _))⟩
      rw [hdiv_eq] at hz; linarith
    have hconst : F p.1 = F (p.1 + ε) := le_antisymm
      (monotoneOn_of_deriv_nonneg (convex_Icc _ _) hF_cd.continuous.continuousOn
        (fun x _ ↦ (hF_diff x).differentiableWithinAt)
        (fun x hx ↦ (h0 x (interior_subset hx)).ge)
        ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))
      (antitoneOn_of_deriv_nonpos (convex_Icc _ _) hF_cd.continuous.continuousOn
        (fun x _ ↦ (hF_diff x).differentiableWithinAt)
        (fun x hx ↦ (h0 x (interior_subset hx)).le)
        ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))
    exact hF_mono.elim (fun h ↦ (h (by linarith)).ne hconst) fun h ↦ (h (by linarith)).ne' hconst
  -- Step 3: Apply the Bendixson–Dulac criterion on the Jordan-filled convex open domain U.
  refine bendixsonDulac_noPeriodicOrbit_simplyConnected (U := U) (V := V) (ρ := ρ)
    (_root_.Analysis.DelayKrasovskiiLienard.Convex.isJordanFilled hU_open hU_conv)
    (contDiff_lienardPlaneVectorField hF_cd hg_cd).contDiffOn
    (contDiff_const : ContDiff ℝ 1 ρ).contDiffOn ?_
  rcases hF_mono with hmono | hanti
  · refine Or.inl ⟨fun p _ ↦ by rw [hdiv_eq, neg_nonpos]; exact hmono.monotone.deriv_nonneg,
      fun p hp r hr ↦ ?_⟩
    by_contra hall
    push Not at hall
    exact hnz p hp r hr fun q hq ↦
      le_antisymm (by rw [hdiv_eq, neg_nonpos]; exact hmono.monotone.deriv_nonneg) (hall q hq)
  · refine Or.inr ⟨fun p _ ↦ by rw [hdiv_eq, neg_nonneg]; exact hanti.antitone.deriv_nonpos,
      fun p hp r hr ↦ ?_⟩
    by_contra hall
    push Not at hall
    exact hnz p hp r hr fun q hq ↦
      le_antisymm (hall q hq) (by rw [hdiv_eq, neg_nonneg]; exact hanti.antitone.deriv_nonpos)

end Applications

/-! ### Non-Vacuity Examples -/

section Examples

-- Non-vacuity check: the unit-parameter Van der Pol oscillator (μ = 1) satisfies
-- `IsLienardLimitCycleSystem` and possesses a unique, globally attracting limit cycle.
example :
    IsLienardLimitCycleSystem (fun x ↦ x ^ 3 / 3 - x) id ∧
    (∃ (γ_star : ℝ → ℝ × ℝ) (T_star : ℝ), 0 < T_star ∧ Function.Periodic γ_star T_star ∧
      (¬ ∃ c, ∀ t, γ_star t = c) ∧ (γ_star 0).1 = 0 ∧ 0 < (γ_star 0).2 ∧
      (∀ t, γ_star (t + T_star / 2) = -γ_star t) ∧
      (∀ t, HasDerivAt γ_star (lienardPlaneVectorField (fun x ↦ x ^ 3 / 3 - x) id (γ_star t)) t) ∧
      (∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T → Function.Periodic γ T → (¬ ∃ c, ∀ t, γ t = c) →
        (∀ t, HasDerivAt γ (lienardPlaneVectorField (fun x ↦ x ^ 3 / 3 - x) id (γ t)) t) →
        Set.range γ = Set.range γ_star) ∧
      (∀ (p₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ), p₀ ≠ (0, 0) → γ 0 = p₀ →
        (∀ t ≥ 0, HasDerivWithinAt γ
          (lienardPlaneVectorField (fun x ↦ x ^ 3 / 3 - x) id (γ t)) (Ici 0) t) →
        Tendsto (fun t ↦ Metric.infDist (γ t) (Set.range γ_star)) atTop (𝓝 0))) := by
  have heq : (fun x : ℝ ↦ x ^ 3 / 3 - x) = fun x ↦ 1 * (x ^ 3 / 3 - x) :=
    funext fun x ↦ (one_mul _).symm
  rw [heq]
  exact ⟨isLienardLimitCycleSystem_vanDerPol zero_lt_one,
    (vanDerPol_uniqueLimitCycle zero_lt_one).2⟩

-- Non-vacuity check: the positively damped Liénard system `F(x) = x + x ^ 3`, `g(x) = x`
-- admits no nonconstant periodic orbit on `ℝ × ℝ`.
example :
    ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
      (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, HasDerivAt γ (lienardPlaneVectorField (fun x ↦ x + x ^ 3) id (γ t)) t) := by
  rintro ⟨γ, T, hT, hper, hnc, hderiv⟩
  exact lienard_noPeriodicOrbit_of_damping_mono_pos isOpen_univ convex_univ
    (contDiff_id.add (contDiff_id.pow 3)) contDiff_id
    (Or.inl (strictMono_id.add (Odd.strictMono_pow (by decide : Odd 3))))
    ⟨γ, T, hT, hper, hnc, fun _ ↦ mem_univ _, hderiv⟩

end Examples

end PaperLib.Dynamics.Bifurcation
