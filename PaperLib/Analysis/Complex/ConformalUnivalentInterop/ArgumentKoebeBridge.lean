/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.ConformalUnivalentInterop.AreaAlexanderBridge
public import PaperLib.Analysis.Complex.UnivalentDistortion.BoundaryUnivalence
public import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
public import TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple
public import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace

import PaperLib.Analysis.Complex.GrowthToolkit.JensenBlaschkePick
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.AutomorphismIsometry
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Isometry
import TauCeti.Analysis.Contour.Winding.Number.Affine

/-!
# Argument Principle, Boundary Correspondence, Koebe Covering, and Schwarz–Pick Bridges

This module unifies `TauCeti.Analysis.Complex.Conformal.{ArgumentPrinciple,BoundaryCorrespondence}`
and `TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace` with
`PaperLib.Analysis.Complex.ConformalUnivalentInterop.AreaAlexanderBridge`,
`PaperLib.Analysis.Complex.UnivalentDistortion.{KoebeRadius,BoundaryUnivalence,Distortion}`,
and `PaperLib.Analysis.Complex.GrowthToolkit.JensenBlaschkePick`. All results are proved
completely under standard Lean axioms.

## Main results

* `ComplexAnalysis.ConformalUnivalentInterop.argumentPrinciple_valueCount_eq_windingNumber` and
  `ComplexAnalysis.ConformalUnivalentInterop.argumentPrinciple_injOn_of_windingNumber_eq_one`:
  value-counting form of the argument principle on arbitrary open domains and a general
  argument-principle injectivity criterion.
* `ComplexAnalysis.ConformalUnivalentInterop.argumentPrinciple_univalence_criterion`:
  Darboux–Lindelöf boundary-univalence bridge on the unit disk combining the winding-number
  criterion with conformal biholomorphism, simply-connectedness, and Dirichlet area.
* `ComplexAnalysis.ConformalUnivalentInterop.koebe_quarterDisk_covering_bridge`,
  `ComplexAnalysis.ConformalUnivalentInterop.koebe_growth_distortion_bridge`, and
  `ComplexAnalysis.ConformalUnivalentInterop.koebe_subdisk_covering_bridge`:
  the Koebe $1/4$-covering theorem, covering-radius and image-area lower bounds, forward and
  inverse-biholomorphism growth/distortion bounds, subdisk covering
  $B(0, r/4) \subseteq f(B(0, r))$, and Koebe sharpness.
* `ComplexAnalysis.ConformalUnivalentInterop.schwarzPick_biholomorph_isometry`,
  `ComplexAnalysis.ConformalUnivalentInterop.poincareDiscBiholomorphIsometryEquiv`, and
  `ComplexAnalysis.ConformalUnivalentInterop.conformalHyperbolicDist`:
  global and infinitesimal Schwarz–Pick Poincaré metric invariance for conformal automorphisms of
  the unit disk, together with well-definedness and conformal invariance of the pullback hyperbolic
  metric on biholomorphic disk images.
* `ComplexAnalysis.ConformalUnivalentInterop.boundaryCorrespondence_homeomorph_transfer` and
  `ComplexAnalysis.ConformalUnivalentInterop.frontierHomeomorph`:
  simultaneous interior, closure, and frontier homeomorphism transfer for continuously extending
  conformal maps, coupled with Koebe covering radii, winding interiors, and finite Dirichlet area.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval

namespace ComplexAnalysis.ConformalUnivalentInterop

/-! ### Section 1: Argument Principle Value Counting and Univalence Criteria -/

/-- **Value-counting form of the argument principle.** For a function $f$ analytic on an open
set $U \subseteq \mathbb{C}$, a value $w \in \mathbb{C}$, a finite set $S$ containing all
solutions of $f(z) = w$ in $U$, and a closed piecewise-$C^1$ null-homologous curve $\gamma$ in
$U$ avoiding $f^{-1}(\{w\})$, the winding number of $f \circ \gamma - w$ around $0$ equals the
winding-weighted sum of multiplicities of $w$-points of $f$ in $S$. -/
theorem argumentPrinciple_valueCount_eq_windingNumber {f : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ}
    {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hval : ∀ z ∈ U, f z = w → z ∈ S) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγU : ∀ t ∈ [[a, b]], γ t ∈ U) (hclosed : γ a = γ b)
    (hγoff : ∀ t ∈ [[a, b]], f (γ t) ≠ w)
    (hnull : TauCeti.Contour.IsNullHomologous γ a b U) :
    TauCeti.Contour.windingNumber (fun t ↦ f (γ t) - w) a b 0 =
      ∑ z ∈ S, TauCeti.Contour.windingNumber γ a b z *
        (analyticOrderNatAt (fun ζ ↦ f ζ - w) z : ℂ) := by
  have hfw : AnalyticOnNhd ℂ (fun ζ ↦ f ζ - w) U := hf.sub analyticOnNhd_const
  have hzeros : ∀ z ∈ U, (fun ζ ↦ f ζ - w) z = 0 → z ∈ S := fun z hz h0 ↦
    hval z hz (sub_eq_zero.mp h0)
  have hγoff' : ∀ t ∈ [[a, b]], (fun ζ ↦ f ζ - w) (γ t) ≠ 0 := fun t ht ↦
    sub_ne_zero.mpr (hγoff t ht)
  simpa [Function.comp_def] using
    TauCeti.argumentPrinciple_windingNumber_of_analyticOnNhd hU hfw hzeros hγ hγU hclosed hγoff'
      hnull

private lemma infinite_ball_complex (z : ℂ) {r : ℝ} (hr : 0 < r) :
    (Metric.ball z r).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ z + ((r / (n + 2 : ℝ) : ℝ) : ℂ))
    ?_ ?_
  · intro m n hmn
    have h1 : ((r / (m + 2 : ℝ) : ℝ) : ℂ) = ((r / (n + 2 : ℝ) : ℝ) : ℂ) := add_left_cancel hmn
    have h2 : r / (m + 2 : ℝ) = r / (n + 2 : ℝ) := Complex.ofReal_injective h1
    have hm : (m + 2 : ℝ) ≠ 0 := by positivity
    have hn : (n + 2 : ℝ) ≠ 0 := by positivity
    field_simp [hm, hn, hr.ne'] at h2
    exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
  · intro n
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact div_lt_self hr (by linarith : (1 : ℝ) < (n : ℝ) + 2)

private lemma one_le_analyticOrderNatAt_of_finite_zeros {f : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ}
    {w z : ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hzU : z ∈ U) (hfw : f z = w)
    (hval : ∀ ζ ∈ U, f ζ = w → ζ ∈ S) :
    1 ≤ analyticOrderNatAt (fun ζ ↦ f ζ - w) z := by
  have han : AnalyticAt ℂ (fun ζ ↦ f ζ - w) z := (hf z hzU).sub analyticAt_const
  have hne_top : analyticOrderAt (fun ζ ↦ f ζ - w) z ≠ ⊤ := by
    intro htop
    have hev : ∀ᶠ ζ in 𝓝 z, f ζ - w = 0 := analyticOrderAt_eq_top.mp htop
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev.and (hU.mem_nhds hzU))
    have hsub : Metric.ball z r ⊆ (↑S : Set ℂ) := fun ζ hζ ↦
      hval ζ (hball ζ hζ).2 (sub_eq_zero.mp (hball ζ hζ).1)
    exact (infinite_ball_complex z hr) (S.finite_toSet.subset hsub)
  have hne_zero : analyticOrderAt (fun ζ ↦ f ζ - w) z ≠ 0 := by
    rw [ne_eq, han.analyticOrderAt_eq_zero]
    simp [hfw]
  have hcast : (analyticOrderNatAt (fun ζ ↦ f ζ - w) z : ℕ∞) =
      analyticOrderAt (fun ζ ↦ f ζ - w) z :=
    Nat.cast_analyticOrderNatAt hne_top
  have hnat_ne : analyticOrderNatAt (fun ζ ↦ f ζ - w) z ≠ 0 := by
    intro h0
    apply hne_zero
    rw [← hcast, h0, Nat.cast_zero]
  exact Nat.one_le_iff_ne_zero.mpr hnat_ne

/-- **General-domain argument-principle injectivity criterion.** Let $U \subseteq \mathbb{C}$ be
open, $D \subseteq U$, $f$ analytic on $U$, and $\gamma$ a closed piecewise-$C^1$ null-homologous
curve in $U$ with winding number $1$ around every point of $D$ and $0$ around every point of
$U \setminus (D \cup \gamma([a, b]))$. If every value $w \in f(D)$ is attained only finitely
often in $U$, is avoided by $f \circ \gamma$, and has image winding number
$n_0(f \circ \gamma - w) = 1$, then $f$ is injective on $D$ and every $z \in D$ is a simple
$f(z)$-point of $f$ ($\mathrm{ord}_z(f - f(z)) = 1$). -/
theorem argumentPrinciple_injOn_of_windingNumber_eq_one {f : ℂ → ℂ} {U D : Set ℂ}
    {γ : ℝ → ℂ} {a b : ℝ} (hU : IsOpen U) (hDU : D ⊆ U) (hf : AnalyticOnNhd ℂ f U)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ [[a, b]], γ t ∈ U) (hclosed : γ a = γ b)
    (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    (hwind_in : ∀ z ∈ D, TauCeti.Contour.windingNumber γ a b z = 1)
    (hwind_out : ∀ z ∈ U, z ∉ D → (∀ t ∈ [[a, b]], γ t ≠ z) →
      TauCeti.Contour.windingNumber γ a b z = 0)
    (hfin : ∀ w ∈ f '' D, ∃ S : Finset ℂ, ∀ z ∈ U, f z = w → z ∈ S)
    (havoid : ∀ w ∈ f '' D, ∀ t ∈ [[a, b]], f (γ t) ≠ w)
    (himg_wind : ∀ w ∈ f '' D, TauCeti.Contour.windingNumber (fun t ↦ f (γ t) - w) a b 0 = 1) :
    Set.InjOn f D ∧ ∀ z ∈ D, analyticOrderNatAt (fun ζ ↦ f ζ - f z) z = 1 := by
  classical
  have hsum_eq_one : ∀ w ∈ f '' D,
      ∃ S : Finset ℂ, (∀ z ∈ U, f z = w → z ∈ S) ∧
        (∑ z ∈ S.filter (fun z ↦ z ∈ D), analyticOrderNatAt (fun ζ ↦ f ζ - w) z) = 1 := by
    intro w hw
    obtain ⟨S₀, hS₀⟩ := hfin w hw
    let S := S₀.filter (fun z ↦ z ∈ U ∧ f z = w)
    have hS : ∀ z ∈ U, f z = w → z ∈ S := fun z hzU hfz ↦
      Finset.mem_filter.mpr ⟨hS₀ z hzU hfz, hzU, hfz⟩
    have harg := argumentPrinciple_valueCount_eq_windingNumber hU hf hS hγ hγU hclosed
      (havoid w hw) hnull
    rw [himg_wind w hw] at harg
    have hsplit : ∑ z ∈ S, TauCeti.Contour.windingNumber γ a b z *
          (analyticOrderNatAt (fun ζ ↦ f ζ - w) z : ℂ) =
        ∑ z ∈ S.filter (fun z ↦ z ∈ D), (analyticOrderNatAt (fun ζ ↦ f ζ - w) z : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun z ↦ z ∈ D)]
      have hpart1 : ∑ z ∈ S.filter (fun z ↦ z ∈ D), TauCeti.Contour.windingNumber γ a b z *
            (analyticOrderNatAt (fun ζ ↦ f ζ - w) z : ℂ) =
          ∑ z ∈ S.filter (fun z ↦ z ∈ D), (analyticOrderNatAt (fun ζ ↦ f ζ - w) z : ℂ) := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [hwind_in z (Finset.mem_filter.mp hz).2, one_mul]
      have hpart2 : ∑ z ∈ S.filter (fun z ↦ ¬ z ∈ D), TauCeti.Contour.windingNumber γ a b z *
            (analyticOrderNatAt (fun ζ ↦ f ζ - w) z : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        have hmemS := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
        have hzU : z ∈ U := hmemS.1
        have hfz : f z = w := hmemS.2
        have hzD : z ∉ D := (Finset.mem_filter.mp hz).2
        have hz_off : ∀ t ∈ [[a, b]], γ t ≠ z := fun t ht hEq ↦
          havoid w hw t ht (hEq ▸ hfz)
        rw [hwind_out z hzU hzD hz_off, zero_mul]
      rw [hpart1, hpart2, add_zero]
    rw [hsplit] at harg
    have hcast : ((∑ z ∈ S.filter (fun z ↦ z ∈ D),
        analyticOrderNatAt (fun ζ ↦ f ζ - w) z : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
      simpa using harg.symm
    exact ⟨S, hS, Nat.cast_injective hcast⟩
  constructor
  · intro z₁ hz₁ z₂ hz₂ hfeq
    by_contra hne
    have hw : f z₁ ∈ f '' D := ⟨z₁, hz₁, rfl⟩
    obtain ⟨S, hS, hsum1⟩ := hsum_eq_one (f z₁) hw
    have hm₁ : z₁ ∈ S.filter (fun z ↦ z ∈ D) :=
      Finset.mem_filter.mpr ⟨hS z₁ (hDU hz₁) rfl, hz₁⟩
    have hm₂ : z₂ ∈ S.filter (fun z ↦ z ∈ D) :=
      Finset.mem_filter.mpr ⟨hS z₂ (hDU hz₂) hfeq.symm, hz₂⟩
    have ho₁ : 1 ≤ analyticOrderNatAt (fun ζ ↦ f ζ - f z₁) z₁ :=
      one_le_analyticOrderNatAt_of_finite_zeros hU hf (hDU hz₁) rfl hS
    have ho₂ : 1 ≤ analyticOrderNatAt (fun ζ ↦ f ζ - f z₁) z₂ :=
      one_le_analyticOrderNatAt_of_finite_zeros hU hf (hDU hz₂) hfeq.symm hS
    have hpair : analyticOrderNatAt (fun ζ ↦ f ζ - f z₁) z₁ +
        analyticOrderNatAt (fun ζ ↦ f ζ - f z₁) z₂ ≤
        ∑ z ∈ S.filter (fun z ↦ z ∈ D), analyticOrderNatAt (fun ζ ↦ f ζ - f z₁) z := by
      have hsub : ({z₁, z₂} : Finset ℂ) ⊆ S.filter (fun z ↦ z ∈ D) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc analyticOrderNatAt (fun ζ ↦ f ζ - f z₁) z₁ +
            analyticOrderNatAt (fun ζ ↦ f ζ - f z₁) z₂
          = ∑ z ∈ ({z₁, z₂} : Finset ℂ), analyticOrderNatAt (fun ζ ↦ f ζ - f z₁) z := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑ z ∈ S.filter (fun z ↦ z ∈ D), analyticOrderNatAt (fun ζ ↦ f ζ - f z₁) z :=
            Finset.sum_le_sum_of_subset hsub
    omega
  · intro z hz
    have hw : f z ∈ f '' D := ⟨z, hz, rfl⟩
    obtain ⟨S, hS, hsum1⟩ := hsum_eq_one (f z) hw
    have hmz : z ∈ S.filter (fun ζ ↦ ζ ∈ D) :=
      Finset.mem_filter.mpr ⟨hS z (hDU hz) rfl, hz⟩
    have hge : 1 ≤ analyticOrderNatAt (fun ζ ↦ f ζ - f z) z :=
      one_le_analyticOrderNatAt_of_finite_zeros hU hf (hDU hz) rfl hS
    have hle : analyticOrderNatAt (fun ζ ↦ f ζ - f z) z ≤ 1 := by
      calc analyticOrderNatAt (fun ζ ↦ f ζ - f z) z
          ≤ ∑ u ∈ S.filter (fun ζ ↦ ζ ∈ D), analyticOrderNatAt (fun ζ ↦ f ζ - f z) u :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmz
        _ = 1 := hsum1
    omega

/-- **Non-degenerate unit-circle witness for `argumentPrinciple_injOn_of_windingNumber_eq_one`.**
Instantiates the general-domain argument-principle injectivity criterion directly on
$U = B(0, 2)$, $D = B(0, 1)$, $\gamma(t) = e^{it}$ on $[-\pi, \pi]$, and $f(z) = 2z + 1$. -/
theorem argumentPrinciple_injOn_unitCircle_witness :
    let f : ℂ → ℂ := fun z ↦ 2 * z + 1
    Set.InjOn f (Metric.ball (0 : ℂ) 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (fun ζ ↦ f ζ - f z) z = 1 := by
  intro f
  let γ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * I)
  have hDU : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 2 :=
    Metric.ball_subset_ball (by norm_num)
  have hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 2) :=
    (analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const
  have hγ : TauCeti.IsPiecewiseC1On γ (-Real.pi) Real.pi := by
    simpa [γ] using Complex.isPiecewiseC1On_comp_exp_mul_I (f := id) analyticOnNhd_id
      (-Real.pi) Real.pi
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 1 := fun t ↦ Complex.norm_exp_ofReal_mul_I t
  have hγU : ∀ t ∈ [[-Real.pi, Real.pi]], γ t ∈ Metric.ball (0 : ℂ) 2 := fun t _ ↦ by
    rw [Metric.mem_ball, dist_zero_right, hγ_norm t]
    norm_num
  have hclosed : γ (-Real.pi) = γ Real.pi := by
    simp [γ, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  have hnull : TauCeti.Contour.IsNullHomologous γ (-Real.pi) Real.pi (Metric.ball (0 : ℂ) 2) := by
    rw [TauCeti.Contour.isNullHomologous_iff]
    intro w hw
    have hw_gt : 1 < ‖w‖ := by
      have hge : (2 : ℝ) ≤ ‖w‖ := by
        simpa [Metric.mem_ball, dist_zero_right, not_lt] using hw
      linarith
    simpa [γ, Complex.unitCircleWindingNumber_def] using
      Complex.unitCircleWindingNumber_id_of_one_lt_norm hw_gt
  have hwind_in : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      TauCeti.Contour.windingNumber γ (-Real.pi) Real.pi z = 1 := fun z hz ↦ by
    simpa [γ, Complex.unitCircleWindingNumber_def] using
      Complex.unitCircleWindingNumber_id_of_mem_ball hz
  have hwind_out : ∀ z ∈ Metric.ball (0 : ℂ) 2, z ∉ Metric.ball (0 : ℂ) 1 →
      (∀ t ∈ [[-Real.pi, Real.pi]], γ t ≠ z) →
      TauCeti.Contour.windingNumber γ (-Real.pi) Real.pi z = 0 := by
    intro z _ hzD hz_off
    have hge : (1 : ℝ) ≤ ‖z‖ := by
      simpa [Metric.mem_ball, dist_zero_right, not_lt] using hzD
    have hgt : 1 < ‖z‖ := by
      refine lt_of_le_of_ne hge fun h1 ↦ ?_
      have harg_mem : Complex.arg z ∈ [[-Real.pi, Real.pi]] := by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
        exact ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
      have hzeq : γ (Complex.arg z) = z := by
        have hpolar := Complex.norm_mul_exp_arg_mul_I z
        rw [← h1, Complex.ofReal_one, one_mul] at hpolar
        exact hpolar
      exact hz_off (Complex.arg z) harg_mem hzeq
    simpa [γ, Complex.unitCircleWindingNumber_def] using
      Complex.unitCircleWindingNumber_id_of_one_lt_norm hgt
  have hfin : ∀ w ∈ f '' Metric.ball (0 : ℂ) 1,
      ∃ S : Finset ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 2, f z = w → z ∈ S := by
    intro w _
    refine ⟨{(w - 1) / 2}, fun z _ hfz ↦ ?_⟩
    simp only [Finset.mem_singleton]
    have h2z : 2 * z = w - 1 := by
      dsimp only [f] at hfz
      linear_combination hfz
    rw [← h2z]
    ring
  have havoid : ∀ w ∈ f '' Metric.ball (0 : ℂ) 1, ∀ t ∈ [[-Real.pi, Real.pi]], f (γ t) ≠ w := by
    rintro _ ⟨z, hz, rfl⟩ t _ hEq
    have hgz : γ t = z := by
      have h2 : (2 : ℂ) * γ t = 2 * z := add_right_cancel hEq
      exact mul_left_cancel₀ two_ne_zero h2
    have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [← hgz, hγ_norm t] at hnorm
    exact lt_irrefl _ hnorm
  have himg_wind : ∀ w ∈ f '' Metric.ball (0 : ℂ) 1,
      TauCeti.Contour.windingNumber (fun t ↦ f (γ t) - w) (-Real.pi) Real.pi 0 = 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have hfun : (fun t ↦ f (γ t) - f z) = fun t ↦ (2 : ℂ) * γ t + (1 - (2 * z + 1)) := by
      ext t
      simp only [f]
      ring
    rw [hfun, TauCeti.Contour.windingNumber_affine_preimage (c := (2 : ℂ)) two_ne_zero]
    have harg_eq : (2 : ℂ)⁻¹ * (0 - (1 - (2 * z + 1))) = z := by ring
    rw [harg_eq]
    exact hwind_in z hz
  exact argumentPrinciple_injOn_of_windingNumber_eq_one Metric.isOpen_ball hDU hf hγ hγU hclosed
    hnull hwind_in hwind_out hfin havoid himg_wind

/-- **Darboux–Lindelöf argument-principle univalence criterion on the unit disk.**
If $f$ is analytic on a neighborhood of $\overline{B(0, 1)}$, nonconstant on $B(0, 1)$, and the
boundary image curve $t \mapsto f(e^{it})$ satisfies
$\mathrm{Re}\,n(f|_{S^1}, w) \le 1$ for every $w \notin f(S^1)$, then $f$ is univalent on
$B(0, 1)$, maps $B(0, 1)$ conformally and biholomorphically onto the open simply connected
winding interior `Complex.windingInterior f` with holomorphic conformal inverse, and the planar
area of `Complex.windingInterior f` equals the Dirichlet energy `Complex.diskDirichletArea f 1`.
-/
theorem argumentPrinciple_univalence_criterion {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hnc : ¬ Set.EqOn f (fun _ ↦ f 0) (Metric.ball (0 : ℂ) 1))
    (hle : ∀ w ∉ f '' Metric.sphere (0 : ℂ) 1, (Complex.unitCircleWindingNumber f w).re ≤ 1) :
    Set.InjOn f (Metric.ball (0 : ℂ) 1) ∧
      f '' Metric.ball (0 : ℂ) 1 = Complex.windingInterior f ∧
      IsOpen (Complex.windingInterior f) ∧
      IsSimplyConnected (Complex.windingInterior f) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ConformalAt f z) ∧
      DifferentiableOn ℂ (Function.invFunOn f (Metric.ball (0 : ℂ) 1))
        (Complex.windingInterior f) ∧
      (∀ w ∈ Complex.windingInterior f,
        ConformalAt (Function.invFunOn f (Metric.ball (0 : ℂ) 1)) w) ∧
      Complex.diskDirichletArea f 1 = (volume (Complex.windingInterior f)).toReal := by
  have hinj := Complex.injOn_ball_of_re_unitCircleWindingNumber_le_one hf hnc hle
  have himg := Complex.image_ball_eq_windingInterior hf hnc hle
  have hdiff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    (hf.mono Metric.ball_subset_closedBall).differentiableOn
  have hvol : Complex.diskDirichletArea f 1 = (volume (Complex.windingInterior f)).toReal := by
    rw [← himg]
    exact Complex.diskDirichletArea_eq_volume_image_of_mem_Icc hdiff
      ⟨zero_le_one, le_rfl⟩ hinj
  exact ⟨hinj, himg,
    Complex.isOpen_windingInterior hf hnc hle,
    Complex.isSimplyConnected_windingInterior hf hnc hle,
    fun _ hz ↦ Complex.conformalAt_of_re_unitCircleWindingNumber_le_one hf hnc hle hz,
    Complex.differentiableOn_invFunOn_windingInterior hf hnc hle,
    fun _ hw ↦ Complex.conformalAt_invFunOn_windingInterior hf hnc hle hw,
    hvol⟩

/-- **Normalized Darboux–Lindelöf bridge to class $\mathcal{S}$, Bieberbach, and Koebe.**
When $f$ satisfies the hypotheses of `argumentPrinciple_univalence_criterion` together with
$f(0) = 0$ and $f'(0) = 1$, then $f \in \mathcal{S}$, $|a_2| \le 2$, and the Koebe quarter-disk
$B(0, 1/4)$ is contained in `Complex.windingInterior f`. -/
theorem argumentPrinciple_schlicht_criterion {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h0 : f 0 = 0) (hd0 : deriv f 0 = 1)
    (hle : ∀ w ∉ f '' Metric.sphere (0 : ℂ) 1, (Complex.unitCircleWindingNumber f w).re ≤ 1) :
    Complex.IsSchlicht f ∧
      ‖Complex.taylorCoeffZero f 2‖ ≤ 2 ∧
      Metric.ball (0 : ℂ) (1 / 4) ⊆ Complex.windingInterior f := by
  have hsch := Complex.isSchlicht_of_re_unitCircleWindingNumber_le_one hf h0 hd0 hle
  have hnc : ¬ Set.EqOn f (fun _ ↦ f 0) (Metric.ball (0 : ℂ) 1) := by
    intro heq
    have hev : f =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ f 0) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) heq
    have hdz : deriv f 0 = 0 := by
      rw [hev.deriv_eq, deriv_const]
    rw [hd0] at hdz
    exact one_ne_zero hdz
  have himg := Complex.image_ball_eq_windingInterior hf hnc hle
  refine ⟨hsch, bieberbach_secondCoeff_le_two hsch, ?_⟩
  rw [← himg]
  exact Complex.ball_one_fourth_subset_image_of_isSchlicht hsch

/-! ### Section 2: Koebe $1/4$-Covering, Growth, and Distortion Bridges -/

/-- **Koebe $1/4$-covering theorem and area/radius bridge.** Every schlicht function
$f \in \mathcal{S}$ covers the open disk $B(0, 1/4)$, has covering radius at least
$(2 + |a_2|)^{-1} \ge 1/4$, omits no point of modulus $< 1/4$, and satisfies the extended-real
area lower bound $\mathrm{vol}(f(B(0, 1))) \ge \pi / 16$. -/
theorem koebe_quarterDisk_covering_bridge {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Metric.ball (0 : ℂ) (1 / 4) ⊆ f '' Metric.ball (0 : ℂ) 1 ∧
      (1 / 4 : ℝ) ≤ Complex.koebeRadius (f '' Metric.ball (0 : ℂ) 1) ∧
      (2 + ‖Complex.taylorCoeffZero f 2‖)⁻¹ ≤
        Complex.koebeRadius (f '' Metric.ball (0 : ℂ) 1) ∧
      ENNReal.ofReal (Real.pi / 16) ≤ volume (f '' Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∉ f '' Metric.ball (0 : ℂ) 1, (1 / 4 : ℝ) ≤ ‖w‖ := by
  have hsub := Complex.ball_one_fourth_subset_image_of_isSchlicht hf
  have hvol_ball : volume (Metric.ball (0 : ℂ) (1 / 4)) = ENNReal.ofReal (Real.pi / 16) := by
    rw [Complex.volume_ball]
    have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    have hsq : ((1 / 4 : ℝ) ^ 2) * Real.pi = Real.pi / 16 := by ring
    rw [hpi, ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / 4),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 / 4) ^ 2), hsq]
  have hvol_le : ENNReal.ofReal (Real.pi / 16) ≤ volume (f '' Metric.ball (0 : ℂ) 1) :=
    hvol_ball ▸ measure_mono hsub
  have href : (2 + ‖Complex.taylorCoeffZero f 2‖)⁻¹ ≤
      Complex.koebeRadius (f '' Metric.ball (0 : ℂ) 1) := by
    simpa [Complex.taylorCoeffZero_def, Nat.factorial] using
      Complex.inv_two_add_norm_a2_le_koebeRadius_of_isSchlicht hf
  exact ⟨hsub, Complex.quarter_le_koebeRadius_of_isSchlicht hf, href, hvol_le,
    fun _ hw ↦ Complex.one_fourth_le_norm_of_notMem_image_of_isSchlicht hf hw⟩

/-- **Koebe growth, distortion, and inverse-biholomorphism derivative bridge.** For every
$f \in \mathcal{S}$ and every $z \in B(0, 1)$, both $f(z)$ and $f'(z)$ satisfy the sharp Koebe
growth and distortion bounds, and the holomorphic inverse of
`DifferentiableOn.toOpenPartialHomeomorph` satisfies the reciprocal derivative distortion bounds
at $f(z)$. -/
theorem koebe_growth_distortion_bridge {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let e := hf.differentiableOn.toOpenPartialHomeomorph Metric.isOpen_ball hf.injOn
    ‖z‖ / (1 + ‖z‖) ^ 2 ≤ ‖f z‖ ∧
      ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 ∧
      (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv f z‖ ∧
      ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 3 ∧
      (1 - ‖z‖) ^ 3 / (1 + ‖z‖) ≤ ‖deriv e.symm (f z)‖ ∧
      ‖deriv e.symm (f z)‖ ≤ (1 + ‖z‖) ^ 3 / (1 - ‖z‖) := by
  intro e
  obtain ⟨hgrow_lo, hgrow_hi⟩ := Complex.norm_bounds_of_isSchlicht hf hz
  obtain ⟨hdist_lo, hdist_hi⟩ := Complex.norm_deriv_bounds_of_isSchlicht hf hz
  have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have h1m : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have h1p : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hd_pos : 0 < ‖deriv f z‖ := lt_of_lt_of_le (by positivity) hdist_lo
  have hderiv_inv : deriv e.symm (f z) = (deriv f z)⁻¹ := by
    have hcoe : (e.symm : ℂ → ℂ) = Function.invFunOn f (Metric.ball 0 1) :=
      DifferentiableOn.toOpenPartialHomeomorph_coe_symm hf.differentiableOn Metric.isOpen_ball
        hf.injOn
    rw [hcoe]
    exact (TauCeti.hasDerivAt_invFunOn hf.differentiableOn Metric.isOpen_ball hf.injOn hz).deriv
  have hnorm_inv : ‖deriv e.symm (f z)‖ = ‖deriv f z‖⁻¹ := by
    rw [hderiv_inv, norm_inv]
  have hinv_lo : (1 - ‖z‖) ^ 3 / (1 + ‖z‖) ≤ ‖deriv e.symm (f z)‖ := by
    rw [hnorm_inv, ← inv_div]
    exact inv_anti₀ hd_pos hdist_hi
  have hinv_hi : ‖deriv e.symm (f z)‖ ≤ (1 + ‖z‖) ^ 3 / (1 - ‖z‖) := by
    rw [hnorm_inv, ← inv_div]
    exact inv_anti₀ (by positivity) hdist_lo
  exact ⟨hgrow_lo, hgrow_hi, hdist_lo, hdist_hi, hinv_lo, hinv_hi⟩

/-- **Subdisk Koebe $1/4$-covering theorem.** For every $f \in \mathcal{S}$ and every subdisk
radius $r \in (0, 1]$, the image $f(B(0, r))$ contains the open disk $B(0, r / 4)$ and has
Koebe covering radius at least $r / 4$. -/
theorem koebe_subdisk_covering_bridge {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    Metric.ball (0 : ℂ) (r / 4) ⊆ f '' Metric.ball (0 : ℂ) r ∧
      r / 4 ≤ Complex.koebeRadius (f '' Metric.ball (0 : ℂ) r) := by
  have hr_pos : 0 < r := hr.1
  have hr_le : r ≤ 1 := hr.2
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  let fr : ℂ → ℂ := fun w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)
  have hmaps : Set.MapsTo (fun w : ℂ ↦ (r : ℂ) * w) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    nlinarith
  have hfr_diff : DifferentiableOn ℂ fr (Metric.ball 0 1) := by
    refine DifferentiableOn.const_mul ?_ _
    exact hf.differentiableOn.comp (differentiableOn_id.const_mul (r : ℂ)) hmaps
  have hfr_inj : Set.InjOn fr (Metric.ball 0 1) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hf_eq : f ((r : ℂ) * w₁) = f ((r : ℂ) * w₂) :=
      mul_left_cancel₀ (inv_ne_zero hrc_ne) heq
    have hmul_eq : (r : ℂ) * w₁ = (r : ℂ) * w₂ := hf.injOn (hmaps hw₁) (hmaps hw₂) hf_eq
    exact mul_left_cancel₀ hrc_ne hmul_eq
  have hfr0 : fr 0 = 0 := by simp [fr, hf.map_zero]
  have hfrd0 : deriv fr 0 = 1 := by
    have hf_at0 : HasDerivAt f 1 ((r : ℂ) * 0) := by
      have hda := (hf.differentiableOn 0 (Metric.mem_ball_self zero_lt_one)).differentiableAt
        (Metric.ball_mem_nhds 0 zero_lt_one)
      simpa [hf.deriv_zero] using hda.hasDerivAt
    have hmul_at0 : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (r : ℂ)
    have hcomp : HasDerivAt (fun w : ℂ ↦ f ((r : ℂ) * w)) (1 * (r : ℂ)) 0 :=
      hf_at0.comp (0 : ℂ) hmul_at0
    have hfr_at0 : HasDerivAt fr ((r : ℂ)⁻¹ * (1 * (r : ℂ))) 0 := hcomp.const_mul (r : ℂ)⁻¹
    rw [hfr_at0.deriv]
    field_simp [hrc_ne]
  have hfr_sch : Complex.IsSchlicht fr :=
    Complex.isSchlicht_iff.mpr ⟨hfr_diff, hfr_inj, hfr0, hfrd0⟩
  have hsub : Metric.ball (0 : ℂ) (r / 4) ⊆ f '' Metric.ball (0 : ℂ) r := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw' : (r : ℂ)⁻¹ * w ∈ Metric.ball (0 : ℂ) (1 / 4) := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le]
      have : ‖w‖ / r < 1 / 4 := (div_lt_iff₀ hr_pos).mpr (by linarith)
      simpa [div_eq_inv_mul] using this
    obtain ⟨u, hu, hfu⟩ := Complex.ball_one_fourth_subset_image_of_isSchlicht hfr_sch hw'
    refine ⟨(r : ℂ) * u, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right] at hu ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      nlinarith
    · have hmul := congrArg (fun z : ℂ ↦ (r : ℂ) * z) hfu
      dsimp only [fr] at hmul
      rwa [← mul_assoc, mul_inv_cancel₀ hrc_ne, one_mul, ← mul_assoc, mul_inv_cancel₀ hrc_ne,
        one_mul] at hmul
  have hcompl_ne : (f '' Metric.ball (0 : ℂ) r)ᶜ.Nonempty := by
    obtain ⟨w, hw⟩ := Complex.nonempty_compl_image_ball_of_isSchlicht hf
    exact ⟨w, fun hmem ↦ hw (Set.image_mono (Metric.ball_subset_ball hr_le) hmem)⟩
  exact ⟨hsub, Complex.le_koebeRadius_of_ball_subset hcompl_ne hsub⟩

/-- **Subdisk Dirichlet area distortion bounds for class $\mathcal{S}$.** For every
$f \in \mathcal{S}$ and $r \in [0, 1)$,
$$\pi r^2 \le \int_{B(0, r)} |f'(z)|^2\,dA(z)
  \le \pi r^2 \left(\frac{1 + r}{(1 - r)^3}\right)^2.$$ -/
theorem koebe_dirichletArea_distortion_bounds {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Real.pi * r ^ 2 ≤ Complex.diskDirichletArea f r ∧
      Complex.diskDirichletArea f r ≤ Real.pi * r ^ 2 * ((1 + r) / (1 - r) ^ 3) ^ 2 := by
  refine ⟨(pi_mul_sq_le_dirichletArea_of_isSchlicht hf hr).1, ?_⟩
  rw [Complex.diskDirichletArea_def]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have hbound : ∀ z ∈ Metric.ball (0 : ℂ) r,
      ‖deriv f z‖ ^ 2 ≤ ((1 + r) / (1 - r) ^ 3) ^ 2 := by
    intro z hz
    have hz_lt_r : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr.2.le hz
    have hhi := (Complex.norm_deriv_bounds_of_isSchlicht hf hz1).2
    have h1mz : 0 < 1 - ‖z‖ := sub_pos.mpr (lt_trans hz_lt_r hr.2)
    have hmono : (1 + ‖z‖) / (1 - ‖z‖) ^ 3 ≤ (1 + r) / (1 - r) ^ 3 := by
      refine div_le_div₀ (by linarith [hr.1]) (by linarith) (pow_pos h1mr 3) ?_
      exact pow_le_pow_left₀ h1mr.le (by linarith) 3
    have hle : ‖deriv f z‖ ≤ (1 + r) / (1 - r) ^ 3 := le_trans hhi hmono
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hint_lhs : IntegrableOn (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) (Metric.ball (0 : ℂ) r) volume :=
    Complex.integrableOn_norm_deriv_sq_ball hf.differentiableOn hr.2
  have hint_rhs : IntegrableOn (fun _ : ℂ ↦ ((1 + r) / (1 - r) ^ 3) ^ 2)
      (Metric.ball (0 : ℂ) r) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  calc ∫ z in Metric.ball (0 : ℂ) r, ‖deriv f z‖ ^ 2
      ≤ ∫ _ in Metric.ball (0 : ℂ) r, ((1 + r) / (1 - r) ^ 3) ^ 2 := by
        refine setIntegral_mono_on hint_lhs hint_rhs Metric.isOpen_ball.measurableSet hbound
    _ = (volume (Metric.ball (0 : ℂ) r)).toReal * ((1 + r) / (1 - r) ^ 3) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    _ = Real.pi * r ^ 2 * ((1 + r) / (1 - r) ^ 3) ^ 2 := by
        rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal hr.1, ENNReal.coe_toReal]
        have hpi : (NNReal.pi : ℝ) = Real.pi := rfl
        rw [hpi]
        ring

/-- **Sharpness witness for the Koebe $1/4$-covering theorem.** The Koebe function achieves
exact covering radius `1 / 4`. -/
theorem koebe_quarterDisk_sharpness_witness :
    Complex.koebeRadius (Complex.koebeFun '' Metric.ball (0 : ℂ) 1) = 1 / 4 := by
  apply le_antisymm
  · rw [Complex.koebeRadius_def]
    have hmem : -(1 / 4 : ℂ) ∈ (Complex.koebeFun '' Metric.ball (0 : ℂ) 1)ᶜ :=
      Complex.neg_one_fourth_notMem_image_koebeFun
    have hle := Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) hmem
    simpa [dist_zero_left] using hle
  · exact Complex.quarter_le_koebeRadius_of_isSchlicht Complex.isSchlicht_koebeFun

/-! ### Section 3: Schwarz–Pick Lemma and Poincaré Metric Invariance -/

private lemma unitDisc_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z‖ < 1 := by
  simpa [Metric.mem_ball, dist_zero_right] using hz

private lemma mem_image_of_bijOn {f : ℂ → ℂ} {s t : Set ℂ} (hbij : Set.BijOn f s t)
    {w : ℂ} (hw : w ∈ t) : w ∈ f '' s := by
  rw [hbij.image_eq]
  exact hw

/-- **Global Poincaré-disk isometry induced by any holomorphic bijection of $B(0, 1)$.**
Every conformal biholomorphism $f$ of the open unit disk onto itself induces an `IsometryEquiv`
`TauCeti.PoincareDisc ≃ᵢ TauCeti.PoincareDisc`. -/
def poincareDiscBiholomorphIsometryEquiv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbij : Set.BijOn f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    TauCeti.PoincareDisc ≃ᵢ TauCeti.PoincareDisc where
  toFun z := Complex.UnitDisc.toPoincare
    (Complex.UnitDisc.mk (f (TauCeti.PoincareDisc.toUnitDisc z : ℂ))
      (unitDisc_of_mem_ball (hbij.mapsTo (TauCeti.PoincareDisc.coe_mem_ball z))))
  invFun w := Complex.UnitDisc.toPoincare
    (Complex.UnitDisc.mk
      (Function.invFunOn f (Metric.ball (0 : ℂ) 1) (TauCeti.PoincareDisc.toUnitDisc w : ℂ))
      (unitDisc_of_mem_ball (Function.invFunOn_mem
        (mem_image_of_bijOn hbij (TauCeti.PoincareDisc.coe_mem_ball w)))))
  left_inv z := by
    apply TauCeti.PoincareDisc.toUnitDisc.injective
    apply Complex.UnitDisc.coe_injective
    simpa [TauCeti.PoincareDisc.toUnitDisc_toPoincare, Complex.UnitDisc.coe_mk] using
      hbij.invOn_invFunOn.1 (TauCeti.PoincareDisc.coe_mem_ball z)
  right_inv w := by
    apply TauCeti.PoincareDisc.toUnitDisc.injective
    apply Complex.UnitDisc.coe_injective
    simpa [TauCeti.PoincareDisc.toUnitDisc_toPoincare, Complex.UnitDisc.coe_mk] using
      hbij.invOn_invFunOn.2 (TauCeti.PoincareDisc.coe_mem_ball w)
  isometry_toFun := by
    have hg_diff : DifferentiableOn ℂ (Function.invFunOn f (Metric.ball (0 : ℂ) 1))
        (Metric.ball (0 : ℂ) 1) := by
      simpa [hbij.image_eq] using
        DifferentiableOn.invFunOn hf Metric.isOpen_ball hbij.injOn
    have hg_maps : Set.MapsTo (Function.invFunOn f (Metric.ball (0 : ℂ) 1))
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦
      Function.invFunOn_mem (mem_image_of_bijOn hbij hw)
    intro z w
    rw [edist_dist, edist_dist]
    congr 1
    simp only [TauCeti.PoincareDisc.dist_eq, TauCeti.PoincareDisc.toUnitDisc_toPoincare,
      Complex.UnitDisc.coe_mk, TauCeti.hyperbolicDist_def]
    congr 1
    exact TauCeti.pseudoHyperbolicExpr_map_eq hf hbij.mapsTo hg_diff hg_maps
      hbij.invOn_invFunOn.1 (TauCeti.PoincareDisc.coe_mem_ball z)
      (TauCeti.PoincareDisc.coe_mem_ball w)

@[simp]
theorem coe_poincareDiscBiholomorphIsometryEquiv_apply {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbij : Set.BijOn f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (z : TauCeti.PoincareDisc) :
    (TauCeti.PoincareDisc.toUnitDisc (poincareDiscBiholomorphIsometryEquiv hf hbij z) : ℂ) =
      f (TauCeti.PoincareDisc.toUnitDisc z : ℂ) := by
  have h : poincareDiscBiholomorphIsometryEquiv hf hbij z =
      Complex.UnitDisc.toPoincare
        (Complex.UnitDisc.mk (f (TauCeti.PoincareDisc.toUnitDisc z : ℂ))
          (unitDisc_of_mem_ball (hbij.mapsTo (TauCeti.PoincareDisc.coe_mem_ball z)))) := rfl
  rw [h, TauCeti.PoincareDisc.toUnitDisc_toPoincare, Complex.UnitDisc.coe_mk]

@[simp]
theorem coe_poincareDiscBiholomorphIsometryEquiv_symm_apply {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbij : Set.BijOn f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (w : TauCeti.PoincareDisc) :
    (TauCeti.PoincareDisc.toUnitDisc
      ((poincareDiscBiholomorphIsometryEquiv hf hbij).symm w) : ℂ) =
      Function.invFunOn f (Metric.ball (0 : ℂ) 1) (TauCeti.PoincareDisc.toUnitDisc w : ℂ) := by
  have h : (poincareDiscBiholomorphIsometryEquiv hf hbij).symm w =
      Complex.UnitDisc.toPoincare
        (Complex.UnitDisc.mk
          (Function.invFunOn f (Metric.ball (0 : ℂ) 1) (TauCeti.PoincareDisc.toUnitDisc w : ℂ))
          (unitDisc_of_mem_ball (Function.invFunOn_mem
            (mem_image_of_bijOn hbij (TauCeti.PoincareDisc.coe_mem_ball w))))) := rfl
  rw [h, TauCeti.PoincareDisc.toUnitDisc_toPoincare, Complex.UnitDisc.coe_mk]

/-- **Schwarz–Pick Poincaré metric invariance for conformal biholomorphisms.**
Every holomorphic bijection $f : B(0, 1) \to B(0, 1)$ preserves the pseudo-hyperbolic distance,
preserves the hyperbolic distance `TauCeti.hyperbolicDist`, preserves the infinitesimal Poincaré
metric density $|f'(z)| / (1 - |f(z)|^2) = 1 / (1 - |z|^2)$, and acts as a global `Isometry` of
`TauCeti.PoincareDisc`. -/
theorem schwarzPick_biholomorph_isometry {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbij : Set.BijOn f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      TauCeti.pseudoHyperbolicExpr (f z) (f w) = TauCeti.pseudoHyperbolicExpr z w) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
        TauCeti.hyperbolicDist (f z) (f w) = TauCeti.hyperbolicDist z w) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖deriv f z‖ / (1 - ‖f z‖ ^ 2) = 1 / (1 - ‖z‖ ^ 2)) ∧
      Isometry (poincareDiscBiholomorphIsometryEquiv hf hbij) := by
  let g := Function.invFunOn f (Metric.ball (0 : ℂ) 1)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := by
    simpa [hbij.image_eq] using
      DifferentiableOn.invFunOn hf Metric.isOpen_ball hbij.injOn
  have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦
    Function.invFunOn_mem (mem_image_of_bijOn hbij hw)
  have hpseudo : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      TauCeti.pseudoHyperbolicExpr (f z) (f w) = TauCeti.pseudoHyperbolicExpr z w :=
    fun z hz w hw ↦ TauCeti.pseudoHyperbolicExpr_map_eq hf hbij.mapsTo hg_diff hg_maps
      hbij.invOn_invFunOn.1 hz hw
  have hhyp : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      TauCeti.hyperbolicDist (f z) (f w) = TauCeti.hyperbolicDist z w := by
    intro z hz w hw
    rw [TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def, hpseudo z hz w hw]
  have hinf : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖deriv f z‖ / (1 - ‖f z‖ ^ 2) = 1 / (1 - ‖z‖ ^ 2) := by
    intro z hz
    have hfz : f z ∈ Metric.ball (0 : ℂ) 1 := hbij.mapsTo hz
    have hupper := Complex.GrowthToolkit.schwarz_pick_deriv_le hf hbij.mapsTo hz
    have hupper_g := Complex.GrowthToolkit.schwarz_pick_deriv_le hg_diff hg_maps hfz
    have hgfz : g (f z) = z := hbij.invOn_invFunOn.1 hz
    have hderiv_g : deriv g (f z) = (deriv f z)⁻¹ :=
      (TauCeti.hasDerivAt_invFunOn hf Metric.isOpen_ball hbij.injOn hz).deriv
    have hd_ne : deriv f z ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hf Metric.isOpen_ball hbij.injOn hz
    have hd_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr hd_ne
    have h1mz : 0 < 1 - ‖z‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (unitDisc_of_mem_ball hz)
    have h1mfz : 0 < 1 - ‖f z‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (unitDisc_of_mem_ball hfz)
    rw [hgfz, hderiv_g, norm_inv] at hupper_g
    have hlower : 1 / (1 - ‖z‖ ^ 2) ≤ ‖deriv f z‖ / (1 - ‖f z‖ ^ 2) := by
      have h1 : (‖deriv f z‖⁻¹) * (1 - ‖f z‖ ^ 2) ≤ 1 - ‖z‖ ^ 2 := by
        rw [div_le_div_iff₀ h1mz h1mfz] at hupper_g
        linarith
      rw [div_le_div_iff₀ h1mz h1mfz]
      have h2 := mul_le_mul_of_nonneg_left h1 hd_pos.le
      have h3 : ‖deriv f z‖ * (‖deriv f z‖⁻¹ * (1 - ‖f z‖ ^ 2)) = 1 - ‖f z‖ ^ 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
      linarith
    exact le_antisymm hupper hlower
  exact ⟨hpseudo, hhyp, hinf, (poincareDiscBiholomorphIsometryEquiv hf hbij).isometry⟩

/-- **Pullback conformal hyperbolic distance** on the image of a conformal uniformization
$f : B(0, 1) \to U$, defined via `TauCeti.hyperbolicDist` pulled back along `Function.invFunOn`.
-/
def conformalHyperbolicDist (f : ℂ → ℂ) (w₁ w₂ : ℂ) : ℝ :=
  TauCeti.hyperbolicDist (Function.invFunOn f (Metric.ball (0 : ℂ) 1) w₁)
    (Function.invFunOn f (Metric.ball (0 : ℂ) 1) w₂)

theorem conformalHyperbolicDist_def (f : ℂ → ℂ) (w₁ w₂ : ℂ) :
    conformalHyperbolicDist f w₁ w₂ =
      TauCeti.hyperbolicDist (Function.invFunOn f (Metric.ball (0 : ℂ) 1) w₁)
        (Function.invFunOn f (Metric.ball (0 : ℂ) 1) w₂) := by
  rfl

@[simp]
theorem conformalHyperbolicDist_self (f : ℂ → ℂ) (w : ℂ) :
    conformalHyperbolicDist f w w = 0 := by
  simp [conformalHyperbolicDist_def, TauCeti.hyperbolicDist_self]

theorem conformalHyperbolicDist_comm (f : ℂ → ℂ) (w₁ w₂ : ℂ) :
    conformalHyperbolicDist f w₁ w₂ = conformalHyperbolicDist f w₂ w₁ := by
  simp [conformalHyperbolicDist_def, TauCeti.hyperbolicDist_comm]

theorem conformalHyperbolicDist_nonneg (f : ℂ → ℂ) (w₁ w₂ : ℂ) :
    0 ≤ conformalHyperbolicDist f w₁ w₂ := by
  simp [conformalHyperbolicDist_def, TauCeti.hyperbolicDist_nonneg]

/-- **Chart independence of the conformal hyperbolic metric.** Any two conformal biholomorphisms
$f_1, f_2 : B(0, 1) \to U$ onto the same domain $U$ induce the exact same pullback hyperbolic
distance on $U$. -/
theorem conformalHyperbolicDist_eq_of_same_image {f₁ f₂ : ℂ → ℂ} {U : Set ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball (0 : ℂ) 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball (0 : ℂ) 1))
    (hbij₁ : Set.BijOn f₁ (Metric.ball (0 : ℂ) 1) U)
    (hbij₂ : Set.BijOn f₂ (Metric.ball (0 : ℂ) 1) U)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ U) (hw₂ : w₂ ∈ U) :
    conformalHyperbolicDist f₁ w₁ w₂ = conformalHyperbolicDist f₂ w₁ w₂ := by
  let g₁ := Function.invFunOn f₁ (Metric.ball (0 : ℂ) 1)
  let g₂ := Function.invFunOn f₂ (Metric.ball (0 : ℂ) 1)
  let ψ := g₂ ∘ f₁
  have hg₂_diff : DifferentiableOn ℂ g₂ U := by
    simpa [hbij₂.image_eq] using
      DifferentiableOn.invFunOn hf₂ Metric.isOpen_ball hbij₂.injOn
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
    hg₂_diff.comp hf₁ hbij₁.mapsTo
  have hbij_g₂ : Set.BijOn g₂ U (Metric.ball (0 : ℂ) 1) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      exact Function.invFunOn_mem (mem_image_of_bijOn hbij₂ hw)
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := hbij₂.invOn_invFunOn.2 hu₁
      have h2 := hbij₂.invOn_invFunOn.2 hu₂
      dsimp only [g₂] at heq
      rw [← h1, ← h2, heq]
    · intro z hz
      exact ⟨f₂ z, hbij₂.mapsTo hz, hbij₂.invOn_invFunOn.1 hz⟩
  have hψ_bij : Set.BijOn ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hbij_g₂.comp hbij₁
  have hz₁ : g₁ w₁ ∈ Metric.ball (0 : ℂ) 1 :=
    Function.invFunOn_mem (mem_image_of_bijOn hbij₁ hw₁)
  have hz₂ : g₁ w₂ ∈ Metric.ball (0 : ℂ) 1 :=
    Function.invFunOn_mem (mem_image_of_bijOn hbij₁ hw₂)
  have hisom := (schwarzPick_biholomorph_isometry hψ_diff hψ_bij).2.1 (g₁ w₁) hz₁ (g₁ w₂) hz₂
  have hψ1 : ψ (g₁ w₁) = g₂ w₁ := by
    simp only [ψ, Function.comp_apply, g₁]
    rw [hbij₁.invOn_invFunOn.2 hw₁]
  have hψ2 : ψ (g₁ w₂) = g₂ w₂ := by
    simp only [ψ, Function.comp_apply, g₁]
    rw [hbij₁.invOn_invFunOn.2 hw₂]
  rw [hψ1, hψ2] at hisom
  exact hisom.symm

/-- **Conformal invariance of the pullback hyperbolic distance.** Pushing forward a conformal
uniformization $f : B(0, 1) \to U$ by any biholomorphism $\varphi : U \to V$ preserves the
conformal hyperbolic distance. -/
theorem conformalHyperbolicDist_comp_biholomorph {f φ : ℂ → ℂ} {U V : Set ℂ}
    (hbij_f : Set.BijOn f (Metric.ball (0 : ℂ) 1) U)
    (hbij_φ : Set.BijOn φ U V)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ U) (hw₂ : w₂ ∈ U) :
    conformalHyperbolicDist (φ ∘ f) (φ w₁) (φ w₂) = conformalHyperbolicDist f w₁ w₂ := by
  have hcomp : Set.BijOn (φ ∘ f) (Metric.ball (0 : ℂ) 1) V := hbij_φ.comp hbij_f
  have heq : ∀ w ∈ U,
      Function.invFunOn (φ ∘ f) (Metric.ball (0 : ℂ) 1) (φ w) =
        Function.invFunOn f (Metric.ball (0 : ℂ) 1) w := by
    intro w hw
    have hz : Function.invFunOn f (Metric.ball (0 : ℂ) 1) w ∈ Metric.ball (0 : ℂ) 1 :=
      Function.invFunOn_mem (mem_image_of_bijOn hbij_f hw)
    have hfw : (φ ∘ f) (Function.invFunOn f (Metric.ball (0 : ℂ) 1) w) = φ w := by
      simp only [Function.comp_apply]
      rw [hbij_f.invOn_invFunOn.2 hw]
    have hinv_mem : Function.invFunOn (φ ∘ f) (Metric.ball (0 : ℂ) 1) (φ w) ∈
        Metric.ball (0 : ℂ) 1 :=
      Function.invFunOn_mem (mem_image_of_bijOn hcomp (hbij_φ.mapsTo hw))
    have hinv_app : (φ ∘ f) (Function.invFunOn (φ ∘ f) (Metric.ball (0 : ℂ) 1) (φ w)) = φ w :=
      hcomp.invOn_invFunOn.2 (hbij_φ.mapsTo hw)
    exact hcomp.injOn hinv_mem hz (hinv_app.trans hfw.symm)
  simp only [conformalHyperbolicDist_def, heq w₁ hw₁, heq w₂ hw₂]

/-- **Canonical Schwarz–Pick witness.** Every standard unit-disk Möbius automorphism
$z \mapsto u (z - a) / (1 - \bar{a} z)$ ($|u| = 1$, $|a| < 1$) satisfies the hypotheses of
`schwarzPick_biholomorph_isometry`, preserving both hyperbolic distance and infinitesimal Poincaré
metric, whereas $z \mapsto z^2$ strictly contracts at $0$. -/
theorem schwarzPick_automorphism_witness (u : Circle) (a : Complex.UnitDisc) :
    let φ : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * z))
    DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
      Set.BijOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖deriv φ z‖ / (1 - ‖φ z‖ ^ 2) = 1 / (1 - ‖z‖ ^ 2)) ∧
      ‖deriv (fun z : ℂ ↦ z ^ 2) 0‖ / (1 - ‖(0 : ℂ) ^ 2‖ ^ 2) < 1 / (1 - ‖(0 : ℂ)‖ ^ 2) := by
  intro φ
  have hdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula u a
  have hbij : Set.BijOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    let e := TauCeti.unitDiscStandardAutomorphismEquiv u a
    have hcoe : ∀ z : Complex.UnitDisc, (e z : ℂ) = φ (z : ℂ) :=
      TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply u a
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      let z' : Complex.UnitDisc := Complex.UnitDisc.mk z (unitDisc_of_mem_ball hz)
      have hmem : ‖(e z' : ℂ)‖ < 1 := (e z').norm_lt_one
      rw [hcoe z', Complex.UnitDisc.coe_mk] at hmem
      simpa [Metric.mem_ball, dist_zero_right] using hmem
    · intro z₁ hz₁ z₂ hz₂ heq
      let u₁ : Complex.UnitDisc := Complex.UnitDisc.mk z₁ (unitDisc_of_mem_ball hz₁)
      let u₂ : Complex.UnitDisc := Complex.UnitDisc.mk z₂ (unitDisc_of_mem_ball hz₂)
      have hcoe_eq : (e u₁ : ℂ) = (e u₂ : ℂ) := by
        rw [hcoe u₁, hcoe u₂, Complex.UnitDisc.coe_mk, Complex.UnitDisc.coe_mk]
        exact heq
      have h1 : e u₁ = e u₂ := Complex.UnitDisc.coe_injective hcoe_eq
      have h2 : u₁ = u₂ := e.injective h1
      simpa [u₁, u₂] using congrArg Complex.UnitDisc.coe h2
    · intro w hw
      let w' : Complex.UnitDisc := Complex.UnitDisc.mk w (unitDisc_of_mem_ball hw)
      refine ⟨(e.symm w' : ℂ), ?_, ?_⟩
      · simpa [Metric.mem_ball, dist_zero_right] using (e.symm w').norm_lt_one
      · rw [← hcoe (e.symm w'), e.apply_symm_apply, Complex.UnitDisc.coe_mk]
  have hinf := (schwarzPick_biholomorph_isometry hdiff hbij).2.2.1
  have hstrict : ‖deriv (fun z : ℂ ↦ z ^ 2) 0‖ / (1 - ‖(0 : ℂ) ^ 2‖ ^ 2) <
      1 / (1 - ‖(0 : ℂ)‖ ^ 2) := by
    have hd0 : deriv (fun z : ℂ ↦ z ^ 2) 0 = 0 := by
      rw [(hasDerivAt_pow 2 (0 : ℂ)).deriv]
      simp
    rw [hd0]
    norm_num
  exact ⟨hdiff, hbij, hinf, hstrict⟩

/-! ### Section 4: Boundary Correspondence Homeomorphism Transfer -/

/-- **Explicit frontier homeomorphism induced by a continuous injective boundary extension.**
Given an open bounded set $U \subseteq \mathbb{C}$, an injective holomorphic map $f$ on $U$,
and a continuous injective extension $F$ on $\overline{U}$ agreeing with $f$ on $U$, restricts
`TauCeti.closureHomeomorph` to an explicit homeomorphism `frontier U ≃ₜ frontier (f '' U)`. -/
def frontierHomeomorph {U : Set ℂ} {f F : ℂ → ℂ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hfd : DifferentiableOn ℂ f U) (hfi : Set.InjOn f U)
    (hFc : ContinuousOn F (closure U)) (hFf : Set.EqOn F f U) (hFi : Set.InjOn F (closure U)) :
    frontier U ≃ₜ frontier (f '' U) := by
  have himg : F '' frontier U = frontier (f '' U) :=
    TauCeti.image_frontier_eq_frontier_image hUo hUb hfd hfi hFc hFf
  have hsub : frontier U ⊆ closure U := frontier_subset_closure
  have hcomp : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier hsub
  have hcont : ContinuousOn F (frontier U) := hFc.mono hsub
  have hinj : Set.InjOn F (frontier U) := hFi.mono hsub
  have hbij : Set.BijOn F (frontier U) (frontier (f '' U)) :=
    ⟨fun x hx ↦ himg ▸ Set.mem_image_of_mem F hx, hinj, fun y hy ↦ himg.symm ▸ hy⟩
  let e : frontier U ≃ frontier (f '' U) := hbij.equiv F
  have hcont_e : Continuous e := by
    refine continuous_induced_rng.mpr ?_
    exact hcont.comp_continuous continuous_subtype_val fun x ↦ x.2
  have : CompactSpace (frontier U) := isCompact_iff_compactSpace.mp hcomp
  exact hcont_e.homeoOfEquivCompactToT2 (f := e)

@[simp]
theorem coe_frontierHomeomorph_apply {U : Set ℂ} {f F : ℂ → ℂ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hfd : DifferentiableOn ℂ f U) (hfi : Set.InjOn f U)
    (hFc : ContinuousOn F (closure U)) (hFf : Set.EqOn F f U) (hFi : Set.InjOn F (closure U))
    (x : frontier U) :
    (frontierHomeomorph hUo hUb hfd hfi hFc hFf hFi x : ℂ) = F x := by
  rfl

theorem coe_frontierHomeomorph_symm_apply {U : Set ℂ} {f F : ℂ → ℂ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hfd : DifferentiableOn ℂ f U) (hfi : Set.InjOn f U)
    (hFc : ContinuousOn F (closure U)) (hFf : Set.EqOn F f U) (hFi : Set.InjOn F (closure U))
    (y : frontier (f '' U)) :
    ((frontierHomeomorph hUo hUb hfd hfi hFc hFf hFi).symm y : ℂ) =
      Function.invFunOn F (frontier U) y := by
  have himg : F '' frontier U = frontier (f '' U) :=
    TauCeti.image_frontier_eq_frontier_image hUo hUb hfd hfi hFc hFf
  have hy_img : (y : ℂ) ∈ F '' frontier U := by
    rw [himg]
    exact y.2
  have hmem_inv : Function.invFunOn F (frontier U) y ∈ frontier U :=
    Function.invFunOn_mem hy_img
  have hF_inv : F (Function.invFunOn F (frontier U) y) = y :=
    Function.invFunOn_eq hy_img
  have hF_symm : F ((frontierHomeomorph hUo hUb hfd hfi hFc hFf hFi).symm y : ℂ) = y := by
    have h1 := congrArg Subtype.val
      ((frontierHomeomorph hUo hUb hfd hfi hFc hFf hFi).apply_symm_apply y)
    rwa [coe_frontierHomeomorph_apply] at h1
  exact hFi (frontier_subset_closure ((frontierHomeomorph hUo hUb hfd hfi hFc hFf hFi).symm y).2)
    (frontier_subset_closure hmem_inv) (hF_symm.trans hF_inv.symm)

/-- **Boundary correspondence simultaneous homeomorphism transfer.**
Under an open bounded domain $U \subseteq \mathbb{C}$, an injective holomorphic map $f$ on $U$,
and a continuous injective extension $F$ on $\overline{U}$ agreeing with $f$ on $U$:
1. $F(\overline{U}) = \overline{f(U)}$ and $F(\partial U) = \partial(f(U))$;
2. $f(U)$ and $F(\partial U)$ are disjoint;
3. $f$ induces simultaneous homeomorphisms on the interior $U \simeq_t f(U)$, closure
   $\overline{U} \simeq_t \overline{f(U)}$, and boundary $\partial U \simeq_t \partial(f(U))$;
4. $f$ is conformal throughout $U$ with holomorphic inverse on $f(U)$. -/
theorem boundaryCorrespondence_homeomorph_transfer {U : Set ℂ} {f F : ℂ → ℂ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hfd : DifferentiableOn ℂ f U) (hfi : Set.InjOn f U)
    (hFc : ContinuousOn F (closure U)) (hFf : Set.EqOn F f U) (hFi : Set.InjOn F (closure U)) :
    F '' closure U = closure (f '' U) ∧
      F '' frontier U = frontier (f '' U) ∧
      Disjoint (f '' U) (F '' frontier U) ∧
      Nonempty (U ≃ₜ f '' U) ∧
      Nonempty (closure U ≃ₜ closure (f '' U)) ∧
      Nonempty (frontier U ≃ₜ frontier (f '' U)) ∧
      (∀ z ∈ U, ConformalAt f z) ∧
      DifferentiableOn ℂ (Function.invFunOn f U) (f '' U) := by
  have hbijU : Set.BijOn f U (f '' U) :=
    ⟨Set.mapsTo_image f U, hfi, Set.surjOn_image f U⟩
  have hdisj : Disjoint (f '' U) (F '' frontier U) := by
    rw [Set.disjoint_left]
    rintro _ hmem ⟨w, hw, rfl⟩
    exact TauCeti.notMem_image_of_mem_frontier hUo hfd hfi hFc hFf hw hmem
  exact ⟨TauCeti.image_closure_eq_closure_image hUb hFc hFf,
    TauCeti.image_frontier_eq_frontier_image hUo hUb hfd hfi hFc hFf,
    hdisj,
    ⟨hfd.toHomeomorphOfBijOn hUo hbijU⟩,
    ⟨TauCeti.closureHomeomorph hUb hFc hFf hFi⟩,
    ⟨frontierHomeomorph hUo hUb hfd hfi hFc hFf hFi⟩,
    fun _ hz ↦ hfd.conformalAt_of_isOpen_of_injOn hUo hfi hz,
    DifferentiableOn.invFunOn hfd hUo hfi⟩

/-- **Boundary-correspondence Koebe radius bridge.** If $f$ is holomorphic and injective on
$B(0, 1)$ with $f(0) = 0$ and extends continuously to $\overline{B(0, 1)}$ as $F$, then the
Koebe covering radius of $f(B(0, 1))$ equals the distance from $0$ to the boundary curve
$F(S^1)$; if $f \in \mathcal{S}$, this boundary distance is at least $1 / 4$. -/
theorem boundaryCorrespondence_disk_koebeRadius_eq_infDist_sphere {f F : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hfi : Set.InjOn f (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hFc : ContinuousOn F (Metric.closedBall (0 : ℂ) 1))
    (hFf : Set.EqOn F f (Metric.ball (0 : ℂ) 1)) :
    Complex.koebeRadius (f '' Metric.ball (0 : ℂ) 1) =
      Metric.infDist 0 (F '' Metric.sphere (0 : ℂ) 1) := by
  have hF_img : F '' Metric.ball (0 : ℂ) 1 = f '' Metric.ball (0 : ℂ) 1 := hFf.image_eq
  have hFd : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) := hfd.congr hFf
  have hFi : Set.InjOn F (Metric.ball (0 : ℂ) 1) := hfi.congr hFf.symm
  have hF0 : F 0 = 0 := by
    rw [hFf (Metric.mem_ball_self zero_lt_one), hf0]
  rw [← hF_img]
  exact Complex.koebeRadius_image_ball_eq_infDist_sphere hFc hFd hFi hF0

/-- **Boundary correspondence + finite Dirichlet area bridge on the unit disk.**
If $f$ is holomorphic and injective on $B(0, 1)$ and extends continuously to $\overline{B(0, 1)}$
as $F$, then the image $f(B(0, 1))$ is bounded of finite planar measure, $|f'|^2$ is integrable on
$B(0, 1)$, and `Complex.diskDirichletArea f 1 = (volume (f '' Metric.ball (0 : ℂ) 1)).toReal`. -/
theorem boundaryCorrespondence_disk_volume_eq_dirichletArea {f F : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hfi : Set.InjOn f (Metric.ball (0 : ℂ) 1))
    (hFc : ContinuousOn F (Metric.closedBall (0 : ℂ) 1))
    (hFf : Set.EqOn F f (Metric.ball (0 : ℂ) 1)) :
    Bornology.IsBounded (f '' Metric.ball (0 : ℂ) 1) ∧
      volume (f '' Metric.ball (0 : ℂ) 1) ≠ ⊤ ∧
      IntegrableOn (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) (Metric.ball (0 : ℂ) 1) volume ∧
      Complex.diskDirichletArea f 1 = (volume (f '' Metric.ball (0 : ℂ) 1)).toReal := by
  have hcomp : IsCompact (F '' Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hFc
  have hsub : f '' Metric.ball (0 : ℂ) 1 ⊆ F '' Metric.closedBall (0 : ℂ) 1 := by
    rw [← hFf.image_eq]
    exact Set.image_mono Metric.ball_subset_closedBall
  have hbdd : Bornology.IsBounded (f '' Metric.ball (0 : ℂ) 1) :=
    hcomp.isBounded.subset hsub
  have hfin : volume (f '' Metric.ball (0 : ℂ) 1) ≠ ⊤ := hbdd.measure_lt_top.ne
  have hint : IntegrableOn (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) (Metric.ball (0 : ℂ) 1) volume :=
    TauCeti.integrableOn_norm_deriv_sq_of_isBounded
      (fun z hz ↦ (hfd z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz))
      Metric.isOpen_ball.nullMeasurableSet hfi hbdd
  have hvol : Complex.diskDirichletArea f 1 = (volume (f '' Metric.ball (0 : ℂ) 1)).toReal :=
    Complex.diskDirichletArea_eq_volume_image_of_mem_Icc hfd ⟨zero_le_one, le_rfl⟩ hfi
  exact ⟨hbdd, hfin, hint, hvol⟩

/-- **Argument-principle + boundary-correspondence bridge for winding interiors.**
If $f$ satisfies `argumentPrinciple_univalence_criterion` and is injective on the closed unit
disk $\overline{B(0, 1)}$, then $f$ induces homeomorphisms
$\overline{B(0, 1)} \simeq_t \overline{\mathrm{windingInterior}(f)}$ and
$S^1 \simeq_t \partial(\mathrm{windingInterior}(f))$. -/
theorem boundaryCorrespondence_windingInterior_homeomorph {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hnc : ¬ Set.EqOn f (fun _ ↦ f 0) (Metric.ball (0 : ℂ) 1))
    (hle : ∀ w ∉ f '' Metric.sphere (0 : ℂ) 1, (Complex.unitCircleWindingNumber f w).re ≤ 1)
    (hinj_cl : Set.InjOn f (Metric.closedBall (0 : ℂ) 1)) :
    Nonempty (Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (Complex.windingInterior f)) ∧
      Nonempty (Metric.sphere (0 : ℂ) 1 ≃ₜ frontier (Complex.windingInterior f)) := by
  have himg := Complex.image_ball_eq_windingInterior hf hnc hle
  have hfd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    (hf.mono Metric.ball_subset_closedBall).differentiableOn
  have hfi : Set.InjOn f (Metric.ball (0 : ℂ) 1) :=
    hinj_cl.mono Metric.ball_subset_closedBall
  have hcl_ball : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
    closure_ball (0 : ℂ) one_ne_zero
  have hfr_ball : frontier (Metric.ball (0 : ℂ) 1) = Metric.sphere (0 : ℂ) 1 :=
    frontier_ball (0 : ℂ) one_ne_zero
  have hFc : ContinuousOn f (closure (Metric.ball (0 : ℂ) 1)) := by
    rw [hcl_ball]
    exact hf.continuousOn
  have hFi : Set.InjOn f (closure (Metric.ball (0 : ℂ) 1)) := by
    rwa [hcl_ball]
  have htr := boundaryCorrespondence_homeomorph_transfer Metric.isOpen_ball
    Metric.isBounded_ball hfd hfi hFc (Set.eqOn_refl f _) hFi
  rw [himg, hcl_ball, hfr_ball] at htr
  exact ⟨htr.2.2.2.2.1, htr.2.2.2.2.2.1⟩

/-- **Non-degenerate boundary-correspondence witness.** The affine conformal map
$f(z) = 2z + 1$ on $B(0, 1)$ satisfies all hypotheses of
`boundaryCorrespondence_homeomorph_transfer` and `frontierHomeomorph`, mapping the unit circle
$S^1$ homeomorphically onto `frontier (f '' B(0, 1)) = f '' S^1` with exact area $4\pi$. -/
theorem boundaryCorrespondence_affine_witness :
    let f : ℂ → ℂ := fun z ↦ 2 * z + 1
    f '' Metric.sphere (0 : ℂ) 1 = frontier (f '' Metric.ball (0 : ℂ) 1) ∧
      Nonempty (Metric.sphere (0 : ℂ) 1 ≃ₜ frontier (f '' Metric.ball (0 : ℂ) 1)) ∧
      Complex.diskDirichletArea f 1 = (volume (f '' Metric.ball (0 : ℂ) 1)).toReal ∧
      Complex.diskDirichletArea f 1 = 4 * Real.pi := by
  intro f
  have hfd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    ((differentiable_id.const_mul (2 : ℂ)).add (differentiable_const 1)).differentiableOn
  have hfc : Continuous f := by fun_prop
  have hfi_all : Function.Injective f := fun z₁ z₂ h ↦ by
    have h1 : (2 : ℂ) * z₁ = (2 : ℂ) * z₂ := add_right_cancel h
    exact mul_left_cancel₀ two_ne_zero h1
  have hfr_ball : frontier (Metric.ball (0 : ℂ) 1) = Metric.sphere (0 : ℂ) 1 :=
    frontier_ball (0 : ℂ) one_ne_zero
  have htr := boundaryCorrespondence_homeomorph_transfer Metric.isOpen_ball
    Metric.isBounded_ball hfd hfi_all.injOn hfc.continuousOn (Set.eqOn_refl f _) hfi_all.injOn
  have hvol := boundaryCorrespondence_disk_volume_eq_dirichletArea hfd hfi_all.injOn
    hfc.continuousOn (Set.eqOn_refl f _)
  have harea : Complex.diskDirichletArea f 1 = 4 * Real.pi := by
    rw [Complex.diskDirichletArea_def]
    have hderiv : ∀ z : ℂ, deriv f z = 2 := fun z ↦ by
      have h : HasDerivAt f (2 * 1 + 0) z :=
        ((hasDerivAt_id' z).const_mul (2 : ℂ)).add (hasDerivAt_const z (1 : ℂ))
      simpa using h.deriv
    have hfn : (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) = fun _ : ℂ ↦ (4 : ℝ) := by
      ext z
      rw [hderiv z, Complex.norm_ofNat]
      norm_num
    rw [hfn, setIntegral_const, smul_eq_mul, Measure.real_def, Complex.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.coe_toReal]
    have hpi : (NNReal.pi : ℝ) = Real.pi := rfl
    rw [hpi]
    ring
  rw [hfr_ball] at htr
  exact ⟨htr.2.1, htr.2.2.2.2.2.1, hvol.2.2.2, harea⟩

end ComplexAnalysis.ConformalUnivalentInterop
