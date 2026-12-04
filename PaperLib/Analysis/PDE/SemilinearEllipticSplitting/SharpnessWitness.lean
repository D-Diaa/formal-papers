/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemilinearEllipticSplitting.SolitonWitness

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Hypothesis-Sharpness Counterexamples for Autonomous Ground States and Profile Splitting

Under standard Lean axioms, hypothesis-sharpness counterexamples showing that the structural
hypotheses of the autonomous whole-space ground-state, fixed-frequency uniqueness, Pohozaev virial,
Esteban--Lions monotonicity, and Benci--Cerami profile-splitting theorems cannot be omitted.

## Main declarations

* `PaperLib.not_bddBelow_autonomousEnergy_of_massSupercritical`,
  `PaperLib.not_exists_isAutonomousGroundStateAt_of_massSupercritical`,
  `PaperLib.not_exists_isAutonomousGroundStateAt_of_nonpos_mass`,
  `PaperLib.not_exists_isAutonomousGroundStateAt_two`: sharpness of mass-subcriticality
  ($p < 2_c(N)$), positive mass ($\rho > 0$), and superlinearity ($p > 2$) for constrained
  ground states.
* `PaperLib.not_exists_fixedFreq_nehari_minimizer_of_neg`,
  `PaperLib.not_exists_fixedFreq_sol_two`: sharpness of positive frequency ($\lambda > 0$) and
  superlinearity ($p > 2$) for fixed-frequency ground states.
* `PaperLib.sechSoliton_two_smul_not_pohozaev`,
  `PaperLib.sechSoliton_constPot_weakSol_not_pohozaev`: sharpness of the autonomous weak PDE
  hypothesis for the whole-space Pohozaev virial identity.
* `PaperLib.exists_weakSol_zeroDerivPot_sechSoliton`,
  `PaperLib.exists_weakSol_zeroMass_arctan`: sharpness of the non-vanishing directional derivative
  and positive-mass hypotheses in Esteban--Lions nonexistence.
* `PaperLib.exists_weakPalaisSmaleSeq_zeroFreq_not_hasBenciCeramiDecomp`: sharpness of the
  positive-frequency hypothesis $\lambda > 0$ in Benci--Cerami profile splitting in every dimension
  $N \ge 1$ via a unit-$L^2$-mass vanishing weak Palais--Smale sequence.

## References

* H. Berestycki and P.-L. Lions, *Nonlinear scalar field equations, I existence of a ground state*,
  Arch. Rational Mech. Anal. 82 (1983), 313--345 (DOI: `10.1007/bf00250555`).
* M. J. Esteban and P.-L. Lions, *Existence and non-existence results for semilinear elliptic
  problems in unbounded domains*, Proc. Roy. Soc. Edinburgh Sect. A 93 (1982), 1--14
  (DOI: `10.1017/s0308210500031607`).
* V. Benci and G. Cerami, *Positive solutions of some nonlinear elliptic problems in exterior
  domains*, Arch. Rational Mech. Anal. 99 (1987), 283--300 (DOI: `10.1007/bf00282048`).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010 (DOI: `10.1007/978-0-387-70914-7`).
* A. Ambrosetti and A. Malchiodi, *Nonlinear Analysis and Semilinear Elliptic Problems*,
  Cambridge University Press, 2007 (DOI: `10.1017/cbo9780511618260`).
-/

public section
noncomputable section

namespace PaperLib

open Filter _root_.MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

private lemma ae_false_absurd {N : ℕ} (h : ∀ᵐ _ : ℝ^[N], False) : False :=
  (NeZero.ne (volume : Measure ℝ^[N]))
    (Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp h))

private lemma norm_rpow_four_sub_two_le (a b B : ℝ) (h : |a| ≤ B) :
    ‖|a| ^ ((4 : ℝ) - 2) * a * b‖ ≤ B ^ 2 * (|a| * |b|) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _),
    show (4 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) h 2)
    (mul_nonneg (abs_nonneg a) (abs_nonneg b))

private lemma exists_unit_bump_w1p0 {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    ∃ u : H₀¹(⊤Ω[N]), 0 < ‖W1p.value (u : H¹(⊤Ω[N]))‖ ∧ 0 < ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ∧
      Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) volume ∧
      0 < (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ∧
      ∀ᵐ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ≤ 1 := by
  obtain ⟨g, hgs, hgc, hg, hg01, hgx⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℝ^[N])) zero_lt_one))
  let φ : 𝓓(⊤Ω[N], ℝ) := ⟨g, hg, hgc, subset_univ _⟩
  let u₁ : H₀¹(⊤Ω[N]) :=
    ⟨W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hval₁ : (W1p.value (u₁ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] g :=
    W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ
  have hgrad₁ : (W1p.gradient (u₁ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ g :=
    W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ
  have hnval₁ : 0 < ‖W1p.value (u₁ : H¹(⊤Ω[N]))‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hz : (W1p.value (u₁ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] (0 : ℝ^[N] → ℝ) := by
      rw [h0]; simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
    have h00 :=
      congrFun (Measure.eq_of_ae_eq (hval₁.symm.trans hz) hg.continuous continuous_const) 0
    rw [hgx, Pi.zero_apply] at h00; exact one_ne_zero h00
  have hngrad₁ : 0 < ‖W1p.gradient (u₁ : H¹(⊤Ω[N]))‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hz : (W1p.gradient (u₁ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] (0 : ℝ^[N] → ℝ^[N]) := by
      rw [h0]; simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero (ℝ^[N]) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
    have hdg0 : ∇ g =ᵐ[volume] (0 : ℝ^[N] → ℝ^[N]) := hgrad₁.symm.trans hz
    have hcont_g : Continuous (∇ g) :=
      (InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp (hg.continuous_fderiv (by simp))
    have hfderiv_all : ∀ x : ℝ^[N], fderiv ℝ g x = 0 := fun x ↦ by
      ext v; rw [← inner_gradient_left,
        congrFun (Measure.eq_of_ae_eq hdg0 hcont_g continuous_const) x, Pi.zero_apply,
        inner_zero_left, zero_apply]
    let e : ℝ^[N] := (2 : ℝ) • PiLp.single 2 ⟨0, hN⟩ (1 : ℝ)
    have he_not : e ∉ tsupport g := fun hm ↦ by
      have hlt : ‖e‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hgs hm
      have hne2 : ‖e‖ = 2 := by simp [e, norm_smul, PiLp.norm_single]
      linarith
    linarith [is_const_of_fderiv_eq_zero (hg.differentiable (by simp)) hfderiv_all e 0,
      image_eq_zero_of_notMem_tsupport he_not, hgx]
  have hint_g : Integrable (fun x : ℝ^[N] ↦ |g x| ^ p) volume :=
    (hg.continuous.abs.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (hgc.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by rw [abs_zero, Real.zero_rpow hp.ne']))
  have hint_g_pos : 0 < ∫ x : ℝ^[N], |g x| ^ p := by
    by_contra hle
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint_g).mp
      (le_antisymm (not_lt.mp hle) (integral_nonneg fun _ ↦ by positivity))
    have h00 := congrFun (Measure.eq_of_ae_eq hae
      (hg.continuous.abs.rpow_const fun _ ↦ Or.inr hp.le) continuous_const) 0
    simp [hgx] at h00
  have hp_ae : (fun x : ℝ^[N] ↦ |W1p.value (u₁ : H¹(⊤Ω[N])) x| ^ p) =ᵐ[volume] fun x ↦ |g x| ^ p :=
    hval₁.mono fun x hx ↦ congrArg (fun t : ℝ ↦ |t| ^ p) hx
  refine ⟨u₁, hnval₁, hngrad₁, hint_g.congr hp_ae.symm, by rwa [integral_congr_ae hp_ae],
    hval₁.mono fun x hx ↦ ?_⟩
  have hgx' := hg01 (mem_range_self x)
  rw [hx, abs_of_nonneg hgx'.1]; exact hgx'.2

private lemma exists_smooth_bump_w1p0 {N : ℕ} (hN : 1 ≤ N) {p ρ : ℝ} (hp : 0 < p) (hρ : 0 < ρ) :
    ∃ u : H₀¹(⊤Ω[N]), u ∈ massSphere ⊤Ω[N] ρ ∧ 0 < ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ∧
      Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) volume ∧
      0 < (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ≤ M := by
  obtain ⟨u₁, hnval₁, hngrad₁, hint₁, hint₁_pos, hbdd₁⟩ := exists_unit_bump_w1p0 hN hp
  let c : ℝ := ρ / ‖W1p.value (u₁ : H¹(⊤Ω[N]))‖
  have hc : 0 < c := div_pos hρ hnval₁
  have hval_c : (W1p.value ((c • u₁ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ c * W1p.value (u₁ : H¹(⊤Ω[N])) x := by
    have hs := W1p.value_smul_ae c (u₁ : H¹(⊤Ω[N]))
    simp only [Opens.coe_top, Measure.restrict_univ] at hs
    exact hs.mono fun x hx ↦ by
      change W1p.value (c • (u₁ : H¹(⊤Ω[N]))) x = _; rw [hx, Pi.smul_apply, smul_eq_mul]
  have hp_ae : (fun x : ℝ^[N] ↦ |W1p.value ((c • u₁ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p) =ᵐ[volume]
      fun x ↦ c ^ p * |W1p.value (u₁ : H¹(⊤Ω[N])) x| ^ p := hval_c.mono fun x hx ↦ by
    dsimp only; rw [hx, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  refine ⟨c • u₁, ?_, ?_, (hint₁.const_mul (c ^ p)).congr hp_ae.symm, ?_, c, hc.le, ?_⟩
  · rw [mem_massSphere_iff, Submodule.coe_smul, W1p.value_smul, norm_smul,
      Real.norm_of_nonneg hc.le, div_mul_cancel₀ _ hnval₁.ne']
  · rw [Submodule.coe_smul, W1p.gradient_smul, norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_pos hc hngrad₁
  · rw [integral_congr_ae hp_ae, integral_const_mul]
    exact mul_pos (Real.rpow_pos_of_pos hc p) hint₁_pos
  · filter_upwards [hval_c, hbdd₁] with x hx hb
    calc |W1p.value ((c • u₁ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x|
        = |c * W1p.value (u₁ : H¹(⊤Ω[N])) x| := congrArg abs hx
      _ = |c| * |W1p.value (u₁ : H¹(⊤Ω[N])) x| := abs_mul _ _
      _ = c * |W1p.value (u₁ : H¹(⊤Ω[N])) x| := congrArg (· * _) (abs_of_pos hc)
      _ ≤ c := mul_le_of_le_one_right hc.le hb

/-- Mass-supercritical unboundedness below: for $N \ge 1$, $p > 2 + 4 / N$, and $\rho > 0$,
`autonomousEnergy` is not bounded below on the mass sphere $S_\rho(\mathbb{R}^N)$. -/
theorem not_bddBelow_autonomousEnergy_of_massSupercritical {N : ℕ} (hN : 1 ≤ N) {p ρ : ℝ}
    (hp : massCriticalExponent N < p) (hρ : 0 < ρ) :
    ¬ BddBelow (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [massCriticalExponent_def] at hp
  have hp0 : 0 < p := zero_lt_two.trans (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hNpos])
  have hα : 2 < (N : ℝ) * (p - 2) / 2 := by
    have := (div_lt_iff₀ hNpos).mp (by linarith : 4 / (N : ℝ) < p - 2); linarith
  obtain ⟨u₀, hu₀_sph, _, _, hI_pos, _⟩ := exists_smooth_bump_w1p0 hN hp0 hρ
  rintro ⟨M, hM⟩
  let G : ℝ := ‖W1p.gradient (u₀ : H¹(⊤Ω[N]))‖ ^ 2
  let I : ℝ := ∫ x : ℝ^[N], |W1p.value (u₀ : H¹(⊤Ω[N])) x| ^ p
  have hlim : Tendsto (fun t : ℝ ↦ (1 / p) * I * t ^ ((N : ℝ) * (p - 2) / 2 - 2)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα)).const_mul_atTop (mul_pos (one_div_pos.mpr hp0) hI_pos)
  obtain ⟨t, ht1, ht_big⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hlim.eventually_gt_atTop ((1 / 2) * G + |M| + 1))).exists
  have ht : 0 < t := zero_lt_one.trans_le ht1
  have hle : M ≤ autonomousEnergy ⊤Ω[N] p (W1p0.fiberDilateUniv t ht u₀) :=
    hM ⟨_, (fiberDilateUniv_mem_massSphere_iff t ht).mpr hu₀_sph, rfl⟩
  rw [autonomousEnergy_fiberDilateUniv t ht p u₀] at hle
  have htpow : t ^ ((N : ℝ) * (p - 2) / 2) = t ^ 2 * t ^ ((N : ℝ) * (p - 2) / 2 - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add ht]; congr 1; ring
  have hle' : M ≤ t ^ 2 * ((1 / 2) * G - (1 / p) * I * t ^ ((N : ℝ) * (p - 2) / 2 - 2)) := by
    have hrew : (1 / 2) * t ^ 2 * G - (1 / p) * t ^ ((N : ℝ) * (p - 2) / 2) * I =
        t ^ 2 * ((1 / 2) * G - (1 / p) * I * t ^ ((N : ℝ) * (p - 2) / 2 - 2)) := by
      rw [htpow]; ring
    linarith [hle]
  have hneg : t ^ 2 * ((1 / 2) * G - (1 / p) * I * t ^ ((N : ℝ) * (p - 2) / 2 - 2)) ≤
      -(t ^ 2 * (|M| + 1)) := by nlinarith [mul_le_mul_of_nonneg_left ht_big.le (sq_nonneg t)]
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  nlinarith [neg_abs_le M, abs_nonneg M]

/-- Refutation of mass-constrained ground-state existence in the mass-supercritical regime
$p > 2 + 4 / N$ ($N \ge 1$, $\rho > 0$). -/
theorem not_exists_isAutonomousGroundStateAt_of_massSupercritical {N : ℕ} (hN : 1 ≤ N) {p ρ : ℝ}
    (hp : massCriticalExponent N < p) (hρ : 0 < ρ) :
    ¬ ∃ (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ) (m lam_inf c₁ : ℝ),
      IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁ := by
  rintro ⟨w, w_rad, m, lam_inf, c₁, h⟩
  exact not_bddBelow_autonomousEnergy_of_massSupercritical hN hp hρ
    (isAutonomousGroundStateAt_iff.mp h).2.1.1

/-- Refutation of mass-constrained ground-state existence when $\rho \le 0$. -/
theorem not_exists_isAutonomousGroundStateAt_of_nonpos_mass {N : ℕ} {p ρ : ℝ} (hρ : ρ ≤ 0) :
    ¬ ∃ (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ) (m lam_inf c₁ : ℝ),
      IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁ := by
  rintro ⟨w, w_rad, m, lam_inf, c₁, h⟩
  have h' := isAutonomousGroundStateAt_iff.mp h
  have hw0 : W1p.value (w : H¹(⊤Ω[N])) = 0 :=
    norm_eq_zero.mp (le_antisymm ((mem_massSphere_iff.mp h'.1.1) ▸ hρ) (norm_nonneg _))
  have hz := Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at hz
  refine ae_false_absurd (N := N) ((h'.2.2.1.2.2.2.2.1.symm.trans (hw0 ▸ hz)).mono fun x hx0 ↦ ?_)
  dsimp only at hx0
  have hxp := h'.2.2.1.2.2.1 ‖x‖ (norm_nonneg x)
  rw [hx0, Pi.zero_apply] at hxp; exact lt_irrefl 0 hxp

/-- Refutation of mass-constrained ground-state existence at the linear exponent $p = 2$ for
$N \ge 1$. -/
theorem not_exists_isAutonomousGroundStateAt_two {N : ℕ} (hN : 1 ≤ N) (ρ : ℝ) :
    ¬ ∃ (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ) (m lam_inf c₁ : ℝ),
      IsAutonomousGroundStateAt 2 ρ w w_rad m lam_inf c₁ := by
  rintro ⟨w, w_rad, m, lam_inf, c₁, h⟩
  have h' := isAutonomousGroundStateAt_iff.mp h
  have hgw0 : W1p.gradient (w : H¹(⊤Ω[N])) = 0 := by
    have hle : m ≤ autonomousEnergy ⊤Ω[N] 2 (W1p0.fiberDilateUniv (1 / 2) (by norm_num) w) := by
      rw [h'.2.1.2.2.1]
      exact csInf_le h'.2.1.1
        ⟨_, (fiberDilateUniv_mem_massSphere_iff _ (by norm_num)).mpr h'.1.1, rfl⟩
    rw [h'.2.1.2.1, autonomousEnergy_fiberDilateUniv (1 / 2) (by norm_num) 2 w,
      autonomousEnergy_def] at hle
    simp only [Opens.coe_top, setIntegral_univ, sub_self, mul_zero, zero_div, Real.rpow_zero,
      mul_one] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hf_cd : ContDiff ℝ 2 (fun x : ℝ^[N] ↦ w_rad ‖x‖) := h'.2.2.1.2.1
  have hz := Lp.coeFn_zero (ℝ^[N]) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at hz
  have hdg0 : ∇ (fun x : ℝ^[N] ↦ w_rad ‖x‖) =ᵐ[volume] (0 : ℝ^[N] → ℝ^[N]) :=
    h'.2.2.1.2.2.2.2.2.symm.trans (hgw0 ▸ hz)
  have hcont_g : Continuous (∇ (fun x : ℝ^[N] ↦ w_rad ‖x‖)) :=
    (InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp
      ((hf_cd.of_le one_le_two).continuous_fderiv one_ne_zero)
  have hfderiv_all : ∀ x : ℝ^[N], fderiv ℝ (fun y : ℝ^[N] ↦ w_rad ‖y‖) x = 0 := fun x ↦ by
    ext v; rw [← inner_gradient_left,
      congrFun (Measure.eq_of_ae_eq hdg0 hcont_g continuous_const) x, Pi.zero_apply,
      inner_zero_left, zero_apply]
  have hconst := is_const_of_fderiv_eq_zero ((hf_cd.of_le one_le_two).differentiable one_ne_zero)
    hfderiv_all (PiLp.single 2 ⟨0, hN⟩ (1 : ℝ)) 0
  have hwr_eq : w_rad 1 = w_rad 0 := by simpa [PiLp.norm_single] using hconst
  exact (h'.2.2.1.2.2.2.1 (le_rfl : (0 : ℝ) ∈ Ici 0)
    (by norm_num : (1 : ℝ) ∈ Ici 0) zero_lt_one).ne hwr_eq

private lemma autonomousAction_eq_of_nehari {N : ℕ} {p lam I : ℝ} {v : H₀¹(⊤Ω[N])}
    (hI : (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) = I)
    (hneh : ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2 + lam * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2 = I) :
    autonomousAction ⊤Ω[N] p lam v = (1 / 2 - 1 / p) * I := by
  rw [autonomousAction_def, autonomousEnergy_def]
  simp only [Opens.coe_top, setIntegral_univ, hI]
  linarith

private lemma smul_nehari_action_of {N : ℕ} {p lam ε b s : ℝ} (hs : 0 < s)
    (hsp : s ^ p * b = s ^ 2 * ε) {u : H₀¹(⊤Ω[N])} (hu_val : ‖W1p.value (u : H¹(⊤Ω[N]))‖ = 1)
    (hu_eq : ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 + lam = ε)
    (hu_int : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) volume)
    (hu_I : (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) = b) :
    IsMassNehariMember ⊤Ω[N] p lam 0 (s • u) ∧
      autonomousAction ⊤Ω[N] p lam (s • u) = (1 / 2 - 1 / p) * (s ^ 2 * ε) := by
  let v : H₀¹(⊤Ω[N]) := s • u
  have hv_ae : (fun x : ℝ^[N] ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) =ᵐ[volume]
      fun x ↦ s ^ p * |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
    have hsm := W1p.value_smul_ae s (u : H¹(⊤Ω[N]))
    simp only [Opens.coe_top, Measure.restrict_univ] at hsm
    exact hsm.mono fun x hx ↦ by
      change |W1p.value (s • (u : H¹(⊤Ω[N]))) x| ^ p = _
      rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs,
        Real.mul_rpow hs.le (abs_nonneg _)]
  have hv_I : (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) = s ^ 2 * ε := by
    rw [integral_congr_ae hv_ae, integral_const_mul, hu_I, hsp]
  have hv_nval : ‖W1p.value (v : H¹(⊤Ω[N]))‖ = s := by
    change ‖W1p.value (s • (u : H¹(⊤Ω[N])))‖ = s
    rw [W1p.value_smul, norm_smul, Real.norm_of_nonneg hs.le, hu_val, mul_one]
  have hv_ngrad : ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2 =
      s ^ 2 * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by
    change ‖W1p.gradient (s • (u : H¹(⊤Ω[N])))‖ ^ 2 = _
    rw [W1p.gradient_smul, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
  have hv_neh_s2ε : ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2 +
      lam * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2 = s ^ 2 * ε := by
    rw [hv_ngrad, hv_nval]; linear_combination s ^ 2 * hu_eq
  refine ⟨?_, autonomousAction_eq_of_nehari hv_I hv_neh_s2ε⟩
  rw [isMassNehariMember_iff]
  refine ⟨fun h0 ↦ by
      change v = 0 at h0
      rw [h0, Submodule.coe_zero, W1p.value_zero, norm_zero] at hv_nval; linarith,
    by simp, by simpa only [Opens.coe_top, Measure.restrict_univ] using
      (hu_int.const_mul (s ^ p)).congr hv_ae.symm, ?_⟩
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top, setIntegral_univ]
  exact hv_neh_s2ε.trans hv_I.symm

/-- Refutation of fixed-frequency positive radial Nehari minimizers when $\lambda < 0$ ($N \ge 1$,
$p > 2$). -/
theorem not_exists_fixedFreq_nehari_minimizer_of_neg {N : ℕ} (hN : 1 ≤ N) {p lam : ℝ}
    (hp : 2 < p) (hlam : lam < 0) :
    ¬ ∃ (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ),
      IsMassNehariMember ⊤Ω[N] p lam 0 w ∧
      (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
      ((W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) ∧
      ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 v →
        autonomousAction ⊤Ω[N] p lam w ≤ autonomousAction ⊤Ω[N] p lam v := by
  rintro ⟨w, w_rad, hw_neh, hw_pos, hw_ae, hw_min⟩
  have hp0 : 0 < p := zero_lt_two.trans hp
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hcoef : 0 < 1 / 2 - 1 / p := by
    rw [sub_pos, one_div_lt_one_div hp0 zero_lt_two]; exact hp
  obtain ⟨_, _, hw_int, hw_eq⟩ := isMassNehariMember_iff.mp hw_neh
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top,
    Measure.restrict_univ] at hw_int hw_eq
  have hw_I_pos : 0 < ∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p := by
    by_contra hle
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hw_int).mp
      (le_antisymm (not_lt.mp hle) (integral_nonneg fun _ ↦ by positivity))
    refine ae_false_absurd (N := N) (hae0.mp (hw_ae.mono fun x hxw hx0 ↦ ?_))
    have hp' := Real.rpow_pos_of_pos (abs_pos.mpr (hw_pos _ (norm_nonneg x)).ne') p
    dsimp only at hx0; rw [hxw, Pi.zero_apply] at hx0; linarith
  have hw_act_pos : 0 < autonomousAction ⊤Ω[N] p lam w := by
    rw [autonomousAction_def, autonomousEnergy_def]; simp only [Opens.coe_top, setIntegral_univ]
    have hrew : (1 / 2 : ℝ) * ‖W1p.gradient (w : H¹(⊤Ω[N]))‖ ^ 2 -
        (1 / p) * (∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p) +
        lam / 2 * ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 =
        (1 / 2 - 1 / p) * ∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p := by
      linear_combination (1 / 2 : ℝ) * hw_eq
    rw [hrew]; exact mul_pos hcoef hw_I_pos
  obtain ⟨u₀, hu₀_sph, hu₀_gpos, hu₀_int, hu₀_Ipos, _⟩ := exists_smooth_bump_w1p0 hN hp0 zero_lt_one
  let G₀ : ℝ := ‖W1p.gradient (u₀ : H¹(⊤Ω[N]))‖ ^ 2
  have hG₀ : 0 < G₀ := pow_pos hu₀_gpos 2
  let I₀ : ℝ := ∫ x : ℝ^[N], |W1p.value (u₀ : H¹(⊤Ω[N])) x| ^ p
  let t₀ : ℝ := √((-lam) / G₀)
  have ht₀ : 0 < t₀ := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hlam) hG₀)
  let α : ℝ := (N : ℝ) * (p - 2) / 2
  let b₀ : ℝ := t₀ ^ α * I₀
  have hb₀ : 0 < b₀ := mul_pos (Real.rpow_pos_of_pos ht₀ α) hu₀_Ipos
  let ε : ℝ := min 1 (autonomousAction ⊤Ω[N] p lam w * b₀ ^ (2 / (p - 2)) / (2 * (1 / 2 - 1 / p)))
  have hε_pos : 0 < ε := lt_min zero_lt_one
    (div_pos (mul_pos hw_act_pos (Real.rpow_pos_of_pos hb₀ _)) (mul_pos zero_lt_two hcoef))
  let t : ℝ := √(((-lam) + ε) / G₀)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos (by linarith) hG₀)
  have ht_ge : t₀ ≤ t := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hG₀.le)
  have ht_sq : t ^ 2 * G₀ + lam = ε := by
    rw [Real.sq_sqrt (div_nonneg (by linarith) hG₀.le), div_mul_cancel₀ _ hG₀.ne']; ring
  let u_t : H₀¹(⊤Ω[N]) := W1p0.fiberDilateUniv t ht_pos u₀
  have hut_val : ‖W1p.value (u_t : H¹(⊤Ω[N]))‖ = 1 := by
    rw [W1p0.norm_value_fiberDilateUniv, mem_massSphere_iff.mp hu₀_sph]
  have hut_grad : ‖W1p.gradient (u_t : H¹(⊤Ω[N]))‖ ^ 2 = t ^ 2 * G₀ := by
    rw [W1p0.norm_gradient_fiberDilateUniv, mul_pow]
  have hut_I_eq : (∫ x : ℝ^[N], |W1p.value (u_t : H¹(⊤Ω[N])) x| ^ p) = t ^ α * I₀ := by
    have he := autonomousEnergy_fiberDilateUniv t ht_pos p u₀
    rw [autonomousEnergy_def] at he; simp only [Opens.coe_top, setIntegral_univ] at he
    exact mul_left_cancel₀ (one_div_ne_zero hp0.ne')
      (by linear_combination -he + (1 / 2 : ℝ) * hut_grad)
  have hut_int : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u_t : H¹(⊤Ω[N])) x| ^ p) volume := by
    have hae : (fun x : ℝ^[N] ↦ |W1p.value (u_t : H¹(⊤Ω[N])) x| ^ p) =ᵐ[volume]
        fun x ↦ (t ^ ((N : ℝ) / 2)) ^ p * |W1p.value (u₀ : H¹(⊤Ω[N])) (t • x)| ^ p :=
      (W1p0.value_fiberDilateUniv_ae t ht_pos u₀).mono fun x hx ↦ by
        dsimp only; rw [hx, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _),
          Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) (abs_nonneg _)]
    exact ((hu₀_int.comp_smul ht_pos.ne').const_mul ((t ^ ((N : ℝ) / 2)) ^ p)).congr hae.symm
  let b : ℝ := t ^ α * I₀
  have hb_ge : b₀ ≤ b :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht₀.le ht_ge (by positivity)) hu₀_Ipos.le
  have hb_pos : 0 < b := lt_of_lt_of_le hb₀ hb_ge
  let s : ℝ := (ε / b) ^ (1 / (p - 2))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hε_pos hb_pos) _
  have hsp : s ^ p * b = s ^ 2 * ε := by
    have hs1 : s ^ p = s ^ 2 * (ε / b) := by
      calc s ^ p = s ^ (2 + (p - 2)) := by congr 1; ring
        _ = s ^ 2 * s ^ (p - 2) := by rw [Real.rpow_add hs_pos, Real.rpow_two]
        _ = s ^ 2 * (ε / b) := by
            congr 1; rw [← Real.rpow_mul (div_pos hε_pos hb_pos).le, one_div_mul_cancel hp2.ne',
              Real.rpow_one]
    rw [hs1]; field_simp [hb_pos.ne']
  obtain ⟨hv_neh, hv_act⟩ := smul_nehari_action_of hs_pos hsp hut_val
    (hut_grad.symm ▸ ht_sq) hut_int hut_I_eq
  have hs2ε : s ^ 2 * ε ≤ ε / b₀ ^ (2 / (p - 2)) := by
    have hs2 : s ^ 2 = ε ^ (2 / (p - 2)) / b ^ (2 / (p - 2)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (div_pos hε_pos hb_pos).le,
        Real.div_rpow hε_pos.le hb_pos.le]; congr 2 <;> ring
    have hpow : s ^ 2 * ε = ε ^ (p / (p - 2)) / b ^ (2 / (p - 2)) := by
      rw [hs2, div_mul_eq_mul_div]; congr 1
      calc ε ^ (2 / (p - 2)) * ε = ε ^ (2 / (p - 2)) * ε ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ε ^ (2 / (p - 2) + 1) := (Real.rpow_add hε_pos _ _).symm
        _ = ε ^ (p / (p - 2)) := by congr 1; field_simp [hp2.ne']; ring
    have hε_le1 : ε ^ (p / (p - 2)) ≤ ε :=
      (Real.rpow_le_rpow_of_exponent_ge hε_pos (min_le_left _ _)
        ((one_le_div hp2).mpr (by linarith))).trans_eq (Real.rpow_one ε)
    rw [hpow]
    exact div_le_div₀ hε_pos.le hε_le1 (Real.rpow_pos_of_pos hb₀ _)
      (Real.rpow_le_rpow hb₀.le hb_ge (by positivity))
  have hstep : (1 / 2 - 1 / p) * (ε / b₀ ^ (2 / (p - 2))) ≤ autonomousAction ⊤Ω[N] p lam w / 2 := by
    have hb0p : 0 < b₀ ^ (2 / (p - 2)) := Real.rpow_pos_of_pos hb₀ _
    have hε_le2 :
        2 * (1 / 2 - 1 / p) * ε ≤ autonomousAction ⊤Ω[N] p lam w * b₀ ^ (2 / (p - 2)) := by
      have := (le_div_iff₀ (mul_pos zero_lt_two hcoef)).mp (min_le_right 1
        (autonomousAction ⊤Ω[N] p lam w * b₀ ^ (2 / (p - 2)) / (2 * (1 / 2 - 1 / p))))
      linarith
    rw [le_div_iff₀ zero_lt_two]
    calc (1 / 2 - 1 / p) * (ε / b₀ ^ (2 / (p - 2))) * 2
        = (2 * (1 / 2 - 1 / p) * ε) / b₀ ^ (2 / (p - 2)) := by ring
      _ ≤ autonomousAction ⊤Ω[N] p lam w * b₀ ^ (2 / (p - 2)) / b₀ ^ (2 / (p - 2)) :=
          div_le_div_of_nonneg_right hε_le2 hb0p.le
      _ = autonomousAction ⊤Ω[N] p lam w := mul_div_cancel_right₀ _ hb0p.ne'
  have hmin := hw_min (s • u_t) hv_neh
  linarith [mul_le_mul_of_nonneg_left hs2ε hcoef.le]

/-- Refutation of nontrivial fixed-frequency autonomous solutions at the linear exponent $p = 2$
for any frequency $\lambda > 1$. -/
theorem not_exists_fixedFreq_sol_two {N : ℕ} {lam : ℝ} (hlam : 1 < lam) :
    ¬ ∃ w : H₀¹(⊤Ω[N]), w ≠ 0 ∧ IsAutonomousLimitSol 2 lam w := by
  rintro ⟨w, hw_ne, hsol⟩
  have h := ((isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hsol)) w).2.2
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, sub_self, Real.rpow_zero,
    one_mul, Opens.coe_top, setIntegral_univ, real_inner_self_eq_norm_sq] at h
  have hval_sq : (∫ x : ℝ^[N], W1p.value (w : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x) =
      ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]; simp only [Opens.coe_top, setIntegral_univ, sq]
  rw [hval_sq] at h
  have hnorm0 : ‖W1p.value (w : H¹(⊤Ω[N]))‖ = 0 := by
    have hmul : (lam - 1) * ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 ≤ 0 := by
      linarith [sq_nonneg ‖W1p.gradient (w : H¹(⊤Ω[N]))‖]
    have hsq0 : ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hlam)
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  exact hw_ne (W1p0.ext_value (p := 2) (by
    rw [Submodule.coe_zero, W1p.value_zero]; exact norm_eq_zero.mp hnorm0))

/-- Violation of the one-dimensional Pohozaev virial identity by the non-solution $2 w$ at
$(p, \lambda) = (4, 1)$. -/
theorem sechSoliton_two_smul_not_pohozaev :
    -(1 / 2 : ℝ) *
        ‖W1p.gradient (((2 : ℝ) • sechSoliton : H₀¹(⊤Ω[1])) : H¹(⊤Ω[1]))‖ ^ 2 +
        (1 / 2 : ℝ) *
          ‖W1p.value (((2 : ℝ) • sechSoliton : H₀¹(⊤Ω[1])) : H¹(⊤Ω[1]))‖ ^ 2 ≠
      (1 / 4 : ℝ) *
        ∫ x : ℝ^[1],
          |W1p.value (((2 : ℝ) • sechSoliton : H₀¹(⊤Ω[1])) : H¹(⊤Ω[1])) x| ^ (4 : ℝ) := by
  have hg : ‖W1p.gradient (((2 : ℝ) • sechSoliton : H₀¹(⊤Ω[1])) : H¹(⊤Ω[1]))‖ ^ 2 = 16 / 3 := by
    rw [Submodule.coe_smul, W1p.gradient_smul, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow,
      sechSoliton_norm_gradient_sq]; norm_num
  have hv : ‖W1p.value (((2 : ℝ) • sechSoliton : H₀¹(⊤Ω[1])) : H¹(⊤Ω[1]))‖ ^ 2 = 16 := by
    rw [Submodule.coe_smul, W1p.value_smul, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow,
      sechSoliton_norm_value_sq]; norm_num
  have hi : (∫ x : ℝ^[1],
      |W1p.value (((2 : ℝ) • sechSoliton : H₀¹(⊤Ω[1])) : H¹(⊤Ω[1])) x| ^ (4 : ℝ)) = 256 / 3 := by
    have hsm := W1p.value_smul_ae (2 : ℝ) (sechSoliton : H¹(⊤Ω[1]))
    simp only [Opens.coe_top, Measure.restrict_univ] at hsm
    have hae : (fun x : ℝ^[1] ↦
        |W1p.value (((2 : ℝ) • sechSoliton : H₀¹(⊤Ω[1])) : H¹(⊤Ω[1])) x| ^ (4 : ℝ)) =ᵐ[volume]
        fun x ↦ (2 : ℝ) ^ (4 : ℝ) * |W1p.value (sechSoliton : H¹(⊤Ω[1])) x| ^ (4 : ℝ) :=
      hsm.mono fun x hx ↦ by
        change |W1p.value ((2 : ℝ) • (sechSoliton : H¹(⊤Ω[1]))) x| ^ (4 : ℝ) = _
        rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos zero_lt_two,
          Real.mul_rpow zero_le_two (abs_nonneg _)]
    rw [integral_congr_ae hae, integral_const_mul, sechSoliton_integral_abs_rpow_four]; norm_num
  intro heq
  have hbad : -(1 / 2 : ℝ) * (16 / 3) + (1 / 2 : ℝ) * 16 = (1 / 4 : ℝ) * (256 / 3) := by
    linear_combination heq - (-(1 / 2 : ℝ)) * hg - (1 / 2 : ℝ) * hv + (1 / 4 : ℝ) * hi
  norm_num at hbad

/-- Violation of the zero-potential Pohozaev virial identity at $\lambda = 0$ by `sechSoliton`,
which solves the constant-potential equation $-\Delta w + 1 \cdot w = w^3$. -/
theorem sechSoliton_constPot_weakSol_not_pohozaev :
    IsWeakSchrodingerSol ⊤Ω[1] 4 0 (fun _ ↦ 1) sechSoliton ∧
    -(1 / 2 : ℝ) * ‖W1p.gradient (sechSoliton : H¹(⊤Ω[1]))‖ ^ 2 ≠
      (1 / 4 : ℝ) * ∫ x : ℝ^[1], |W1p.value (sechSoliton : H¹(⊤Ω[1])) x| ^ (4 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [isWeakSchrodingerSol_iff]; intro v
    have hs := (isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp
      sechSoliton_isAutonomousLimitSol)) v
    have hint1 : Integrable (fun x : ℝ^[1] ↦
        (1 : ℝ) * W1p.value (sechSoliton : H¹(⊤Ω[1])) x * W1p.value (v : H¹(⊤Ω[1])) x)
        (volume.restrict ⊤Ω[1]) :=
      ((Lp.memLp (W1p.value (sechSoliton : H¹(⊤Ω[1])))).integrable_mul
        (Lp.memLp (W1p.value (v : H¹(⊤Ω[1]))))).congr
          (Eventually.of_forall fun _ ↦ by simp only [one_mul, Pi.mul_apply])
    refine ⟨hint1, hs.2.1, ?_⟩
    have hv_eq : (∫ x in (⊤Ω[1] : Set ℝ^[1]), (1 : ℝ) * W1p.value (sechSoliton : H¹(⊤Ω[1])) x *
        W1p.value (v : H¹(⊤Ω[1])) x) =
        ⟪W1p.value (sechSoliton : H¹(⊤Ω[1])), W1p.value (v : H¹(⊤Ω[1]))⟫_ℝ := by
      simp only [one_mul]; exact (W1p.inner_value_eq_setIntegral _ _).symm
    have hs' := hs.2.2
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, one_mul] at hs'
    linear_combination hs' + hv_eq
  · intro heq
    have hbad : -(1 / 2 : ℝ) * (4 / 3) = (1 / 4 : ℝ) * (16 / 3) := by
      linear_combination heq - (-(1 / 2 : ℝ)) * sechSoliton_norm_gradient_sq +
        (1 / 4 : ℝ) * sechSoliton_integral_abs_rpow_four
    norm_num at hbad

/-- Sharpness of the non-vanishing derivative hypothesis in Esteban--Lions nonexistence: for the
zero potential $V \equiv 0$, `sechSoliton` is a $C^1 \cap H^2$ solution on $S_2(\mathbb{R})$. -/
theorem exists_weakSol_zeroDerivPot_sechSoliton :
    sechSoliton ∈ massSphere ⊤Ω[1] 2 ∧
    PaperLib.Sobolev.HasC1H2CoordRep sechSoliton ∧
    IsWeakSchrodingerSol ⊤Ω[1] 4 1 0 sechSoliton :=
  ⟨sechSoliton_mem_massSphere, sechSoliton_hasC1H2CoordRep,
    isAutonomousLimitSol_iff.mp sechSoliton_isAutonomousLimitSol⟩

/-- Sharpness of the positive-mass hypothesis $\rho > 0$ in Esteban--Lions nonexistence: at
$\rho = 0$, $u = 0$ is a trivial $C^1 \cap H^2$ solution for $V(x) = \arctan(x_0)$. -/
theorem exists_weakSol_zeroMass_arctan (lam : ℝ) :
    (0 : H₀¹(⊤Ω[1])) ∈ massSphere ⊤Ω[1] 0 ∧
    PaperLib.Sobolev.HasC1H2CoordRep (0 : H₀¹(⊤Ω[1])) ∧
    IsWeakSchrodingerSol ⊤Ω[1] 4 lam (-(fun x : ℝ^[1] ↦ Real.arctan (x 0))) 0 := by
  refine ⟨by rw [mem_massSphere_iff, Submodule.coe_zero, W1p.value_zero, norm_zero],
    PaperLib.Sobolev.hasC1H2CoordRep_zero 1, isWeakSchrodingerSol_zero ⊤Ω[1] 4 lam _⟩

private lemma value_eq_zero_of_zeroFreq_weakSol_nonpos_action {N : ℕ} {v : H₀¹(⊤Ω[N])}
    (hsol : IsWeakSchrodingerSol ⊤Ω[N] 4 0 0 v)
    (hact : schrodingerAction ⊤Ω[N] 4 0 0 v ≤ 0) : W1p.value (v : H¹(⊤Ω[N])) = 0 := by
  obtain ⟨_, hp_int, hneh⟩ := hsol.nehari_eq (by norm_num : (2 : ℝ) < 4)
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top,
    Measure.restrict_univ] at hp_int hneh
  rw [schrodingerAction_zero_pot, autonomousAction_def, autonomousEnergy_def] at hact
  simp only [Opens.coe_top, setIntegral_univ, zero_div, zero_mul, add_zero] at hact
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hp_int).mp
    (le_antisymm (by linarith) (integral_nonneg fun _ ↦ by positivity))
  refine Lp.ext ?_
  have h0 := Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at h0 ⊢
  filter_upwards [hae0, h0] with x hx hx0
  have hzero : |W1p.value (v : H¹(⊤Ω[N])) x| = 0 := by
    by_contra hne
    have hpos := Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) 4
    linarith [show |W1p.value (v : H¹(⊤Ω[N])) x| ^ (4 : ℝ) = 0 from hx]
  rw [abs_eq_zero.mp hzero, hx0, Pi.zero_apply]

private lemma integral_abs_mul_abs_le_l2 {N : ℕ}
    (f g : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) :
    (∫ x : ℝ^[N], |f x| * |g x|) ≤ ‖f‖ * ‖g‖ := by
  let f' := (Lp.memLp f).norm.toLp _
  let g' := (Lp.memLp g).norm.toLp _
  have h1 := abs_real_inner_le_norm f' g'
  have hnf : ‖f'‖ = ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]; exact (Lp.memLp f).aestronglyMeasurable
  have hng : ‖g'‖ = ‖g‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]; exact (Lp.memLp g).aestronglyMeasurable
  have hinner : ⟪f', g'⟫_ℝ = ∫ x : ℝ^[N], |f x| * |g x| := by
    rw [MeasureTheory.L2.inner_def]; simp only [Opens.coe_top, setIntegral_univ]
    have ha := (Lp.memLp f).norm.coeFn_toLp
    have hb := (Lp.memLp g).norm.coeFn_toLp
    simp only [Opens.coe_top, Measure.restrict_univ] at ha hb
    refine integral_congr_ae (ha.mp (hb.mono fun x hxb hxa ↦ ?_))
    dsimp only [f', g']; rw [hxa, hxb, RCLike.inner_apply, conj_trivial, mul_comm]; dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rw [hinner, hnf, hng, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at h1; exact h1

private lemma zeroFreq_weak_residual_le {N : ℕ} {u : H₀¹(⊤Ω[N])} {B : ℝ}
    (hu_val : ‖W1p.value (u : H¹(⊤Ω[N]))‖ = 1)
    (hbdd : ∀ᵐ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ≤ B) (v : H₀¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦ (0 : ℝ^[N] → ℝ) x * W1p.value (u : H¹(⊤Ω[N])) x *
      W1p.value (v : H¹(⊤Ω[N])) x) (volume.restrict ⊤Ω[N]) ∧
    Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ ((4 : ℝ) - 2) *
      W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x) (volume.restrict ⊤Ω[N]) ∧
    |⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v : H¹(⊤Ω[N]))⟫_ℝ +
        0 * ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ +
        (∫ x in (⊤Ω[N] : Set ℝ^[N]), (0 : ℝ^[N] → ℝ) x * W1p.value (u : H¹(⊤Ω[N])) x *
          W1p.value (v : H¹(⊤Ω[N])) x) -
        ∫ x in (⊤Ω[N] : Set ℝ^[N]), |W1p.value (u : H¹(⊤Ω[N])) x| ^ ((4 : ℝ) - 2) *
          W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x| ≤
      (‖W1p.gradient (u : H¹(⊤Ω[N]))‖ + B ^ 2) * ‖v‖ := by
  have hdom : ∀ᵐ x : ℝ^[N],
      ‖|W1p.value (u : H¹(⊤Ω[N])) x| ^ ((4 : ℝ) - 2) * W1p.value (u : H¹(⊤Ω[N])) x *
          W1p.value (v : H¹(⊤Ω[N])) x‖ ≤
        B ^ 2 * (|W1p.value (u : H¹(⊤Ω[N])) x| * |W1p.value (v : H¹(⊤Ω[N])) x|) :=
    hbdd.mono fun x hxb ↦ norm_rpow_four_sub_two_le _ _ _ hxb
  have hprod_int : Integrable (fun x : ℝ^[N] ↦
      |W1p.value (u : H¹(⊤Ω[N])) x| * |W1p.value (v : H¹(⊤Ω[N])) x|) volume := by
    have hm := (Lp.memLp (W1p.value (u : H¹(⊤Ω[N])))).norm.integrable_mul
      (Lp.memLp (W1p.value (v : H¹(⊤Ω[N])))).norm
    simp only [Opens.coe_top, Measure.restrict_univ] at hm
    exact hm.congr (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, Real.norm_eq_abs])
  have hmeas : AEStronglyMeasurable (fun x : ℝ^[N] ↦
      |W1p.value (u : H¹(⊤Ω[N])) x| ^ ((4 : ℝ) - 2) * W1p.value (u : H¹(⊤Ω[N])) x *
        W1p.value (v : H¹(⊤Ω[N])) x) volume := by
    have h1 : AEStronglyMeasurable (W1p.value (u : H¹(⊤Ω[N]))) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (Lp.memLp (W1p.value (u : H¹(⊤Ω[N])))).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (W1p.value (v : H¹(⊤Ω[N]))) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (Lp.memLp (W1p.value (v : H¹(⊤Ω[N])))).aestronglyMeasurable
    have hpow : AEStronglyMeasurable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ ((4 : ℝ) - 2))
        volume :=
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).comp_aestronglyMeasurable h1)
    exact (hpow.mul h1).mul h2
  have hp_int : Integrable (fun x : ℝ^[N] ↦
      |W1p.value (u : H¹(⊤Ω[N])) x| ^ ((4 : ℝ) - 2) * W1p.value (u : H¹(⊤Ω[N])) x *
        W1p.value (v : H¹(⊤Ω[N])) x) volume :=
    (hprod_int.const_mul (B ^ 2)).mono' hmeas hdom
  refine ⟨by simp only [Pi.zero_apply, zero_mul]; exact integrable_zero _ _ _,
    by simpa only [Opens.coe_top, Measure.restrict_univ] using hp_int, ?_⟩
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top, setIntegral_univ]
  have hnv : ‖W1p.value (v : H¹(⊤Ω[N]))‖ ≤ ‖v‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [W1p0.norm_sq_eq v, sq_nonneg ‖W1p.gradient (v : H¹(⊤Ω[N]))‖])
  have hng : ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ≤ ‖v‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [W1p0.norm_sq_eq v, sq_nonneg ‖W1p.value (v : H¹(⊤Ω[N]))‖])
  have hb1 : |⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v : H¹(⊤Ω[N]))⟫_ℝ| ≤
      ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hng (norm_nonneg _))
  have hcs := integral_abs_mul_abs_le_l2 (W1p.value (u : H¹(⊤Ω[N]))) (W1p.value (v : H¹(⊤Ω[N])))
  rw [hu_val, one_mul] at hcs
  have hb2 : |∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ ((4 : ℝ) - 2) *
      W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x| ≤ B ^ 2 * ‖v‖ :=
    abs_integral_le_integral_abs.trans
      ((integral_mono_ae hp_int.norm (hprod_int.const_mul _) hdom).trans (by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hcs.trans hnv) (sq_nonneg B)))
  have htri := abs_sub ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v : H¹(⊤Ω[N]))⟫_ℝ
    (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ ((4 : ℝ) - 2) *
      W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x)
  linarith

private lemma not_hasBenciCeramiDecomp_zeroFreq_unit_mass {N : ℕ} {u : ℕ → H₀¹(⊤Ω[N])}
    (hu_val : ∀ n : ℕ, ‖W1p.value (u n : H¹(⊤Ω[N]))‖ = 1) :
    ¬ HasBenciCeramiDecomp ⊤Ω[N] 4 0 0 0 u := by
  intro hbc
  obtain ⟨k, u₀', h, w, y, hdec⟩ := hasBenciCeramiDecomp_iff.mp hbc
  obtain ⟨_, hu₀'_sol, hw_sol, _, _, _, hact_split, hmass_split⟩ :=
    isBenciCeramiDecompAt_iff.mp hdec
  have hact_nn : ∀ v : H₀¹(⊤Ω[N]), IsWeakSchrodingerSol ⊤Ω[N] 4 0 0 v →
      0 ≤ schrodingerAction ⊤Ω[N] 4 0 0 v := fun v hv ↦ by
    obtain ⟨_, _, hneh⟩ := hv.nehari_eq (by norm_num : (2 : ℝ) < 4)
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top,
      Measure.restrict_univ] at hneh
    rw [schrodingerAction_zero_pot, autonomousAction_def, autonomousEnergy_def]
    simp only [Opens.coe_top, setIntegral_univ, zero_div, zero_mul, add_zero]
    linarith [sq_nonneg ‖W1p.gradient (v : H¹(⊤Ω[N]))‖]
  have hw_nn : ∀ i : Fin h, 0 ≤ autonomousAction ⊤Ω[N] 4 0 (w i) := fun i ↦ by
    rw [← schrodingerAction_zero_pot]
    exact hact_nn (w i) (isAutonomousLimitSol_iff.mp (hw_sol i).2)
  have hsum_nn : 0 ≤ ∑ j : Fin h, autonomousAction ⊤Ω[N] 4 0 (w j) :=
    Finset.sum_nonneg fun j _ ↦ hw_nn j
  have hu₀'_val : W1p.value (u₀' : H¹(⊤Ω[N])) = 0 :=
    value_eq_zero_of_zeroFreq_weakSol_nonpos_action hu₀'_sol (by linarith)
  have hw_val : ∀ j : Fin h, W1p.value (w j : H¹(⊤Ω[N])) = 0 := fun j ↦ by
    have hle : autonomousAction ⊤Ω[N] 4 0 (w j) ≤ ∑ i : Fin h, autonomousAction ⊤Ω[N] 4 0 (w i) :=
      Finset.single_le_sum (fun i _ ↦ hw_nn i) (Finset.mem_univ j)
    exact value_eq_zero_of_zeroFreq_weakSol_nonpos_action
      (isAutonomousLimitSol_iff.mp (hw_sol j).2)
      (by rw [schrodingerAction_zero_pot]; linarith [hact_nn u₀' hu₀'_sol])
  have hrhs0 : ‖W1p.value (u₀' : H¹(⊤Ω[N]))‖ ^ 2 +
      ∑ j : Fin h, ‖W1p.value (w j : H¹(⊤Ω[N]))‖ ^ 2 = 0 := by simp [hu₀'_val, hw_val]
  have hlhs1 : Tendsto (fun n : ℕ ↦ ‖W1p.value (u (k n) : H¹(⊤Ω[N]))‖ ^ 2) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ by rw [hu_val (k n), one_pow]
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hlhs1 (hrhs0 ▸ hmass_split)
  norm_num at h10

/-- Sharpness of the positive-frequency hypothesis $\lambda > 0$ in Benci--Cerami profile
splitting: in any dimension $N \ge 1$ (in particular $N = 1$), at $(p, \lambda, c, V) =
(4, 0, 0, 0)$ there exists a unit-$L^2$-mass vanishing weak Palais--Smale sequence failing
`HasBenciCeramiDecomp`. -/
theorem exists_weakPalaisSmaleSeq_zeroFreq_not_hasBenciCeramiDecomp {N : ℕ} (hN : 1 ≤ N) :
    ∃ u : ℕ → H₀¹(⊤Ω[N]),
      (∀ n : ℕ, u n ∈ massSphere ⊤Ω[N] 1) ∧
      IsWeakPalaisSmaleSeq ⊤Ω[N] 4 0 0 0 u ∧ ¬ HasBenciCeramiDecomp ⊤Ω[N] 4 0 0 0 u := by
  obtain ⟨u₀, hu₀_sph, _, _, _, M, _, hu₀_bdd⟩ :=
    exists_smooth_bump_w1p0 (N := N) hN (by norm_num : (0 : ℝ) < 4) zero_lt_one
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let u : ℕ → H₀¹(⊤Ω[N]) := fun n ↦ W1p0.fiberDilateUniv (t n) (ht_pos n) u₀
  have hu_val : ∀ n : ℕ, ‖W1p.value (u n : H¹(⊤Ω[N]))‖ = 1 := fun n ↦ by
    rw [W1p0.norm_value_fiberDilateUniv, mem_massSphere_iff.mp hu₀_sph]
  refine ⟨u, fun n ↦ mem_massSphere_iff.mpr (hu_val n), ?_,
    not_hasBenciCeramiDecomp_zeroFreq_unit_mass hu_val⟩
  rw [isWeakPalaisSmaleSeq_iff]
  refine ⟨?_, fun n ↦ ‖W1p.gradient (u n : H¹(⊤Ω[N]))‖ + (t n ^ ((N : ℝ) / 2) * M) ^ 2, ?_,
    fun n v ↦ ?_⟩
  · have hact : ∀ n : ℕ, schrodingerAction ⊤Ω[N] 4 0 0 (u n) =
        (1 / 2 : ℝ) * (t n) ^ 2 * ‖W1p.gradient (u₀ : H¹(⊤Ω[N]))‖ ^ 2 -
          (1 / 4 : ℝ) * (t n) ^ (N : ℝ) * ∫ x : ℝ^[N], |W1p.value (u₀ : H¹(⊤Ω[N])) x| ^ (4 : ℝ) :=
      fun n ↦ by
        rw [schrodingerAction_zero_pot, autonomousAction_def, zero_div, zero_mul, add_zero,
          autonomousEnergy_fiberDilateUniv (t n) (ht_pos n) 4 u₀]
        congr 2; congr 1; congr 1; ring
    have h1 : Tendsto (fun n : ℕ ↦
        (1 / 2 : ℝ) * (t n) ^ 2 * ‖W1p.gradient (u₀ : H¹(⊤Ω[N]))‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((ht_lim.pow 2).const_mul (1 / 2 : ℝ)).mul_const _
    have h2 : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (t n) ^ (N : ℝ) *
        ∫ x : ℝ^[N], |W1p.value (u₀ : H¹(⊤Ω[N])) x| ^ (4 : ℝ)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (t n) ^ (N : ℝ)) atTop (𝓝 0) := by
        have h : (fun n : ℕ ↦ (t n) ^ (N : ℝ)) = fun n ↦ (t n) ^ N :=
          funext fun n ↦ Real.rpow_natCast _ _
        rw [h]; simpa [zero_pow (Nat.pos_iff_ne_zero.mp hN)] using ht_lim.pow N
      simpa using (hpow.const_mul (1 / 4 : ℝ)).mul_const _
    simpa using (h1.sub h2).congr fun n ↦ (hact n).symm
  · have h1' : Tendsto (fun n : ℕ ↦ t n * ‖W1p.gradient (u₀ : H¹(⊤Ω[N]))‖) atTop (𝓝 0) := by
      simpa using ht_lim.mul_const ‖W1p.gradient (u₀ : H¹(⊤Ω[N]))‖
    have h1 : Tendsto (fun n : ℕ ↦ ‖W1p.gradient (u n : H¹(⊤Ω[N]))‖) atTop (𝓝 0) :=
      h1'.congr fun n ↦ (W1p0.norm_gradient_fiberDilateUniv (t n) (ht_pos n) u₀).symm
    have h2' : Tendsto (fun n : ℕ ↦ (t n) ^ N * M ^ 2) atTop (𝓝 0) := by
      simpa [zero_pow (Nat.pos_iff_ne_zero.mp hN)] using (ht_lim.pow N).mul_const (M ^ 2)
    have h2 : Tendsto (fun n : ℕ ↦ (t n ^ ((N : ℝ) / 2) * M) ^ 2) atTop (𝓝 0) :=
      h2'.congr fun n ↦ by
        rw [mul_pow, ← Real.rpow_natCast (t n ^ ((N : ℝ) / 2)) 2, ← Real.rpow_mul (ht_pos n).le,
          show (N : ℝ) / 2 * (2 : ℕ) = (N : ℝ) by push_cast; ring, Real.rpow_natCast]
    simpa using h1.add h2
  · refine zeroFreq_weak_residual_le (hu_val n) ?_ v
    have hcomp := (Measure.quasiMeasurePreserving_smul volume (ht_pos n).ne').ae hu₀_bdd
    filter_upwards [W1p0.value_fiberDilateUniv_ae (t n) (ht_pos n) u₀, hcomp] with x hxu hxb
    rw [hxu, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (ht_pos n) _)]
    exact mul_le_mul_of_nonneg_left hxb (Real.rpow_nonneg (ht_pos n).le _)

end SharpnessCounterexamples

end PaperLib
