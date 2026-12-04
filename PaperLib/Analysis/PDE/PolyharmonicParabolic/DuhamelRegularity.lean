/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PolyharmonicParabolic.KernelEvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularity and Parabolic Equation for the Polyharmonic Duhamel Operator

Develops the inhomogeneous Duhamel (variation-of-constants) operator
$$
D_G(t, x) = \int_0^t S_m(t - s)\bigl(G(\cdot, s)\bigr)(x)\,\mathrm{d}s
$$
associated with the polyharmonic heat evolution `polyharmonicFlow` on a finite-dimensional real
inner product space `E`, under standard Lean axioms. For source terms `G : E → ℝ → ℝ` that are
jointly continuous, bounded, and uniformly spatially Lipschitz on `E × [0, T₀]`, we establish
supremum stability, joint space-time continuity, spatial `C^{2m}` regularity with derivative
pass-through and uniform bounds, uniform continuity and joint continuity of the `2m`-th spatial
derivative, and the inhomogeneous parabolic equation
`∂_t D_G(t, x) = -(-1)^m Δ^m D_G(t, x) + G(x, t)` for `t ∈ (0, T₀)`.

## Main definitions

* `PaperLib.PolyharmonicParabolic.polyharmonicDuhamel`: the Duhamel integral operator
  `∫ s in (0 : ℝ)..t, polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x`.

## Main results

* `PaperLib.PolyharmonicParabolic.abs_polyharmonicDuhamel_le`,
  `PaperLib.PolyharmonicParabolic.continuousOn_polyharmonicDuhamel`: supremum bound and joint
  space-time continuity on `E × [0, T₀]`.
* `PaperLib.PolyharmonicParabolic.contDiff_polyharmonicDuhamel`,
  `PaperLib.PolyharmonicParabolic.iteratedFDeriv_polyharmonicDuhamel`,
  `PaperLib.PolyharmonicParabolic.norm_iteratedFDeriv_polyharmonicDuhamel_le`,
  `PaperLib.PolyharmonicParabolic.uniformContinuous_iteratedFDeriv_polyharmonicDuhamel`,
  `PaperLib.PolyharmonicParabolic.continuousOn_iteratedFDeriv_polyharmonicDuhamel`,
  `PaperLib.PolyharmonicParabolic.continuousOn_iteratedLaplacian_polyharmonicDuhamel`: spatial
  `C^{2m}` regularity, derivative pass-through formula, uniform derivative bounds, uniform and
  joint continuity of `D^{2m}_x D_G`, and joint continuity of `Δ^m D_G`.
* `PaperLib.PolyharmonicParabolic.hasDerivAt_polyharmonicDuhamel`: inhomogeneous parabolic
  differential equation `∂_t D_G(t, x) = -(-1)^m Δ^m D_G(t, x) + G(x, t)` for `t ∈ (0, T₀)`.

## References

* [L. Hörmander, *The Analysis of Linear Partial Differential Operators. I: Distribution Theory
  and Fourier Analysis*][hormander2003], Classics in Mathematics, Springer, Berlin, 2003,
  Chapters 4 and 7.
* [A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*][lunardi1995],
  Progress in Nonlinear Differential Equations and their Applications 16, Birkhäuser, Basel, 1995,
  Chapter 4.
-/

public section

noncomputable section

namespace PaperLib.PolyharmonicParabolic

open Filter MeasureTheory Real
open scoped ContDiff Laplacian SchwartzMap Topology

private lemma continuousOn_duhamel_of_tail_split {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {u : E × ℝ → F} {T₀ : ℝ}
    (h0 : ∀ (x₀ : E) {ε : ℝ}, 0 < ε → ∃ η > 0, ∀ x : E, ∀ t ∈ Set.Icc 0 T₀,
      dist (x, t) (x₀, (0 : ℝ)) < η → dist (u (x, t)) (u (x₀, 0)) < ε)
    (hpos : ∀ (_x₀ : E) {t₀ : ℝ}, t₀ ∈ Set.Ioc 0 T₀ → ∀ {ε : ℝ}, 0 < ε →
      ∃ δ > 0, ∃ I_a : E × ℝ → F,
        ContinuousOn I_a (Set.univ ×ˢ (Set.Icc (t₀ - δ) (t₀ + δ) ∩ Set.Icc 0 T₀)) ∧
        ∀ x : E, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ) ∩ Set.Icc 0 T₀,
          ‖u (x, t) - I_a (x, t)‖ < ε / 4) :
    ContinuousOn u (Set.univ ×ˢ Set.Icc 0 T₀) := by
  rw [Metric.continuousOn_iff]; rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩ ε hε
  rcases ht₀.1.eq_or_lt with rfl | ht₀_pos
  · obtain ⟨η, hη_pos, hη⟩ := h0 x₀ hε; exact ⟨η, hη_pos, fun ⟨x, t⟩ ⟨_, ht⟩ ↦ hη x t ht⟩
  · obtain ⟨δ, hδ_pos, I_a, hI_cont, h_bd⟩ := hpos x₀ ⟨ht₀_pos, ht₀.2⟩ hε
    have ht₀_loc : t₀ ∈ Set.Icc (t₀ - δ) (t₀ + δ) ∩ Set.Icc 0 T₀ :=
      ⟨⟨by linarith, by linarith⟩, ht₀⟩
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousOn_iff.mp hI_cont (x₀, t₀)
      ⟨Set.mem_univ _, ht₀_loc⟩ (ε / 2) (half_pos hε)
    refine ⟨min δ η, lt_min hδ_pos hη_pos, fun ⟨x, t⟩ ⟨_, ht⟩ hdist ↦ ?_⟩
    have hdt : |t - t₀| < δ := by
      simpa [Real.dist_eq] using
        (le_max_right (dist x x₀) (dist t t₀)).trans_lt (hdist.trans_le (min_le_left _ _))
    have ht_loc : t ∈ Set.Icc (t₀ - δ) (t₀ + δ) ∩ Set.Icc 0 T₀ :=
      ⟨⟨by linarith [(abs_sub_lt_iff.mp hdt).2], by linarith [(abs_sub_lt_iff.mp hdt).1]⟩, ht⟩
    have hmain : ‖I_a (x, t) - I_a (x₀, t₀)‖ < ε / 2 := by
      simpa [dist_eq_norm] using hη (x, t) ⟨Set.mem_univ _, ht_loc⟩
        (hdist.trans_le (min_le_right _ _))
    have h1 := norm_add_le (u (x, t) - I_a (x, t)) (I_a (x, t) - I_a (x₀, t₀))
    have h2 := norm_sub_le (u (x, t) - I_a (x, t) + (I_a (x, t) - I_a (x₀, t₀)))
      (u (x₀, t₀) - I_a (x₀, t₀))
    rw [dist_eq_norm, show u (x, t) - u (x₀, t₀) =
      (u (x, t) - I_a (x, t) + (I_a (x, t) - I_a (x₀, t₀))) -
        (u (x₀, t₀) - I_a (x₀, t₀)) by abel]
    linarith [h_bd x t ht_loc, h_bd x₀ t₀ ht₀_loc]

/-! ### 1. Definition, Domination, Integrability, and Space-Time Continuity -/

section DuhamelDefAndBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Inhomogeneous Duhamel integral operator associated with `polyharmonicFlow` of order `m ≥ 1`. -/
def polyharmonicDuhamel (m : ℕ) (hm : 1 ≤ m) (G : E → ℝ → ℝ) (t : ℝ) (x : E) : ℝ :=
  ∫ s in (0 : ℝ)..t, polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x

/-- Definitional formula for `polyharmonicDuhamel`. -/
theorem polyharmonicDuhamel_def {m : ℕ} (hm : 1 ≤ m) (G : E → ℝ → ℝ) (t : ℝ) (x : E) :
    polyharmonicDuhamel m hm G t x =
      ∫ s in (0 : ℝ)..t, polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x := by
  rfl

/-- At `t = 0`, `polyharmonicDuhamel` vanishes identically. -/
@[simp]
theorem polyharmonicDuhamel_zero {m : ℕ} (hm : 1 ≤ m) (G : E → ℝ → ℝ) (x : E) :
    polyharmonicDuhamel m hm G 0 x = 0 := by
  simp [polyharmonicDuhamel_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma rpow_two_mul_inv_two_mul {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 * m)) ^ (1 / (2 * m : ℝ)) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  rw [show ((2 * m : ℕ) : ℝ) * (1 / (2 * m : ℝ)) = 1 by push_cast; field_simp, Real.rpow_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma intervalIntegrable_mono_Icc {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {a b c d : ℝ} (hcd : c ≤ d) (hab : a ≤ b) (hac : a ≤ c) (hdb : d ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable f volume c d :=
  hf.mono_set (by rw [Set.uIcc_of_le hcd, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hac hdb)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_split_add_sub_le {F : Type*} [NormedAddCommGroup F] (a b c d : F) :
    ‖(a + c) - (b + d)‖ ≤ ‖a - b‖ + (‖c‖ + ‖d‖) := by
  rw [show (a + c) - (b + d) = (a - b) + (c - d) by abel]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))

private lemma iteratedFDeriv_polyharmonicKernel_scaling {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r)
    (j : ℕ) (z : E) :
    iteratedFDeriv ℝ j (polyharmonicKernel E hm hr) z =
      ((r ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) *
          ((r ^ (1 / (2 * m : ℝ)))⁻¹) ^ j) •
        iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one)
          ((r ^ (1 / (2 * m : ℝ)))⁻¹ • z) := by
  set ρ : ℝ := r ^ (1 / (2 * m : ℝ))
  have hK1_cd : ContDiff ℝ (j : ℕ) (fun w : E ↦ polyharmonicKernel E hm zero_lt_one w) :=
    ((polyharmonicKernel E hm zero_lt_one).smooth ⊤).of_le (mod_cast le_top)
  have hK1_comp_cd :
      ContDiff ℝ (j : ℕ) (fun w : E ↦ polyharmonicKernel E hm zero_lt_one (ρ⁻¹ • w)) :=
    hK1_cd.comp (contDiff_const.smul contDiff_id)
  have hfun : (polyharmonicKernel E hm hr : E → ℝ) =
      ρ ^ (-(Module.finrank ℝ E : ℝ)) •
        fun w : E ↦ polyharmonicKernel E hm zero_lt_one (ρ⁻¹ • w) := by
    funext w; exact polyharmonicKernel_scaling hm hr w
  rw [hfun, iteratedFDeriv_const_smul_apply hK1_comp_cd.contDiffAt,
    iteratedFDeriv_comp_const_smul ρ⁻¹ hK1_cd, smul_smul]

private lemma exists_integrable_domination_iteratedFDeriv_polyharmonicKernel {m : ℕ} (hm : 1 ≤ m)
    (j : ℕ) {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ w : E → ℝ, Integrable w volume ∧
      ∀ r (hr : r ∈ Set.Icc a b) (z : E),
        ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm (ha.trans_le hr.1)) z‖ ≤ w z := by
  let ψ : 𝓢(E, ℝ) := polyharmonicKernel E hm zero_lt_one
  set p : ℕ := (volume : Measure E).integrablePower
  set S : ℝ := (Finset.Iic (p, j)).sup (fun n ↦ SchwartzMap.seminorm ℝ n.1 n.2) ψ
  set rMin : ℝ := a ^ (1 / (2 * m : ℝ)); set rMax : ℝ := b ^ (1 / (2 * m : ℝ))
  have hrMin_pos : 0 < rMin := Real.rpow_pos_of_pos ha _
  set C : ℝ := (rMin ^ Module.finrank ℝ E)⁻¹ * (rMin⁻¹) ^ j * ((max 1 rMax) ^ p * (2 ^ p * S))
  refine ⟨fun z ↦ C * (1 + ‖z‖) ^ (-(p : ℝ)),
    (Measure.integrable_pow_neg_integrablePower volume).const_mul C, fun r hr z ↦ ?_⟩
  have hr_pos : 0 < r := ha.trans_le hr.1
  set ρ : ℝ := r ^ (1 / (2 * m : ℝ)); have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hr_pos _
  have hρ_ge : rMin ≤ ρ := Real.rpow_le_rpow ha.le hr.1 (by positivity)
  have hρ_le : ρ ≤ rMax := Real.rpow_le_rpow hr_pos.le hr.2 (by positivity)
  have hρ_dim : ρ ^ (-(Module.finrank ℝ E : ℝ)) ≤ (rMin ^ Module.finrank ℝ E)⁻¹ := by
    rw [Real.rpow_neg hρ_pos.le, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hrMin_pos _) (pow_le_pow_left₀ hrMin_pos.le hρ_ge _)
  have hρ_j : (ρ⁻¹) ^ j ≤ (rMin⁻¹) ^ j :=
    pow_le_pow_left₀ (inv_nonneg.mpr hρ_pos.le) (inv_anti₀ hrMin_pos hρ_ge) j
  have hcomp : 1 + ‖z‖ ≤ max 1 rMax * (1 + ‖ρ⁻¹ • z‖) := by
    have hnorm : ‖z‖ ≤ rMax * ‖ρ⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hρ_pos).le]
      calc ‖z‖ = (ρ * ρ⁻¹) * ‖z‖ := by rw [mul_inv_cancel₀ hρ_pos.ne', one_mul]
        _ ≤ (rMax * ρ⁻¹) * ‖z‖ := by gcongr
        _ = rMax * (ρ⁻¹ * ‖z‖) := mul_assoc _ _ _
    calc 1 + ‖z‖ ≤ 1 + rMax * ‖ρ⁻¹ • z‖ := add_le_add_right hnorm 1
      _ ≤ max 1 rMax + max 1 rMax * ‖ρ⁻¹ • z‖ := add_le_add (le_max_left 1 rMax)
            (mul_le_mul_of_nonneg_right (le_max_right 1 rMax) (norm_nonneg _))
      _ = max 1 rMax * (1 + ‖ρ⁻¹ • z‖) := by ring
  have hψ_le : ‖iteratedFDeriv ℝ j (ψ : E → ℝ) (ρ⁻¹ • z)‖ ≤
      ((max 1 rMax) ^ p * (2 ^ p * S)) * (1 + ‖z‖) ^ (-(p : ℝ)) := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖z‖), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    calc _ ≤ ‖iteratedFDeriv ℝ j (ψ : E → ℝ) (ρ⁻¹ • z)‖ * (max 1 rMax * (1 + ‖ρ⁻¹ • z‖)) ^ p := by
          gcongr
      _ = (max 1 rMax) ^ p * ((1 + ‖ρ⁻¹ • z‖) ^ p *
            ‖iteratedFDeriv ℝ j (ψ : E → ℝ) (ρ⁻¹ • z)‖) := by rw [mul_pow]; ring
      _ ≤ (max 1 rMax) ^ p * (2 ^ p * S) := mul_le_mul_of_nonneg_left
            (ψ.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, j)) le_rfl le_rfl (ρ⁻¹ • z))
            (by positivity)
  rw [iteratedFDeriv_polyharmonicKernel_scaling hm hr_pos j z, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hρ_pos _).le (by positivity))]
  exact (mul_le_mul (mul_le_mul hρ_dim hρ_j (by positivity) (by positivity)) hψ_le
    (norm_nonneg _) (by positivity)).trans_eq (by dsimp [C]; ring)

private lemma continuousOn_polyharmonicFlow_iteratedFDeriv {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ} {T₀ M_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    {U : Set P} {x : P → E} {r s : P → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hx : ContinuousOn x U) (hr : ContinuousOn r U) (hs : ContinuousOn s U)
    (hr_mem : ∀ u ∈ U, r u ∈ Set.Icc a b) (hs_mem : ∀ u ∈ U, s u ∈ Set.Icc 0 T₀) (j : ℕ) :
    ContinuousOn
      (fun u : P ↦ iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y (s u)) (r u)) (x u))
      U := by
  obtain ⟨w, hw_int, hw⟩ :=
    exists_integrable_domination_iteratedFDeriv_polyharmonicKernel (E := E) hm j ha hab
  by_cases hU : U.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hU
    have hM0 : 0 ≤ M_G := (abs_nonneg (G 0 (s u₀))).trans (hM (s u₀) (hs_mem u₀ hu₀) 0)
    let F : P → E → (E [×j]→L[ℝ] ℝ) := fun u z ↦
      if hu : r u ∈ Set.Icc a b then
        G (x u - z) (s u) • iteratedFDeriv ℝ j (polyharmonicKernel E hm (ha.trans_le hu.1)) z
      else 0
    have hF_meas : ∀ u ∈ U, AEStronglyMeasurable (F u) volume := fun u hu ↦ by
      have hru := hr_mem u hu
      rw [show F u = fun z : E ↦ G (x u - z) (s u) •
          iteratedFDeriv ℝ j (polyharmonicKernel E hm (ha.trans_le hru.1)) z from
          funext fun z ↦ by dsimp only [F]; rw [dite_eq_left hru]]
      exact ((hG_cont.comp_continuous ((continuous_const.sub continuous_id).prodMk continuous_const)
        fun _ ↦ ⟨Set.mem_univ _, hs_mem u hu⟩).smul (((polyharmonicKernel E hm
        (ha.trans_le hru.1)).smooth (j : ℕ)).continuous_iteratedFDeriv le_rfl)).aestronglyMeasurable
    have hF_bound : ∀ u ∈ U, ∀ᵐ z ∂volume, ‖F u z‖ ≤ M_G * w z := fun u hu ↦
      Filter.Eventually.of_forall fun z ↦ by
        have hru := hr_mem u hu; dsimp only [F]; rw [dite_eq_left hru, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hM (s u) (hs_mem u hu) (x u - z)) (hw (r u) hru z) (norm_nonneg _) hM0
    have hF_cont : ∀ᵐ z ∂volume, ContinuousOn (fun u ↦ F u z) U :=
      Filter.Eventually.of_forall fun z ↦ by
        have hρ : ContinuousOn (fun u : P ↦ r u ^ (1 / (2 * m : ℝ))) U :=
          hr.rpow_const fun u hu ↦ Or.inl (ha.trans_le (hr_mem u hu).1).ne'
        have hρ_inv : ContinuousOn (fun u : P ↦ (r u ^ (1 / (2 * m : ℝ)))⁻¹) U :=
          hρ.inv₀ fun u hu ↦ (Real.rpow_pos_of_pos (ha.trans_le (hr_mem u hu).1) _).ne'
        have hdim : ContinuousOn
            (fun u : P ↦ (r u ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ))) U :=
          hρ.rpow_const fun u hu ↦ Or.inl (Real.rpow_pos_of_pos (ha.trans_le (hr_mem u hu).1) _).ne'
        refine ((hG_cont.comp ((hx.sub (continuousOn_const (c := z))).prodMk hs) fun u hu ↦
          ⟨Set.mem_univ _, hs_mem u hu⟩).smul ((hdim.mul (hρ_inv.pow j)).smul
            ((((polyharmonicKernel E hm zero_lt_one).smooth
              (j : ℕ)).continuous_iteratedFDeriv le_rfl).comp_continuousOn
              (hρ_inv.smul (continuousOn_const (c := z)))))).congr fun u hu ↦ ?_
        have hru := hr_mem u hu; dsimp only [F]
        rw [dite_eq_left hru, iteratedFDeriv_polyharmonicKernel_scaling hm (ha.trans_le hru.1) j z]
        rfl
    refine (MeasureTheory.continuousOn_of_dominated hF_meas hF_bound (hw_int.const_mul M_G)
      hF_cont).congr fun u hu ↦ ?_
    have hru := hr_mem u hu; have hru_pos : 0 < r u := ha.trans_le hru.1
    have hg_cont : Continuous (fun y : E ↦ G y (s u)) :=
      hG_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦
        ⟨Set.mem_univ _, hs_mem u hu⟩
    rw [show polyharmonicFlow m hm (fun y ↦ G y (s u)) (r u) =
        schwartzConv (polyharmonicKernel E hm hru_pos) (fun y ↦ G y (s u)) from
        funext fun y ↦ polyharmonicFlow_of_pos hm _ hru_pos y,
      iteratedFDeriv_schwartzConv_eq_integral_sub (polyharmonicKernel E hm hru_pos)
        hg_cont.aestronglyMeasurable (fun y ↦ hM (s u) (hs_mem u hu) y) j (x u)]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun z ↦ by dsimp only [F]; rw [dite_eq_left hru])
  · rw [Set.not_nonempty_iff_eq_empty] at hU; subst hU; exact continuousOn_empty _

private lemma continuousOn_integral_polyharmonicFlow_iteratedFDeriv {m : ℕ} (hm : 1 ≤ m)
    {G : E → ℝ → ℝ} {T₀ M_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    {t₀ δ B : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T₀) (hδ : 0 < δ) (h2δ : 2 * δ < t₀) (j : ℕ)
    (hB : ∀ p ∈ Set.univ ×ˢ (Set.Icc (t₀ - δ) (t₀ + δ) ∩ Set.Icc 0 T₀),
      ∀ s ∈ Set.Ioc 0 (t₀ - 2 * δ),
        ‖iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y s) (p.2 - s)) p.1‖ ≤ B) :
    ContinuousOn
      (fun p : E × ℝ ↦ ∫ s in (0 : ℝ)..(t₀ - 2 * δ),
        iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y s) (p.2 - s)) p.1)
      (Set.univ ×ˢ (Set.Icc (t₀ - δ) (t₀ + δ) ∩ Set.Icc 0 T₀)) := by
  set a : ℝ := t₀ - 2 * δ; have ha_pos : 0 < a := sub_pos.mpr h2δ
  let S_loc : Set (E × ℝ) := Set.univ ×ˢ (Set.Icc (t₀ - δ) (t₀ + δ) ∩ Set.Icc 0 T₀)
  refine (MeasureTheory.continuousOn_of_dominated (F := fun p s ↦
      iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y s) (p.2 - s)) p.1)
    (fun p hp ↦ ((continuousOn_polyharmonicFlow_iteratedFDeriv hm hG_cont hM (U := Set.Icc 0 a)
      (x := fun _ ↦ p.1) (r := fun s ↦ p.2 - s) (s := fun s ↦ s) (a := δ) (b := T₀) hδ
      (by linarith [hp.2.2.2, hp.2.1.1]) continuousOn_const
      (continuousOn_const.sub continuousOn_id) continuousOn_id
      (fun s hs ↦ ⟨by linarith [hp.2.1.1, hs.2], by linarith [hp.2.2.2, hs.1]⟩)
      (fun s hs ↦ ⟨hs.1, hs.2.trans (by linarith [ht₀.2])⟩) j).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun p hp ↦ by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hB p hp s hs)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact continuousOn_polyharmonicFlow_iteratedFDeriv hm hG_cont hM (U := S_loc)
        (x := Prod.fst) (r := fun p ↦ p.2 - s) (s := fun _ ↦ s) (a := δ) (b := T₀) hδ
        (by linarith [ht₀.2, hδ]) continuous_fst.continuousOn
        (continuous_snd.continuousOn.sub continuousOn_const) continuousOn_const
        (fun p hp ↦ ⟨by linarith [hp.2.1.1, hs.2], by linarith [hp.2.2.2, hs.1]⟩)
        (fun _ _ ↦ ⟨hs.1.le, hs.2.trans (by linarith [ht₀.2])⟩) j)).congr fun p _ ↦
    intervalIntegral.integral_of_le ha_pos.le

private lemma aestronglyMeasurable_polyharmonicFlow_iteratedFDeriv {m : ℕ} (hm : 1 ≤ m)
    {G : E → ℝ → ℝ} {T₀ M_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₀) (j : ℕ) (x : E) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x)
      (volume.restrict (Set.uIoc 0 t)) := by
  rw [Set.uIoc_of_le ht.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
  rw [isOpen_Ioo.continuousOn_iff]; intro s hs; set c : ℝ := (s + t) / 2
  exact (continuousOn_polyharmonicFlow_iteratedFDeriv hm hG_cont hM (U := Set.Icc 0 c)
    (x := fun _ ↦ x) (r := fun τ ↦ t - τ) (s := fun τ ↦ τ) (a := t - c) (b := t)
    (by dsimp [c]; linarith [hs.2]) (by dsimp [c]; linarith [hs.1, hs.2]) continuousOn_const
    (continuousOn_const.sub continuousOn_id) continuousOn_id
    (fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    (fun τ hτ ↦ ⟨hτ.1, hτ.2.trans (by dsimp [c]; linarith [hs.2, ht.2])⟩) j).continuousAt
    (Icc_mem_nhds hs.1 (by dsimp [c]; linarith [hs.2]))

private lemma intervalIntegrable_polyharmonicFlow_scalar {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ}
    {T₀ M_G : ℝ} (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₀) (x : E) :
    IntervalIntegrable
      (fun s : ℝ ↦ polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  let eval0 : (E [×0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hmeas0 := aestronglyMeasurable_polyharmonicFlow_iteratedFDeriv hm hG_cont hM ht 0 x
  rw [Set.uIoc_of_le ht.1] at hmeas0
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
    (C := (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M_G)).mono'
    ((eval0.continuous.comp_aestronglyMeasurable hmeas0).congr
      (Filter.Eventually.of_forall fun s ↦ by simp [eval0])) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  exact abs_polyharmonicFlow_le hm (hM s ⟨hs.1.le, hs.2.trans ht.2⟩) (sub_nonneg.mpr hs.2) x

/-- Uniform supremum bound for `polyharmonicDuhamel` on `[0, T₀]`. -/
theorem abs_polyharmonicDuhamel_le {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ} {T₀ M_G : ℝ}
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₀) (x : E) :
    |polyharmonicDuhamel m hm G t x| ≤
      (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M_G * t := by
  have hM0 : 0 ≤ M_G := (abs_nonneg (G 0 0)).trans (hM 0 ⟨le_rfl, ht.1.trans ht.2⟩ 0)
  have hC0 : 0 ≤ (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M_G :=
    mul_nonneg (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _) hM0
  rw [polyharmonicDuhamel_def]
  by_cases hi : IntervalIntegrable
      (fun s : ℝ ↦ polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x) volume 0 t
  · rw [← Real.norm_eq_abs]
    refine ((intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_on ht.1 hi.norm
        (intervalIntegrable_const (c := (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M_G))
        fun s hs ↦ by
          rw [Real.norm_eq_abs]
          exact abs_polyharmonicFlow_le hm (hM s ⟨hs.1, hs.2.trans ht.2⟩)
            (sub_nonneg.mpr hs.2) x)).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  · rw [intervalIntegral.integral_undef hi, abs_zero]; exact mul_nonneg hC0 ht.1

/-- Joint space-time continuity of `(x, t) ↦ polyharmonicDuhamel m hm G t x` on `E × [0, T₀]`. -/
theorem continuousOn_polyharmonicDuhamel {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ} {T₀ : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hG_bdd : ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G) :
    ContinuousOn (fun p : E × ℝ ↦ polyharmonicDuhamel m hm G p.2 p.1)
      (Set.univ ×ˢ Set.Icc 0 T₀) := by
  obtain ⟨M_G, hM0, hM⟩ := hG_bdd
  let C₀ : ℝ := (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M_G
  have hC0 : 0 ≤ C₀ := mul_nonneg (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _) hM0
  refine continuousOn_duhamel_of_tail_split (fun x₀ ε hε ↦ ?_) (fun _ t₀ ht₀ ε hε ↦ ?_)
  · refine ⟨ε / (C₀ + 1), by positivity, fun x t ht hdist ↦ ?_⟩
    have htle : t < ε / (C₀ + 1) := by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] using
        (le_max_right (dist x x₀) (dist t 0)).trans_lt hdist
    rw [Real.dist_eq, polyharmonicDuhamel_zero, sub_zero]
    calc _ ≤ C₀ * t := abs_polyharmonicDuhamel_le hm hM ht x
      _ ≤ C₀ * (ε / (C₀ + 1)) := mul_le_mul_of_nonneg_left htle.le hC0
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < C₀ + 1)]; nlinarith
  · set δ : ℝ := min (t₀ / 3) (ε / (15 * (C₀ + 1)))
    have hδ_pos : 0 < δ := lt_min (div_pos ht₀.1 zero_lt_three) (by positivity)
    have h2δ_lt : 2 * δ < t₀ := by linarith [min_le_left (t₀ / 3) (ε / (15 * (C₀ + 1)))]
    have h3δ_bd : C₀ * (3 * δ) < ε / 4 := by
      calc C₀ * (3 * δ) ≤ C₀ * (3 * (ε / (15 * (C₀ + 1)))) := by gcongr; exact min_le_right _ _
        _ = (3 * C₀ / (15 * (C₀ + 1))) * ε := by ring
        _ < (1 / 4) * ε := mul_lt_mul_of_pos_right
            (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith) hε
        _ = ε / 4 := by ring
    set a : ℝ := t₀ - 2 * δ; have ha_pos : 0 < a := sub_pos.mpr h2δ_lt
    let eval0 : (E [×0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨δ, hδ_pos, fun p ↦ ∫ s in (0 : ℝ)..a,
      polyharmonicFlow m hm (fun y ↦ G y s) (p.2 - s) p.1, ?_, fun x t ht_loc ↦ ?_⟩
    · refine (eval0.continuous.comp_continuousOn
        (continuousOn_integral_polyharmonicFlow_iteratedFDeriv hm hG_cont hM ⟨ht₀.1.le, ht₀.2⟩
          hδ_pos h2δ_lt 0 (B := C₀) fun p hp s hs ↦ by
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
            exact abs_polyharmonicFlow_le hm (hM s ⟨hs.1.le, hs.2.trans (by linarith [ht₀.2])⟩)
              (by linarith [hp.2.1.1, hs.2]) p.1)).congr fun p hp ↦ ?_
      have hp_cont := continuousOn_polyharmonicFlow_iteratedFDeriv hm hG_cont hM (U := Set.Icc 0 a)
        (x := fun _ ↦ p.1) (r := fun s ↦ p.2 - s) (s := fun s ↦ s) (a := δ) (b := T₀) hδ_pos
        (by linarith [hp.2.2.2, hp.2.1.1]) continuousOn_const
        (continuousOn_const.sub continuousOn_id) continuousOn_id
        (fun s hs ↦ ⟨by linarith [hp.2.1.1, hs.2], by linarith [hp.2.2.2, hs.1]⟩)
        (fun s hs ↦ ⟨hs.1, hs.2.trans (by linarith [ht₀.2])⟩) 0
      change _ = eval0 (∫ s in (0 : ℝ)..a,
        iteratedFDeriv ℝ 0 (polyharmonicFlow m hm (fun y ↦ G y s) (p.2 - s)) p.1)
      rw [← eval0.intervalIntegral_comp_comm (hp_cont.intervalIntegrable_of_Icc ha_pos.le)]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp [eval0]
    · have ha_t : a ≤ t := by dsimp [a]; linarith [ht_loc.1.1]
      have hi := intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM ht_loc.2 x
      rw [show polyharmonicDuhamel m hm G t x -
          (∫ s in (0 : ℝ)..a, polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x) =
          ∫ s in a..t, polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x by
          rw [polyharmonicDuhamel_def, ← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_mono_Icc ha_pos.le ht_loc.2.1 le_rfl ha_t hi)
            (intervalIntegrable_mono_Icc ha_t ht_loc.2.1 ha_pos.le le_rfl hi)]; ring,
        Real.norm_eq_abs, ← Real.norm_eq_abs]
      refine ((intervalIntegral.norm_integral_le_integral_norm ha_t).trans
        (intervalIntegral.integral_mono_on ha_t (intervalIntegrable_mono_Icc ha_t ht_loc.2.1
          ha_pos.le le_rfl hi).norm (intervalIntegrable_const (c := C₀)) fun s hs ↦ by
            rw [Real.norm_eq_abs]; exact abs_polyharmonicFlow_le hm
              (hM s ⟨ha_pos.le.trans hs.1, hs.2.trans ht_loc.2.2⟩) (sub_nonneg.mpr hs.2)
              x)).trans_lt ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left (by dsimp [a]; linarith [ht_loc.1.2]) hC0).trans_lt h3δ_bd

end DuhamelDefAndBasic

/-! ### 2. Spatial `C^{2m}` Regularity, Derivative Formula, and Continuity of `D^{2m}` -/

section SpatialRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma neg_pred_div_two_mul_gt_neg_one {m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ 2 * m) :
    -1 < -((j : ℝ) - 1) / (2 * m) := by
  have h2m : (0 : ℝ) < 2 * m := by positivity
  have hj' : (j : ℝ) ≤ 2 * m := by exact_mod_cast hj
  rw [lt_div_iff₀ h2m]; linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma intervalIntegrable_rpow_sub_left {t α : ℝ} (hα : -1 < α) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ α) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := t - b) (b := t - a) hα).comp_sub_left t
  simpa [sub_sub_cancel] using h.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_rpow_sub_left {a t α : ℝ} (hα : -1 < α) :
    ∫ s in a..t, (t - s) ^ α = (t - a) ^ (α + 1) / (α + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ α) t, sub_self,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]

private lemma intervalIntegrable_polyharmonicFlow_iteratedFDeriv {m : ℕ} (hm : 1 ≤ m)
    {G : E → ℝ → ℝ} {T₀ M_G L_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hL : 0 ≤ L_G) (hLip : ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₀) {j : ℕ} (hj : j ≤ 2 * m) (x : E) :
    IntervalIntegrable
      (fun s : ℝ ↦ iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x)
      volume 0 t := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    have hs := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
      (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM ht x)
    let e₀ : ℝ →L[ℝ] (E [×0]→L[ℝ] ℝ) :=
      (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine IntegrableOn.congr_fun (e₀.integrable_comp hs) (fun s _ ↦ ?_) measurableSet_Ioc
    ext _; simp [e₀]
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    have hmeas := aestronglyMeasurable_polyharmonicFlow_iteratedFDeriv hm hG_cont hM ht j x
    rw [Set.uIoc_of_le ht.1] at hmeas
    set Cj : ℝ :=
      L_G * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) z‖
    have hbound := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
      ((intervalIntegrable_rpow_sub_left (t := t) (neg_pred_div_two_mul_gt_neg_one hm hj)
        0 t).const_mul Cj)
    refine hbound.mono' hmeas ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa [Cj, mul_comm] using norm_iteratedFDeriv_polyharmonicFlow_le_of_lipschitz hm hj_pos
      (hM s ⟨hs.1.le, hs.2.le.trans ht.2⟩) hL (hLip s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      (sub_pos.mpr hs.2) x

private lemma hasFDerivAt_duhamel_iterated {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ} {T₀ M_G L_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hL : 0 ≤ L_G) (hLip : ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T₀) {j : ℕ} (hj : j < 2 * m) (x : E) :
    HasFDerivAt
      (fun z : E ↦ ∫ s in (0 : ℝ)..t,
        iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) z)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) ℝ
        (∫ s in (0 : ℝ)..t,
          iteratedFDeriv ℝ (j + 1) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x))
      x := by
  let eL : (E [×(j + 1)]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (E →L[ℝ] E [×j]→L[ℝ] ℝ) :=
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) ℝ
  let e : (E [×(j + 1)]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E [×j]→L[ℝ] ℝ) :=
    eL.toContinuousLinearEquiv.toContinuousLinearMap
  have ht_Icc : t ∈ Set.Icc 0 T₀ := ⟨ht.1.le, ht.2⟩
  set Cj1 : ℝ :=
    L_G * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ (j + 1) (polyharmonicKernel E hm zero_lt_one) z‖
  have hα : -1 < -((j : ℝ)) / (2 * m) := by
    simpa using neg_pred_div_two_mul_gt_neg_one hm (Nat.succ_le_of_lt hj)
  have h_bound : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 t)), ∀ z ∈ (Set.univ : Set E),
      ‖e (iteratedFDeriv ℝ (j + 1) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) z)‖ ≤
        Cj1 * (t - s) ^ (-(j : ℝ) / (2 * m)) := by
    rw [Set.uIoc_of_le ht.1.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs z _
    change ‖eL (iteratedFDeriv ℝ (j + 1) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) z)‖ ≤ _
    rw [eL.norm_map]
    have hle := norm_iteratedFDeriv_polyharmonicFlow_le_of_lipschitz hm (Nat.succ_pos j)
      (hM s ⟨hs.1.le, hs.2.le.trans ht.2⟩) hL (hLip s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      (sub_pos.mpr hs.2) z
    rw [show -((((j + 1 : ℕ) : ℝ)) - 1) / (2 * m) = -(j : ℝ) / (2 * m) by push_cast; ring] at hle
    simpa [Cj1, mul_comm] using hle
  have h_diff : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 t)), ∀ z ∈ (Set.univ : Set E),
      HasFDerivAt
        (fun w : E ↦ iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) w)
        (e (iteratedFDeriv ℝ (j + 1) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) z)) z := by
    rw [Set.uIoc_of_le ht.1.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs z _
    have hg_cont : Continuous (fun y : E ↦ G y s) :=
      hG_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦
        ⟨Set.mem_univ _, hs.1.le, hs.2.le.trans ht.2⟩
    have hcd := contDiff_polyharmonicFlow hm hg_cont.aestronglyMeasurable
      (hM s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (sub_pos.mpr hs.2)
    rw [← show fderiv ℝ (iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y s) (t - s))) z =
        e (iteratedFDeriv ℝ (j + 1) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) z) by
        rw [iteratedFDeriv_succ_eq_comp_left,
          Function.comp_apply]; exact (eL.apply_symm_apply _).symm]
    exact ((hcd.iteratedFDeriv_right (i := j) (by simp)).differentiable one_ne_zero z).hasFDerivAt
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le'' Filter.univ_mem
    (Filter.Eventually.of_forall fun z ↦
      aestronglyMeasurable_polyharmonicFlow_iteratedFDeriv hm hG_cont hM ht_Icc j z)
    (intervalIntegrable_polyharmonicFlow_iteratedFDeriv hm hG_cont hM hL hLip ht_Icc
      (Nat.le_of_lt hj) x)
    (e.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_polyharmonicFlow_iteratedFDeriv hm hG_cont hM ht_Icc (j + 1) x))
    h_bound ((intervalIntegrable_rpow_sub_left (t := t) hα 0 t).const_mul Cj1) h_diff
  rw [e.intervalIntegral_comp_comm (intervalIntegrable_polyharmonicFlow_iteratedFDeriv hm hG_cont
    hM hL hLip ht_Icc (Nat.succ_le_of_lt hj) x)] at hres
  exact hres

/-- Derivative pass-through formula for `polyharmonicDuhamel` up to order `2 * m`. -/
theorem iteratedFDeriv_polyharmonicDuhamel {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ} {T₀ : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hG_bdd : ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hG_lip : ∃ L_G : ℝ, 0 ≤ L_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₀) {j : ℕ} (hj : j ≤ 2 * m) (x : E) :
    iteratedFDeriv ℝ j (polyharmonicDuhamel m hm G t) x =
      ∫ s in (0 : ℝ)..t,
        iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x := by
  obtain ⟨M_G, _, hM⟩ := hG_bdd; obtain ⟨L_G, hL, hLip⟩ := hG_lip
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [show polyharmonicDuhamel m hm G 0 = fun _ : E ↦ (0 : ℝ) from
      funext (polyharmonicDuhamel_zero hm G)]; simp
  · induction j generalizing x with
    | zero =>
      let e₀ : ℝ →L[ℝ] (E [×0]→L[ℝ] ℝ) :=
        (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      change e₀ (polyharmonicDuhamel m hm G t x) = _
      rw [polyharmonicDuhamel_def, ← e₀.intervalIntegral_comp_comm
        (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM ht x)]
      exact intervalIntegral.integral_congr fun s _ ↦ by ext _; simp [e₀]
    | succ j ih =>
      have hj_lt : j < 2 * m := Nat.lt_of_succ_le hj
      have hderiv := hasFDerivAt_duhamel_iterated hm hG_cont hM hL hLip ⟨ht_pos, ht.2⟩ hj_lt x
      let eL : (E [×(j + 1)]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (E →L[ℝ] E [×j]→L[ℝ] ℝ) :=
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) ℝ
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        show iteratedFDeriv ℝ j (polyharmonicDuhamel m hm G t) = fun z : E ↦
          ∫ s in (0 : ℝ)..t, iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) z
          from funext fun z ↦ ih (Nat.le_of_lt hj_lt) z, hderiv.fderiv]
      exact eL.symm_apply_apply _

private lemma norm_integral_iteratedFDeriv_duhamel_tail_le {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ}
    {T₀ M_G L_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hL : 0 ≤ L_G) (hLip : ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T₀) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * m)
    (x : E) :
    ‖∫ s in a..t, iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x‖ ≤
      (L_G * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) z‖) *
        ((t - a) ^ (1 - ((j : ℝ) - 1) / (2 * m)) / (1 - ((j : ℝ) - 1) / (2 * m))) := by
  set Cj : ℝ :=
    L_G * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) z‖
  have ht_Icc : t ∈ Set.Icc 0 T₀ := ⟨ha.trans hat, htT⟩
  have hα : -1 < -((j : ℝ) - 1) / (2 * m) := neg_pred_div_two_mul_gt_neg_one hm hj2
  have hmono :
      ∫ s in a..t, ‖iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x‖ ≤
      ∫ s in a..t, Cj * (t - s) ^ (-((j : ℝ) - 1) / (2 * m)) := by
    rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
    refine MeasureTheory.integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp
        (intervalIntegrable_mono_Icc hat ht_Icc.1 ha le_rfl
          (intervalIntegrable_polyharmonicFlow_iteratedFDeriv hm hG_cont hM hL hLip ht_Icc hj2
            x)).norm)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp
        ((intervalIntegrable_rpow_sub_left (t := t) hα a t).const_mul Cj)) ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa [Cj, mul_comm] using norm_iteratedFDeriv_polyharmonicFlow_le_of_lipschitz hm hj1
      (hM s ⟨ha.trans hs.1.le, hs.2.le.trans htT⟩) hL
      (hLip s ⟨ha.trans hs.1.le, hs.2.le.trans htT⟩) (sub_pos.mpr hs.2) x
  refine (intervalIntegral.norm_integral_le_integral_norm hat).trans (hmono.trans_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_rpow_sub_left hα,
    show -((j : ℝ) - 1) / (2 * m) + 1 = 1 - ((j : ℝ) - 1) / (2 * m) by ring]

private lemma norm_integral_iteratedFDeriv_duhamel_top_tail_le {m : ℕ} (hm : 1 ≤ m)
    {G : E → ℝ → ℝ} {T₀ M_G L_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hL : 0 ≤ L_G) (hLip : ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T₀) (x : E) :
    ‖∫ s in a..t,
        iteratedFDeriv ℝ (2 * m) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x‖ ≤
      (L_G * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ (2 * m) (polyharmonicKernel E hm zero_lt_one) z‖) *
        (2 * m) * (t - a) ^ (1 / (2 * m : ℝ)) := by
  have h1 := norm_integral_iteratedFDeriv_duhamel_tail_le hm hG_cont hM hL hLip ha hat htT
    (by omega : 1 ≤ 2 * m) le_rfl x
  have h2m : (2 * (m : ℝ)) ≠ 0 := by positivity
  rw [show (1 : ℝ) - (((2 * m : ℕ) : ℝ) - 1) / (2 * m) = 1 / (2 * m : ℝ) by
    push_cast; field_simp; ring] at h1
  refine h1.trans_eq ?_; field_simp

/-- Uniform continuity of `iteratedFDeriv ℝ (2 * m) (polyharmonicDuhamel m hm G t)` on `E` for
each `t ∈ [0, T₀]`. -/
theorem uniformContinuous_iteratedFDeriv_polyharmonicDuhamel {m : ℕ} (hm : 1 ≤ m)
    {G : E → ℝ → ℝ} {T₀ : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hG_bdd : ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hG_lip : ∃ L_G : ℝ, 0 ≤ L_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₀) :
    UniformContinuous (iteratedFDeriv ℝ (2 * m) (polyharmonicDuhamel m hm G t)) := by
  obtain ⟨M_G, hM0, hM⟩ := hG_bdd; obtain ⟨L_G, hL, hLip⟩ := hG_lip
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [show iteratedFDeriv ℝ (2 * m) (polyharmonicDuhamel m hm G 0) = 0 from
      funext fun x ↦ by simp [funext (polyharmonicDuhamel_zero hm G)]]
    exact uniformContinuous_const
  · set C_tail : ℝ := (L_G * ∫ z : E,
      ‖z‖ * ‖iteratedFDeriv ℝ (2 * m) (polyharmonicKernel E hm zero_lt_one) z‖) * (2 * m)
    have hC_tail : 0 ≤ C_tail := mul_nonneg (mul_nonneg hL (MeasureTheory.integral_nonneg fun _ ↦
      by positivity)) (by positivity)
    set C_2m1 : ℝ :=
      (∫ z : E, ‖iteratedFDeriv ℝ (2 * m + 1) (polyharmonicKernel E hm zero_lt_one) z‖) * M_G
    have hC_2m1 : 0 ≤ C_2m1 :=
      mul_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) hM0
    rw [Metric.uniformContinuous_iff]; intro ε hε
    set δ : ℝ := min (t / 2) ((ε / (3 * (C_tail + 1))) ^ (2 * m))
    have hδ_pos : 0 < δ := lt_min (half_pos ht_pos) (pow_pos (by positivity) _)
    set a : ℝ := t - δ
    have ha_pos : 0 < a := sub_pos.mpr (lt_of_le_of_lt (min_le_left _ _) (half_lt_self ht_pos))
    have hδ_rpow := (Real.rpow_le_rpow hδ_pos.le (min_le_right (t / 2) _)
      (by positivity : (0 : ℝ) ≤ 1 / (2 * m : ℝ))).trans_eq
      (rpow_two_mul_inv_two_mul hm (by positivity))
    have htail_bd : ∀ x : E, ‖∫ s in a..t,
        iteratedFDeriv ℝ (2 * m) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x‖ < ε / 3 :=
      fun x ↦ (norm_integral_iteratedFDeriv_duhamel_top_tail_le hm hG_cont hM hL hLip ha_pos.le
        (by linarith) ht.2 x).trans_lt (by
          rw [show t - a = δ by dsimp [a]; ring]
          calc C_tail * δ ^ (1 / (2 * m : ℝ)) ≤ C_tail * (ε / (3 * (C_tail + 1))) :=
                mul_le_mul_of_nonneg_left hδ_rpow hC_tail
            _ < ε / 3 := by
                rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (C_tail + 1))]
                nlinarith)
    set K_δ : ℝ := δ ^ (-((2 * m + 1 : ℕ) : ℝ) / (2 * m)) * C_2m1
    have hK_δ : 0 ≤ K_δ := by positivity
    refine ⟨ε / (3 * (a * K_δ + 1)), by positivity, fun {x₁ x₂} hdist ↦ ?_⟩
    have hsplit : ∀ x : E, iteratedFDeriv ℝ (2 * m) (polyharmonicDuhamel m hm G t) x =
        (∫ s in (0 : ℝ)..a,
          iteratedFDeriv ℝ (2 * m) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x) +
        ∫ s in a..t,
          iteratedFDeriv ℝ (2 * m) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x :=
      fun x ↦ by
        have hi := intervalIntegrable_polyharmonicFlow_iteratedFDeriv hm hG_cont hM hL hLip
          ht le_rfl x
        rw [iteratedFDeriv_polyharmonicDuhamel hm hG_cont ⟨M_G, hM0, hM⟩ ⟨L_G, hL, hLip⟩ ht
          le_rfl x]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_mono_Icc ha_pos.le ht_pos.le le_rfl (by linarith) hi)
          (intervalIntegrable_mono_Icc (by linarith) ht_pos.le ha_pos.le le_rfl hi)).symm
    have hi_1a := intervalIntegrable_mono_Icc ha_pos.le ht_pos.le le_rfl (by linarith)
      (intervalIntegrable_polyharmonicFlow_iteratedFDeriv hm hG_cont hM hL hLip ht le_rfl x₁)
    have hi_2a := intervalIntegrable_mono_Icc ha_pos.le ht_pos.le le_rfl (by linarith)
      (intervalIntegrable_polyharmonicFlow_iteratedFDeriv hm hG_cont hM hL hLip ht le_rfl x₂)
    have hmain : ‖(∫ s in (0 : ℝ)..a,
        iteratedFDeriv ℝ (2 * m) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x₁) -
        (∫ s in (0 : ℝ)..a,
          iteratedFDeriv ℝ (2 * m) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x₂)‖ <
        ε / 3 := by
      rw [← intervalIntegral.integral_sub hi_1a hi_2a]
      refine ((intervalIntegral.norm_integral_le_integral_norm ha_pos.le).trans
        (intervalIntegral.integral_mono_on ha_pos.le (hi_1a.sub hi_2a).norm
          (intervalIntegrable_const (c := K_δ * dist x₁ x₂)) fun s hs ↦ ?_)).trans_lt ?_
      · have hts : δ ≤ t - s := by dsimp [a] at hs; linarith [hs.2]
        have hts_pos : 0 < t - s := lt_of_lt_of_le hδ_pos hts
        have hg_cont : Continuous (fun y : E ↦ G y s) :=
          hG_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦
            ⟨Set.mem_univ _, hs.1, hs.2.trans (by linarith [ht.2])⟩
        have hdist_s := (lipschitzWith_iteratedFDeriv_schwartzConv (polyharmonicKernel E hm hts_pos)
          hg_cont.aestronglyMeasurable (hM s ⟨hs.1, hs.2.trans (by linarith [ht.2])⟩)
          (2 * m)).dist_le_mul x₁ x₂
        rw [← (funext fun y ↦ polyharmonicFlow_of_pos hm _ hts_pos y :
          polyharmonicFlow m hm (fun y ↦ G y s) (t - s) = _), dist_eq_norm] at hdist_s
        have hpow_le := Real.rpow_le_rpow_of_nonpos hδ_pos hts
          (by rw [neg_div, neg_nonpos]; positivity : -((2 * m + 1 : ℕ) : ℝ) / (2 * m) ≤ 0)
        have hcoe_le :
            ((∫ y : E, ‖iteratedFDeriv ℝ (2 * m + 1) (polyharmonicKernel E hm hts_pos) y‖) *
                M_G).toNNReal ≤ K_δ := by
          rw [integral_norm_iteratedFDeriv_polyharmonicKernel hm hts_pos (2 * m + 1),
            show ((t - s) ^ (-((2 * m + 1 : ℕ) : ℝ) / (2 * m)) * ∫ z : E,
              ‖iteratedFDeriv ℝ (2 * m + 1) (polyharmonicKernel E hm zero_lt_one) z‖) * M_G =
              (t - s) ^ (-((2 * m + 1 : ℕ) : ℝ) / (2 * m)) * C_2m1 by dsimp [C_2m1]; ring,
            Real.coe_toNNReal _ (mul_nonneg (Real.rpow_pos_of_pos hts_pos _).le hC_2m1)]
          exact mul_le_mul_of_nonneg_right hpow_le hC_2m1
        exact hdist_s.trans (mul_le_mul_of_nonneg_right hcoe_le dist_nonneg)
      · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        calc a * (K_δ * dist x₁ x₂) ≤ (a * K_δ) * (ε / (3 * (a * K_δ + 1))) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hdist.le (mul_nonneg ha_pos.le hK_δ)
          _ < ε / 3 := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (a * K_δ + 1))]
              nlinarith
    rw [dist_eq_norm, hsplit x₁, hsplit x₂]
    exact (norm_split_add_sub_le _ _ _ _).trans_lt (by linarith [htail_bd x₁, htail_bd x₂])

/-- Spatial `C^{2m}` regularity of `polyharmonicDuhamel m hm G t` for all `t ∈ [0, T₀]`. -/
theorem contDiff_polyharmonicDuhamel {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ} {T₀ : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hG_bdd : ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hG_lip : ∃ L_G : ℝ, 0 ≤ L_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₀) :
    ContDiff ℝ (2 * m) (polyharmonicDuhamel m hm G t) := by
  obtain ⟨M_G, hM0, hM⟩ := hG_bdd
  obtain ⟨L_G, hL, hLip⟩ := hG_lip
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [show polyharmonicDuhamel m hm G 0 = fun _ : E ↦ (0 : ℝ) from
      funext (polyharmonicDuhamel_zero hm G)]; exact contDiff_const
  · rw [show (2 * m : ℕ∞ω) = ((2 * m : ℕ) : ℕ∞ω) by push_cast; rfl,
      contDiff_nat_iff_continuous_differentiable]
    have hdiff : ∀ j : ℕ, j < 2 * m →
        Differentiable ℝ (fun x ↦ iteratedFDeriv ℝ j (polyharmonicDuhamel m hm G t) x) :=
      fun j hj x ↦ by
        rw [show iteratedFDeriv ℝ j (polyharmonicDuhamel m hm G t) = fun z : E ↦
            ∫ s in (0 : ℝ)..t, iteratedFDeriv ℝ j (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) z
            from funext fun z ↦ iteratedFDeriv_polyharmonicDuhamel hm hG_cont ⟨M_G, hM0, hM⟩
              ⟨L_G, hL, hLip⟩ ht (Nat.le_of_lt hj) z]
        exact (hasFDerivAt_duhamel_iterated hm hG_cont hM hL hLip ⟨ht_pos,
          ht.2⟩ hj x).differentiableAt
    refine ⟨fun j hj ↦ ?_, hdiff⟩
    rcases lt_or_eq_of_le hj with hj_lt | rfl
    · exact (hdiff j hj_lt).continuous
    · exact (uniformContinuous_iteratedFDeriv_polyharmonicDuhamel hm hG_cont ⟨M_G, hM0, hM⟩
        ⟨L_G, hL, hLip⟩ ht).continuous

/-- Uniform bound on all spatial derivatives up to order `2 * m` of `polyharmonicDuhamel` on
`E × [0, T₀]`. -/
theorem norm_iteratedFDeriv_polyharmonicDuhamel_le {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ}
    {T₀ : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hG_bdd : ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hG_lip : ∃ L_G : ℝ, 0 ≤ L_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖) :
    ∃ M_D : ℝ, 0 ≤ M_D ∧ ∀ t ∈ Set.Icc 0 T₀, ∀ j ≤ 2 * m, ∀ x : E,
      ‖iteratedFDeriv ℝ j (polyharmonicDuhamel m hm G t) x‖ ≤ M_D := by
  by_cases hT : T₀ < 0
  · exact ⟨0, le_rfl, fun t ht ↦ False.elim (by linarith [ht.1, ht.2, hT])⟩
  have hT₀ : 0 ≤ T₀ := not_lt.mp hT
  obtain ⟨M_G, hM0, hM⟩ := hG_bdd; obtain ⟨L_G, hL, hLip⟩ := hG_lip
  let B : ℕ → ℝ := fun j ↦
    if j = 0 then (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M_G * T₀
    else (L_G * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) z‖) *
        (T₀ ^ (1 - ((j : ℝ) - 1) / (2 * m)) / (1 - ((j : ℝ) - 1) / (2 * m)))
  have hB_nonneg : ∀ j : ℕ, j ≤ 2 * m → 0 ≤ B j := fun j hj ↦ by
    dsimp [B]; split_ifs with hj0
    · exact mul_nonneg (mul_nonneg (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _) hM0) hT₀
    · exact mul_nonneg (mul_nonneg hL (MeasureTheory.integral_nonneg fun _ ↦ by positivity))
        (div_nonneg (Real.rpow_nonneg hT₀ _)
          (by have h := neg_pred_div_two_mul_gt_neg_one hm hj; rw [neg_div] at h; linarith))
  refine ⟨∑ j ∈ Finset.range (2 * m + 1), B j, Finset.sum_nonneg fun j hj ↦
    hB_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), fun t ht j hj x ↦ ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun i hi ↦ hB_nonneg i (Nat.lt_succ_iff.mp
    (Finset.mem_range.mp hi))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp only [B, ↓reduceIte, norm_iteratedFDeriv_zero]
    exact (abs_polyharmonicDuhamel_le hm hM ht x).trans (mul_le_mul_of_nonneg_left ht.2
      (mul_nonneg (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _) hM0))
  · simp only [B, hj_pos.ne', ↓reduceIte]
    rw [iteratedFDeriv_polyharmonicDuhamel hm hG_cont ⟨M_G, hM0, hM⟩ ⟨L_G, hL, hLip⟩ ht hj x]
    have htail := norm_integral_iteratedFDeriv_duhamel_tail_le hm hG_cont hM hL hLip le_rfl ht.1
      ht.2 hj_pos hj x
    rw [sub_zero] at htail
    have hexp_pos : 0 < 1 - ((j : ℝ) - 1) / (2 * m) := by
      have h := neg_pred_div_two_mul_gt_neg_one hm hj; rw [neg_div] at h; linarith
    have hpow_le := Real.rpow_le_rpow ht.1 ht.2 hexp_pos.le
    refine htail.trans ?_; gcongr

/-- Joint space-time continuity of
`(x, t) ↦ iteratedFDeriv ℝ (2 * m) (polyharmonicDuhamel m hm G t) x` on `E × [0, T₀]`. -/
theorem continuousOn_iteratedFDeriv_polyharmonicDuhamel {m : ℕ} (hm : 1 ≤ m)
    {G : E → ℝ → ℝ} {T₀ : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hG_bdd : ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hG_lip : ∃ L_G : ℝ, 0 ≤ L_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖) :
    ContinuousOn
      (fun p : E × ℝ ↦ iteratedFDeriv ℝ (2 * m) (polyharmonicDuhamel m hm G p.2) p.1)
      (Set.univ ×ˢ Set.Icc 0 T₀) := by
  obtain ⟨M_G, hM0, hM⟩ := hG_bdd; obtain ⟨L_G, hL, hLip⟩ := hG_lip
  set C_2m : ℝ :=
    L_G * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ (2 * m) (polyharmonicKernel E hm zero_lt_one) z‖
  have hC_2m : 0 ≤ C_2m := mul_nonneg hL (MeasureTheory.integral_nonneg fun _ ↦ by positivity)
  set C_tail : ℝ := C_2m * (2 * m); have hC_tail : 0 ≤ C_tail := by positivity
  refine continuousOn_duhamel_of_tail_split (fun x₀ ε hε ↦ ?_) (fun _ t₀ ht₀ ε hε ↦ ?_)
  · refine ⟨(ε / (C_tail + 1)) ^ (2 * m), pow_pos (by positivity) _, fun x t ht hdist ↦ ?_⟩
    have htle : t < (ε / (C_tail + 1)) ^ (2 * m) := by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] using
        (le_max_right (dist x x₀) (dist t 0)).trans_lt hdist
    have h0 : iteratedFDeriv ℝ (2 * m) (polyharmonicDuhamel m hm G 0) x₀ = 0 := by
      rw [show polyharmonicDuhamel m hm G 0 = fun _ : E ↦ (0 : ℝ) from
        funext (polyharmonicDuhamel_zero hm G)]; simp
    rw [dist_eq_norm, h0, sub_zero,
      iteratedFDeriv_polyharmonicDuhamel hm hG_cont ⟨M_G, hM0, hM⟩ ⟨L_G, hL, hLip⟩ ht le_rfl x]
    have h1 := norm_integral_iteratedFDeriv_duhamel_top_tail_le hm hG_cont hM hL hLip le_rfl ht.1
      ht.2 x
    rw [sub_zero] at h1
    have ht_rpow := (Real.rpow_le_rpow ht.1 htle.le (by positivity :
      (0 : ℝ) ≤ 1 / (2 * m : ℝ))).trans_eq (rpow_two_mul_inv_two_mul hm (by positivity))
    calc _ ≤ C_tail * t ^ (1 / (2 * m : ℝ)) := h1
      _ ≤ C_tail * (ε / (C_tail + 1)) := mul_le_mul_of_nonneg_left ht_rpow hC_tail
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < C_tail + 1)]; nlinarith
  · set δ : ℝ := min (t₀ / 3) (((ε / (6 * (C_tail + 1))) ^ (2 * m)) / 3)
    have hδ_pos : 0 < δ := lt_min (div_pos ht₀.1 zero_lt_three) (by positivity)
    have h2δ_lt : 2 * δ < t₀ := by
      linarith [min_le_left (t₀ / 3) (((ε / (6 * (C_tail + 1))) ^ (2 * m)) / 3)]
    have h3δ_rpow : C_tail * (3 * δ) ^ (1 / (2 * m : ℝ)) < ε / 4 := by
      have hle := (Real.rpow_le_rpow (by positivity : 0 ≤ 3 * δ)
        (by linarith [min_le_right (t₀ / 3) (((ε / (6 * (C_tail + 1))) ^ (2 * m)) / 3)])
        (by positivity : (0 : ℝ) ≤ 1 / (2 * m : ℝ))).trans_eq
        (rpow_two_mul_inv_two_mul hm (by positivity))
      calc _ ≤ C_tail * (ε / (6 * (C_tail + 1))) := mul_le_mul_of_nonneg_left hle hC_tail
        _ < ε / 4 := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * (C_tail + 1))]; nlinarith
    set a : ℝ := t₀ - 2 * δ; have ha_pos : 0 < a := sub_pos.mpr h2δ_lt
    set B_loc : ℝ := C_2m * δ ^ (-(((2 * m : ℕ) : ℝ) - 1) / (2 * m))
    refine ⟨δ, hδ_pos, fun p ↦ ∫ s in (0 : ℝ)..a, iteratedFDeriv ℝ (2 * m)
      (polyharmonicFlow m hm (fun y ↦ G y s) (p.2 - s)) p.1, ?_, fun x t ht_loc ↦ ?_⟩
    · exact continuousOn_integral_polyharmonicFlow_iteratedFDeriv hm hG_cont hM ⟨ht₀.1.le, ht₀.2⟩
        hδ_pos h2δ_lt (2 * m) (B := B_loc) fun p hp s hs ↦ by
          have hps : δ ≤ p.2 - s := by linarith [hp.2.1.1, hs.2]
          have hs_Icc : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans (by linarith [ht₀.2])⟩
          have hle := norm_iteratedFDeriv_polyharmonicFlow_le_of_lipschitz hm
            (by omega : 1 ≤ 2 * m) (hM s hs_Icc) hL (hLip s hs_Icc) (lt_of_lt_of_le hδ_pos hps) p.1
          have hpow : (p.2 - s) ^ (-(((2 * m : ℕ) : ℝ) - 1) / (2 * m)) ≤
              δ ^ (-(((2 * m : ℕ) : ℝ) - 1) / (2 * m)) :=
            Real.rpow_le_rpow_of_nonpos hδ_pos hps (by
              rw [neg_div, neg_nonpos]
              exact div_nonneg (sub_nonneg.mpr
                (by exact_mod_cast (by omega : 1 ≤ 2 * m) : (1 : ℝ) ≤ _)) (by positivity))
          calc _ ≤ C_2m * (p.2 - s) ^ (-(((2 * m : ℕ) : ℝ) - 1) / (2 * m)) := by
                simpa [C_2m, mul_comm] using hle
            _ ≤ B_loc := mul_le_mul_of_nonneg_left hpow hC_2m
    · have ha_t : a ≤ t := by dsimp [a]; linarith [ht_loc.1.1]
      have hi := intervalIntegrable_polyharmonicFlow_iteratedFDeriv hm hG_cont hM hL hLip
        ht_loc.2 le_rfl x
      rw [iteratedFDeriv_polyharmonicDuhamel hm hG_cont ⟨M_G, hM0, hM⟩ ⟨L_G, hL, hLip⟩
          ht_loc.2 le_rfl x,
        show (∫ s in (0 : ℝ)..t,
            iteratedFDeriv ℝ (2 * m) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x) -
          (∫ s in (0 : ℝ)..a,
            iteratedFDeriv ℝ (2 * m) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x) =
          ∫ s in a..t,
            iteratedFDeriv ℝ (2 * m) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_mono_Icc ha_pos.le ht_loc.2.1 le_rfl ha_t hi)
            (intervalIntegrable_mono_Icc ha_t ht_loc.2.1 ha_pos.le le_rfl hi)]; abel]
      exact (norm_integral_iteratedFDeriv_duhamel_top_tail_le hm hG_cont hM hL hLip ha_pos.le ha_t
        ht_loc.2.2 x).trans_lt ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr ha_t)
        (by dsimp [a]; linarith [ht_loc.1.2]) (by positivity : (0 : ℝ) ≤ 1 / (2 * m : ℝ)))
        hC_tail).trans_lt h3δ_rpow)

/-- Joint space-time continuity of
`(x, t) ↦ InnerProductSpace.iteratedLaplacian m (polyharmonicDuhamel m hm G t) x` on
`E × [0, T₀]`. -/
theorem continuousOn_iteratedLaplacian_polyharmonicDuhamel {m : ℕ} (hm : 1 ≤ m)
    {G : E → ℝ → ℝ} {T₀ : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hG_bdd : ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hG_lip : ∃ L_G : ℝ, 0 ≤ L_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖) :
    ContinuousOn (fun p : E × ℝ ↦
        InnerProductSpace.iteratedLaplacian m (polyharmonicDuhamel m hm G p.2) p.1)
      (Set.univ ×ˢ Set.Icc 0 T₀) :=
  continuousOn_iteratedLaplacian_of_continuousOn
    (u := fun z t ↦ polyharmonicDuhamel m hm G t z)
    (fun (p : E × ℝ) hp ↦ by
      simpa using (contDiff_polyharmonicDuhamel hm hG_cont hG_bdd hG_lip hp.2).contDiffAt)
    (continuousOn_iteratedFDeriv_polyharmonicDuhamel hm hG_cont hG_bdd hG_lip)

end SpatialRegularity

/-! ### 3. Inhomogeneous Parabolic Evolution Equation -/

section TimePDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma iteratedLaplacian_polyharmonicDuhamel_eq_integral {m : ℕ} (hm : 1 ≤ m)
    {G : E → ℝ → ℝ} {T₀ M_G L_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hL : 0 ≤ L_G) (hLip : ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T₀) (x : E) :
    -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicDuhamel m hm G t) x) =
      ∫ s in (0 : ℝ)..t, -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m
        (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x) := by
  have hM0 : 0 ≤ M_G := (abs_nonneg (G 0 0)).trans (hM 0 ⟨le_rfl, ht.1.le.trans ht.2⟩ 0)
  have ht_Icc : t ∈ Set.Icc 0 T₀ := ⟨ht.1.le, ht.2⟩
  have hcd_nat : ContDiffAt ℝ (2 * m : ℕ) (polyharmonicDuhamel m hm G t) x := by
    simpa using (contDiff_polyharmonicDuhamel hm hG_cont ⟨M_G, hM0, hM⟩ ⟨L_G, hL, hLip⟩
      ht_Icc).contDiffAt
  rw [iteratedLaplacian_eq_iteratedLaplacianCLM hcd_nat,
    iteratedFDeriv_polyharmonicDuhamel hm hG_cont ⟨M_G, hM0, hM⟩ ⟨L_G, hL, hLip⟩ ht_Icc le_rfl x]
  let L : (E [×(2 * m)]→L[ℝ] ℝ) →L[ℝ] ℝ := (-((-1 : ℝ) ^ m)) • iteratedLaplacianCLM E m
  have hi := intervalIntegrable_polyharmonicFlow_iteratedFDeriv hm hG_cont hM hL hLip
    ht_Icc le_rfl x
  rw [show -((-1 : ℝ) ^ m * iteratedLaplacianCLM E m (∫ s in (0 : ℝ)..t,
      iteratedFDeriv ℝ (2 * m) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x)) =
      L (∫ s in (0 : ℝ)..t,
        iteratedFDeriv ℝ (2 * m) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x) by simp [L],
    ← L.intervalIntegral_comp_comm hi]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le ht.1.le]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hst hs_mem
  have hg_cont : Continuous (fun y : E ↦ G y s) :=
    hG_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦
      ⟨Set.mem_univ _, hs_mem.1.le, hs_mem.2.trans ht.2⟩
  have hcd_2m : ContDiffAt ℝ (2 * m : ℕ) (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x :=
    ((contDiff_polyharmonicFlow hm hg_cont.aestronglyMeasurable
      (hM s ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩) (sub_pos.mpr (hs_mem.2.lt_of_ne hst))).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  simp [L, ← iteratedLaplacian_eq_iteratedLaplacianCLM hcd_2m]

private lemma abs_iteratedLaplacian_polyharmonicFlow_le {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ}
    {M L : ℝ} (hg : Continuous g) (hM : ∀ y, |g y| ≤ M) (hL : 0 ≤ L)
    (hLip : ∀ x y : E, |g x - g y| ≤ L * ‖x - y‖) {σ : ℝ} (hσ : 0 < σ) (x : E) :
    |-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicFlow m hm g σ) x)| ≤
      ‖iteratedLaplacianCLM E m‖ *
        (L * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ (2 * m) (polyharmonicKernel E hm zero_lt_one) z‖) *
        σ ^ (-(((2 * m : ℕ) : ℝ) - 1) / (2 * m)) := by
  rw [abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc |InnerProductSpace.iteratedLaplacian m (polyharmonicFlow m hm g σ) x|
      ≤ ‖iteratedLaplacianCLM E m‖ * ‖iteratedFDeriv ℝ (2 * m) (polyharmonicFlow m hm g σ) x‖ :=
        norm_iteratedLaplacian_le_of_contDiffAt
          (((contDiff_polyharmonicFlow hm hg.aestronglyMeasurable hM hσ).of_le
            (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    _ ≤ ‖iteratedLaplacianCLM E m‖ * (σ ^ (-(((2 * m : ℕ) : ℝ) - 1) / (2 * m)) * (L * ∫ z : E,
          ‖z‖ * ‖iteratedFDeriv ℝ (2 * m) (polyharmonicKernel E hm zero_lt_one) z‖)) :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_polyharmonicFlow_le_of_lipschitz hm
          (by omega : 1 ≤ 2 * m) hM hL hLip hσ x) (norm_nonneg _)
    _ = _ := by ring

private lemma abs_polyharmonicFlow_sub_le_integral_rpow {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {M L : ℝ}
    (hg : Continuous g) (hM : ∀ y, |g y| ≤ M) (hL : 0 ≤ L)
    (hLip : ∀ x y : E, |g x - g y| ≤ L * ‖x - y‖) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    (x : E) :
    |polyharmonicFlow m hm g σ₂ x - polyharmonicFlow m hm g σ₁ x| ≤
      ∫ σ in σ₁..σ₂, (‖iteratedLaplacianCLM E m‖ * (L * ∫ z : E, ‖z‖ *
        ‖iteratedFDeriv ℝ (2 * m) (polyharmonicKernel E hm zero_lt_one) z‖)) *
        σ ^ (-(((2 * m : ℕ) : ℝ) - 1) / (2 * m)) := by
  rw [polyharmonicFlow_sub_eq_integral hm hg.aestronglyMeasurable hM hσ₁ hσ x, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hσ).trans ?_
  have huc := continuousOn_polyharmonicFlow_iteratedFDeriv (P := E × ℝ) hm
    (G := fun y _ ↦ g y) (T₀ := 1) (hg.comp continuous_fst).continuousOn (fun _ _ y ↦ hM y)
    (U := {x} ×ˢ Set.Icc σ₁ σ₂) (x := Prod.fst) (r := Prod.snd) (s := fun _ ↦ 0) hσ₁ hσ
    continuous_fst.continuousOn continuous_snd.continuousOn continuousOn_const
    (fun _ hp ↦ hp.2) (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩) (2 * m)
  have hlap := continuousOn_iteratedLaplacian_of_continuousOn
    (u := fun z σ ↦ polyharmonicFlow m hm g σ z) (s := {x} ×ˢ Set.Icc σ₁ σ₂)
    (fun (p : E × ℝ) hp ↦ ((contDiff_polyharmonicFlow hm hg.aestronglyMeasurable hM
      (hσ₁.trans_le hp.2.1)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) huc
  have hcont_int : ContinuousOn (fun σ : ℝ ↦
      ‖-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicFlow m hm g σ) x)‖)
      (Set.Icc σ₁ σ₂) := ((continuousOn_const.mul (hlap.comp
        (continuousOn_const.prodMk continuousOn_id)
        fun σ hσ_mem ↦ ⟨Set.mem_singleton x, hσ_mem⟩)).neg).norm
  exact intervalIntegral.integral_mono_on hσ (hcont_int.intervalIntegrable_of_Icc hσ)
    ((intervalIntegral.intervalIntegrable_rpow'
      (neg_pred_div_two_mul_gt_neg_one hm le_rfl)).const_mul _) fun σ hσ_mem ↦ by
      rw [Real.norm_eq_abs]
      exact abs_iteratedLaplacian_polyharmonicFlow_le hm hg hM hL hLip (hσ₁.trans_le hσ_mem.1) x

private lemma abs_polyharmonicFlow_sub_le_of_lower {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {M L : ℝ}
    (hg : Continuous g) (hM : ∀ y, |g y| ≤ M) (hL : 0 ≤ L)
    (hLip : ∀ x y : E, |g x - g y| ≤ L * ‖x - y‖) {c σ₁ σ₂ : ℝ} (hc : 0 < c) (hcσ₁ : c ≤ σ₁)
    (hσ : σ₁ ≤ σ₂) (x : E) :
    |polyharmonicFlow m hm g σ₂ x - polyharmonicFlow m hm g σ₁ x| ≤
      (‖iteratedLaplacianCLM E m‖ *
        (L * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ (2 * m) (polyharmonicKernel E hm zero_lt_one) z‖) *
        c ^ (-(((2 * m : ℕ) : ℝ) - 1) / (2 * m))) * (σ₂ - σ₁) := by
  set C_Δ : ℝ := ‖iteratedLaplacianCLM E m‖ *
    (L * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ (2 * m) (polyharmonicKernel E hm zero_lt_one) z‖)
  have hC_Δ : 0 ≤ C_Δ :=
    mul_nonneg (norm_nonneg _) (mul_nonneg hL (MeasureTheory.integral_nonneg fun _ ↦ by positivity))
  refine (abs_polyharmonicFlow_sub_le_integral_rpow hm hg hM hL hLip (hc.trans_le hcσ₁) hσ x).trans
    ((intervalIntegral.integral_mono_on hσ ((intervalIntegral.intervalIntegrable_rpow'
      (neg_pred_div_two_mul_gt_neg_one hm le_rfl)).const_mul C_Δ) (intervalIntegrable_const (c :=
        C_Δ * c ^ (-(((2 * m : ℕ) : ℝ) - 1) / (2 * m)))) fun σ hσ_mem ↦
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc (hcσ₁.trans hσ_mem.1)
        (by rw [neg_div, neg_nonpos]; exact div_nonneg (sub_nonneg.mpr
          (by exact_mod_cast (by omega : 1 ≤ 2 * m) : (1 : ℝ) ≤ _)) (by positivity))) hC_Δ).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]))

private lemma abs_polyharmonicFlow_sub_le_rpow {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {M L : ℝ}
    (hg : Continuous g) (hM : ∀ y, |g y| ≤ M) (hL : 0 ≤ L)
    (hLip : ∀ x y : E, |g x - g y| ≤ L * ‖x - y‖) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    (x : E) :
    |polyharmonicFlow m hm g σ₂ x - polyharmonicFlow m hm g σ₁ x| ≤
      (‖iteratedLaplacianCLM E m‖ *
        (L * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ (2 * m) (polyharmonicKernel E hm zero_lt_one) z‖) *
        (2 * m)) * σ₂ ^ (1 / (2 * m : ℝ)) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hσ
  set C_Δ : ℝ := ‖iteratedLaplacianCLM E m‖ *
    (L * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ (2 * m) (polyharmonicKernel E hm zero_lt_one) z‖)
  have hC_Δ : 0 ≤ C_Δ :=
    mul_nonneg (norm_nonneg _) (mul_nonneg hL (MeasureTheory.integral_nonneg fun _ ↦ by positivity))
  have hα : -1 < -(((2 * m : ℕ) : ℝ) - 1) / (2 * m) := neg_pred_div_two_mul_gt_neg_one hm le_rfl
  have hbound_full := (intervalIntegral.intervalIntegrable_rpow' hα (a := 0) (b :=
    σ₂)).const_mul C_Δ
  have hpart0 : 0 ≤ ∫ σ in (0 : ℝ)..σ₁, C_Δ * σ ^ (-(((2 * m : ℕ) : ℝ) - 1) / (2 * m)) :=
    intervalIntegral.integral_nonneg hσ₁.le fun σ hσ_mem ↦ mul_nonneg hC_Δ
      (Real.rpow_nonneg hσ_mem.1 _)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mono_Icc hσ₁.le hσ₂.le le_rfl hσ hbound_full)
    (intervalIntegrable_mono_Icc hσ hσ₂.le hσ₁.le le_rfl hbound_full)
  have heval : ∫ σ in (0 : ℝ)..σ₂, C_Δ * σ ^ (-(((2 * m : ℕ) : ℝ) - 1) / (2 * m)) =
      (C_Δ * (2 * m)) * σ₂ ^ (1 / (2 * m : ℝ)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hα)]
    push_cast
    rw [show -((2 * (m : ℝ)) - 1) / (2 * m) + 1 = 1 / (2 * m : ℝ) by field_simp; ring,
      Real.zero_rpow (by positivity), sub_zero]; field_simp
  linarith [abs_polyharmonicFlow_sub_le_integral_rpow hm hg hM hL hLip hσ₁ hσ x]

private lemma tendsto_slope_polyharmonicFlow_sub {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ}
    {T₀ M_G : ℝ} (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G) {t s : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (htT : t ≤ T₀) (x : E) :
    Tendsto (fun τ : ℝ ↦ (τ - t)⁻¹ * (polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x -
        polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x)) (𝓝[≠] t)
      (𝓝 (-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m
        (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x))) := by
  have hs_Icc : s ∈ Set.Icc 0 T₀ := ⟨hs, hst.le.trans htT⟩
  have hg_cont : Continuous (fun y : E ↦ G y s) :=
    hG_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨Set.mem_univ _, hs_Icc⟩
  have hd := hasDerivAt_polyharmonicFlow hm hg_cont.aestronglyMeasurable (hM s hs_Icc)
    (sub_pos.mpr hst) x
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with τ hτ
          exact fun h ↦ absurd (sub_left_inj.mp h) hτ))).congr fun τ ↦ by
    dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]
    rw [slope_def_field, div_eq_inv_mul, show τ - s - (t - s) = τ - t by ring]

private lemma abs_duhamel_tail_average_le {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ}
    {T₀ L_G : ℝ} (hL : 0 ≤ L_G)
    (hLip : ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {a b t τ ε : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hab : a < b) (hbT : b ≤ T₀) (hτb : b ≤ τ)
    (hτ_le : τ - a ≤ (ε / (3 * ((L_G * ∫ z : E, ‖z‖ *
      |polyharmonicKernel E hm zero_lt_one z|) + 1))) ^ (2 * m))
    (x : E) (hGs : ∀ s ∈ Set.Icc a b, |G x s - G x t| < ε / 3)
    (hi : IntervalIntegrable (fun s : ℝ ↦ polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x)
      volume a b) :
    |((b - a)⁻¹ * ∫ s in a..b, polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x) - G x t| < ε := by
  set C_lip : ℝ := L_G * ∫ z : E, ‖z‖ * |polyharmonicKernel E hm zero_lt_one z|
  have hC_lip : 0 ≤ C_lip := mul_nonneg hL (MeasureTheory.integral_nonneg fun _ ↦ by positivity)
  have hconst_eq : (b - a)⁻¹ * ∫ _ in a..b, G x t = G x t := by
    rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_mul]
  rw [show ((b - a)⁻¹ * ∫ s in a..b, polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x) - G x t =
      (b - a)⁻¹ * ∫ s in a..b, (polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x - G x t) by
      conv_lhs => rw [← hconst_eq, ← mul_sub, ← intervalIntegral.integral_sub hi
        intervalIntegrable_const], abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hab))]
  have hint_le : |∫ s in a..b, (polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x - G x t)| ≤
      (b - a) * ((2 / 3) * ε) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans
      ((intervalIntegral.integral_mono_on hab.le (hi.sub intervalIntegrable_const).norm
        (intervalIntegrable_const (c := (2 / 3) * ε)) fun s hs ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]))
    rw [Real.norm_eq_abs]; have hτs : 0 ≤ τ - s := by linarith [hs.2, hτb]
    have hflow_s : |polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x - G x s| ≤
        C_lip * (τ - s) ^ (1 / (2 * m : ℝ)) := by
      rcases hτs.eq_or_lt with h0 | hpos
      · simp only [← h0, polyharmonicFlow_zero, sub_self, abs_zero]
        exact mul_nonneg hC_lip (Real.rpow_nonneg le_rfl _)
      · rw [polyharmonicFlow_of_pos hm _ hpos x]
        have h1 := abs_schwartzConv_sub_le_of_lipschitz (integral_polyharmonicKernel hm hpos)
          hL (hLip s ⟨ha.trans hs.1, hs.2.trans hbT⟩) x
        rw [integral_norm_mul_abs_polyharmonicKernel hm hpos] at h1
        simpa [C_lip, mul_assoc, mul_left_comm, mul_comm] using h1
    have hpow := (Real.rpow_le_rpow hτs (by linarith [hs.1, hτ_le]) (by positivity)).trans_eq
      (rpow_two_mul_inv_two_mul hm (by positivity))
    have hflow_bd : |polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x - G x s| ≤ ε / 3 :=
      (hflow_s.trans (mul_le_mul_of_nonneg_left hpow hC_lip)).trans (by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (C_lip + 1))]; nlinarith)
    linarith [abs_sub_le (polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x) (G x s) (G x t),
      hGs s hs]
  exact (mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr (sub_pos.mpr hab)).le).trans_lt (by
    rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_mul]; linarith)

private lemma tendsto_duhamel_tail_right {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ} {T₀ M_G L_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hL : 0 ≤ L_G) (hLip : ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T₀) (x : E) :
    Tendsto (fun τ : ℝ ↦ (τ - t)⁻¹ * ∫ s in t..τ, polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x)
      (𝓝[>] t) (𝓝 (G x t)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp
    ((hG_cont.continuousWithinAt ⟨Set.mem_univ x, ht.1.le, ht.2.le⟩).comp
      (continuous_const.prodMk continuous_id).continuousWithinAt fun s hs ↦ ⟨Set.mem_univ x, hs⟩)
    (ε / 3) (by positivity)
  set C_lip : ℝ := L_G * ∫ z : E, ‖z‖ * |polyharmonicKernel E hm zero_lt_one z|
  set δ₂ : ℝ := (ε / (3 * (C_lip + 1))) ^ (2 * m)
  refine ⟨min (T₀ - t) (min δ₁ δ₂), lt_min (sub_pos.mpr ht.2) (lt_min hδ₁_pos (pow_pos
    (by positivity) _)), fun {τ} hτ_gt hdist ↦ ?_⟩
  have hτ_sub_lt : τ - t < min (T₀ - t) (min δ₁ δ₂) := by
    simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr (hτ_gt : t < τ))] using hdist
  have hτ_le_T₀ : τ ≤ T₀ := by linarith [lt_of_lt_of_le hτ_sub_lt (min_le_left _ _)]
  have hτ_Icc : τ ∈ Set.Icc 0 T₀ := ⟨ht.1.le.trans (hτ_gt : t < τ).le, hτ_le_T₀⟩
  rw [Real.dist_eq]
  exact abs_duhamel_tail_average_le hm hL hLip hε ht.1.le hτ_gt hτ_le_T₀ le_rfl
    (lt_of_lt_of_le hτ_sub_lt ((min_le_right _ _).trans (min_le_right _ _))).le x
    (fun s hs ↦ by
      simpa [Real.dist_eq] using hδ₁ ⟨ht.1.le.trans hs.1, hs.2.trans hτ_le_T₀⟩
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            linarith [hs.2, lt_of_lt_of_le hτ_sub_lt ((min_le_right _ _).trans (min_le_left _ _))]))
    (intervalIntegrable_mono_Icc (hτ_gt : t < τ).le hτ_Icc.1 ht.1.le le_rfl
      (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM hτ_Icc x))

private lemma tendsto_duhamel_tail_left {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ} {T₀ M_G L_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hL : 0 ≤ L_G) (hLip : ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T₀) (x : E) :
    Tendsto (fun τ : ℝ ↦ (t - τ)⁻¹ * ∫ s in τ..t, polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x)
      (𝓝[<] t) (𝓝 (G x t)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp
    ((hG_cont.continuousWithinAt ⟨Set.mem_univ x, ht.1.le, ht.2.le⟩).comp
      (continuous_const.prodMk continuous_id).continuousWithinAt fun s hs ↦ ⟨Set.mem_univ x, hs⟩)
    (ε / 3) (by positivity)
  set C_lip : ℝ := L_G * ∫ z : E, ‖z‖ * |polyharmonicKernel E hm zero_lt_one z|
  set δ₂ : ℝ := (ε / (3 * (C_lip + 1))) ^ (2 * m)
  refine ⟨min t (min δ₁ δ₂), lt_min ht.1 (lt_min hδ₁_pos (pow_pos (by positivity) _)),
    fun {τ} hτ_lt hdist ↦ ?_⟩
  have ht_sub_lt : t - τ < min t (min δ₁ δ₂) := by
    simpa [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (hτ_lt : τ < t))] using hdist
  have hτ_pos : 0 < τ := by linarith [lt_of_lt_of_le ht_sub_lt (min_le_left _ _)]
  rw [Real.dist_eq]
  exact abs_duhamel_tail_average_le hm hL hLip hε hτ_pos.le hτ_lt ht.2.le le_rfl
    (lt_of_lt_of_le ht_sub_lt ((min_le_right _ _).trans (min_le_right _ _))).le x
    (fun s hs ↦ by
      simpa [Real.dist_eq] using hδ₁ ⟨hτ_pos.le.trans hs.1, hs.2.trans ht.2.le⟩
        (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
            linarith [hs.1, lt_of_lt_of_le ht_sub_lt ((min_le_right _ _).trans (min_le_left _ _))]))
    (intervalIntegrable_mono_Icc (hτ_lt : τ < t).le ht.1.le hτ_pos.le le_rfl
      (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM ⟨ht.1.le, ht.2.le⟩ x))

private lemma tendsto_duhamel_bulk_right {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ} {T₀ M_G L_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hL : 0 ≤ L_G) (hLip : ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T₀) (x : E) :
    Tendsto
      (fun τ : ℝ ↦ (τ - t)⁻¹ * ∫ s in (0 : ℝ)..t,
        (polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x -
          polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x))
      (𝓝[>] t)
      (𝓝 (-((-1 : ℝ) ^ m *
        InnerProductSpace.iteratedLaplacian m (polyharmonicDuhamel m hm G t) x))) := by
  rw [iteratedLaplacian_polyharmonicDuhamel_eq_integral hm hG_cont hM hL hLip ⟨ht.1, ht.2.le⟩ x,
    intervalIntegral.integral_of_le ht.1.le]
  let F : ℝ → ℝ → ℝ := fun τ s ↦ (τ - t)⁻¹ * (polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x -
    polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x)
  set C_Δ : ℝ := ‖iteratedLaplacianCLM E m‖ *
    (L_G * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ (2 * m) (polyharmonicKernel E hm zero_lt_one) z‖)
  let bound : ℝ → ℝ := fun s ↦ C_Δ * (t - s) ^ (-(((2 * m : ℕ) : ℝ) - 1) / (2 * m))
  have hα : -1 < -(((2 * m : ℕ) : ℝ) - 1) / (2 * m) := neg_pred_div_two_mul_gt_neg_one hm le_rfl
  have hIoo_mem : Set.Ioo t T₀ ∈ 𝓝[>] t := Ioo_mem_nhdsGT ht.2
  have hF_meas : ∀ᶠ τ in 𝓝[>] t, AEStronglyMeasurable (F τ) (volume.restrict (Set.Ioc 0 t)) := by
    filter_upwards [hIoo_mem] with τ hτ
    have hτ_Icc : τ ∈ Set.Icc 0 T₀ := ⟨ht.1.le.trans hτ.1.le, hτ.2.le⟩
    have hm1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp
      (intervalIntegrable_mono_Icc ht.1.le hτ_Icc.1 le_rfl hτ.1.le
        (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM hτ_Icc x))).aestronglyMeasurable
    have hm2 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp
      (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM ⟨ht.1.le, ht.2.le⟩
        x)).aestronglyMeasurable
    exact (hm1.sub hm2).const_mul (τ - t)⁻¹
  have hF_bound : ∀ᶠ τ in 𝓝[>] t, ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), ‖F τ s‖ ≤ bound s := by
    filter_upwards [hIoo_mem] with τ hτ
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_Icc : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
    have hle := abs_polyharmonicFlow_sub_le_of_lower hm (hG_cont.comp_continuous
        (continuous_id.prodMk continuous_const) fun _ ↦ ⟨Set.mem_univ _, hs_Icc⟩)
      (hM s hs_Icc) hL (hLip s hs_Icc) (sub_pos.mpr hs.2) (le_rfl : t - s ≤ t - s)
      (by linarith [hτ.1] : t - s ≤ τ - s) x
    have hτt_pos : 0 < τ - t := sub_pos.mpr hτ.1
    dsimp only [F, bound]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hτt_pos)]
    calc _ ≤ (τ - t)⁻¹ * (C_Δ * (t - s) ^ (-(((2 * m : ℕ) : ℝ) - 1) / (2 * m)) *
            ((τ - s) - (t - s))) := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hτt_pos).le
      _ = bound s := by
          rw [show (τ - s) - (t - s) = τ - t by ring, mul_comm _ (τ - t), ← mul_assoc,
            inv_mul_cancel₀ hτt_pos.ne', one_mul]
  have hF_lim : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), Tendsto (fun τ : ℝ ↦ F τ s) (𝓝[>] t)
      (𝓝 (-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m
        (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x))) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (tendsto_slope_polyharmonicFlow_sub hm hG_cont hM hs.1.le hs.2 ht.2.le x).mono_left
      (nhdsWithin_mono t (s := Set.Ioi t) fun _ (h : t < _) ↦ ne_of_gt h)
  refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp
      ((intervalIntegrable_rpow_sub_left (t := t) hα 0 t).const_mul C_Δ)) hF_lim).congr' ?_
  filter_upwards [hIoo_mem] with τ _
  rw [← intervalIntegral.integral_of_le ht.1.le]
  dsimp only [F]; rw [intervalIntegral.integral_const_mul]

private lemma tendsto_duhamel_bulk_left {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ} {T₀ M_G L_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hL : 0 ≤ L_G) (hLip : ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T₀) (x : E) :
    Tendsto
      (fun τ : ℝ ↦ (t - τ)⁻¹ * ∫ s in (0 : ℝ)..τ,
        (polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x -
          polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x))
      (𝓝[<] t)
      (𝓝 (-((-1 : ℝ) ^ m *
        InnerProductSpace.iteratedLaplacian m (polyharmonicDuhamel m hm G t) x))) := by
  have hIoo_half : Set.Ioo (t / 2) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (half_lt_self ht.1)
  set C_Δ : ℝ := ‖iteratedLaplacianCLM E m‖ *
    (L_G * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ (2 * m) (polyharmonicKernel E hm zero_lt_one) z‖)
  have hC_Δ : 0 ≤ C_Δ :=
    mul_nonneg (norm_nonneg _) (mul_nonneg hL (MeasureTheory.integral_nonneg fun _ ↦ by positivity))
  have hmid : Tendsto (fun τ : ℝ ↦ (t - τ)⁻¹ * ∫ s in (2 * τ - t)..τ,
      (polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x -
        polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x)) (𝓝[<] t) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    set C_mid : ℝ := C_Δ * (2 * m); have hC_mid : 0 ≤ C_mid := by positivity
    refine ⟨min (t / 2) (((ε / (C_mid + 1)) ^ (2 * m)) / 2), lt_min (half_pos ht.1) (by positivity),
      fun {τ} hτ_lt hdist ↦ ?_⟩
    have hτ_lt' : τ < t := hτ_lt
    have htτ_lt : t - τ < min (t / 2) (((ε / (C_mid + 1)) ^ (2 * m)) / 2) := by
      simpa [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hτ_lt')] using hdist
    have ha_pos : 0 < 2 * τ - t := by linarith [lt_of_lt_of_le htτ_lt (min_le_left _ _)]
    have ha_le_τ : 2 * τ - t ≤ τ := by linarith
    have hτ_Icc : τ ∈ Set.Icc 0 T₀ := ⟨by linarith, hτ_lt'.le.trans ht.2.le⟩
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hτ_lt'))]
    set B_mid : ℝ := C_mid * (2 * (t - τ)) ^ (1 / (2 * m : ℝ))
    have hmono1 : ‖∫ s in (2 * τ - t)..τ, (polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x -
        polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x)‖ ≤ (t - τ) * B_mid := by
      refine (intervalIntegral.norm_integral_le_integral_norm ha_le_τ).trans ?_
      rw [intervalIntegral.integral_of_le ha_le_τ]
      refine (MeasureTheory.integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le
          ha_le_τ).mp ((intervalIntegrable_mono_Icc ha_le_τ ht.1.le ha_pos.le hτ_lt'.le
            (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM ⟨ht.1.le, ht.2.le⟩ x)).sub
            (intervalIntegrable_mono_Icc ha_le_τ hτ_Icc.1 ha_pos.le le_rfl
              (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM hτ_Icc x))).norm)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le_τ).mp
          (intervalIntegrable_const (c := B_mid))) ?_).trans_eq (by
          rw [← intervalIntegral.integral_of_le ha_le_τ, intervalIntegral.integral_const,
            smul_eq_mul, show τ - (2 * τ - t) = t - τ by ring])
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs_Icc : s ∈ Set.Icc 0 T₀ := ⟨ha_pos.le.trans hs.1.le, hs.2.le.trans hτ_Icc.2⟩
      have hle := abs_polyharmonicFlow_sub_le_rpow hm (hG_cont.comp_continuous
          (continuous_id.prodMk continuous_const) fun _ ↦ ⟨Set.mem_univ _, hs_Icc⟩)
        (hM s hs_Icc) hL (hLip s hs_Icc) (sub_pos.mpr hs.2)
        (by linarith [hτ_lt'] : τ - s ≤ t - s) x
      have hpow : (t - s) ^ (1 / (2 * m : ℝ)) ≤ (2 * (t - τ)) ^ (1 / (2 * m : ℝ)) :=
        Real.rpow_le_rpow (by linarith [hs.2, hτ_lt']) (by linarith [hs.1]) (by positivity)
      rw [Real.norm_eq_abs]; exact hle.trans (mul_le_mul_of_nonneg_left hpow hC_mid)
    have h2δ_rpow : (2 * (t - τ)) ^ (1 / (2 * m : ℝ)) ≤ ε / (C_mid + 1) :=
      (Real.rpow_le_rpow (by linarith [hτ_lt'])
        (by linarith [lt_of_lt_of_le htτ_lt (min_le_right (t / 2) _)]) (by positivity)).trans_eq
        (rpow_two_mul_inv_two_mul hm (by positivity))
    rw [Real.norm_eq_abs] at hmono1
    calc _ ≤ (t - τ)⁻¹ * ((t - τ) * B_mid) :=
          mul_le_mul_of_nonneg_left hmono1 (inv_pos.mpr (sub_pos.mpr hτ_lt')).le
      _ = B_mid := by rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hτ_lt').ne', one_mul]
      _ ≤ C_mid * (ε / (C_mid + 1)) := mul_le_mul_of_nonneg_left h2δ_rpow hC_mid
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < C_mid + 1)]; nlinarith
  have hfar : Tendsto (fun τ : ℝ ↦ (t - τ)⁻¹ * ∫ s in (0 : ℝ)..(2 * τ - t),
      (polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x -
        polyharmonicFlow m hm (fun y ↦ G y s) (τ - s) x)) (𝓝[<] t)
      (𝓝 (-((-1 : ℝ) ^ m *
        InnerProductSpace.iteratedLaplacian m (polyharmonicDuhamel m hm G t) x))) := by
    rw [iteratedLaplacian_polyharmonicDuhamel_eq_integral hm hG_cont hM hL hLip ⟨ht.1, ht.2.le⟩ x,
      intervalIntegral.integral_of_le ht.1.le]
    let F : ℝ → ℝ → ℝ := fun τ s ↦ Set.indicator (Set.Iic (2 * τ - t))
      (fun u ↦ (t - τ)⁻¹ * (polyharmonicFlow m hm (fun y ↦ G y u) (t - u) x -
        polyharmonicFlow m hm (fun y ↦ G y u) (τ - u) x)) s
    set p_exp : ℝ := (((2 * m : ℕ) : ℝ) - 1) / (2 * m); set C_far : ℝ := 2 ^ p_exp * C_Δ
    let bound : ℝ → ℝ := fun s ↦ C_far * (t - s) ^ (-p_exp)
    have hα : -1 < -p_exp := by
      dsimp [p_exp]; rw [← neg_div]; exact neg_pred_div_two_mul_gt_neg_one hm le_rfl
    have hF_meas : ∀ᶠ τ in 𝓝[<] t, AEStronglyMeasurable (F τ) (volume.restrict (Set.Ioc 0 t)) := by
      filter_upwards [hIoo_half] with τ hτ
      have ha_pos : 0 < 2 * τ - t := by linarith [hτ.1]
      have hτ_Icc : τ ∈ Set.Icc 0 T₀ := ⟨by linarith [hτ.1, ht.1], hτ.2.le.trans ht.2.le⟩
      refine (aestronglyMeasurable_indicator_iff measurableSet_Iic).mpr ?_
      rw [Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, Set.Ioc_inter_Iic,
        min_eq_right (by linarith [hτ.2] : 2 * τ - t ≤ t)]
      exact ((((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_pos.le).mp
        (intervalIntegrable_mono_Icc ha_pos.le ht.1.le le_rfl (by linarith [hτ.2])
          (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM ⟨ht.1.le, ht.2.le⟩
            x))).aestronglyMeasurable).sub
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_pos.le).mp
          (intervalIntegrable_mono_Icc ha_pos.le hτ_Icc.1 le_rfl (by linarith [hτ.2])
            (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM
              hτ_Icc x))).aestronglyMeasurable)).const_mul (t - τ)⁻¹
    have hF_bound : ∀ᶠ τ in 𝓝[<] t, ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), ‖F τ s‖ ≤ bound s := by
      filter_upwards [hIoo_half] with τ hτ
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [F]
      by_cases hs_mem : s ∈ Set.Iic (2 * τ - t)
      · rw [Set.indicator_of_mem hs_mem]
        have hs_Icc : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
        have hc : 0 < (t - s) / 2 := half_pos (sub_pos.mpr hs.2)
        have hle := abs_polyharmonicFlow_sub_le_of_lower hm (hG_cont.comp_continuous
            (continuous_id.prodMk continuous_const) fun _ ↦ ⟨Set.mem_univ _, hs_Icc⟩)
          (hM s hs_Icc) hL (hLip s hs_Icc) hc (by have : s ≤ 2 * τ - t := hs_mem; linarith)
          (by linarith [hτ.2] : τ - s ≤ t - s) x
        have hpow_eq : ((t - s) / 2) ^ (-p_exp) = 2 ^ p_exp * (t - s) ^ (-p_exp) := by
          rw [Real.rpow_neg hc.le, Real.div_rpow (sub_nonneg.mpr hs.2.le) zero_le_two, inv_div,
            div_eq_mul_inv, ← Real.rpow_neg (sub_nonneg.mpr hs.2.le), mul_comm]
        have htτ_pos : 0 < t - τ := sub_pos.mpr hτ.2
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr htτ_pos)]
        rw [show -(((2 * m : ℕ) : ℝ) - 1) / (2 * m) = -p_exp by dsimp [p_exp]; ring,
          hpow_eq] at hle
        calc _ ≤ (t - τ)⁻¹ * ((C_Δ * (2 ^ p_exp * (t - s) ^ (-p_exp))) * ((t - s) - (τ - s))) :=
              mul_le_mul_of_nonneg_left hle (inv_pos.mpr htτ_pos).le
          _ = bound s := by
              rw [show (t - s) - (τ - s) = t - τ by ring, mul_comm _ (t - τ), ← mul_assoc,
                inv_mul_cancel₀ htτ_pos.ne', one_mul]; dsimp [bound, C_far]; ring
      · rw [Set.indicator_of_notMem hs_mem, norm_zero]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hC_Δ)
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
    have hF_lim : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), Tendsto (fun τ : ℝ ↦ F τ s) (𝓝[<] t)
        (𝓝 (-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m
          (polyharmonicFlow m hm (fun y ↦ G y s) (t - s)) x))) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      refine ((tendsto_slope_polyharmonicFlow_sub hm hG_cont hM hs.1.le hs.2 ht.2.le x).mono_left
        (nhdsWithin_mono t (s := Set.Iio t) fun _ (h : _ < t) ↦ ne_of_lt h)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by linarith [hs.2] : (s + t) / 2 < t)] with τ hτ
      dsimp only [F]
      rw [Set.indicator_of_mem (by change s ≤ 2 * τ - t; linarith [hτ.1] : s ∈ Set.Iic _),
        show τ - t = -(t - τ) by ring, inv_neg, neg_mul, ← mul_neg, neg_sub]
    refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp
        ((intervalIntegrable_rpow_sub_left (t := t) hα 0 t).const_mul C_far)) hF_lim).congr' ?_
    filter_upwards [hIoo_half] with τ hτ; dsimp only [F]
    rw [MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, Set.Ioc_inter_Iic,
      min_eq_right (by linarith [hτ.2] : 2 * τ - t ≤ t),
      ← intervalIntegral.integral_of_le (by linarith [hτ.1] : 0 ≤ 2 * τ - t),
      intervalIntegral.integral_const_mul]
  simpa only [add_zero] using (hfar.add hmid).congr' (by
    filter_upwards [hIoo_half] with τ hτ
    have hτ_Icc : τ ∈ Set.Icc 0 T₀ := ⟨by linarith [hτ.1, ht.1], hτ.2.le.trans ht.2.le⟩
    have hi_sub := (intervalIntegrable_mono_Icc hτ_Icc.1 ht.1.le le_rfl hτ.2.le
      (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM ⟨ht.1.le, ht.2.le⟩ x)).sub
      (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM hτ_Icc x)
    rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc (by linarith [hτ.1] : 0 ≤ 2 * τ - t) hτ_Icc.1 le_rfl
        (by linarith [hτ.2]) hi_sub)
      (intervalIntegrable_mono_Icc (by linarith [hτ.2]) hτ_Icc.1
        (by linarith [hτ.1] : 0 ≤ 2 * τ - t) le_rfl hi_sub)])

/-- Inhomogeneous parabolic differential equation for `polyharmonicDuhamel`: for `t ∈ (0, T₀)` and
`x ∈ E`, `∂_t D_G(t, x) = -(-1)^m Δ^m D_G(t, x) + G(x, t)`. -/
theorem hasDerivAt_polyharmonicDuhamel {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ} {T₀ : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hG_bdd : ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    (hG_lip : ∃ L_G : ℝ, 0 ≤ L_G ∧ ∀ s ∈ Set.Icc 0 T₀, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T₀) (x : E) :
    HasDerivAt (fun τ ↦ polyharmonicDuhamel m hm G τ x)
      (-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicDuhamel m hm G t) x) +
        G x t)
      t := by
  obtain ⟨M_G, _, hM⟩ := hG_bdd; obtain ⟨L_G, hL, hLip⟩ := hG_lip
  rw [hasDerivAt_iff_tendsto_slope_left_right]; refine ⟨?_, ?_⟩
  · refine ((tendsto_duhamel_bulk_left hm hG_cont hM hL hLip ht x).add
      (tendsto_duhamel_tail_left hm hG_cont hM hL hLip ht x)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht.1] with τ hτ
    have hi_t := intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM ⟨ht.1.le, ht.2.le⟩ x
    have hi_t0τ := intervalIntegrable_mono_Icc hτ.1.le ht.1.le le_rfl hτ.2.le hi_t
    rw [slope_def_field, polyharmonicDuhamel_def, polyharmonicDuhamel_def, ←
      intervalIntegral.integral_add_adjacent_intervals hi_t0τ
        (intervalIntegrable_mono_Icc hτ.2.le ht.1.le hτ.1.le le_rfl hi_t)]
    conv_lhs => rw [← mul_add, intervalIntegral.integral_sub hi_t0τ
      (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM
        ⟨hτ.1.le, hτ.2.le.trans ht.2.le⟩ x)]
    rw [show τ - t = -(t - τ) by ring, div_neg, div_eq_inv_mul]; ring
  · refine ((tendsto_duhamel_bulk_right hm hG_cont hM hL hLip ht x).add
      (tendsto_duhamel_tail_right hm hG_cont hM hL hLip ht x)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht.2] with τ hτ
    have hi_τ := intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM
      ⟨ht.1.le.trans hτ.1.le, hτ.2.le⟩ x
    have hi_τ0t := intervalIntegrable_mono_Icc ht.1.le (ht.1.le.trans hτ.1.le) le_rfl hτ.1.le hi_τ
    rw [slope_def_field, polyharmonicDuhamel_def, polyharmonicDuhamel_def, ←
      intervalIntegral.integral_add_adjacent_intervals hi_τ0t
        (intervalIntegrable_mono_Icc hτ.1.le (ht.1.le.trans hτ.1.le) ht.1.le le_rfl hi_τ)]
    conv_lhs => rw [← mul_add, intervalIntegral.integral_sub hi_τ0t
      (intervalIntegrable_polyharmonicFlow_scalar hm hG_cont hM ⟨ht.1.le, ht.2.le⟩ x)]
    rw [div_eq_inv_mul]; ring

end TimePDE

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` exercising the Duhamel operator, spatial
`C^{2m}` regularity, joint continuity, and inhomogeneous parabolic equation. -/
example :
    ∃ (G : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ),
      (∀ x, polyharmonicDuhamel 1 (le_refl 1) G 0 x = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (polyharmonicDuhamel 1 (le_refl 1) G t)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun τ ↦ polyharmonicDuhamel 1 (le_refl 1) G τ x)
        (-((-1 : ℝ) ^ 1 *
          InnerProductSpace.iteratedLaplacian 1 (polyharmonicDuhamel 1 (le_refl 1) G t) x) +
          G x t) t) := by
  let G : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦ Real.sin (x 0) * Real.cos s
  have hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((Real.continuous_sin.comp
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst)).mul
      (Real.continuous_cos.comp continuous_snd)).continuousOn
  have hG_bdd : ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y, |G y s| ≤ M_G :=
    ⟨1, zero_le_one, fun s _ y ↦ by
      simpa [G, abs_mul] using mul_le_mul (Real.abs_sin_le_one (y 0)) (Real.abs_cos_le_one s)
        (abs_nonneg _) zero_le_one⟩
  have hG_lip : ∃ L_G : ℝ, 0 ≤ L_G ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y, |G x s - G y s| ≤ L_G * ‖x - y‖ :=
    ⟨1, zero_le_one, fun s _ x y ↦ by
      have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| :=
        (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt)
          (fun u _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one u)
          (Set.mem_univ (y 0)) (Set.mem_univ (x 0))).trans_eq (by simp [Real.norm_eq_abs])
      rw [one_mul]; dsimp [G]; rw [← sub_mul, abs_mul]
      exact (mul_le_mul hsin (Real.abs_cos_le_one s) (abs_nonneg _) (abs_nonneg _)).trans
        (by rw [mul_one]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0)⟩
  exact ⟨G, fun x ↦ polyharmonicDuhamel_zero (le_refl 1) G x,
    fun t ht ↦ contDiff_polyharmonicDuhamel (le_refl 1) hG_cont hG_bdd hG_lip ht,
    fun t ht x ↦ hasDerivAt_polyharmonicDuhamel (le_refl 1) hG_cont hG_bdd hG_lip ht x⟩

end PaperLib.PolyharmonicParabolic
