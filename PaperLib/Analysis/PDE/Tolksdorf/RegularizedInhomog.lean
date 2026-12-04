/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
public import PaperLib.Analysis.NonlinearPotentialPDE.RadialEllipticWeight
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceRegularized
import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Variational.DirectMethod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Regularized Inhomogeneous `p`-Laplace Equations and `W^{2,2}_loc` Nirenberg Regularity

This module develops the smooth truncated superquadratic regularization
`smoothTruncatedSuperquadWeight` and general `W^{1,2}` / `W^{2,2}_loc` theory for inhomogeneous
quasilinear divergence-form elliptic equations `-div (w.flux (∇u)) = f`, proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Smooth truncated weight (`PaperLib.Analysis.PDE.smoothTruncatedSuperquadWeight`)**:
   for any `2 ≤ p`, `0 < ε`, and truncation threshold `0 < R`, a `RadialEllipticWeight` matching
   `(ε^2 + ‖ξ‖^2)^{(p-2)/2}` for `‖ξ‖^2 ≤ R` and smoothly truncated to a constant for
   `‖ξ‖^2 ≥ 2 * R`, with `θLo = 0`, `θHi = p - 2`, `cLo = ε^{p-2}`,
   `cHi = (ε^2 + 2 * R)^{(p-2)/2}`, and the `ε`-independent quadratic energy coercivity lower bound
   (`PaperLib.Analysis.PDE.smoothTruncatedSuperquadWeight_energy_ge`).
2. **Flux-difference monotonicity (`PaperLib.Analysis.PDE.flux_sub_sq_le_inner_flux_sub`)**:
   for any `RadialEllipticWeight` with `θLo = 0` and `θHi = p - 2` (`2 ≤ p`),
   `‖w.flux ξ - w.flux η‖^2 ≤ (p - 1) * w.cHi * ⟪w.flux ξ - w.flux η, ξ - η⟫`.
3. **Existence, uniqueness, and uniform `L²` gradient bound
   (`PaperLib.Analysis.PDE.existsUnique_inhomog_weakSol`,
   `PaperLib.Analysis.PDE.exists_regularized_inhomog_sol`)**:
   unique `W^{1,2}(Ω)` weak solution in `u₂ + W_0^{1,2}(Ω)` for any `RadialEllipticWeight` on any
   `2`-Poincaré domain `Ω`, together with an `ε`-independent gradient bound uniformly over
   `ε ∈ (0, ε₀]` on any finite-measure `2`-Poincaré domain.
4. **Interior `W^{2,2}` Nirenberg regularity (`PaperLib.Analysis.PDE.inhomog_nirenberg_w22`)**:
   for any `RadialEllipticWeight` and any compactly contained open subdomain `V ⊂⊂ Ω`, existence
   of `W^{1,2}(V)` representatives for each partial derivative `(∇u)_j` and weak Hessian symmetry.

## Main definitions

* `PaperLib.Analysis.PDE.truncQuad`
* `PaperLib.Analysis.PDE.smoothTruncatedSuperquadWeight`

## Main results

* `PaperLib.Analysis.PDE.truncQuad_eq_of_le`
* `PaperLib.Analysis.PDE.truncQuad_le_two_mul`
* `PaperLib.Analysis.PDE.smoothTruncatedSuperquadWeight_μ_eq_of_le`
* `PaperLib.Analysis.PDE.smoothTruncatedSuperquadWeight_energy_ge`
* `PaperLib.Analysis.PDE.flux_sub_sq_le_inner_flux_sub`
* `PaperLib.Analysis.PDE.existsUnique_inhomog_weakSol`
* `PaperLib.Analysis.PDE.exists_regularized_inhomog_sol`
* `PaperLib.Analysis.PDE.inhomog_nirenberg_w22`

## References

* P. Tolksdorf, *Regularity for a more general class of quasilinear elliptic equations*,
  J. Differential Equations 51 (1984), no. 1, 126--150.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

namespace PaperLib.Analysis.PDE

private lemma quad_young_le {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    a * b ≤ (c / 2) * b ^ 2 + a ^ 2 / (2 * c) := by
  have hsq : 0 ≤ (c * b - a) ^ 2 := sq_nonneg _
  have hclear : 2 * c * ((c / 2) * b ^ 2 + a ^ 2 / (2 * c)) = (c * b) ^ 2 + a ^ 2 := by
    field_simp [hc.ne']
  exact le_of_mul_le_mul_left (by rw [hclear]; linarith only [hsq]) (by positivity)

/-! ### 1. Smooth Truncated Superquadratic Radial Elliptic Weight -/

private def truncQuadIntegrand (R t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - R) / R)

/-- Smooth truncated quadratic profile `φ_R(s) = ∫_0^s (1 - σ((t - R) / R)) dt` for a truncation
threshold `R > 0`, equal to `s` for `s ≤ R` and constant `≤ 2 * R` for `s ≥ 2 * R`. -/
def truncQuad (R s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, (1 - Real.smoothTransition ((t - R) / R))

private lemma contDiff_truncQuadIntegrand (R : ℝ) : ContDiff ℝ ∞ (truncQuadIntegrand R) :=
  contDiff_const.sub ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_id.sub contDiff_const).div_const R))

private lemma truncQuadIntegrand_nonneg (R t : ℝ) : 0 ≤ truncQuadIntegrand R t :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

private lemma truncQuadIntegrand_le_one (R t : ℝ) : truncQuadIntegrand R t ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

private lemma truncQuadIntegrand_eq_one_of_le {R t : ℝ} (hR : 0 < R) (ht : t ≤ R) :
    truncQuadIntegrand R t = 1 := by
  have hle : (t - R) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hR.le
  simp [truncQuadIntegrand, Real.smoothTransition.zero_of_nonpos hle]

private lemma truncQuadIntegrand_eq_zero_of_two_mul_le {R t : ℝ} (hR : 0 < R) (ht : 2 * R ≤ t) :
    truncQuadIntegrand R t = 0 := by
  have hge : 1 ≤ (t - R) / R := (one_le_div hR).mpr (by linarith)
  simp [truncQuadIntegrand, Real.smoothTransition.one_of_one_le hge]

private lemma antitone_truncQuadIntegrand {R : ℝ} (hR : 0 < R) : Antitone (truncQuadIntegrand R) :=
  fun _ _ hab ↦ sub_le_sub_left
    (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hab R) hR.le)) 1

private lemma hasDerivAt_truncQuad (R s : ℝ) :
    HasDerivAt (truncQuad R) (truncQuadIntegrand R s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((contDiff_truncQuadIntegrand R).continuous.intervalIntegrable 0 s)
    ((contDiff_truncQuadIntegrand R).continuous.stronglyMeasurableAtFilter _ _)
    (contDiff_truncQuadIntegrand R).continuous.continuousAt

private lemma contDiff_truncQuad (R : ℝ) : ContDiff ℝ ∞ (truncQuad R) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun s ↦ (hasDerivAt_truncQuad R s).differentiableAt, ?_⟩
  simpa only [show deriv (truncQuad R) = truncQuadIntegrand R from
    funext fun s ↦ (hasDerivAt_truncQuad R s).deriv] using contDiff_truncQuadIntegrand R

/-- On `s ≤ R`, `truncQuad R s` agrees identically with `s`. -/
theorem truncQuad_eq_of_le {R s : ℝ} (hR : 0 < R) (hs : s ≤ R) : truncQuad R s = s := by
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) s, truncQuadIntegrand R t = 1 := fun t ht ↦
    truncQuadIntegrand_eq_one_of_le hR (ht.2.trans (max_le hR.le hs))
  rw [truncQuad]; change ∫ t in (0 : ℝ)..s, truncQuadIntegrand R t = s
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one]

/-- `truncQuad R s` is nonnegative for all `s ≥ 0`. -/
theorem truncQuad_nonneg {R s : ℝ} (hs : 0 ≤ s) : 0 ≤ truncQuad R s :=
  intervalIntegral.integral_nonneg hs fun t _ ↦ truncQuadIntegrand_nonneg R t

/-- For `R > 0` and `s ≥ 0`, `truncQuad R s` is uniformly bounded above by `2 * R`. -/
theorem truncQuad_le_two_mul {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) : truncQuad R s ≤ 2 * R := by
  rw [truncQuad]; change ∫ t in (0 : ℝ)..s, truncQuadIntegrand R t ≤ 2 * R
  have hle : ∀ a b : ℝ, a ≤ b → ∫ t in a..b, truncQuadIntegrand R t ≤ b - a := fun a b hab ↦
    (intervalIntegral.integral_mono_on hab
      ((contDiff_truncQuadIntegrand R).continuous.intervalIntegrable a b)
      intervalIntegrable_const fun t _ ↦ truncQuadIntegrand_le_one R t).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one])
  by_cases hs2R : s ≤ 2 * R
  · linarith [hle 0 s hs]
  · have h2Rs : 2 * R ≤ s := le_of_not_ge hs2R
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((contDiff_truncQuadIntegrand R).continuous.intervalIntegrable 0 (2 * R))
      ((contDiff_truncQuadIntegrand R).continuous.intervalIntegrable (2 * R) s)
    have h2 : ∫ t in (2 * R)..s, truncQuadIntegrand R t = 0 := by
      have hcongr : ∀ t ∈ uIcc (2 * R) s, truncQuadIntegrand R t = 0 := fun t ht ↦
        truncQuadIntegrand_eq_zero_of_two_mul_le hR ((le_min le_rfl h2Rs).trans ht.1)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    linarith [hle 0 (2 * R) (by linarith)]

private lemma mul_truncQuadIntegrand_le_truncQuad {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) :
    s * truncQuadIntegrand R s ≤ truncQuad R s := by
  rw [truncQuad]
  calc s * truncQuadIntegrand R s
      = ∫ _ in (0 : ℝ)..s, truncQuadIntegrand R s := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ ∫ t in (0 : ℝ)..s, truncQuadIntegrand R t :=
        intervalIntegral.integral_mono_on hs intervalIntegrable_const
          ((contDiff_truncQuadIntegrand R).continuous.intervalIntegrable 0 s)
          fun t ht ↦ antitone_truncQuadIntegrand hR ht.2

/-- Smooth truncated superquadratic radial elliptic weight matching `(ε^2 + ‖ξ‖^2)^{(p-2)/2}`
for `‖ξ‖^2 ≤ R` and smoothly truncated to a constant for `‖ξ‖^2 ≥ 2 * R`, with uniform ellipticity
constants `cLo = ε^{p-2}`, `cHi = (ε^2 + 2 * R)^{(p-2)/2}`, `θLo = 0`, and `θHi = p - 2`. -/
@[expose]
def smoothTruncatedSuperquadWeight {p ε R : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hR : 0 < R) :
    RadialEllipticWeight where
  μ := fun s ↦ (ε ^ 2 + truncQuad R s) ^ ((p - 2) / 2)
  dom := ε ^ 2
  hdom := sq_pos_of_pos hε
  cLo := ε ^ (p - 2)
  cHi := (ε ^ 2 + 2 * R) ^ ((p - 2) / 2)
  θLo := 0
  θHi := p - 2
  hc_lo := Real.rpow_pos_of_pos hε _
  hθ_lo_lt := zero_lt_one
  hθ_lo_nonneg := le_rfl
  hθ_hi_nonneg := sub_nonneg.mpr hp
  hμ_smooth := fun s hs ↦ by
    have hs' : -(ε ^ 2) < s := hs
    have hpos : 0 < ε ^ 2 + truncQuad R s := by
      rcases le_or_gt s 0 with hs0 | hs0
      · rw [truncQuad_eq_of_le hR (hs0.trans hR.le)]; linarith
      · linarith [sq_pos_of_pos hε, truncQuad_nonneg (R := R) hs0.le]
    exact ((Real.contDiffAt_rpow_const_of_ne (p := (p - 2) / 2) hpos.ne').comp s
      (contDiffAt_const.add (contDiff_truncQuad R).contDiffAt)).contDiffWithinAt
  hμ_bounds := fun s hs ↦ by
    have hpow_lo : (ε ^ 2) ^ ((p - 2) / 2) = ε ^ (p - 2) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; norm_num; ring
    constructor
    · rw [← hpow_lo]
      exact Real.rpow_le_rpow (sq_nonneg ε) (by linarith [truncQuad_nonneg (R := R) hs])
        (by linarith)
    · exact Real.rpow_le_rpow (by linarith [sq_pos_of_pos hε, truncQuad_nonneg (R := R) hs])
        (by linarith [truncQuad_le_two_mul hR hs]) (by linarith)
  hμ_deriv := fun s hs ↦ by
    have hpos : 0 < ε ^ 2 + truncQuad R s := by
      linarith [sq_pos_of_pos hε, truncQuad_nonneg (R := R) hs]
    have hd : HasDerivAt (fun t : ℝ ↦ (ε ^ 2 + truncQuad R t) ^ ((p - 2) / 2))
        (truncQuadIntegrand R s * ((p - 2) / 2) *
          (ε ^ 2 + truncQuad R s) ^ ((p - 2) / 2 - 1)) s :=
      ((hasDerivAt_truncQuad R s).const_add (ε ^ 2)).rpow_const (p := (p - 2) / 2)
        (Or.inl hpos.ne')
    rw [hd.deriv]
    have hpow : (ε ^ 2 + truncQuad R s) ^ ((p - 2) / 2) =
        (ε ^ 2 + truncQuad R s) ^ ((p - 2) / 2 - 1) * (ε ^ 2 + truncQuad R s) := by
      rw [← Real.rpow_add_one hpos.ne']; ring_nf
    have hrew : 2 * s * (truncQuadIntegrand R s * ((p - 2) / 2) *
          (ε ^ 2 + truncQuad R s) ^ ((p - 2) / 2 - 1)) =
        (p - 2) * ((s * truncQuadIntegrand R s) / (ε ^ 2 + truncQuad R s)) *
          (ε ^ 2 + truncQuad R s) ^ ((p - 2) / 2) := by rw [hpow]; field_simp [hpos.ne']
    rw [hrew]
    have hfrac_nn : 0 ≤ (s * truncQuadIntegrand R s) / (ε ^ 2 + truncQuad R s) :=
      div_nonneg (mul_nonneg hs (truncQuadIntegrand_nonneg R s)) hpos.le
    have hfrac_le : (s * truncQuadIntegrand R s) / (ε ^ 2 + truncQuad R s) ≤ 1 :=
      (div_le_one hpos).mpr
        ((mul_truncQuadIntegrand_le_truncQuad hR hs).trans (by linarith [sq_nonneg ε]))
    have hμ_nn : 0 ≤ (ε ^ 2 + truncQuad R s) ^ ((p - 2) / 2) := Real.rpow_nonneg hpos.le _
    constructor
    · rw [neg_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) hfrac_nn) hμ_nn
    · exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (sub_nonneg.mpr hp) hfrac_le) hμ_nn

@[simp] theorem smoothTruncatedSuperquadWeight_μ {p ε R : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hR : 0 < R) (s : ℝ) :
    (smoothTruncatedSuperquadWeight hp hε hR).μ s = (ε ^ 2 + truncQuad R s) ^ ((p - 2) / 2) := rfl

@[simp] theorem smoothTruncatedSuperquadWeight_dom {p ε R : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hR : 0 < R) : (smoothTruncatedSuperquadWeight hp hε hR).dom = ε ^ 2 := rfl

@[simp] theorem smoothTruncatedSuperquadWeight_cLo {p ε R : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hR : 0 < R) : (smoothTruncatedSuperquadWeight hp hε hR).cLo = ε ^ (p - 2) := rfl

@[simp] theorem smoothTruncatedSuperquadWeight_cHi {p ε R : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hR : 0 < R) :
    (smoothTruncatedSuperquadWeight hp hε hR).cHi = (ε ^ 2 + 2 * R) ^ ((p - 2) / 2) := rfl

@[simp] theorem smoothTruncatedSuperquadWeight_θLo {p ε R : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hR : 0 < R) : (smoothTruncatedSuperquadWeight hp hε hR).θLo = 0 := rfl

@[simp] theorem smoothTruncatedSuperquadWeight_θHi {p ε R : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hR : 0 < R) : (smoothTruncatedSuperquadWeight hp hε hR).θHi = p - 2 := rfl

/-- On `s ≤ R`, `smoothTruncatedSuperquadWeight` agrees with `(ε^2 + s)^{(p-2)/2}`. -/
theorem smoothTruncatedSuperquadWeight_μ_eq_of_le {p ε R : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hR : 0 < R) {s : ℝ} (hs : s ≤ R) :
    (smoothTruncatedSuperquadWeight hp hε hR).μ s = (ε ^ 2 + s) ^ ((p - 2) / 2) := by
  rw [smoothTruncatedSuperquadWeight_μ, truncQuad_eq_of_le hR hs]

/-- Uniform (`ε`-independent) quadratic coercivity lower bound for
`smoothTruncatedSuperquadWeight`: for any `0 ≤ a ≤ R`,
`(1/2) * a^{(p-2)/2} * (‖ξ‖^2 - a) ≤ w.energy ξ`. -/
theorem smoothTruncatedSuperquadWeight_energy_ge {E : Type*} [NormedAddCommGroup E]
    {p ε R a : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hR : 0 < R) (ha0 : 0 ≤ a) (haR : a ≤ R) (ξ : E) :
    (1 / 2 : ℝ) * a ^ ((p - 2) / 2) * (‖ξ‖ ^ 2 - a) ≤
      (smoothTruncatedSuperquadWeight hp hε hR).energy ξ := by
  set w := smoothTruncatedSuperquadWeight hp hε hR
  rcases le_or_gt (‖ξ‖ ^ 2) a with hlea | hgta
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hlea))
      (w.energy_nonneg ξ)
  · rw [w.energy_def]
    have hint1 : IntervalIntegrable w.μ volume 0 a :=
      (w.continuousOn_μ_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ha0
    have hint2 : IntervalIntegrable w.μ volume a (‖ξ‖ ^ 2) :=
      (w.continuousOn_μ_Ici.mono fun t (ht : t ∈ Icc a (‖ξ‖ ^ 2)) ↦
        ha0.trans ht.1).intervalIntegrable_of_Icc hgta.le
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hnonneg1 : 0 ≤ ∫ s in (0 : ℝ)..a, w.μ s :=
      intervalIntegral.integral_nonneg ha0 fun s hs ↦ w.μ_nonneg hs.1
    have hge_a : ∀ s ∈ Icc a (‖ξ‖ ^ 2), a ^ ((p - 2) / 2) ≤ w.μ s := fun s hs ↦ by
      have hμa : a ^ ((p - 2) / 2) ≤ w.μ a := by
        rw [smoothTruncatedSuperquadWeight_μ_eq_of_le hp hε hR haR]
        exact Real.rpow_le_rpow ha0 (by linarith [sq_pos_of_pos hε]) (by linarith)
      exact hμa.trans (w.monotoneOn_μ_of_θ_lo_eq_zero (smoothTruncatedSuperquadWeight_θLo hp hε hR)
        ha0 (ha0.trans hs.1) hs.1)
    have hconst : a ^ ((p - 2) / 2) * (‖ξ‖ ^ 2 - a) ≤ ∫ s in a..‖ξ‖ ^ 2, w.μ s :=
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] :
        a ^ ((p - 2) / 2) * (‖ξ‖ ^ 2 - a) = ∫ _ in a..‖ξ‖ ^ 2, a ^ ((p - 2) / 2)).trans_le
        (intervalIntegral.integral_mono_on hgta.le intervalIntegrable_const hint2 hge_a)
    linarith

/-! ### 2. Flux-Difference Monotonicity Inequality -/

private lemma norm_fluxDeriv_sq_le_inner_fluxDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 ≤ p) (w : RadialEllipticWeight)
    (hθlo : w.θLo = 0) (hθhi : w.θHi = p - 2) (ζ v : E) :
    ‖w.fluxDeriv ζ v‖ ^ 2 ≤ (p - 1) * w.cHi * ⟪w.fluxDeriv ζ v, v⟫_ℝ := by
  set a : ℝ := w.μ (‖ζ‖ ^ 2); set b : ℝ := 2 * deriv w.μ (‖ζ‖ ^ 2)
  have ha_pos : 0 < a := w.μ_pos (sq_nonneg _)
  have ha_hi : a ≤ w.cHi := (w.hμ_bounds (‖ζ‖ ^ 2) (sq_nonneg _)).2
  have hd := w.hμ_deriv (‖ζ‖ ^ 2) (sq_nonneg _)
  rw [hθlo, neg_zero, zero_mul, hθhi] at hd
  have hba : 2 * ‖ζ‖ ^ 2 * deriv w.μ (‖ζ‖ ^ 2) = b * ‖ζ‖ ^ 2 := by dsimp only [b]; ring
  have hb0 : 0 ≤ b * ‖ζ‖ ^ 2 := by linarith only [hd.1, hba]
  have hbhi : b * ‖ζ‖ ^ 2 ≤ (p - 2) * a := by linarith only [hd.2, hba]
  have hinner_nn : 0 ≤ ⟪w.fluxDeriv ζ v, v⟫_ℝ := by
    rw [real_inner_comm]; have hlo := (w.inner_fluxDeriv_bounds ζ v).1
    rw [hθlo, sub_zero, one_mul] at hlo; exact le_trans (mul_nonneg ha_pos.le (sq_nonneg _)) hlo
  have hmain : ‖w.fluxDeriv ζ v‖ ^ 2 ≤ (p - 1) * a * ⟪w.fluxDeriv ζ v, v⟫_ℝ := by
    by_cases hζ : ζ = 0
    · have ha0 : w.μ (‖(0 : E)‖ ^ 2) = a := by rw [← hζ]
      rw [hζ, RadialEllipticWeight.fluxDeriv_apply, inner_zero_left, mul_zero, zero_smul,
        add_zero, norm_smul, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        mul_pow, ha0, Real.norm_of_nonneg ha_pos.le]
      nlinarith [show a ^ 2 ≤ (p - 1) * a * a by nlinarith [sq_nonneg a], sq_nonneg ‖v‖]
    · have hN_pos : 0 < ‖ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hζ)
      have hexp_norm : ‖w.fluxDeriv ζ v‖ ^ 2 =
          a ^ 2 * ‖v‖ ^ 2 + 2 * a * b * ⟪ζ, v⟫_ℝ ^ 2 + b ^ 2 * ⟪ζ, v⟫_ℝ ^ 2 * ‖ζ‖ ^ 2 := by
        rw [w.fluxDeriv_apply, norm_add_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg ha_pos.le,
          Real.norm_eq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real, mul_pow,
          mul_pow, sq_abs, real_inner_comm v ζ]; dsimp only [b]; ring
      have hexp_inner : ⟪w.fluxDeriv ζ v, v⟫_ℝ = a * ‖v‖ ^ 2 + b * ⟪ζ, v⟫_ℝ ^ 2 := by
        rw [w.fluxDeriv_apply, inner_add_left, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring
      have hcs : ⟪ζ, v⟫_ℝ ^ 2 ≤ ‖ζ‖ ^ 2 * ‖v‖ ^ 2 := by
        simpa only [sq_abs, mul_pow] using sq_le_sq'
          (by linarith [abs_nonneg ⟪ζ, v⟫_ℝ, mul_nonneg (norm_nonneg ζ) (norm_nonneg v)])
          (abs_real_inner_le_norm ζ v)
      have hid : ‖ζ‖ ^ 2 * ((p - 1) * a * ⟪w.fluxDeriv ζ v, v⟫_ℝ - ‖w.fluxDeriv ζ v‖ ^ 2) =
          (p - 2) * a ^ 2 * (‖ζ‖ ^ 2 * ‖v‖ ^ 2 - ⟪ζ, v⟫_ℝ ^ 2) +
          (a + b * ‖ζ‖ ^ 2) * ((p - 2) * a - b * ‖ζ‖ ^ 2) * ⟪ζ, v⟫_ℝ ^ 2 := by
        rw [hexp_norm, hexp_inner]; ring
      have hrhs_nn : 0 ≤ (p - 2) * a ^ 2 * (‖ζ‖ ^ 2 * ‖v‖ ^ 2 - ⟪ζ, v⟫_ℝ ^ 2) +
          (a + b * ‖ζ‖ ^ 2) * ((p - 2) * a - b * ‖ζ‖ ^ 2) * ⟪ζ, v⟫_ℝ ^ 2 :=
        add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg a)) (sub_nonneg.mpr hcs))
          (mul_nonneg (mul_nonneg (by linarith only [ha_pos, hb0]) (by linarith only [hbhi]))
            (sq_nonneg _))
      rw [← hid] at hrhs_nn; linarith [nonneg_of_mul_nonneg_right hrhs_nn hN_pos]
  calc ‖w.fluxDeriv ζ v‖ ^ 2 ≤ (p - 1) * a * ⟪w.fluxDeriv ζ v, v⟫_ℝ := hmain
    _ ≤ (p - 1) * w.cHi * ⟪w.fluxDeriv ζ v, v⟫_ℝ := by gcongr; linarith

private lemma sq_integral_le_integral_sq {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
  set m : ℝ := ∫ t in (0 : ℝ)..1, f t
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..1, (f t - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hint_f2 : IntervalIntegrable (fun t ↦ f t ^ 2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable 0 1
  have hint_2mf : IntervalIntegrable (fun t ↦ 2 * m * f t) volume 0 1 :=
    (hf.intervalIntegrable 0 1).const_mul (2 * m)
  rw [show (fun t ↦ (f t - m) ^ 2) = fun t ↦ f t ^ 2 - 2 * m * f t + m ^ 2 from
      funext fun t ↦ by ring,
    intervalIntegral.integral_add (hint_f2.sub hint_2mf) intervalIntegrable_const,
    intervalIntegral.integral_sub hint_f2 hint_2mf, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h1
  dsimp only [m] at h1 ⊢; linarith

/-- Flux-difference monotonicity inequality for any superquadratic radial elliptic weight with
`θLo = 0` and `θHi = p - 2` (`2 ≤ p`):
`‖w.flux ξ - w.flux η‖^2 ≤ (p - 1) * w.cHi * ⟪w.flux ξ - w.flux η, ξ - η⟫`. -/
theorem flux_sub_sq_le_inner_flux_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 2 ≤ p) (w : RadialEllipticWeight) (hθlo : w.θLo = 0)
    (hθhi : w.θHi = p - 2) (ξ η : E) :
    ‖w.flux ξ - w.flux η‖ ^ 2 ≤ (p - 1) * w.cHi * ⟪w.flux ξ - w.flux η, ξ - η⟫_ℝ := by
  set u : E := w.flux ξ - w.flux η
  by_cases hu : u = 0
  · simp [hu]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set v : E := ξ - η
  let γ : ℝ → E := fun t ↦ η + t • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add η
  have hfd_cont : Continuous fun t : ℝ ↦ w.fluxDeriv (γ t) v := by
    have hdμ := w.continuousOn_deriv_μ_Ici.comp_continuous (hγ_cont.norm.pow 2) fun _ ↦ sq_nonneg _
    have hμc := w.contDiff_μ_norm_sq.continuous.comp hγ_cont
    rw [show (fun t : ℝ ↦ w.fluxDeriv (γ t) v) = fun t ↦
        w.μ (‖γ t‖ ^ 2) • v + (2 * deriv w.μ (‖γ t‖ ^ 2) * ⟪γ t, v⟫_ℝ) • γ t from
      funext fun t ↦ w.fluxDeriv_apply (γ t) v]
    exact (hμc.smul continuous_const).add
      (((continuous_const.mul hdμ).mul (hγ_cont.inner continuous_const)).smul hγ_cont)
  have hγ1 : γ 1 = ξ := by simp [γ, v]
  have hγ0 : γ 0 = η := by simp [γ]
  have hftc_u : ‖u‖ ^ 2 = ∫ t in (0 : ℝ)..1, ⟪u, w.fluxDeriv (γ t) v⟫_ℝ := by
    have hg : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ ⟪u, w.flux (γ s)⟫_ℝ) ⟪u, w.fluxDeriv (γ t) v⟫_ℝ t := fun t _ ↦ by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t
          ((w.hasFDerivAt_flux (γ t)).comp_hasDerivAt t (hγ_deriv t))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg
      ((continuous_const.inner hfd_cont).intervalIntegrable 0 1)
    rw [hγ1, hγ0, ← inner_sub_right, real_inner_self_eq_norm_sq] at hftc; exact hftc.symm
  have hftc_v : ⟪u, v⟫_ℝ = ∫ t in (0 : ℝ)..1, ⟪w.fluxDeriv (γ t) v, v⟫_ℝ := by
    have hg : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ ⟪w.flux (γ s), v⟫_ℝ) ⟪w.fluxDeriv (γ t) v, v⟫_ℝ t := fun t _ ↦ by
      simpa only [Function.comp_def, inner_zero_right, zero_add] using
        ((w.hasFDerivAt_flux (γ t)).comp_hasDerivAt t (hγ_deriv t)).inner ℝ
          (hasDerivAt_const t v)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg
      ((hfd_cont.inner continuous_const).intervalIntegrable 0 1)
    rw [hγ1, hγ0, ← inner_sub_left] at hftc; exact hftc.symm
  have hu_le_int : ‖u‖ ^ 2 ≤ ‖u‖ * ∫ t in (0 : ℝ)..1, ‖w.fluxDeriv (γ t) v‖ := by
    calc ‖u‖ ^ 2 = ∫ t in (0 : ℝ)..1, ⟪u, w.fluxDeriv (γ t) v⟫_ℝ := hftc_u
      _ ≤ ∫ t in (0 : ℝ)..1, ‖u‖ * ‖w.fluxDeriv (γ t) v‖ := intervalIntegral.integral_mono_on
          zero_le_one ((continuous_const.inner hfd_cont).intervalIntegrable 0 1)
          ((continuous_const.mul hfd_cont.norm).intervalIntegrable 0 1)
          fun t _ ↦ real_inner_le_norm _ _
      _ = ‖u‖ * ∫ t in (0 : ℝ)..1, ‖w.fluxDeriv (γ t) v‖ := intervalIntegral.integral_const_mul _ _
  have hu_sq_le : ‖u‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖w.fluxDeriv (γ t) v‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg u) (by nlinarith [hu_pos]) 2).trans
      (sq_integral_le_integral_sq hfd_cont.norm)
  have hint_mono : ∫ t in (0 : ℝ)..1, ‖w.fluxDeriv (γ t) v‖ ^ 2 ≤
      (p - 1) * w.cHi * ∫ t in (0 : ℝ)..1, ⟪w.fluxDeriv (γ t) v, v⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((hfd_cont.norm.pow 2).intervalIntegrable 0 1)
      ((continuous_const.mul (hfd_cont.inner continuous_const)).intervalIntegrable 0 1)
      fun t _ ↦ norm_fluxDeriv_sq_le_inner_fluxDeriv hp w hθlo hθhi (γ t) v
  rw [← hftc_v] at hint_mono; exact hu_sq_le.trans hint_mono

/-! ### 3. Existence and Uniform `L²` Gradient Bound for Regularized Solutions -/

private lemma regularized_inhomog_inner_le {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {Ω : Opens E} {f : E → ℝ}
    (hf : MemLp f 2 (m.restrict (Ω : Set E))) (v : W1p m Ω 2) :
    |∫ x in (Ω : Set E), f x * W1p.value v x ∂m| ≤ ‖hf.toLp f‖ * ‖W1p.value v‖ := by
  have heq : ∫ x in (Ω : Set E), f x * W1p.value v x ∂m = ⟪hf.toLp f, W1p.value v⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
    change f x * W1p.value v x = W1p.value v x * hf.toLp f x; rw [hx, mul_comm]
  rw [heq]; exact abs_real_inner_le_norm _ _

private lemma regularized_inhomog_strictConvexOn {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} (w : RadialEllipticWeight)
    {C_P : ℝ} (hP : SupportsPPoincare m Ω 2 C_P) (u₂ : W1p m Ω 2) {f : E → ℝ}
    (hf : MemLp f 2 (m.restrict (Ω : Set E))) :
    StrictConvexOn ℝ {v : W1p m Ω 2 | v - u₂ ∈ w1p0Submodule m Ω 2}
      (fun v ↦ w.dirichletEnergy v -
        ∫ x in (Ω : Set E), f x * W1p.value (v - u₂) x ∂m) := by
  refine ⟨convex_affineDirichletSet u₂, fun v₁ hv₁ v₂ hv₂ hne a b ha hb hab ↦ ?_⟩
  set m₀ : W1p m Ω 2 := a • v₁ + b • v₂
  have hm_eq : ∀ᵐ x ∂m.restrict (Ω : Set E),
      W1p.gradient m₀ x = a • W1p.gradient v₁ x + b • W1p.gradient v₂ x := by
    rw [show W1p.gradient m₀ = a • W1p.gradient v₁ + b • W1p.gradient v₂ by
      simp only [m₀, ← W1p.gradientL_apply, map_add, map_smul]]
    filter_upwards [Lp.coeFn_add (a • W1p.gradient v₁) (b • W1p.gradient v₂),
      Lp.coeFn_smul a (W1p.gradient v₁), Lp.coeFn_smul b (W1p.gradient v₂)] with x h0 h1 h2
    rw [h0, Pi.add_apply, h1, h2]; rfl
  have hv12_sub : ∀ᵐ x ∂m.restrict (Ω : Set E),
      W1p.gradient (v₁ - v₂) x = W1p.gradient v₁ x - W1p.gradient v₂ x := by
    rw [W1p.gradient_sub]; exact Lp.coeFn_sub (W1p.gradient v₁) (W1p.gradient v₂)
  have hv12_mem : v₁ - v₂ ∈ w1p0Submodule m Ω 2 :=
    (show v₁ - v₂ = (v₁ - u₂) - (v₂ - u₂) by abel) ▸ Submodule.sub_mem _ hv₁ hv₂
  have hgrad12_pos : 0 < ∫ x in (Ω : Set E), ‖W1p.gradient (v₁ - v₂) x‖ ^ 2 ∂m := by
    rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
      hne (sub_eq_zero.mp (hP.eq_zero_of_gradient_eq_zero hv12_mem h0)))
  set c₀ : ℝ := (1 / 2 : ℝ) * (1 - w.θLo) * w.cLo
  have hc₀ : 0 < c₀ := by positivity [w.one_sub_θ_lo_pos, w.hc_lo]
  have hpt : ∀ᵐ x ∂m.restrict (Ω : Set E),
      w.energy (W1p.gradient m₀ x) + c₀ * (a * b) * ‖W1p.gradient (v₁ - v₂) x‖ ^ 2 ≤
      a * w.energy (W1p.gradient v₁ x) + b * w.energy (W1p.gradient v₂ x) := by
    filter_upwards [hm_eq, hv12_sub] with x hx hm12
    have h1 := w.energy_sub_ge (W1p.gradient v₁ x) (W1p.gradient m₀ x)
    have h2 := w.energy_sub_ge (W1p.gradient v₂ x) (W1p.gradient m₀ x)
    have hlin : a * ⟪w.flux (W1p.gradient m₀ x), W1p.gradient v₁ x - W1p.gradient m₀ x⟫_ℝ +
        b * ⟪w.flux (W1p.gradient m₀ x), W1p.gradient v₂ x - W1p.gradient m₀ x⟫_ℝ = 0 := by
      have hz : a • (W1p.gradient v₁ x - W1p.gradient m₀ x) +
          b • (W1p.gradient v₂ x - W1p.gradient m₀ x) = 0 := by
        rw [hx, show a • (W1p.gradient v₁ x - (a • W1p.gradient v₁ x + b • W1p.gradient v₂ x)) +
            b • (W1p.gradient v₂ x - (a • W1p.gradient v₁ x + b • W1p.gradient v₂ x)) =
            (a * (1 - (a + b))) • W1p.gradient v₁ x + (b * (1 - (a + b))) • W1p.gradient v₂ x by
            module, hab, sub_self, mul_zero, mul_zero, zero_smul, zero_smul, add_zero]
      rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hz, inner_zero_right]
    have hquad : a * ‖W1p.gradient v₁ x - W1p.gradient m₀ x‖ ^ 2 +
        b * ‖W1p.gradient v₂ x - W1p.gradient m₀ x‖ ^ 2 =
        a * b * ‖W1p.gradient (v₁ - v₂) x‖ ^ 2 := by
      have hd1 : W1p.gradient v₁ x - W1p.gradient m₀ x = b • W1p.gradient (v₁ - v₂) x := by
        rw [hx, hm12]
        calc W1p.gradient v₁ x - (a • W1p.gradient v₁ x + b • W1p.gradient v₂ x)
            = ((1 - a) • W1p.gradient v₁ x - b • W1p.gradient v₂ x) := by module
          _ = b • (W1p.gradient v₁ x - W1p.gradient v₂ x) := by
              rw [show (1 : ℝ) - a = b by linarith only [hab]]; module
      have hd2 : W1p.gradient v₂ x - W1p.gradient m₀ x = (-a) • W1p.gradient (v₁ - v₂) x := by
        rw [hx, hm12]
        calc W1p.gradient v₂ x - (a • W1p.gradient v₁ x + b • W1p.gradient v₂ x)
            = (-a) • W1p.gradient v₁ x + (1 - b) • W1p.gradient v₂ x := by module
          _ = (-a) • (W1p.gradient v₁ x - W1p.gradient v₂ x) := by
              rw [show (1 : ℝ) - b = a by linarith only [hab]]; module
      rw [hd1, hd2, norm_smul, norm_smul, Real.norm_of_nonneg hb.le, Real.norm_eq_abs,
        abs_neg, abs_of_pos ha, mul_pow, mul_pow]
      calc a * (b ^ 2 * ‖W1p.gradient (v₁ - v₂) x‖ ^ 2) +
            b * (a ^ 2 * ‖W1p.gradient (v₁ - v₂) x‖ ^ 2)
          = a * b * (b + a) * ‖W1p.gradient (v₁ - v₂) x‖ ^ 2 := by ring
        _ = a * b * ‖W1p.gradient (v₁ - v₂) x‖ ^ 2 := by rw [add_comm, hab, mul_one]
    have hsum : (a + b) * w.energy (W1p.gradient m₀ x) +
        (1 / 2 : ℝ) * (1 - w.θLo) * w.cLo *
          (a * ‖W1p.gradient v₁ x - W1p.gradient m₀ x‖ ^ 2 +
            b * ‖W1p.gradient v₂ x - W1p.gradient m₀ x‖ ^ 2) ≤
        a * w.energy (W1p.gradient v₁ x) + b * w.energy (W1p.gradient v₂ x) := by
      linarith only [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 hb.le, hlin]
    rw [hab, one_mul, hquad] at hsum
    exact hsum.trans_eq' (by dsimp only [c₀]; ring)
  have hint_strict : w.dirichletEnergy m₀ <
      a * w.dirichletEnergy v₁ + b * w.dirichletEnergy v₂ := by
    have hm_int := integral_mono_ae
      ((w.integrable_energy_gradient m₀).add
        ((Lp.memLp (W1p.gradient (v₁ - v₂))).norm.integrable_sq.const_mul _))
      (((w.integrable_energy_gradient v₁).const_mul a).add
        ((w.integrable_energy_gradient v₂).const_mul b)) hpt
    simp only [Pi.add_apply] at hm_int
    rw [integral_add (w.integrable_energy_gradient m₀)
        ((Lp.memLp (W1p.gradient (v₁ - v₂))).norm.integrable_sq.const_mul _),
      integral_const_mul,
      integral_add ((w.integrable_energy_gradient v₁).const_mul a)
        ((w.integrable_energy_gradient v₂).const_mul b),
      integral_const_mul, integral_const_mul] at hm_int
    have hpos_term : 0 < c₀ * (a * b) *
        ∫ x in (Ω : Set E), ‖W1p.gradient (v₁ - v₂) x‖ ^ 2 ∂m := by positivity
    simp only [RadialEllipticWeight.dirichletEnergy_def] at hm_int ⊢
    linarith only [hm_int, hpos_term]
  have hL_aff : ∫ x in (Ω : Set E), f x * W1p.value (m₀ - u₂) x ∂m =
      a * (∫ x in (Ω : Set E), f x * W1p.value (v₁ - u₂) x ∂m) +
      b * (∫ x in (Ω : Set E), f x * W1p.value (v₂ - u₂) x ∂m) := by
    have hm_sub : m₀ - u₂ = a • (v₁ - u₂) + b • (v₂ - u₂) := by
      calc a • v₁ + b • v₂ - u₂ = a • v₁ + b • v₂ - (a + b) • u₂ := by rw [hab, one_smul]
        _ = a • (v₁ - u₂) + b • (v₂ - u₂) := by module
    have hval : ∀ᵐ x ∂m.restrict (Ω : Set E),
        W1p.value (m₀ - u₂) x = a * W1p.value (v₁ - u₂) x + b * W1p.value (v₂ - u₂) x := by
      rw [show W1p.value (m₀ - u₂) = a • W1p.value (v₁ - u₂) + b • W1p.value (v₂ - u₂) by
        simp only [hm_sub, ← W1p.valueL_apply, map_add, map_smul]]
      filter_upwards [Lp.coeFn_add (a • W1p.value (v₁ - u₂)) (b • W1p.value (v₂ - u₂)),
        Lp.coeFn_smul a (W1p.value (v₁ - u₂)), Lp.coeFn_smul b (W1p.value (v₂ - u₂))] with
        x h0 h1' h2'
      rw [h0, Pi.add_apply, h1', h2', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hadd := integral_add ((hf.integrable_mul (Lp.memLp (W1p.value (v₁ - u₂)))).const_mul a)
      ((hf.integrable_mul (Lp.memLp (W1p.value (v₂ - u₂)))).const_mul b)
    simp only [Pi.mul_apply] at hadd
    calc ∫ x in (Ω : Set E), f x * W1p.value (m₀ - u₂) x ∂m
        = ∫ x in (Ω : Set E),
            (a * (f x * W1p.value (v₁ - u₂) x) + b * (f x * W1p.value (v₂ - u₂) x)) ∂m := by
          refine integral_congr_ae (hval.mono fun x hx ↦ ?_); dsimp only; rw [hx]; ring
      _ = _ := by rw [hadd, integral_const_mul, integral_const_mul]
  simp only [smul_eq_mul]; linarith only [hint_strict, hL_aff]

private lemma regularized_inhomog_coercive {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {Ω : Opens E} (w : RadialEllipticWeight) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω 2 C_P) (u₂ : W1p m Ω 2) {f : E → ℝ}
    (hf : MemLp f 2 (m.restrict (Ω : Set E))) :
    IsNormCoerciveOn (fun v : W1p m Ω 2 ↦
      ((w.dirichletEnergy v -
        ∫ x in (Ω : Set E), f x * W1p.value (v - u₂) x ∂m : ℝ) : EReal))
      {v : W1p m Ω 2 | v - u₂ ∈ w1p0Submodule m Ω 2} := by
  have hCP : 0 ≤ C_P := (supportsPPoincare_iff.mp hP).1; have hK : 0 < 1 + C_P := by linarith
  have hα : 0 < w.cLo / (16 * (1 + C_P) ^ 2) := by positivity [w.hc_lo]
  set C0 : ℝ := C_P ^ 2 * ‖hf.toLp f‖ ^ 2 / w.cLo + C_P * ‖hf.toLp f‖ * ‖W1p.gradient u₂‖
  set β : ℝ := (1 / 4 : ℝ) * w.cLo *
      (‖u₂‖ ^ 2 / (2 * (1 + C_P) ^ 2) + ‖W1p.gradient u₂‖ ^ 2) + C0
  refine isNormCoerciveOn_of_rpow_norm_le (p := 2) hα (by norm_num) (β := β) fun v hv ↦ ?_
  have hdir_low : (1 / 2 : ℝ) * w.cLo * ‖W1p.gradient v‖ ^ 2 ≤ w.dirichletEnergy v := by
    rw [w.dirichletEnergy_def, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← integral_const_mul]
    exact integral_mono_ae ((Lp.memLp (W1p.gradient v)).norm.integrable_sq.const_mul _)
      (w.integrable_energy_gradient v) (Eventually.of_forall fun x ↦ (w.energy_bounds _).1)
  have hL_le : (∫ x in (Ω : Set E), f x * W1p.value (v - u₂) x ∂m) ≤
      (1 / 4 : ℝ) * w.cLo * ‖W1p.gradient v‖ ^ 2 + C0 := by
    have h1 := (le_abs_self _).trans (regularized_inhomog_inner_le hf (v - u₂))
    have h2 : ‖W1p.value (v - u₂)‖ ≤ C_P * (‖W1p.gradient v‖ + ‖W1p.gradient u₂‖) :=
      ((supportsPPoincare_iff.mp hP).2 hv).trans (mul_le_mul_of_nonneg_left
        (by rw [W1p.gradient_sub]; exact norm_sub_le _ _) hCP)
    have h3 : C_P * ‖hf.toLp f‖ * ‖W1p.gradient v‖ ≤
        (1 / 4 : ℝ) * w.cLo * ‖W1p.gradient v‖ ^ 2 + C_P ^ 2 * ‖hf.toLp f‖ ^ 2 / w.cLo :=
      (quad_young_le (half_pos w.hc_lo)
        (C_P * ‖hf.toLp f‖) ‖W1p.gradient v‖).trans_eq
        (by field_simp [w.hc_lo.ne']; ring)
    have h4 : (∫ x in (Ω : Set E), f x * W1p.value (v - u₂) x ∂m) ≤
        C_P * ‖hf.toLp f‖ * ‖W1p.gradient v‖ + C_P * ‖hf.toLp f‖ * ‖W1p.gradient u₂‖ := by
      nlinarith [norm_nonneg (hf.toLp f)]
    dsimp only [C0]; linarith only [h3, h4]
  have hnorm : ‖v‖ ≤ (1 + C_P) * (‖W1p.gradient v‖ + ‖W1p.gradient u₂‖) + ‖u₂‖ := by
    have h1 : ‖v‖ ≤ ‖v - u₂‖ + ‖u₂‖ := by simpa [sub_add_cancel] using norm_add_le (v - u₂) u₂
    have h3 : ‖W1p.gradient (v - u₂)‖ ≤ ‖W1p.gradient v‖ + ‖W1p.gradient u₂‖ := by
      rw [W1p.gradient_sub]; exact norm_sub_le _ _
    nlinarith [hP.norm_le_one_add_mul_norm_gradient hv]
  have hsq1 : ‖v‖ ^ 2 ≤
      2 * (1 + C_P) ^ 2 * (‖W1p.gradient v‖ + ‖W1p.gradient u₂‖) ^ 2 + 2 * ‖u₂‖ ^ 2 := by
    nlinarith [sq_le_sq' (by linarith [norm_nonneg v]) hnorm,
      sq_nonneg ((1 + C_P) * (‖W1p.gradient v‖ + ‖W1p.gradient u₂‖) - ‖u₂‖)]
  have hsq3 : ‖v‖ ^ 2 ≤ 4 * (1 + C_P) ^ 2 * ‖W1p.gradient v‖ ^ 2 +
      4 * (1 + C_P) ^ 2 * ‖W1p.gradient u₂‖ ^ 2 + 2 * ‖u₂‖ ^ 2 := by
    nlinarith [sq_nonneg (‖W1p.gradient v‖ - ‖W1p.gradient u₂‖), sq_nonneg (1 + C_P)]
  have hfin : w.cLo / (16 * (1 + C_P) ^ 2) * ‖v‖ ^ (2 : ℝ) - β ≤
      (1 / 4 : ℝ) * w.cLo * ‖W1p.gradient v‖ ^ 2 - C0 := by
    rw [Real.rpow_two]
    have hmul := mul_le_mul_of_nonneg_left hsq3
      (by positivity : 0 ≤ w.cLo / (16 * (1 + C_P) ^ 2))
    have hident : w.cLo / (16 * (1 + C_P) ^ 2) *
        (4 * (1 + C_P) ^ 2 * ‖W1p.gradient v‖ ^ 2 +
          4 * (1 + C_P) ^ 2 * ‖W1p.gradient u₂‖ ^ 2 + 2 * ‖u₂‖ ^ 2) =
        (1 / 4 : ℝ) * w.cLo * ‖W1p.gradient v‖ ^ 2 +
          (1 / 4 : ℝ) * w.cLo * (‖u₂‖ ^ 2 / (2 * (1 + C_P) ^ 2) + ‖W1p.gradient u₂‖ ^ 2) := by
      field_simp [hK.ne']; ring
    dsimp only [β]; linarith only [hmul, hident]
  exact EReal.coe_le_coe_iff.mpr (hfin.trans (by linarith only [hdir_low, hL_le]))

private lemma regularized_inhomog_continuous_linear {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} (u₂ : W1p m Ω 2) {f : E → ℝ}
    (hf : MemLp f 2 (m.restrict (Ω : Set E))) :
    Continuous (fun v : W1p m Ω 2 ↦ ∫ x in (Ω : Set E), f x * W1p.value (v - u₂) x ∂m) := by
  rw [Metric.continuous_iff]; intro v δ hδ
  set Mf : ℝ := ‖hf.toLp f‖ + 1; have hMf : 0 < Mf := by positivity
  refine ⟨δ / Mf, div_pos hδ hMf, fun v' hv' ↦ ?_⟩
  have hsub : (∫ x in (Ω : Set E), f x * W1p.value (v' - u₂) x ∂m) -
      (∫ x in (Ω : Set E), f x * W1p.value (v - u₂) x ∂m) =
      ∫ x in (Ω : Set E), f x * W1p.value (v' - v) x ∂m := by
    have hsub' := integral_sub (hf.integrable_mul (Lp.memLp (W1p.value (v' - u₂))))
      (hf.integrable_mul (Lp.memLp (W1p.value (v - u₂))))
    simp only [Pi.mul_apply] at hsub'; rw [← hsub']; refine integral_congr_ae ?_
    rw [show W1p.value (v' - v) = W1p.value (v' - u₂) - W1p.value (v - u₂) by
      rw [show v' - v = v' - u₂ - (v - u₂) by abel, ← W1p.valueL_apply,
        ← W1p.valueL_apply, ← W1p.valueL_apply, map_sub]]
    filter_upwards [Lp.coeFn_sub (W1p.value (v' - u₂)) (W1p.value (v - u₂))] with x hx
    rw [← mul_sub, hx]; rfl
  rw [Real.dist_eq, hsub]
  calc |∫ x in (Ω : Set E), f x * W1p.value (v' - v) x ∂m|
      ≤ ‖hf.toLp f‖ * ‖W1p.value (v' - v)‖ := regularized_inhomog_inner_le hf (v' - v)
    _ ≤ ‖hf.toLp f‖ * ‖v' - v‖ := mul_le_mul_of_nonneg_left (W1p.norm_value_le _) (norm_nonneg _)
    _ < Mf * (δ / Mf) := by
        rw [dist_eq_norm] at hv'
        rcases eq_or_lt_of_le (norm_nonneg (v' - v)) with h0 | hpos
        · rw [← h0, mul_zero]; positivity
        · exact mul_lt_mul (lt_add_one _) hv'.le hpos hMf.le
    _ = δ := mul_div_cancel₀ δ hMf.ne'

private lemma regularized_inhomog_weak_of_isMinOn {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} (w : RadialEllipticWeight)
    {u₂ u : W1p m Ω 2} {f : E → ℝ} (hf : MemLp f 2 (m.restrict (Ω : Set E)))
    (huA : u - u₂ ∈ w1p0Submodule m Ω 2)
    (hu_min : IsMinOn (fun v ↦ w.dirichletEnergy v -
        ∫ x in (Ω : Set E), f x * W1p.value (v - u₂) x ∂m)
      {v | v - u₂ ∈ w1p0Submodule m Ω 2} u) :
    ∀ φ : W1p0 m Ω 2,
      ∫ x in (Ω : Set E), ⟪w.flux (W1p.gradient u x), W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ ∂m =
      ∫ x in (Ω : Set E), f x * W1p.value (φ : W1p m Ω 2) x ∂m := by
  intro φ
  let L : W1p m Ω 2 → ℝ := fun v ↦ ∫ x in (Ω : Set E), f x * W1p.value (v - u₂) x ∂m
  have hloc : IsLocalMin (fun t : ℝ ↦ w.dirichletEnergy (u + t • (φ : W1p m Ω 2)) -
      L (u + t • (φ : W1p m Ω 2))) 0 :=
    Eventually.of_forall fun t ↦ by
      simp only [zero_smul, add_zero]
      refine isMinOn_iff.mp hu_min (u + t • (φ : W1p m Ω 2)) ?_
      change u + t • (φ : W1p m Ω 2) - u₂ ∈ w1p0Submodule m Ω 2
      rw [show u + t • (φ : W1p m Ω 2) - u₂ = (u - u₂) + t • (φ : W1p m Ω 2) by abel]
      exact Submodule.add_mem _ huA (Submodule.smul_mem _ t φ.2)
  have hd_L : HasDerivAt (fun t : ℝ ↦ L (u + t • (φ : W1p m Ω 2)))
      (∫ x in (Ω : Set E), f x * W1p.value (φ : W1p m Ω 2) x ∂m) 0 := by
    have hlin : ∀ t : ℝ, L (u + t • (φ : W1p m Ω 2)) =
        L u + t * ∫ x in (Ω : Set E), f x * W1p.value (φ : W1p m Ω 2) x ∂m := fun t ↦ by
      have hval : ∀ᵐ x ∂m.restrict (Ω : Set E), W1p.value (u + t • (φ : W1p m Ω 2) - u₂) x =
          W1p.value (u - u₂) x + t * W1p.value (φ : W1p m Ω 2) x := by
        rw [show u + t • (φ : W1p m Ω 2) - u₂ = (u - u₂) + t • (φ : W1p m Ω 2) by abel,
          show W1p.value ((u - u₂) + t • (φ : W1p m Ω 2)) =
            W1p.value (u - u₂) + t • W1p.value (φ : W1p m Ω 2) by
            simp only [← W1p.valueL_apply, map_add, map_smul]]
        filter_upwards [Lp.coeFn_add (W1p.value (u - u₂)) (t • W1p.value (φ : W1p m Ω 2)),
          Lp.coeFn_smul t (W1p.value (φ : W1p m Ω 2))] with x h0 h2
        rw [h0, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
      dsimp only [L]
      have hadd := integral_add (hf.integrable_mul (Lp.memLp (W1p.value (u - u₂))))
        ((hf.integrable_mul (Lp.memLp (W1p.value (φ : W1p m Ω 2)))).const_mul t)
      simp only [Pi.mul_apply] at hadd
      calc ∫ x in (Ω : Set E), f x * W1p.value (u + t • (φ : W1p m Ω 2) - u₂) x ∂m
          = ∫ x in (Ω : Set E), (f x * W1p.value (u - u₂) x +
              t * (f x * W1p.value (φ : W1p m Ω 2) x)) ∂m := by
            refine integral_congr_ae (hval.mono fun x hx ↦ ?_); dsimp only; rw [hx]; ring
        _ = _ := by rw [hadd, integral_const_mul]
    refine HasDerivAt.congr_of_eventuallyEq ?_ (Eventually.of_forall hlin)
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add (L u)
  have hd_E := (w.hasDerivAt_dirichletEnergy_line u (φ : W1p m Ω 2)).sub hd_L
  have h0 : deriv ((fun t : ℝ ↦ w.dirichletEnergy (u + t • (φ : W1p m Ω 2))) -
      fun t : ℝ ↦ L (u + t • (φ : W1p m Ω 2))) 0 = 0 := hloc.deriv_eq_zero
  rw [hd_E.deriv] at h0; exact sub_eq_zero.mp h0

private lemma existsUnique_inhomog_minimizer {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} (w : RadialEllipticWeight) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω 2 C_P) (u₂ : W1p m Ω 2) {f : E → ℝ}
    (hf : MemLp f 2 (m.restrict (Ω : Set E))) :
    ∃ u : W1p m Ω 2,
      u - u₂ ∈ w1p0Submodule m Ω 2 ∧
      IsMinOn (fun v ↦ w.dirichletEnergy v -
          ∫ x in (Ω : Set E), f x * W1p.value (v - u₂) x ∂m)
        {v | v - u₂ ∈ w1p0Submodule m Ω 2} u ∧
      (∀ φ : W1p0 m Ω 2,
        ∫ x in (Ω : Set E), ⟪w.flux (W1p.gradient u x),
          W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ ∂m =
        ∫ x in (Ω : Set E), f x * W1p.value (φ : W1p m Ω 2) x ∂m) ∧
      ∀ u' : W1p m Ω 2,
        u' - u₂ ∈ w1p0Submodule m Ω 2 →
        (∀ φ : W1p0 m Ω 2,
          ∫ x in (Ω : Set E), ⟪w.flux (W1p.gradient u' x),
            W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ ∂m =
          ∫ x in (Ω : Set E), f x * W1p.value (φ : W1p m Ω 2) x ∂m) →
        u' = u := by
  obtain ⟨u, ⟨huA, hu_min⟩, -⟩ :=
    TauCeti.existsUnique_isMinOn_of_strictConvexOn (E := W1p m Ω 2)
      (W1p.surjective_inclusionInDoubleDual (by norm_num) (by simp))
      ⟨u₂, by simp⟩ (isClosed_affineDirichletSet u₂)
      (regularized_inhomog_strictConvexOn w hP u₂ hf)
      (w.continuous_dirichletEnergy.sub
        (regularized_inhomog_continuous_linear u₂ hf)).continuousOn.lowerSemicontinuousOn
      (Or.inr (regularized_inhomog_coercive w hP u₂ hf))
  have hweak := regularized_inhomog_weak_of_isMinOn w hf huA hu_min
  refine ⟨u, huA, hu_min, hweak, fun u' hu'A hweak' ↦ ?_⟩
  have hdiff : u' - u ∈ w1p0Submodule m Ω 2 :=
    (show u' - u = (u' - u₂) - (u - u₂) by abel) ▸ Submodule.sub_mem _ hu'A huA
  let φ : W1p0 m Ω 2 := ⟨u' - u, hdiff⟩
  have heq : ∫ x in (Ω : Set E),
      ⟪w.flux (W1p.gradient u' x) - w.flux (W1p.gradient u x), W1p.gradient (u' - u) x⟫_ℝ ∂m =
        0 := by
    have hsub : (fun x ↦ ⟪w.flux (W1p.gradient u' x) - w.flux (W1p.gradient u x),
          W1p.gradient (u' - u) x⟫_ℝ) =
        fun x ↦ ⟪w.flux (W1p.gradient u' x), W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ -
          ⟪w.flux (W1p.gradient u x), W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ :=
      funext fun _ ↦ inner_sub_left _ _ _
    rw [hsub, integral_sub (w.integrable_inner_flux_gradient u' _)
      (w.integrable_inner_flux_gradient u _), hweak' φ, hweak φ, sub_self]
  have hge : (1 - w.θLo) * w.cLo * ‖W1p.gradient (u' - u)‖ ^ 2 ≤ 0 := by
    rw [← heq, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp (W1p.gradient (u' - u))).norm.integrable_sq.const_mul _)
      (((w.integrable_inner_flux_gradient u' _).sub (w.integrable_inner_flux_gradient u _)).congr
        (Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm)) ?_
    have hg_sub : ∀ᵐ x ∂m.restrict (Ω : Set E),
        W1p.gradient (u' - u) x = W1p.gradient u' x - W1p.gradient u x := by
      rw [W1p.gradient_sub]; exact Lp.coeFn_sub (W1p.gradient u') (W1p.gradient u)
    filter_upwards [hg_sub] with x hx; rw [hx]; exact w.inner_flux_sub_ge _ _
  have hc : 0 < (1 - w.θLo) * w.cLo := mul_pos w.one_sub_θ_lo_pos w.hc_lo
  have hgrad0 : W1p.gradient (u' - u) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  exact sub_eq_zero.mp (hP.eq_zero_of_gradient_eq_zero hdiff hgrad0)

/-- Existence and uniqueness of weak solutions to `-div (w.flux (∇u)) = f` in `u₂ + W_0^{1,2}(Ω)`
for any `RadialEllipticWeight` `w` on any open domain `Ω` supporting a `2`-Poincaré inequality. -/
theorem existsUnique_inhomog_weakSol {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {Ω : Opens E} (w : RadialEllipticWeight) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω 2 C_P) (u₂ : W1p m Ω 2) {f : E → ℝ}
    (hf : MemLp f 2 (m.restrict (Ω : Set E))) :
    ∃! u : W1p m Ω 2,
      u - u₂ ∈ w1p0Submodule m Ω 2 ∧
      ∀ φ : W1p0 m Ω 2,
        ∫ x in (Ω : Set E), ⟪w.flux (W1p.gradient u x),
          W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ ∂m =
        ∫ x in (Ω : Set E), f x * W1p.value (φ : W1p m Ω 2) x ∂m := by
  obtain ⟨u, huA, -, hweak, huniq⟩ := existsUnique_inhomog_minimizer w hP u₂ hf
  exact ⟨u, ⟨huA, hweak⟩, fun u' ⟨hu'A, hweak'⟩ ↦ huniq u' hu'A hweak'⟩

/-- Existence, uniqueness, and `ε`-independent `L²` gradient bound for weak solutions of
`-div (w_{ε,R}.flux (∇u)) = f` in `u₂ + W_0^{1,2}(Ω)` on any finite-measure open domain `Ω`
supporting a `2`-Poincaré inequality, uniformly over `ε ∈ (0, ε₀]`. -/
theorem exists_regularized_inhomog_sol {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {Ω : Opens E} {C_P p R ε₀ : ℝ}
    (hP : SupportsPPoincare m Ω 2 C_P) (hvol : m (Ω : Set E) ≠ ⊤)
    (hp : 2 ≤ p) (hR : 0 < R) (hε₀ : 0 < ε₀) :
    ∃ C_E : ℝ, 0 < C_E ∧
      ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ ε₀ →
        ∀ (u₂ : W1p m Ω 2) {f : E → ℝ}, MemLp f 2 (m.restrict (Ω : Set E)) →
          ∃! u : W1p m Ω 2,
            u - u₂ ∈ w1p0Submodule m Ω 2 ∧
            (∀ φ : W1p0 m Ω 2,
              ∫ x in (Ω : Set E),
                ⟪(smoothTruncatedSuperquadWeight hp hε hR).flux (W1p.gradient u x),
                  W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ ∂m =
              ∫ x in (Ω : Set E), f x * W1p.value (φ : W1p m Ω 2) x ∂m) ∧
            ∫ x in (Ω : Set E), ‖W1p.gradient u x‖ ^ 2 ∂m ≤
              C_E * ((∫ x in (Ω : Set E), ‖W1p.gradient u₂ x‖ ^ 2 ∂m) +
                (∫ x in (Ω : Set E), f x ^ 2 ∂m) + m.real (Ω : Set E)) := by
  have hCP : 0 ≤ C_P := (supportsPPoincare_iff.mp hP).1
  set c_a : ℝ := R ^ ((p - 2) / 2)
  have hc_a : 0 < c_a := Real.rpow_pos_of_pos hR _
  set M_hi : ℝ := (ε₀ ^ 2 + 2 * R) ^ ((p - 2) / 2)
  have hM_hi : 0 < M_hi := Real.rpow_pos_of_pos (by positivity) _
  set C_E : ℝ := 2 * M_hi / c_a + 2 + 6 * C_P ^ 2 / c_a ^ 2 + 2 * R
  refine ⟨C_E, by positivity, fun {ε} hε hε_le u₂ {f} hf ↦ ?_⟩
  set w := smoothTruncatedSuperquadWeight hp hε hR
  obtain ⟨u, huA, hu_min, hweak, huniq⟩ := existsUnique_inhomog_minimizer w hP u₂ hf
  have hbound : ∫ x in (Ω : Set E), ‖W1p.gradient u x‖ ^ 2 ∂m ≤
      C_E * ((∫ x in (Ω : Set E), ‖W1p.gradient u₂ x‖ ^ 2 ∂m) +
        (∫ x in (Ω : Set E), f x ^ 2 ∂m) + m.real (Ω : Set E)) := by
    have hf_norm_sq : ‖hf.toLp f‖ ^ 2 = ∫ x in (Ω : Set E), f x ^ 2 ∂m := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
      change hf.toLp f x * hf.toLp f x = f x ^ 2; rw [hx, sq]
    have hEu2 : w.dirichletEnergy u - (∫ x in (Ω : Set E), f x * W1p.value (u - u₂) x ∂m) ≤
        w.dirichletEnergy u₂ - (∫ x in (Ω : Set E), f x * W1p.value (u₂ - u₂) x ∂m) :=
      isMinOn_iff.mp hu_min u₂ (by simp)
    have hLu2 : ∫ x in (Ω : Set E), f x * W1p.value (u₂ - u₂) x ∂m = 0 := by
      simp only [sub_self, ← W1p.valueL_apply, map_zero]
      refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [Lp.coeFn_zero ℝ 2 (m.restrict (Ω : Set E))] with x hx; rw [hx]; simp
    have hw_cHi : w.cHi ≤ M_hi :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
    have hEu2_le : w.dirichletEnergy u₂ ≤
        (1 / 2 : ℝ) * M_hi * ∫ x in (Ω : Set E), ‖W1p.gradient u₂ x‖ ^ 2 ∂m := by
      rw [w.dirichletEnergy_def, ← integral_const_mul]
      refine integral_mono_ae (w.integrable_energy_gradient u₂)
        ((Lp.memLp (W1p.gradient u₂)).norm.integrable_sq.const_mul _)
        (Eventually.of_forall fun x ↦ (w.energy_bounds _).2.trans (by dsimp only; gcongr))
    have hR_int : Integrable (fun _ : E ↦ R) (m.restrict (Ω : Set E)) :=
      integrableOn_const (hs := hvol)
    have hEu_low : (1 / 2 : ℝ) * c_a * (∫ x in (Ω : Set E), ‖W1p.gradient u x‖ ^ 2 ∂m) -
        (1 / 2 : ℝ) * c_a * R * m.real (Ω : Set E) ≤ w.dirichletEnergy u := by
      rw [w.dirichletEnergy_def]
      have h1 : (1 / 2 : ℝ) * c_a * (∫ x in (Ω : Set E), ‖W1p.gradient u x‖ ^ 2 ∂m) -
          (1 / 2 : ℝ) * c_a * R * m.real (Ω : Set E) =
          ∫ x in (Ω : Set E), (1 / 2 : ℝ) * c_a * (‖W1p.gradient u x‖ ^ 2 - R) ∂m := by
        rw [integral_const_mul,
          integral_sub (Lp.memLp (W1p.gradient u)).norm.integrable_sq hR_int,
          setIntegral_const, smul_eq_mul]; ring
      rw [h1]
      exact integral_mono_ae
        (((Lp.memLp (W1p.gradient u)).norm.integrable_sq.sub hR_int).const_mul _)
        (w.integrable_energy_gradient u)
        (Eventually.of_forall fun x ↦
          smoothTruncatedSuperquadWeight_energy_ge hp hε hR hR.le le_rfl _)
    have hLu_le : (∫ x in (Ω : Set E), f x * W1p.value (u - u₂) x ∂m) ≤
        (1 / 4 : ℝ) * c_a * (∫ x in (Ω : Set E), ‖W1p.gradient u x‖ ^ 2 ∂m) +
        (1 / 2 : ℝ) * c_a * (∫ x in (Ω : Set E), ‖W1p.gradient u₂ x‖ ^ 2 ∂m) +
        (3 * C_P ^ 2 / (2 * c_a)) * (∫ x in (Ω : Set E), f x ^ 2 ∂m) := by
      have h1 := (le_abs_self _).trans (regularized_inhomog_inner_le hf (u - u₂))
      have h2 : ‖W1p.value (u - u₂)‖ ≤ C_P * (‖W1p.gradient u‖ + ‖W1p.gradient u₂‖) :=
        ((supportsPPoincare_iff.mp hP).2 huA).trans (mul_le_mul_of_nonneg_left
          (by rw [W1p.gradient_sub]; exact norm_sub_le _ _) hCP)
      have hy1 : C_P * ‖hf.toLp f‖ * ‖W1p.gradient u‖ ≤
          (1 / 4 : ℝ) * c_a * ‖W1p.gradient u‖ ^ 2 + (C_P ^ 2 / c_a) * ‖hf.toLp f‖ ^ 2 :=
        (quad_young_le (by positivity : 0 < c_a / 2) (C_P * ‖hf.toLp f‖)
          ‖W1p.gradient u‖).trans_eq (by field_simp [hc_a.ne']; ring)
      have hy2 : C_P * ‖hf.toLp f‖ * ‖W1p.gradient u₂‖ ≤
          (1 / 2 : ℝ) * c_a * ‖W1p.gradient u₂‖ ^ 2 + (C_P ^ 2 / (2 * c_a)) * ‖hf.toLp f‖ ^ 2 :=
        (quad_young_le hc_a (C_P * ‖hf.toLp f‖) ‖W1p.gradient u₂‖).trans_eq
          (by field_simp [hc_a.ne'])
      have h3 : (∫ x in (Ω : Set E), f x * W1p.value (u - u₂) x ∂m) ≤
          C_P * ‖hf.toLp f‖ * ‖W1p.gradient u‖ + C_P * ‖hf.toLp f‖ * ‖W1p.gradient u₂‖ := by
        nlinarith [norm_nonneg (hf.toLp f)]
      have hcoeff : (C_P ^ 2 / c_a) * ‖hf.toLp f‖ ^ 2 + (C_P ^ 2 / (2 * c_a)) * ‖hf.toLp f‖ ^ 2 =
          (3 * C_P ^ 2 / (2 * c_a)) * ‖hf.toLp f‖ ^ 2 := by field_simp [hc_a.ne']; ring
      rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← hf_norm_sq]
      linarith only [h3, hy1, hy2, hcoeff]
    have hquarter : (1 / 4 : ℝ) * c_a * ∫ x in (Ω : Set E), ‖W1p.gradient u x‖ ^ 2 ∂m ≤
        ((1 / 2 : ℝ) * M_hi + (1 / 2 : ℝ) * c_a) *
          (∫ x in (Ω : Set E), ‖W1p.gradient u₂ x‖ ^ 2 ∂m) +
        (3 * C_P ^ 2 / (2 * c_a)) * (∫ x in (Ω : Set E), f x ^ 2 ∂m) +
        (1 / 2 : ℝ) * c_a * R * m.real (Ω : Set E) := by
      linarith only [hEu2, hLu2, hEu2_le, hEu_low, hLu_le]
    have hCE_id : (1 / 4 : ℝ) * c_a * C_E =
        ((1 / 2 : ℝ) * M_hi + (1 / 2 : ℝ) * c_a) + 3 * C_P ^ 2 / (2 * c_a) +
          (1 / 2 : ℝ) * c_a * R := by dsimp only [C_E]; field_simp [hc_a.ne']; ring
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (1 / 4 : ℝ) * c_a)
    rw [← mul_assoc, hCE_id]
    nlinarith only [hquarter, integral_nonneg (μ := m.restrict (Ω : Set E))
        (fun x ↦ sq_nonneg ‖W1p.gradient u₂ x‖),
      integral_nonneg (μ := m.restrict (Ω : Set E)) (fun x ↦ sq_nonneg (f x)),
      measureReal_nonneg (μ := m) (s := (Ω : Set E)), hM_hi.le, hc_a.le, hR.le, sq_nonneg C_P,
      show 0 ≤ (1 / 2 : ℝ) * M_hi + (1 / 2 : ℝ) * c_a by positivity,
      show 0 ≤ 3 * C_P ^ 2 / (2 * c_a) by positivity,
      show 0 ≤ (1 / 2 : ℝ) * c_a * R by positivity]
  exact ⟨u, ⟨huA, hweak, hbound⟩, fun u' ⟨hu'A, hweak', _⟩ ↦ huniq u' hu'A hweak'⟩

/-! ### 4. Interior `W^{2,2}` Nirenberg Regularity for Inhomogeneous Solutions -/

private lemma integral_flux_diffQuot_inhomog_le {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω U : Opens E} (w : RadialEllipticWeight)
    {h : W1p m Ω 2} {f : E → ℝ} (hf : MemLp f 2 (m.restrict (Ω : Set E)))
    (hh : ∀ φ : W1p0 m Ω 2,
      ∫ x in (Ω : Set E), ⟪w.flux (W1p.gradient h x), W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ ∂m =
      ∫ x in (Ω : Set E), f x * W1p.value (φ : W1p m Ω 2) x ∂m)
    (hU : U ≤ Ω) {e : E} (he : ‖e‖ = 1) {r t : ℝ} (htr : |t| < r)
    {S : Set E} (hS : IsCompact S) (hSΩ : cthickening r S ⊆ (Ω : Set E))
    (v : W1p0 m U 2)
    (hvS : ∀ᵐ x ∂m.restrict (U : Set E), x ∉ S → W1p.value (v : W1p m U 2) x = 0)
    (hvgS : ∀ᵐ x ∂m.restrict (U : Set E), x ∉ S → W1p.gradient (v : W1p m U 2) x = 0) :
    |∫ x in (U : Set E),
      ⟪t⁻¹ • (w.flux (W1p.gradient h (x + t • e)) - w.flux (W1p.gradient h x)),
        W1p.gradient (v : W1p m U 2) x⟫_ℝ ∂m| ≤
      ‖hf.toLp f‖ * ‖W1p.gradient (v : W1p m U 2)‖ := by
  have htop_eq : m.restrict ((⊤ : Opens E) : Set E) = m := by
    rw [Opens.coe_top, Measure.restrict_univ]
  let vTop : W1p m ⊤ 2 := (W1p0.extendByZeroL le_top v).1
  have hval_vTop : ∀ᵐ x ∂m, W1p.value vTop x =
      (U : Set E).indicator (W1p.value (v : W1p m U 2)) x := by
    rw [W1p0.value_extendByZeroL le_top v]
    exact (coeFn_extendByZeroLpₗᵢ ℝ (μ := m) U.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : U ≤ ⊤))
      (W1p.value (v : W1p m U 2))).filter_mono (ae_mono htop_eq.ge)
  have hgrad_vTop : ∀ᵐ x ∂m, W1p.gradient vTop x =
      (U : Set E).indicator (W1p.gradient (v : W1p m U 2)) x := by
    rw [W1p0.gradient_extendByZeroL le_top v]
    exact (coeFn_extendByZeroLpₗᵢ ℝ (μ := m) U.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : U ≤ ⊤))
      (W1p.gradient (v : W1p m U 2))).filter_mono (ae_mono htop_eq.ge)
  have hvTop_S : ∀ᵐ x ∂m, x ∉ S → W1p.value vTop x = 0 := by
    filter_upwards [hval_vTop, (ae_restrict_iff' U.isOpen.measurableSet).mp hvS] with x hx1 hx2 hxS
    rw [hx1]; by_cases hxU : x ∈ (U : Set E)
    · rw [indicator_of_mem hxU]; exact hx2 hxU hxS
    · rw [indicator_of_notMem hxU]
  have hgradTop_S : ∀ᵐ x ∂m, x ∉ S → W1p.gradient vTop x = 0 := by
    filter_upwards [hgrad_vTop, (ae_restrict_iff' U.isOpen.measurableSet).mp hvgS] with
      x hx1 hx2 hxS
    rw [hx1]; by_cases hxU : x ∈ (U : Set E)
    · rw [indicator_of_mem hxU]; exact hx2 hxU hxS
    · rw [indicator_of_notMem hxU]
  let φTop : W1p m ⊤ 2 := W1p.differenceQuotient le_rfl e (-t) (mapsTo_univ _ _) vTop
  let φΩ : W1p m Ω 2 := W1p.restrictL le_top φTop
  let K : Set E := S ∪ ((· + t • e) '' S)
  have hK : IsCompact K := hS.union (hS.image (continuous_id.add continuous_const))
  have hKΩ : K ⊆ (Ω : Set E) := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hSΩ (self_subset_cthickening _ hx)
    · refine hSΩ (mem_cthickening_of_dist_le (y + t • e) y r S hy ?_)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he, mul_one]; exact htr.le
  have hq : ∀ᵐ x ∂m, x + (-t) • e ∉ S → W1p.value vTop (x + (-t) • e) = 0 :=
    (measurePreserving_add_right m ((-t) • e)).quasiMeasurePreserving.ae hvTop_S
  have hdq_v : ∀ᵐ x ∂m, W1p.value φTop x =
      (-t)⁻¹ * (W1p.value vTop (x + (-t) • e) - W1p.value vTop x) :=
    (W1p.value_differenceQuotient_ae le_rfl e (-t) (mapsTo_univ _ _) vTop).filter_mono
      (ae_mono htop_eq.ge)
  have hφ_outK : ∀ᵐ x ∂m.restrict (Ω : Set E), x ∉ K → W1p.value φΩ x = 0 := by
    filter_upwards [W1p.value_restrictL_ae le_top φTop, ae_restrict_of_ae hdq_v,
      ae_restrict_of_ae hvTop_S, ae_restrict_of_ae hq] with x hres hdq h0 h1 hxK
    rw [hres, hdq]
    have hxS : x ∉ S := fun h ↦ hxK (Or.inl h)
    have hxsS : x + (-t) • e ∉ S := fun h ↦ hxK (Or.inr ⟨x + (-t) • e, h, by module⟩)
    rw [h1 hxsS, h0 hxS, sub_self, mul_zero]
  have htest := hh ⟨φΩ, W1p.mem_w1p0Submodule_of_isCompact (by simp) hK hKΩ hφ_outK⟩
  let F : E → E := (Ω : Set E).indicator fun x ↦ w.flux (W1p.gradient h x)
  have hF_mem : MemLp F 2 m := by
    have h1 : MemLp (fun x ↦ w.flux (W1p.gradient h x)) 2 (m.restrict (Ω : Set E)) := by
      refine ((Lp.memLp (W1p.gradient h)).norm.const_mul w.cHi).mono'
        (w.contDiff_flux.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (W1p.gradient h))) (Eventually.of_forall fun x ↦ ?_)
      rw [w.norm_flux]
      exact mul_le_mul_of_nonneg_right (w.hμ_bounds _ (sq_nonneg _)).2 (norm_nonneg _)
    let e0 := extendByZeroLpₗᵢ ℝ (μ := m) Ω.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (h1.toLp _)
    refine (Lp.memLp e0).mono_measure htop_eq.ge |>.ae_eq ?_
    have hcoe := (coeFn_extendByZeroLpₗᵢ ℝ (μ := m) Ω.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (h1.toLp _)).filter_mono
      (ae_mono htop_eq.ge)
    filter_upwards [hcoe, (ae_restrict_iff' Ω.isOpen.measurableSet).mp h1.coeFn_toLp] with x h1' h2'
    rw [h1']; by_cases hxΩ : x ∈ (Ω : Set E)
    · simp only [F, indicator_of_mem hxΩ, h2' hxΩ]
    · simp only [F, indicator_of_notMem hxΩ]
  have hvTop_grad_mem : MemLp (W1p.gradient vTop : E → E) 2 m :=
    (Lp.memLp (W1p.gradient vTop)).mono_measure htop_eq.ge
  have hint1 : Integrable (fun x ↦ ⟪F x, W1p.gradient vTop (x + (-t) • e)⟫_ℝ) m :=
    memLp_two_integrable_inner hF_mem
      (hvTop_grad_mem.comp_measurePreserving (measurePreserving_add_right m ((-t) • e)))
  have hint2 : Integrable (fun x ↦ ⟪F x, W1p.gradient vTop x⟫_ℝ) m :=
    memLp_two_integrable_inner hF_mem hvTop_grad_mem
  have hglobal : ∫ x in (Ω : Set E), ⟪w.flux (W1p.gradient h x), W1p.gradient φΩ x⟫_ℝ ∂m =
      (-t)⁻¹ * ((∫ x, ⟪F x, W1p.gradient vTop (x + (-t) • e)⟫_ℝ ∂m) -
        (∫ x, ⟪F x, W1p.gradient vTop x⟫_ℝ ∂m)) := by
    rw [← integral_sub hint1 hint2, ← integral_const_mul,
      ← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae ?_
    have hdq_g : ∀ᵐ x ∂m, W1p.gradient φTop x =
        (-t)⁻¹ • (W1p.gradient vTop (x + (-t) • e) - W1p.gradient vTop x) :=
      (W1p.gradient_differenceQuotient_ae le_rfl e (-t) (mapsTo_univ _ _) vTop).filter_mono
        (ae_mono htop_eq.ge)
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp
      (W1p.gradient_restrictL_ae le_top φTop), hdq_g] with x hr hd
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ, hr hxΩ, hd, inner_smul_right, inner_sub_right]
      simp [F, indicator_of_mem hxΩ]
    · rw [indicator_of_notMem hxΩ]; simp [F, indicator_of_notMem hxΩ]
  have hshift : ∫ x, ⟪F x, W1p.gradient vTop (x + (-t) • e)⟫_ℝ ∂m =
      ∫ y, ⟪F (y + t • e), W1p.gradient vTop y⟫_ℝ ∂m := by
    rw [← (measurePreserving_add_right m (t • e)).integral_comp
      (Homeomorph.addRight (t • e)).measurableEmbedding
      (fun x ↦ ⟪F x, W1p.gradient vTop (x + (-t) • e)⟫_ℝ)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [show y + t • e + (-t) • e = y by module]
  have hUeq : (-t)⁻¹ * ((∫ y, ⟪F (y + t • e), W1p.gradient vTop y⟫_ℝ ∂m) -
        (∫ y, ⟪F y, W1p.gradient vTop y⟫_ℝ ∂m)) =
      -∫ y in (U : Set E),
        ⟪t⁻¹ • (w.flux (W1p.gradient h (y + t • e)) - w.flux (W1p.gradient h y)),
          W1p.gradient (v : W1p m U 2) y⟫_ℝ ∂m := by
    have hint1' : Integrable (fun y ↦ ⟪F (y + t • e), W1p.gradient vTop y⟫_ℝ) m :=
      memLp_two_integrable_inner
        (hF_mem.comp_measurePreserving (measurePreserving_add_right m (t • e))) hvTop_grad_mem
    rw [← integral_sub hint1' hint2, ← integral_const_mul, ← integral_neg,
      ← integral_indicator U.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_vTop, hgradTop_S] with y hy hyS
    by_cases hyU : y ∈ (U : Set E)
    · by_cases hySm : y ∈ S
      · have hytΩ : y + t • e ∈ (Ω : Set E) :=
          hSΩ (mem_cthickening_of_dist_le (y + t • e) y r S hySm (by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he, mul_one]
            exact htr.le))
        rw [indicator_of_mem hyU, hy, indicator_of_mem hyU]
        simp only [F, indicator_of_mem hytΩ, indicator_of_mem (hU hyU), inv_neg, neg_mul,
          inner_smul_left, inner_sub_left, RCLike.conj_to_real]
      · rw [indicator_of_mem hyU]
        have h0' : W1p.gradient (v : W1p m U 2) y = 0 := by
          have := hyS hySm; rw [hy, indicator_of_mem hyU] at this; exact this
        simp [hyS hySm, h0']
    · rw [indicator_of_notMem hyU, hy, indicator_of_notMem hyU]; simp
  have hnorm_φ : ‖W1p.value φΩ‖ ≤ ‖W1p.gradient (v : W1p m U 2)‖ := by
    have hel := W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le (by simp) vTop e (-t) hK
      subset_rfl fun _ _ _ _ ↦ trivial
    have hinner : eLpNorm (fun x ↦ ⟪e, W1p.gradient vTop x⟫_ℝ) 2
          (m.restrict ((⊤ : Opens E) : Set E)) ≤
        eLpNorm (W1p.gradient vTop : E → E) 2 (m.restrict ((⊤ : Opens E) : Set E)) := by
      refine eLpNorm_mono_ae (aestronglyMeasurable_const.inner
        (Lp.aestronglyMeasurable (W1p.gradient vTop))) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm e _).trans (by rw [he, one_mul])
    have hvTop_grad_norm : eLpNorm (W1p.gradient vTop : E → E) 2
          (m.restrict ((⊤ : Opens E) : Set E)) =
        eLpNorm (W1p.gradient (v : W1p m U 2) : E → E) 2 (m.restrict (U : Set E)) := by
      have h1 : eLpNorm (W1p.gradient vTop : E → E) 2 (m.restrict ((⊤ : Opens E) : Set E)) =
          eLpNorm ((U : Set E).indicator (W1p.gradient (v : W1p m U 2) : E → E)) 2 m :=
        (le_antisymm (eLpNorm_mono_measure _ htop_eq.le) (eLpNorm_mono_measure _ htop_eq.ge)).trans
          (eLpNorm_congr_ae hgrad_vTop)
      rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet]
    have hφ_eLp : eLpNorm (W1p.value φΩ : E → ℝ) 2 (m.restrict (Ω : Set E)) ≤
        eLpNorm (W1p.gradient (v : W1p m U 2) : E → E) 2 (m.restrict (U : Set E)) := by
      have h1 : eLpNorm (W1p.value φΩ : E → ℝ) 2 (m.restrict (Ω : Set E)) =
          eLpNorm (W1p.value φΩ : E → ℝ) 2 (m.restrict K) := by
        have hcon : (W1p.value φΩ : E → ℝ) =ᵐ[m.restrict (Ω : Set E)]
            K.indicator (W1p.value φΩ : E → ℝ) := by
          filter_upwards [hφ_outK] with x hx
          by_cases hxK : x ∈ K
          · rw [indicator_of_mem hxK]
          · rw [indicator_of_notMem hxK, hx hxK]
        rw [eLpNorm_congr_ae hcon,
          eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet,
          Measure.restrict_restrict hK.measurableSet, inter_eq_left.mpr hKΩ]
      have h2 : eLpNorm (W1p.value φΩ : E → ℝ) 2 (m.restrict K) =
          eLpNorm (fun x ↦ (-t)⁻¹ * (W1p.value vTop (x + (-t) • e) - W1p.value vTop x)) 2
            (m.restrict K) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards
          [ae_restrict_of_ae_restrict_of_subset hKΩ (W1p.value_restrictL_ae le_top φTop),
           ae_restrict_of_ae (μ := m) (s := K) hdq_v] with x hx1 hx2
        rw [hx1, hx2]
      rw [h1, h2]; exact hel.trans (hinner.trans_eq hvTop_grad_norm)
    rw [Lp.norm_def, Lp.norm_def]; exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hφ_eLp
  have hrhs_le : |∫ x in (Ω : Set E), f x * W1p.value (φΩ : W1p m Ω 2) x ∂m| ≤
      ‖hf.toLp f‖ * ‖W1p.gradient (v : W1p m U 2)‖ :=
    (regularized_inhomog_inner_le hf φΩ).trans (mul_le_mul_of_nonneg_left hnorm_φ (norm_nonneg _))
  dsimp only at htest; rw [hglobal, hshift, hUeq] at htest
  have hneg_eq : ∫ x in (U : Set E),
        ⟪t⁻¹ • (w.flux (W1p.gradient h (x + t • e)) - w.flux (W1p.gradient h x)),
          W1p.gradient (v : W1p m U 2) x⟫_ℝ ∂m =
      -(∫ x in (Ω : Set E), f x * W1p.value φΩ x ∂m) := by linarith
  rw [hneg_eq, abs_neg]; exact hrhs_le

private lemma exists_nirenberg_bound_of_inhomog {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω V : Opens E} (w : RadialEllipticWeight)
    {h : W1p m Ω 2} {f : E → ℝ} (hf : MemLp f 2 (m.restrict (Ω : Set E)))
    (hh : ∀ φ : W1p0 m Ω 2,
      ∫ x in (Ω : Set E), ⟪w.flux (W1p.gradient h x), W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ ∂m =
      ∫ x in (Ω : Set E), f x * W1p.value (φ : W1p m Ω 2) x ∂m)
    (hVc : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ (Ω : Set E))
    (e : E) (he : ‖e‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 < r ∧
      cthickening (2 * r) (closure (V : Set E)) ⊆ (Ω : Set E) ∧
      ∀ t : ℝ, t ≠ 0 → |t| < r →
        eLpNorm (fun x ↦ t⁻¹ • (W1p.gradient h (x + t • e) - W1p.gradient h x)) 2
          (m.restrict (V : Set E)) ≤ ENNReal.ofReal C := by
  obtain ⟨ρ, hρ, hρΩ⟩ := hVc.exists_cthickening_subset_open Ω.isOpen hVΩ
  set r : ℝ := ρ / 2; have hr : 0 < r := half_pos hρ
  have h2r : cthickening (2 * r) (closure (V : Set E)) ⊆ (Ω : Set E) := by
    rwa [show 2 * r = ρ by ring]
  let U : Opens E := ⟨thickening r (closure (V : Set E)), isOpen_thickening⟩
  have hUΩ : U ≤ Ω := fun _ hx ↦
    h2r (cthickening_mono (by linarith) _ (thickening_subset_cthickening _ _ hx))
  obtain ⟨η, M, hη_cd, hη_rng, hη_one, hη_cpt, hη_ts, hM0, _, hgradηM⟩ :=
    hVc.exists_contDiff_cutoff_with_bounds U.isOpen (self_subset_thickening hr _)
  have hη_mem : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x ↦ hη_rng (mem_range_self x)
  let η2 : E → ℝ := fun x ↦ (η x) ^ 2
  have hη2_cd : ContDiff ℝ ∞ η2 := hη_cd.pow 2
  have hη2_grad : ∀ x, ∇ η2 x = (2 * η x) • ∇ η x := fun x ↦ by
    have hd := (hη_cd.differentiable (by simp) x).hasFDerivAt.pow 2
    rw [_root_.gradient, hd.fderiv, map_smul, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; rfl
  have hη2_cpt : HasCompactSupport η2 := hη_cpt.comp_left (g := fun y : ℝ ↦ y ^ 2) (by simp)
  have hη2_ts : tsupport η2 ⊆ (U : Set E) :=
    (tsupport_comp_subset (g := fun y : ℝ ↦ y ^ 2) (by simp) η).trans hη_ts
  set M2 : ℝ := 2 * M + 1; have hM2 : 0 ≤ M2 := by positivity
  have hη2M : ∀ x ∈ (U : Set E), |η2 x| ≤ M2 := fun x _ ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [(hη_mem x).1, (hη_mem x).2, hM0]
  have hgradη2M : ∀ x ∈ (U : Set E), ‖∇ η2 x‖ ≤ M2 := fun x _ ↦ by
    rw [hη2_grad, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hη_mem x).1])]
    nlinarith [hgradηM x, (hη_mem x).2, norm_nonneg (∇ η x)]
  have hK_thick : cthickening r (tsupport η) ⊆ (Ω : Set E) := fun x hx ↦ by
    refine h2r (mem_cthickening_iff.mpr ?_)
    have hx_le : infEDist x (tsupport η) ≤ ENNReal.ofReal r := mem_cthickening_iff.mp hx
    by_cases hne : (tsupport η).Nonempty
    · obtain ⟨y, hy, hy_min⟩ := hη_cpt.exists_isMinOn hne
        (continuous_const.edist continuous_id).continuousOn
      calc infEDist x (closure (V : Set E))
          ≤ edist x y + infEDist y (closure (V : Set E)) := infEDist_le_edist_add_infEDist
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add
            ((le_infEDist.mpr fun _ hz ↦ hy_min hz).trans hx_le)
            (mem_thickening_iff_infEDist_lt.mp (hη_ts hy)).le
        _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr.le hr.le, two_mul]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, infEDist_empty] at hx_le
      exact absurd hx_le (not_le.mpr ENNReal.ofReal_lt_top)
  set α_lo : ℝ := (1 - w.θLo) * w.cLo; have hα_lo : 0 < α_lo := mul_pos w.one_sub_θ_lo_pos w.hc_lo
  set Λ_hi : ℝ := (1 + w.θHi) * w.cHi; have hΛ_hi : 0 < Λ_hi :=
    mul_pos w.one_add_θ_hi_pos w.c_hi_pos
  set C : ℝ := Real.sqrt ((4 / α_lo) * ((8 * Λ_hi ^ 2 * M ^ 2 / α_lo + α_lo * M ^ 2) *
    ‖W1p.gradient h‖ ^ 2 + (2 / α_lo) * ‖hf.toLp f‖ ^ 2))
  refine ⟨C, Real.sqrt_nonneg _, r, hr, h2r, fun t _ htr ↦ ?_⟩
  have hUt : MapsTo (· + t • e) U Ω := fun x hx ↦ by
    refine h2r (mem_cthickening_iff.mpr ?_)
    calc infEDist (x + t • e) (closure (V : Set E))
        ≤ edist (x + t • e) x + infEDist x (closure (V : Set E)) := infEDist_le_edist_add_infEDist
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
          gcongr
          · rw [edist_dist, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he,
              mul_one]
            exact ENNReal.ofReal_le_ofReal htr.le
          · exact (mem_thickening_iff_infEDist_lt.mp hx).le
      _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr.le hr.le, two_mul]
  let Dh : W1p m U 2 := W1p.differenceQuotient hUΩ e t hUt h
  let v : W1p0 m U 2 := ⟨W1p.contDiffSMul η2 hη2_cd hM2 hη2M hgradη2M Dh,
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp) hη2_cd hM2 hη2M hgradη2M
      hη2_cpt hη2_ts Dh⟩
  have hvS : ∀ᵐ x ∂m.restrict (U : Set E), x ∉ tsupport η → W1p.value (v : W1p m U 2) x = 0 := by
    filter_upwards [W1p.value_contDiffSMul_ae hη2_cd hM2 hη2M hgradη2M Dh] with x hx hxS
    rw [hx]; simp [η2, image_eq_zero_of_notMem_tsupport hxS]
  have hvgS : ∀ᵐ x ∂m.restrict (U : Set E), x ∉ tsupport η →
      W1p.gradient (v : W1p m U 2) x = 0 := by
    filter_upwards [W1p.gradient_contDiffSMul_ae hη2_cd hM2 hη2M hgradη2M Dh] with x hx hxS
    rw [hx, hη2_grad]; simp [η2, image_eq_zero_of_notMem_tsupport hxS]
  have htest := integral_flux_diffQuot_inhomog_le w hf hh hUΩ he htr hη_cpt hK_thick v hvS hvgS
  let Q : E → E := fun x ↦ t⁻¹ • (W1p.gradient h (x + t • e) - W1p.gradient h x)
  let DF : E → E := fun x ↦ t⁻¹ • (w.flux (W1p.gradient h (x + t • e)) - w.flux (W1p.gradient h x))
  have hQ_ae : ∀ᵐ x ∂m.restrict (U : Set E), W1p.gradient Dh x = Q x :=
    W1p.gradient_differenceQuotient_ae hUΩ e t hUt h
  have hDF_mem : MemLp DF 2 (m.restrict (U : Set E)) := by
    have h1 : AEStronglyMeasurable (fun x ↦ W1p.gradient h (x + t • e)) (m.restrict (U : Set E)) :=
      ((Lp.memLp (W1p.gradient h)).comp_add_right_restrict_of_mapsTo hUt).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x ↦ W1p.gradient h x) (m.restrict (U : Set E)) :=
      (Lp.aestronglyMeasurable (W1p.gradient h)).mono_measure (Measure.restrict_mono hUΩ le_rfl)
    refine (((Lp.memLp (W1p.gradient Dh)).ae_eq hQ_ae).norm.const_mul Λ_hi).mono'
      (((w.contDiff_flux.continuous.comp_aestronglyMeasurable h1).sub
        (w.contDiff_flux.continuous.comp_aestronglyMeasurable h2)).const_smul t⁻¹)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [DF, Q, norm_smul, Real.norm_eq_abs]
    calc |t⁻¹| * ‖w.flux (W1p.gradient h (x + t • e)) - w.flux (W1p.gradient h x)‖
        ≤ |t⁻¹| * (Λ_hi * ‖W1p.gradient h (x + t • e) - W1p.gradient h x‖) := by
          gcongr; exact w.norm_flux_sub_le _ _
      _ = Λ_hi * (|t⁻¹| * ‖W1p.gradient h (x + t • e) - W1p.gradient h x‖) := by ring
  have hInt_test : Integrable (fun x ↦ ⟪DF x, W1p.gradient (v : W1p m U 2) x⟫_ℝ)
      (m.restrict (U : Set E)) :=
    memLp_two_integrable_inner hDF_mem (Lp.memLp (W1p.gradient (v : W1p m U 2)))
  have hQ_sq : Integrable (fun x ↦ ‖Q x‖ ^ 2) (m.restrict (U : Set E)) :=
    ((Lp.memLp (W1p.gradient Dh)).ae_eq hQ_ae).norm.integrable_sq
  have hηQ_sq : Integrable (fun x ↦ (η x) ^ 2 * ‖Q x‖ ^ 2) (m.restrict (U : Set E)) := by
    refine hQ_sq.mono' ((hη_cd.continuous.pow 2).aestronglyMeasurable.mul
      hQ_sq.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [(hη_mem x).1, (hη_mem x).2])
  have hInt_lhs : Integrable (fun x ↦ (α_lo / 2) * ((η x) ^ 2 * ‖Q x‖ ^ 2))
      (m.restrict (U : Set E)) := hηQ_sq.const_mul _
  have hInt_rhs : Integrable (fun x ↦ (8 * Λ_hi ^ 2 * M ^ 2 / α_lo) * (W1p.value Dh x) ^ 2)
      (m.restrict (U : Set E)) :=
    ((Lp.memLp (W1p.value Dh)).integrable_sq.congr
      (Eventually.of_forall fun x ↦ by simp)).const_mul _
  have hpt : ∀ᵐ x ∂m.restrict (U : Set E),
      (α_lo / 2) * ((η x) ^ 2 * ‖Q x‖ ^ 2) -
        (8 * Λ_hi ^ 2 * M ^ 2 / α_lo) * (W1p.value Dh x) ^ 2 ≤
      ⟪DF x, W1p.gradient (v : W1p m U 2) x⟫_ℝ := by
    filter_upwards [W1p.gradient_contDiffSMul_ae hη2_cd hM2 hη2M hgradη2M Dh,
      hQ_ae] with x hgv hQx
    change _ ≤ ⟪DF x, W1p.gradient (W1p.contDiffSMul η2 hη2_cd hM2 hη2M hgradη2M Dh) x⟫_ℝ
    rw [hgv, hQx, hη2_grad, inner_add_right]
    have hterm1 : ⟪DF x, η2 x • Q x⟫_ℝ = (η x) ^ 2 * ⟪DF x, Q x⟫_ℝ := inner_smul_right _ _ _
    have hterm2 : ⟪DF x, W1p.value Dh x • (2 * η x) • ∇ η x⟫_ℝ =
        W1p.value Dh x * (2 * η x * ⟪DF x, ∇ η x⟫_ℝ) := by
      rw [inner_smul_right, inner_smul_right]
    rw [hterm1, hterm2]
    have h1 : α_lo * ‖Q x‖ ^ 2 ≤ ⟪DF x, Q x⟫_ℝ := by
      simp only [DF, Q, inner_smul_left, inner_smul_right, RCLike.conj_to_real, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [w.inner_flux_sub_ge (W1p.gradient h (x +
        t • e)) (W1p.gradient h x), sq_nonneg (t⁻¹)]
    have h2 : |⟪DF x, ∇ η x⟫_ℝ| ≤ Λ_hi * ‖Q x‖ * M := by
      have hDFq : ‖DF x‖ ≤ Λ_hi * ‖Q x‖ := by
        simp only [DF, Q, norm_smul, Real.norm_eq_abs]
        calc |t⁻¹| * ‖w.flux (W1p.gradient h (x + t • e)) - w.flux (W1p.gradient h x)‖
            ≤ |t⁻¹| * (Λ_hi * ‖W1p.gradient h (x + t • e) - W1p.gradient h x‖) := by
              gcongr; exact w.norm_flux_sub_le _ _
          _ = Λ_hi * (|t⁻¹| * ‖W1p.gradient h (x + t • e) - W1p.gradient h x‖) := by ring
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hDFq (hgradηM x) (norm_nonneg _)
        (mul_nonneg hΛ_hi.le (norm_nonneg _)))
    have h3 : -(2 * |W1p.value Dh x| * η x * (Λ_hi * ‖Q x‖ * M)) ≤
        W1p.value Dh x * (2 * η x * ⟪DF x, ∇ η x⟫_ℝ) := by
      have hab : |W1p.value Dh x * (2 * η x * ⟪DF x, ∇ η x⟫_ℝ)| ≤
          2 * |W1p.value Dh x| * η x * (Λ_hi * ‖Q x‖ * M) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
          abs_of_nonneg (hη_mem x).1]
        have hle := mul_le_mul_of_nonneg_left h2
          (mul_nonneg (abs_nonneg (W1p.value Dh x)) (mul_nonneg zero_le_two (hη_mem x).1))
        linarith only [hle]
      linarith [neg_abs_le (W1p.value Dh x * (2 * η x * ⟪DF x, ∇ η x⟫_ℝ))]
    have hyoung : 2 * |W1p.value Dh x| * η x * (Λ_hi * ‖Q x‖ * M) ≤
        (α_lo / 2) * ((η x) ^ 2 * ‖Q x‖ ^ 2) +
          (8 * Λ_hi ^ 2 * M ^ 2 / α_lo) * (W1p.value Dh x) ^ 2 := by
      have h1 := quad_young_le hα_lo (2 * Λ_hi * M * |W1p.value Dh x|) (η x * ‖Q x‖)
      have hR : (α_lo / 2) * (η x * ‖Q x‖) ^ 2 + (2 * Λ_hi * M * |W1p.value Dh x|) ^ 2 /
            (2 * α_lo) ≤ (α_lo / 2) * ((η x) ^ 2 * ‖Q x‖ ^ 2) +
            (8 * Λ_hi ^ 2 * M ^ 2 / α_lo) * (W1p.value Dh x) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]
        have hdiff : (8 * Λ_hi ^ 2 * M ^ 2 / α_lo) * (W1p.value Dh x) ^ 2 -
            2 ^ 2 * Λ_hi ^ 2 * M ^ 2 * (W1p.value Dh x) ^ 2 / (2 * α_lo) =
            6 * (Λ_hi ^ 2 * M ^ 2 * (W1p.value Dh x) ^ 2 / α_lo) := by
          field_simp [hα_lo.ne']; ring
        linarith [show 0 ≤ Λ_hi ^ 2 * M ^ 2 * (W1p.value Dh x) ^ 2 / α_lo by positivity]
      linarith only [h1, hR, show 2 * |W1p.value Dh x| * η x * (Λ_hi * ‖Q x‖ * M) =
        (2 * Λ_hi * M * |W1p.value Dh x|) * (η x * ‖Q x‖) by ring]
    have h1' : α_lo * ((η x) ^ 2 * ‖Q x‖ ^ 2) ≤ (η x) ^ 2 * ⟪DF x, Q x⟫_ℝ := by
      nlinarith [sq_nonneg (η x)]
    linarith
  have hgrad_v_sq : ‖W1p.gradient (v : W1p m U 2)‖ ^ 2 ≤
      2 * (∫ x in (U : Set E), (η x) ^ 2 * ‖Q x‖ ^ 2 ∂m) +
      8 * M ^ 2 * (∫ x in (U : Set E), (W1p.value Dh x) ^ 2 ∂m) := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hint_Dh : Integrable (fun x ↦ (W1p.value Dh x) ^ 2) (m.restrict (U : Set E)) :=
      (Lp.memLp (W1p.value Dh)).integrable_sq.congr (Eventually.of_forall fun x ↦ by simp)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hηQ_sq.const_mul 2) (hint_Dh.const_mul (8 * M ^ 2))]
    refine integral_mono_ae ((Lp.memLp (W1p.gradient (v : W1p m U 2))).norm.integrable_sq)
      ((hηQ_sq.const_mul 2).add (hint_Dh.const_mul (8 * M ^ 2))) ?_
    filter_upwards [W1p.gradient_contDiffSMul_ae hη2_cd hM2 hη2M hgradη2M Dh, hQ_ae] with
      x hgv hQx
    change ‖W1p.gradient (W1p.contDiffSMul η2 hη2_cd hM2 hη2M hgradη2M Dh) x‖ ^ 2 ≤ _
    rw [hgv, hQx, hη2_grad]
    have htri : ‖η2 x • Q x + W1p.value Dh x • (2 * η x) • ∇ η x‖ ≤
        (η x) ^ 2 * ‖Q x‖ + 2 * M * |W1p.value Dh x| := by
      have h1 : ‖η2 x • Q x‖ ≤ (η x) ^ 2 * ‖Q x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      have h2 : ‖W1p.value Dh x • (2 * η x) • ∇ η x‖ ≤ 2 * M * |W1p.value Dh x| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_of_nonneg (by linarith [(hη_mem x).1])]
        have hle : |W1p.value Dh x| * (2 * η x * ‖∇ η x‖) ≤ |W1p.value Dh x| * (2 * 1 * M) := by
          gcongr; exacts [(hη_mem x).2, hgradηM x]
        linarith
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hη_sq_le : (η x) ^ 4 ≤ (η x) ^ 2 := by
      have hle1 : (η x) ^ 2 ≤ 1 := by nlinarith [(hη_mem x).1, (hη_mem x).2]
      nlinarith [sq_nonneg (η x)]
    calc ‖η2 x • Q x + W1p.value Dh x • (2 * η x) • ∇ η x‖ ^ 2
        ≤ ((η x) ^ 2 * ‖Q x‖ + 2 * M * |W1p.value Dh x|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * ((η x) ^ 2 * ‖Q x‖) ^ 2 + 2 * (2 * M * |W1p.value Dh x|) ^ 2 := by
          nlinarith [sq_nonneg ((η x) ^ 2 * ‖Q x‖ - 2 * M * |W1p.value Dh x|)]
      _ = 2 * ((η x) ^ 4 * ‖Q x‖ ^ 2) + 8 * M ^ 2 * |W1p.value Dh x| ^ 2 := by ring
      _ ≤ 2 * ((η x) ^ 2 * ‖Q x‖ ^ 2) + 8 * M ^ 2 * (W1p.value Dh x) ^ 2 := by rw [sq_abs]; gcongr
  have hRHS_young : ‖hf.toLp f‖ * ‖W1p.gradient (v : W1p m U 2)‖ ≤
      (α_lo / 4) * (∫ x in (U : Set E), (η x) ^ 2 * ‖Q x‖ ^ 2 ∂m) +
      α_lo * M ^ 2 * (∫ x in (U : Set E), (W1p.value Dh x) ^ 2 ∂m) +
      (2 / α_lo) * ‖hf.toLp f‖ ^ 2 := by
    have h1 : ‖hf.toLp f‖ * ‖W1p.gradient (v : W1p m U 2)‖ ≤
        (α_lo / 8) * ‖W1p.gradient (v : W1p m U 2)‖ ^ 2 + (2 / α_lo) * ‖hf.toLp f‖ ^ 2 :=
      (quad_young_le (by positivity : 0 < α_lo / 4) ‖hf.toLp f‖
        ‖W1p.gradient (v : W1p m U 2)‖).trans_eq (by field_simp [hα_lo.ne']; ring)
    linarith [mul_le_mul_of_nonneg_left hgrad_v_sq (by positivity : 0 ≤ α_lo / 8)]
  have hint_le : (α_lo / 4) * ∫ x in (U : Set E), (η x) ^ 2 * ‖Q x‖ ^ 2 ∂m ≤
      (8 * Λ_hi ^ 2 * M ^ 2 / α_lo + α_lo * M ^ 2) *
        ∫ x in (U : Set E), (W1p.value Dh x) ^ 2 ∂m + (2 / α_lo) * ‖hf.toLp f‖ ^ 2 := by
    have hm := integral_mono_ae (hInt_lhs.sub hInt_rhs) hInt_test hpt
    simp only [Pi.sub_apply] at hm
    have htest_le : ∫ x in (U : Set E), ⟪DF x, W1p.gradient (v : W1p m U 2) x⟫_ℝ ∂m ≤
        ‖hf.toLp f‖ * ‖W1p.gradient (v : W1p m U 2)‖ := (le_abs_self _).trans htest
    rw [integral_sub hInt_lhs hInt_rhs, integral_const_mul, integral_const_mul] at hm
    linarith
  have hDh_bound : ∫ x in (U : Set E), (W1p.value Dh x) ^ 2 ∂m ≤ ‖W1p.gradient h‖ ^ 2 := by
    have hUc : IsCompact (closure (U : Set E)) :=
      (hVc.isBounded.thickening (δ := r)).isCompact_closure
    have hseg : ∀ x ∈ closure (U : Set E), ∀ s ∈ Icc (0 : ℝ) 1,
        x + s • t • e ∈ (Ω : Set E) := fun x hx s hs ↦ by
      refine h2r (mem_cthickening_iff.mpr ?_)
      calc infEDist (x + s • t • e) (closure (V : Set E))
          ≤ edist (x + s • t • e) x + infEDist x (closure (V : Set E)) :=
            infEDist_le_edist_add_infEDist
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
            gcongr
            · rw [edist_dist, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
                Real.norm_eq_abs, Real.norm_eq_abs, he, mul_one, abs_of_nonneg hs.1]
              exact ENNReal.ofReal_le_ofReal
                ((mul_le_of_le_one_left (abs_nonneg t) hs.2).trans htr.le)
            · exact mem_cthickening_iff.mp ((closure_thickening_subset_cthickening r _) hx)
        _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr.le hr.le, two_mul]
    have hel := W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le (by simp) h e t hUc subset_rfl hseg
    have hinner : eLpNorm (fun x ↦ ⟪e, W1p.gradient h x⟫_ℝ) 2 (m.restrict (Ω : Set E)) ≤
        eLpNorm (W1p.gradient h : E → E) 2 (m.restrict (Ω : Set E)) := by
      refine eLpNorm_mono_ae (aestronglyMeasurable_const.inner
        (Lp.aestronglyMeasurable (W1p.gradient h))) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm e _).trans (by rw [he, one_mul])
    have hval_le : ‖W1p.value Dh‖ ≤ ‖W1p.gradient h‖ := by
      have h1 : eLpNorm (W1p.value Dh : E → ℝ) 2 (m.restrict (U : Set E)) ≤
          eLpNorm (W1p.gradient h : E → E) 2 (m.restrict (Ω : Set E)) := by
        rw [eLpNorm_congr_ae (W1p.value_differenceQuotient_ae hUΩ e t hUt h)]
        exact (eLpNorm_mono_measure _ (Measure.restrict_mono subset_closure le_rfl)).trans
          (hel.trans hinner)
      rw [Lp.norm_def, Lp.norm_def]; exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h1
    rw [W1p.integral_value_sq_eq_norm_value_sq Dh]; exact pow_le_pow_left₀ (norm_nonneg _) hval_le 2
  have hV_le_U : ∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m ≤
      ∫ x in (U : Set E), (η x) ^ 2 * ‖Q x‖ ^ 2 ∂m := by
    calc ∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m
        = ∫ x in (V : Set E), (η x) ^ 2 * ‖Q x‖ ^ 2 ∂m := by
          refine setIntegral_congr_fun V.isOpen.measurableSet fun x hx ↦ ?_
          rw [interior_subset (hη_one (subset_closure hx))]; ring
      _ ≤ ∫ x in (U : Set E), (η x) ^ 2 * ‖Q x‖ ^ 2 ∂m :=
          setIntegral_mono_set hηQ_sq (Eventually.of_forall fun x ↦ by positivity)
            (subset_closure.trans (self_subset_thickening hr _)).eventuallySubset
  have hsq_C : ∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m ≤ C ^ 2 := by
    have h1 : (α_lo / 4) * ∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m ≤
        (8 * Λ_hi ^ 2 * M ^ 2 / α_lo + α_lo * M ^ 2) * ‖W1p.gradient h‖ ^ 2 +
        (2 / α_lo) * ‖hf.toLp f‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hV_le_U (by positivity)).trans (hint_le.trans (by gcongr))
    have h2 : ∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m ≤
        (4 / α_lo) * ((8 * Λ_hi ^ 2 * M ^ 2 / α_lo + α_lo * M ^ 2) * ‖W1p.gradient h‖ ^ 2 +
          (2 / α_lo) * ‖hf.toLp f‖ ^ 2) :=
      ((le_div_iff₀' (by positivity : 0 < α_lo / 4)).mpr h1).trans_eq (by field_simp [hα_lo.ne'])
    exact h2.trans_eq (Real.sq_sqrt (by positivity)).symm
  have hQ_memV : MemLp Q 2 (m.restrict (V : Set E)) :=
    ((Lp.memLp (W1p.gradient Dh)).ae_eq hQ_ae).mono_measure
      (Measure.restrict_mono (subset_closure.trans (self_subset_thickening hr _)) le_rfl)
  rw [show eLpNorm Q 2 (m.restrict (V : Set E)) =
      ENNReal.ofReal (Real.sqrt (∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m)) by
    have hnorm : ‖hQ_memV.toLp Q‖ = Real.sqrt (∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m) := by
      have hsq : ∫ x in (V : Set E), ‖hQ_memV.toLp Q x‖ ^ 2 ∂m = ‖hQ_memV.toLp Q‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)
      have heq : ∫ x in (V : Set E), ‖hQ_memV.toLp Q x‖ ^ 2 ∂m = ∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m :=
        integral_congr_ae (hQ_memV.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [← heq, hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [← hnorm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact (eLpNorm_congr_ae hQ_memV.coeFn_toLp).symm]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _, hsq_C⟩)

private lemma exists_weakLineDeriv_grad_coord_of_inhomog {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω V : Opens E} (w : RadialEllipticWeight)
    {h : W1p m Ω 2} {f : E → ℝ} (hf : MemLp f 2 (m.restrict (Ω : Set E)))
    (hh : ∀ φ : W1p0 m Ω 2,
      ∫ x in (Ω : Set E), ⟪w.flux (W1p.gradient h x), W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ ∂m =
      ∫ x in (Ω : Set E), f x * W1p.value (φ : W1p m Ω 2) x ∂m)
    (hVc : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ (Ω : Set E))
    (e v : E) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) :
    ∃ g : Lp ℝ 2 (m.restrict (V : Set E)),
      HasWeakLineDerivOn m V (fun x ↦ ⟪W1p.gradient h x, v⟫_ℝ) g e := by
  obtain ⟨C, hC0, r, hr, h2r, hbound⟩ := exists_nirenberg_bound_of_inhomog w hf hh hVc hVΩ e he
  have hV_sub : (V : Set E) ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  have hloc : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient h x, v⟫_ℝ) (V : Set E) m :=
    (((W1p.hasWeakFDerivOn h).hasWeakLineDerivOn v).locallyIntegrableOn_deriv.mono_set
      hV_sub).congr (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])
  obtain ⟨g, -, hwd⟩ := exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
      hloc e hC0 fun K hKV _ ↦ by
    refine Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr),
      self_mem_nhdsWithin] with t ht ht0
    have htr : |t| < r := by simpa [Real.dist_eq] using ht
    have hpt : ∀ x, ‖t⁻¹ * (⟪W1p.gradient h (x + t • e), v⟫_ℝ - ⟪W1p.gradient h x, v⟫_ℝ)‖ ≤
        ‖t⁻¹ • (W1p.gradient h (x + t • e) - W1p.gradient h x)‖ := fun x ↦ by
      have heq : t⁻¹ * (⟪W1p.gradient h (x + t • e), v⟫_ℝ - ⟪W1p.gradient h x, v⟫_ℝ) =
          ⟪t⁻¹ • (W1p.gradient h (x + t • e) - W1p.gradient h x), v⟫_ℝ := by
        rw [inner_smul_left, inner_sub_left]; simp
      rw [heq, Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (by rw [hv, mul_one])
    have hmeas : AEStronglyMeasurable
        (fun x ↦ t⁻¹ * (⟪W1p.gradient h (x + t • e), v⟫_ℝ - ⟪W1p.gradient h x, v⟫_ℝ))
        (m.restrict K) := by
      have hKt : MapsTo (· + t • e) (V : Set E) (Ω : Set E) := fun x hx ↦
        h2r (mem_cthickening_of_dist_le (x + t • e) x (2 * r) (closure (V : Set E))
          (subset_closure hx)
          (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he, mul_one]
              linarith))
      have h1 := ((Lp.memLp (W1p.gradient h)).comp_add_right_restrict_of_mapsTo
        hKt).aestronglyMeasurable.mono_measure (Measure.restrict_mono hKV le_rfl)
      have h2 := (Lp.aestronglyMeasurable (W1p.gradient h)).mono_measure
        (Measure.restrict_mono (hKV.trans hV_sub) le_rfl)
      exact (((h1.inner aestronglyMeasurable_const).sub
        (h2.inner aestronglyMeasurable_const)).const_mul t⁻¹)
    exact (eLpNorm_mono_ae hmeas (Eventually.of_forall hpt)).trans
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hKV le_rfl)).trans (hbound t ht0 htr))
  exact ⟨g, hwd⟩

private lemma memLp_smul_const_two {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure E} {f : E → ℝ} (hf : MemLp f 2 μ) (v : E) :
    MemLp (fun x ↦ f x • v) 2 μ := by
  simpa [Function.comp_def] using (ContinuousLinearMap.toSpanSingleton ℝ v).comp_memLp' hf

/-- Interior `W^{2,2}(V)` Nirenberg regularity for weak solutions of `-div (w.flux (∇u)) = f`
with any `RadialEllipticWeight` `w` on any compactly contained open subdomain `V ⊂⊂ Ω`:
each partial derivative `(∇u)_j` admits a Sobolev representative `d j ∈ W^{1,2}(V)`,
and the weak Hessian `(∇(d j))_i = (∇(d i))_j` is symmetric a.e. on `V`. -/
theorem inhomog_nirenberg_w22 {N : ℕ} {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω V : Opens (EuclideanSpace ℝ (Fin N))}
    (w : RadialEllipticWeight) {u : W1p m Ω 2} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : MemLp f 2 (m.restrict (Ω : Set _)))
    (hweq : ∀ φ : W1p0 m Ω 2,
      ∫ x in (Ω : Set _), ⟪w.flux (W1p.gradient u x), W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ ∂m =
      ∫ x in (Ω : Set _), f x * W1p.value (φ : W1p m Ω 2) x ∂m)
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ d : Fin N → W1p m V 2,
      (∀ j : Fin N, W1p.value (d j) =ᵐ[m.restrict (V : Set _)] fun x ↦ W1p.gradient u x j) ∧
      (∀ i j : Fin N, ∀ᵐ x ∂m.restrict (V : Set _),
        W1p.gradient (d j) x i = W1p.gradient (d i) x j) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    subset_closure.trans hVΩ
  have hinner_coord : ∀ (ξ : EuclideanSpace ℝ (Fin N)) (j : Fin N), ⟪ξ, b j⟫_ℝ = ξ j := fun ξ j ↦ by
    simp [b, EuclideanSpace.basisFun_apply, PiLp.inner_apply, RCLike.inner_apply]
  have hpart : ∀ j : Fin N, ∃ dj : W1p m V 2,
      W1p.value dj =ᵐ[m.restrict (V : Set _)] (fun x ↦ W1p.gradient u x j) ∧
      HasWeakLineDerivOn m V (W1p.value u) (W1p.value dj) (b j) := by
    intro j
    choose g hg_wd using fun i : Fin N ↦
      exists_weakLineDeriv_grad_coord_of_inhomog w hf hweq hVc hVΩ (b j) (b i)
        (b.orthonormal.1 j) (b.orthonormal.1 i)
    have hval_mem : MemLp (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ) 2 (m.restrict (V : Set _)) :=
      ((innerSL ℝ (b j)).comp_memLp' ((Lp.memLp (W1p.gradient u)).mono_measure
        (Measure.restrict_mono hV_sub le_rfl))).ae_eq
        (Eventually.of_forall fun x ↦ by
          rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm])
    have hgrad_mem : MemLp (fun x ↦ ∑ i : Fin N, g i x • b i) 2 (m.restrict (V : Set _)) :=
      memLp_finsetSum Finset.univ fun i _ ↦ memLp_smul_const_two (Lp.memLp (g i)) (b i)
    have hwd_d : HasWeakFDerivOn m V (hval_mem.toLp _)
        (fun x ↦ innerSL ℝ (hgrad_mem.toLp _ x)) := by
      have hwd_raw : HasWeakFDerivOn m V (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ)
          (fun x ↦ innerSL ℝ (∑ i : Fin N, g i x • b i)) := by
        have hloc_j : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ) (V : Set _) m :=
          (((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv.mono_set
            hV_sub).congr (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])
        refine b.toBasis.hasWeakFDerivOn_of_forall hloc_j fun i ↦ ?_
        have hcoeff : ∀ x, innerSL ℝ (∑ k : Fin N, g k x • b k) (b i) = g i x := fun x ↦ by
          simp [innerSL_apply_apply, b.inner_eq_ite]
        simp only [OrthonormalBasis.coe_toBasis, hcoeff]
        have hwd_b (k : Fin N) : HasWeakLineDerivOn m V (W1p.value u)
            (fun x ↦ ⟪W1p.gradient u x, b k⟫_ℝ) (b k) :=
          (((W1p.hasWeakFDerivOn u).mono hV_sub).hasWeakLineDerivOn (b k)).congr_ae_deriv
            (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])
        exact (hwd_b i).comm (hg_wd i) (hwd_b j)
      exact (hwd_raw.congr_ae hval_mem.coeFn_toLp.symm).congr_ae_deriv
        (hgrad_mem.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    let dj : W1p m V 2 := W1p.mk (hval_mem.toLp _) (hgrad_mem.toLp _) hwd_d
    have hdj_val : W1p.value dj =ᵐ[m.restrict (V : Set _)] fun x ↦ W1p.gradient u x j := by
      rw [W1p.value_mk]
      exact hval_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, hinner_coord]
    have hdj_wd : HasWeakLineDerivOn m V (W1p.value u) (W1p.value dj) (b j) :=
      ((((W1p.hasWeakFDerivOn u).mono hV_sub).hasWeakLineDerivOn (b j)).congr_ae_deriv
        (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply, hinner_coord])).congr_ae_deriv
        hdj_val.symm
    exact ⟨dj, hdj_val, hdj_wd⟩
  choose d hd_val hd_wd using hpart
  refine ⟨d, hd_val, fun i j ↦ ?_⟩
  have hwd (a c : Fin N) :
      HasWeakLineDerivOn m V (W1p.value (d a)) (fun x ↦ W1p.gradient (d a) x c) (b c) :=
    ((W1p.hasWeakFDerivOn (d a)).hasWeakLineDerivOn (b c)).congr_ae_deriv
      (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply, hinner_coord])
  exact (hwd j i).ae_eq ((hd_wd i).comm (hwd i j) (hd_wd j))

end PaperLib.Analysis.PDE

end
