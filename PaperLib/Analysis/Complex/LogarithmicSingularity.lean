/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.ChordalMetric
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Smooth Functions and Logarithmic Singularities on the Riemann Sphere

This module defines smooth ($C^\infty$) real-valued functions on the Riemann sphere `OnePoint ℂ`
using its standard affine and inverted charts (`OnePoint.affineChart` and `OnePoint.invChart`),
defines logarithmic singularities at finite points and at $\infty$, introduces the spherical
logarithmic kernel `Complex.sphericalLogKernel` and spherical Green function
`Complex.sphereGreenFunction`, and proves the decomposition characterization of functions with
finitely many logarithmic singularities into a globally smooth function plus a finite linear
combination of spherical logarithmic kernels.

## Main declarations

* `Complex.IsSmoothOnOnePoint`, `Complex.IsSmoothOnePoint`: $C^\infty$ smoothness on open
  subsets and on all of `OnePoint ℂ`.
* `Complex.HasLogarithmicSingularityAt`, `Complex.HasLogarithmicSingularities`: local and
  global specifications of logarithmic singularities on `OnePoint ℂ`.
* `Complex.sphericalLogKernel`, `Complex.sphereGreenFunction`: the spherical logarithmic kernel
  $\log d_{\chi}(p, q)$ and normalized Green kernel $-\frac{1}{2} - \log d_{\chi}(p, q)$.
* `Complex.log_norm_sub_eq_sphericalLogKernel`, `Complex.isSmoothOnOnePoint_sphericalLogKernel`,
  `Complex.hasLogarithmicSingularities_sphericalLogKernel`: planar-to-chordal logarithmic bridge
  and single-pole singularity theorem.
* `Complex.hasLogarithmicSingularities_iff_exists_smooth_add_sum`: decomposition of functions
  with finitely many logarithmic singularities as $h + \sum_i c_i \log d_{\chi}(p_i, \cdot)$
  with $h$ globally smooth on `OnePoint ℂ`.
* `Complex.IsSmoothOnePoint.continuous`, `Complex.IsSmoothOnePoint.bddAbove_abs`,
  `Complex.IsSmoothOnePoint.exists_chordalDist_lipschitz`: continuity, uniform boundedness,
  and chordal Lipschitz regularity of smooth functions on `OnePoint ℂ`.
* `Complex.memLp_sphericalLogKernel`, `Complex.integrable_sphericalLogKernel`: finite-exponent
  $L^q$ and $L^1$ integrability of `Complex.sphericalLogKernel` under
  `Complex.sphericalMeasure`.
* `Complex.hasLogarithmicSingularities_log_norm`: witness showing that $\log \|w\|$ on
  `OnePoint ℂ` has logarithmic singularities at $0$ and $\infty$ with weights $1$ and $-1$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal OnePoint Real

namespace Complex

private lemma continuous_invChart_symm :
    Continuous (OnePoint.invChart.symm : ℂ → OnePoint ℂ) :=
  continuousOn_univ.mp <| by
    rw [← OnePoint.invChart_target]
    exact OnePoint.invChart.continuousOn_symm

/-! ### Smooth functions on `OnePoint ℂ` -/

/-- A function `f : OnePoint ℂ → ℝ` is smooth ($C^\infty$) on `U ⊆ OnePoint ℂ` if its affine
chart expression `z ↦ f z` is $C^\infty$ on `{z : ℂ | (z : OnePoint ℂ) ∈ U}`, and when
`∞ ∈ U`, its inverted-chart expression `z ↦ f (OnePoint.invChart.symm z)` is $C^\infty$ at
`0`. -/
def IsSmoothOnOnePoint (f : OnePoint ℂ → ℝ) (U : Set (OnePoint ℂ)) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ f z) {z : ℂ | (z : OnePoint ℂ) ∈ U} ∧
    ((∞ : OnePoint ℂ) ∈ U →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ f (OnePoint.invChart.symm z)) 0)

/-- Definitional unfolding of `Complex.IsSmoothOnOnePoint`. -/
theorem isSmoothOnOnePoint_def (f : OnePoint ℂ → ℝ) (U : Set (OnePoint ℂ)) :
    IsSmoothOnOnePoint f U =
      (ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ f z) {z : ℂ | (z : OnePoint ℂ) ∈ U} ∧
        ((∞ : OnePoint ℂ) ∈ U →
          ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ f (OnePoint.invChart.symm z)) 0)) := (rfl)

/-- Characterization of `Complex.IsSmoothOnOnePoint`. -/
@[simp]
theorem isSmoothOnOnePoint_iff (f : OnePoint ℂ → ℝ) (U : Set (OnePoint ℂ)) :
    IsSmoothOnOnePoint f U ↔
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ f z) {z : ℂ | (z : OnePoint ℂ) ∈ U} ∧
        ((∞ : OnePoint ℂ) ∈ U →
          ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ f (OnePoint.invChart.symm z)) 0) := (Iff.rfl)

/-- A function `f : OnePoint ℂ → ℝ` is globally smooth ($C^\infty$) on `OnePoint ℂ` if it is
smooth on `Set.univ`. -/
def IsSmoothOnePoint (f : OnePoint ℂ → ℝ) : Prop :=
  IsSmoothOnOnePoint f Set.univ

/-- Definitional unfolding of `Complex.IsSmoothOnePoint`. -/
theorem isSmoothOnePoint_def (f : OnePoint ℂ → ℝ) :
    IsSmoothOnePoint f = IsSmoothOnOnePoint f Set.univ := (rfl)

/-- Characterization of `Complex.IsSmoothOnePoint`. -/
@[simp]
theorem isSmoothOnePoint_iff (f : OnePoint ℂ → ℝ) :
    IsSmoothOnePoint f ↔
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ f z) Set.univ ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ f (OnePoint.invChart.symm z)) 0 := by
  simp [isSmoothOnePoint_def]

/-- Monotonicity of `Complex.IsSmoothOnOnePoint` under subset inclusion. -/
theorem IsSmoothOnOnePoint.mono {f : OnePoint ℂ → ℝ} {U V : Set (OnePoint ℂ)}
    (hf : IsSmoothOnOnePoint f V) (hUV : U ⊆ V) : IsSmoothOnOnePoint f U := by
  rw [isSmoothOnOnePoint_iff] at hf ⊢
  exact ⟨hf.1.mono fun _ hz ↦ hUV hz, fun hinf ↦ hf.2 (hUV hinf)⟩

/-- Congruence of `Complex.IsSmoothOnOnePoint` on an open set. -/
theorem IsSmoothOnOnePoint.congr_of_isOpen {f g : OnePoint ℂ → ℝ} {U : Set (OnePoint ℂ)}
    (hUo : IsOpen U) (hf : IsSmoothOnOnePoint f U) (hfg : ∀ q ∈ U, g q = f q) :
    IsSmoothOnOnePoint g U := by
  rw [isSmoothOnOnePoint_iff] at hf ⊢
  refine ⟨hf.1.congr fun z hz ↦ hfg _ hz, fun hinf ↦ ?_⟩
  have hnhds : {z : ℂ | OnePoint.invChart.symm z ∈ U} ∈ 𝓝 (0 : ℂ) := by
    refine (hUo.preimage continuous_invChart_symm).mem_nhds ?_
    simpa [OnePoint.invChart_symm_zero] using hinf
  refine (hf.2 hinf).congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with z hz
  exact hfg _ hz

/-- A globally smooth function on `OnePoint ℂ` is smooth on every subset. -/
theorem IsSmoothOnePoint.isSmoothOnOnePoint {f : OnePoint ℂ → ℝ} (hf : IsSmoothOnePoint f)
    (U : Set (OnePoint ℂ)) : IsSmoothOnOnePoint f U := by
  rw [isSmoothOnePoint_def] at hf
  exact hf.mono (subset_univ U)

/-- Constant functions are smooth on any subset of `OnePoint ℂ`. -/
theorem isSmoothOnOnePoint_const (a : ℝ) (U : Set (OnePoint ℂ)) :
    IsSmoothOnOnePoint (fun _ ↦ a) U := by
  rw [isSmoothOnOnePoint_iff]
  exact ⟨contDiffOn_const, fun _ ↦ contDiffAt_const⟩

/-- Constant functions are globally smooth on `OnePoint ℂ`. -/
theorem isSmoothOnePoint_const (a : ℝ) : IsSmoothOnePoint (fun _ ↦ a) :=
  isSmoothOnOnePoint_const a Set.univ

/-- Sum of smooth functions on `U ⊆ OnePoint ℂ` is smooth on `U`. -/
theorem IsSmoothOnOnePoint.add {f g : OnePoint ℂ → ℝ} {U : Set (OnePoint ℂ)}
    (hf : IsSmoothOnOnePoint f U) (hg : IsSmoothOnOnePoint g U) :
    IsSmoothOnOnePoint (fun q ↦ f q + g q) U := by
  rw [isSmoothOnOnePoint_iff] at hf hg ⊢
  exact ⟨hf.1.add hg.1, fun hinf ↦ (hf.2 hinf).add (hg.2 hinf)⟩

/-- Difference of smooth functions on `U ⊆ OnePoint ℂ` is smooth on `U`. -/
theorem IsSmoothOnOnePoint.sub {f g : OnePoint ℂ → ℝ} {U : Set (OnePoint ℂ)}
    (hf : IsSmoothOnOnePoint f U) (hg : IsSmoothOnOnePoint g U) :
    IsSmoothOnOnePoint (fun q ↦ f q - g q) U := by
  rw [isSmoothOnOnePoint_iff] at hf hg ⊢
  exact ⟨hf.1.sub hg.1, fun hinf ↦ (hf.2 hinf).sub (hg.2 hinf)⟩

/-- Scalar multiple of a smooth function on `U ⊆ OnePoint ℂ` is smooth on `U`. -/
theorem IsSmoothOnOnePoint.smul {f : OnePoint ℂ → ℝ} {U : Set (OnePoint ℂ)} (a : ℝ)
    (hf : IsSmoothOnOnePoint f U) :
    IsSmoothOnOnePoint (fun q ↦ a * f q) U := by
  rw [isSmoothOnOnePoint_iff] at hf ⊢
  exact ⟨contDiffOn_const.mul hf.1, fun hinf ↦ contDiffAt_const.mul (hf.2 hinf)⟩

/-- Sum of globally smooth functions on `OnePoint ℂ` is globally smooth. -/
theorem IsSmoothOnePoint.add {f g : OnePoint ℂ → ℝ}
    (hf : IsSmoothOnePoint f) (hg : IsSmoothOnePoint g) :
    IsSmoothOnePoint (fun q ↦ f q + g q) :=
  IsSmoothOnOnePoint.add hf hg

/-- Difference of globally smooth functions on `OnePoint ℂ` is globally smooth. -/
theorem IsSmoothOnePoint.sub {f g : OnePoint ℂ → ℝ}
    (hf : IsSmoothOnePoint f) (hg : IsSmoothOnePoint g) :
    IsSmoothOnePoint (fun q ↦ f q - g q) :=
  IsSmoothOnOnePoint.sub hf hg

/-- Scalar multiple of a globally smooth function on `OnePoint ℂ` is globally smooth. -/
theorem IsSmoothOnePoint.smul {f : OnePoint ℂ → ℝ} (a : ℝ) (hf : IsSmoothOnePoint f) :
    IsSmoothOnePoint (fun q ↦ a * f q) :=
  IsSmoothOnOnePoint.smul a hf

/-! ### Logarithmic singularities on `OnePoint ℂ` -/

/-- A function `f : OnePoint ℂ → ℝ` has a logarithmic singularity of weight `c` at
`p : OnePoint ℂ` if in the local affine or inverted chart around `p`, `f - c * log ‖·‖`
agrees on a punctured neighborhood with a smooth ($C^\infty$) function. -/
def HasLogarithmicSingularityAt (f : OnePoint ℂ → ℝ) (p : OnePoint ℂ) (c : ℝ) : Prop :=
  OnePoint.rec
    (∃ U, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∃ g : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
      ∀ z ∈ U \ {0}, f ((z⁻¹ : ℂ) : OnePoint ℂ) - c * Real.log ‖z‖ = g z)
    (fun z₀ ↦ ∃ U, IsOpen U ∧ z₀ ∈ U ∧ ∃ g : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
      ∀ z ∈ U \ {z₀}, f z - c * Real.log ‖z - z₀‖ = g z)
    p

/-- Definitional unfolding of `Complex.HasLogarithmicSingularityAt`. -/
theorem hasLogarithmicSingularityAt_def (f : OnePoint ℂ → ℝ) (p : OnePoint ℂ) (c : ℝ) :
    HasLogarithmicSingularityAt f p c =
      OnePoint.rec
        (∃ U, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∃ g : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
          ∀ z ∈ U \ {0}, f ((z⁻¹ : ℂ) : OnePoint ℂ) - c * Real.log ‖z‖ = g z)
        (fun z₀ ↦ ∃ U, IsOpen U ∧ z₀ ∈ U ∧ ∃ g : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
          ∀ z ∈ U \ {z₀}, f z - c * Real.log ‖z - z₀‖ = g z)
        p := (rfl)

/-- Characterization of `Complex.HasLogarithmicSingularityAt` at `∞`. -/
@[simp]
theorem hasLogarithmicSingularityAt_infty_iff (f : OnePoint ℂ → ℝ) (c : ℝ) :
    HasLogarithmicSingularityAt f (∞ : OnePoint ℂ) c ↔
      ∃ U, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∃ g : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
        ∀ z ∈ U \ {0}, f ((z⁻¹ : ℂ) : OnePoint ℂ) - c * Real.log ‖z‖ = g z := (Iff.rfl)

/-- Characterization of `Complex.HasLogarithmicSingularityAt` at a finite point `z₀ : ℂ`. -/
@[simp]
theorem hasLogarithmicSingularityAt_coe_iff (f : OnePoint ℂ → ℝ) (z₀ : ℂ) (c : ℝ) :
    HasLogarithmicSingularityAt f (z₀ : OnePoint ℂ) c ↔
      ∃ U, IsOpen U ∧ z₀ ∈ U ∧ ∃ g : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
        ∀ z ∈ U \ {z₀}, f z - c * Real.log ‖z - z₀‖ = g z := (Iff.rfl)

/-- A function `f : OnePoint ℂ → ℝ` has logarithmic singularities at distinct poles `p` with
nonzero weights `c` if `f` is smooth away from `Set.range p` and has a logarithmic singularity
of weight `c i` at each `p i`. -/
def HasLogarithmicSingularities {k : ℕ} (p : Fin k → OnePoint ℂ) (c : Fin k → ℝ)
    (f : OnePoint ℂ → ℝ) : Prop :=
  Function.Injective p ∧ (∀ i, c i ≠ 0) ∧ IsSmoothOnOnePoint f (Set.range p)ᶜ ∧
    ∀ i, HasLogarithmicSingularityAt f (p i) (c i)

/-- Definitional unfolding of `Complex.HasLogarithmicSingularities`. -/
theorem hasLogarithmicSingularities_def {k : ℕ} (p : Fin k → OnePoint ℂ) (c : Fin k → ℝ)
    (f : OnePoint ℂ → ℝ) :
    HasLogarithmicSingularities p c f =
      (Function.Injective p ∧ (∀ i, c i ≠ 0) ∧ IsSmoothOnOnePoint f (Set.range p)ᶜ ∧
        ∀ i, HasLogarithmicSingularityAt f (p i) (c i)) := (rfl)

/-- Characterization of `Complex.HasLogarithmicSingularities`. -/
@[simp]
theorem hasLogarithmicSingularities_iff {k : ℕ} (p : Fin k → OnePoint ℂ) (c : Fin k → ℝ)
    (f : OnePoint ℂ → ℝ) :
    HasLogarithmicSingularities p c f ↔
      Function.Injective p ∧ (∀ i, c i ≠ 0) ∧ IsSmoothOnOnePoint f (Set.range p)ᶜ ∧
        ∀ i, HasLogarithmicSingularityAt f (p i) (c i) := (Iff.rfl)

/-! ### Spherical logarithmic kernel and Green function -/

/-- Spherical logarithmic kernel $\log d_{\chi}(p, q)$ on `OnePoint ℂ`. -/
noncomputable def sphericalLogKernel (p q : OnePoint ℂ) : ℝ :=
  Real.log (onePointChordalDist p q)

/-- Definitional unfolding of `Complex.sphericalLogKernel`. -/
theorem sphericalLogKernel_def :
    sphericalLogKernel = fun p q : OnePoint ℂ ↦ Real.log (onePointChordalDist p q) := (rfl)

/-- Pointwise evaluation formula for `Complex.sphericalLogKernel`. -/
@[simp]
theorem sphericalLogKernel_apply (p q : OnePoint ℂ) :
    sphericalLogKernel p q = Real.log (onePointChordalDist p q) := (rfl)

/-- Symmetry of `Complex.sphericalLogKernel`. -/
theorem sphericalLogKernel_comm (p q : OnePoint ℂ) :
    sphericalLogKernel p q = sphericalLogKernel q p := by
  simp only [sphericalLogKernel_apply, onePointChordalDist_comm]

/-- On the diagonal, `Complex.sphericalLogKernel p p` vanishes (`Real.log 0 = 0`). -/
theorem sphericalLogKernel_self (p : OnePoint ℂ) :
    sphericalLogKernel p p = 0 := by
  simp only [sphericalLogKernel_apply, onePointChordalDist_self, Real.log_zero]

/-- `Complex.sphericalLogKernel` is everywhere nonpositive because `onePointChordalDist p q ≤ 1`. -/
theorem sphericalLogKernel_nonpos (p q : OnePoint ℂ) :
    sphericalLogKernel p q ≤ 0 := by
  rw [sphericalLogKernel_apply]
  rcases eq_or_lt_of_le (onePointChordalDist_nonneg p q) with h0 | hpos
  · simp [← h0]
  · exact Real.log_nonpos hpos.le (onePointChordalDist_le_one p q)

/-- Measurability of `fun z : ℂ ↦ sphericalLogKernel p z`. -/
theorem measurable_sphericalLogKernel_coe (p : OnePoint ℂ) :
    Measurable (fun z : ℂ ↦ sphericalLogKernel p z) := by
  simp_rw [sphericalLogKernel_comm p _, sphericalLogKernel_apply]
  exact Real.measurable_log.comp (measurable_chordalDist_coe p)

/-- Normalized spherical Green function $-\frac{1}{2} - \log d_{\chi}(p, q)$ on `OnePoint ℂ`. -/
noncomputable def sphereGreenFunction (p q : OnePoint ℂ) : ℝ :=
  -(1 / 2 : ℝ) - sphericalLogKernel p q

/-- Definitional unfolding of `Complex.sphereGreenFunction`. -/
theorem sphereGreenFunction_def :
    sphereGreenFunction = fun p q : OnePoint ℂ ↦ -(1 / 2 : ℝ) - sphericalLogKernel p q := (rfl)

/-- Pointwise evaluation formula for `Complex.sphereGreenFunction`. -/
@[simp]
theorem sphereGreenFunction_apply (p q : OnePoint ℂ) :
    sphereGreenFunction p q = -(1 / 2 : ℝ) - sphericalLogKernel p q := (rfl)

/-- Symmetry of `Complex.sphereGreenFunction`. -/
theorem sphereGreenFunction_comm (p q : OnePoint ℂ) :
    sphereGreenFunction p q = sphereGreenFunction q p := by
  simp only [sphereGreenFunction_apply, sphericalLogKernel_comm]

/-! ### Planar-chordal bridge and smoothness of `sphericalLogKernel` -/

private lemma contDiff_norm_sq : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ ‖z‖ ^ 2) := by
  have hre : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ z.im) := Complex.imCLM.contDiff
  have heq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 := by
    ext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [heq]
  exact (hre.pow 2).add (him.pow 2)

private lemma contDiff_half_log_one_add_norm_sq :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2)) := by
  refine contDiff_const.mul ((contDiff_const.add contDiff_norm_sq).log fun z ↦ ?_)
  positivity

private lemma sphericalLogKernel_infty_coe (z : ℂ) :
    sphericalLogKernel ∞ (z : OnePoint ℂ) = -(1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2) := by
  have hz : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [sphericalLogKernel_apply, onePointChordalDist_comm, chordalDist_coe_infty, one_div,
    Real.log_inv, Real.log_sqrt hz.le]
  ring

private lemma sphericalLogKernel_infty_inv {z : ℂ} (hz : z ≠ 0) :
    sphericalLogKernel ∞ ((z⁻¹ : ℂ) : OnePoint ℂ) =
      Real.log ‖z‖ - (1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2) := by
  have h1z : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [sphericalLogKernel_infty_coe, norm_inv, inv_pow,
    show 1 + (‖z‖ ^ 2)⁻¹ = (1 + ‖z‖ ^ 2) / (‖z‖ ^ 2) by
      field_simp [hnz.ne']; ring,
    Real.log_div h1z.ne' (pow_ne_zero 2 hnz.ne'), Real.log_pow]
  push_cast
  ring

private lemma chordalDist_coe_invChart_symm (z₀ w : ℂ) :
    onePointChordalDist (z₀ : OnePoint ℂ) (OnePoint.invChart.symm w) =
      ‖1 - w * z₀‖ / (Real.sqrt (1 + ‖z₀‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) := by
  by_cases hw : w = 0
  · subst hw
    rw [OnePoint.invChart_symm_zero, chordalDist_coe_infty]
    simp
  · rw [OnePoint.invChart_symm_of_ne_zero hw, chordalDist_coe_coe]
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1w : 0 < 1 + ‖w‖ ^ 2 := by positivity
    have hnorm : ‖z₀ - w⁻¹‖ = ‖1 - w * z₀‖ / ‖w‖ := by
      rw [show z₀ - w⁻¹ = -(1 - w * z₀) / w by field_simp [hw]; ring,
        norm_div, norm_neg]
    have hsqrt : Real.sqrt (1 + ‖w⁻¹‖ ^ 2) = Real.sqrt (1 + ‖w‖ ^ 2) / ‖w‖ := by
      rw [norm_inv, inv_pow, show 1 + (‖w‖ ^ 2)⁻¹ = (1 + ‖w‖ ^ 2) / ‖w‖ ^ 2 by
        field_simp [hnw.ne']; ring, Real.sqrt_div h1w.le, Real.sqrt_sq hnw.le]
    rw [hnorm, hsqrt]
    field_simp [hnw.ne']

private lemma sphericalLogKernel_coe_invChart_symm {z₀ w : ℂ} (hwz : 1 - w * z₀ ≠ 0) :
    sphericalLogKernel (z₀ : OnePoint ℂ) (OnePoint.invChart.symm w) =
      (1 / 2 : ℝ) * Real.log (‖1 - w * z₀‖ ^ 2) -
        (1 / 2 : ℝ) * Real.log (1 + ‖z₀‖ ^ 2) -
        (1 / 2 : ℝ) * Real.log (1 + ‖w‖ ^ 2) := by
  have hn : 0 < ‖1 - w * z₀‖ := norm_pos_iff.mpr hwz
  have h1z : 0 < 1 + ‖z₀‖ ^ 2 := by positivity
  have h1w : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [sphericalLogKernel_apply, chordalDist_coe_invChart_symm,
    Real.log_div hn.ne' (mul_pos (Real.sqrt_pos.mpr h1z) (Real.sqrt_pos.mpr h1w)).ne',
    Real.log_mul (Real.sqrt_pos.mpr h1z).ne' (Real.sqrt_pos.mpr h1w).ne',
    Real.log_sqrt h1z.le, Real.log_sqrt h1w.le, Real.log_pow]
  push_cast
  ring

/-- Planar-to-chordal logarithmic bridge: for `w ≠ z`,
$\log \|w - z\| = \log d_{\chi}(z, w) - \log d_{\chi}(\infty, w) +
\frac{1}{2}\log(1 + \|z\|^2)$. -/
theorem log_norm_sub_eq_sphericalLogKernel (z w : ℂ) (hwz : w ≠ z) :
    Real.log ‖w - z‖ =
      sphericalLogKernel z w - sphericalLogKernel ∞ w +
        (1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2) := by
  have hd_zw : 0 < onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) :=
    chordalDist_pos_of_ne hwz.symm
  have hd_z : 0 < onePointChordalDist (z : OnePoint ℂ) (∞ : OnePoint ℂ) := chordalDist_infty_pos z
  have hd_w : 0 < onePointChordalDist (w : OnePoint ℂ) (∞ : OnePoint ℂ) := chordalDist_infty_pos w
  have hz1 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [norm_sub_rev, norm_sub_eq_chordalDist_div,
    Real.log_div hd_zw.ne' (mul_pos hd_z hd_w).ne',
    Real.log_mul hd_z.ne' hd_w.ne',
    chordalDist_coe_infty z, one_div, Real.log_inv, Real.log_sqrt hz1.le]
  simp only [sphericalLogKernel_apply, onePointChordalDist_comm (∞ : OnePoint ℂ) (w : OnePoint ℂ)]
  ring

/-- `Complex.sphericalLogKernel p` is smooth ($C^\infty$) away from `p`. -/
theorem isSmoothOnOnePoint_sphericalLogKernel (p : OnePoint ℂ) :
    IsSmoothOnOnePoint (sphericalLogKernel p) ({p}ᶜ) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [isSmoothOnOnePoint_iff]
    refine ⟨?_, fun hinf ↦ absurd rfl hinf⟩
    have hset :
        {z : ℂ | (z : OnePoint ℂ) ∈ ({(∞ : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))} = univ := by
      ext z; simp [OnePoint.coe_ne_infty]
    rw [hset]
    refine (contDiff_half_log_one_add_norm_sq.neg.contDiffOn).congr fun z _ ↦ ?_
    rw [sphericalLogKernel_infty_coe]
    ring
  | coe z₀ =>
    rw [isSmoothOnOnePoint_iff]
    constructor
    · have hset : {z : ℂ | (z : OnePoint ℂ) ∈ ({(z₀ : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))} =
          {z₀}ᶜ := by
        ext z; simp [OnePoint.coe_injective.eq_iff]
      rw [hset]
      let F : ℂ → ℝ := fun z ↦
        (1 / 2 : ℝ) * Real.log (‖z - z₀‖ ^ 2) -
          (1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2) -
          (1 / 2 : ℝ) * Real.log (1 + ‖z₀‖ ^ 2)
      have hF : ContDiffOn ℝ (⊤ : ℕ∞) F ({z₀}ᶜ) := by
        have hterm1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (1 / 2 : ℝ) * Real.log (‖z - z₀‖ ^ 2))
            ({z₀}ᶜ) :=
          contDiffOn_const.mul
            (((contDiff_norm_sq.comp (contDiff_id.sub contDiff_const)).contDiffOn).log
              fun z (hz : z ≠ z₀) ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)))
        exact (hterm1.sub contDiff_half_log_one_add_norm_sq.contDiffOn).sub contDiffOn_const
      refine hF.congr fun z (hz : z ≠ z₀) ↦ ?_
      have hn : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
      have h1z : 0 < 1 + ‖z‖ ^ 2 := by positivity
      have h1z₀ : 0 < 1 + ‖z₀‖ ^ 2 := by positivity
      dsimp only [F]
      rw [sphericalLogKernel_apply, onePointChordalDist_comm (z₀ : OnePoint ℂ) z,
        chordalDist_coe_coe,
        Real.log_div hn.ne' (mul_pos (Real.sqrt_pos.mpr h1z) (Real.sqrt_pos.mpr h1z₀)).ne',
        Real.log_mul (Real.sqrt_pos.mpr h1z).ne' (Real.sqrt_pos.mpr h1z₀).ne',
        Real.log_sqrt h1z.le, Real.log_sqrt h1z₀.le, Real.log_pow]
      push_cast
      ring
    · intro _
      let G : ℂ → ℝ := fun w ↦
        (1 / 2 : ℝ) * Real.log (‖1 - w * z₀‖ ^ 2) -
          (1 / 2 : ℝ) * Real.log (1 + ‖z₀‖ ^ 2) -
          (1 / 2 : ℝ) * Real.log (1 + ‖w‖ ^ 2)
      have haff : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ (1 : ℂ) - w * z₀) := by
        have hmul : ContDiff ℂ (⊤ : ℕ∞) (fun w : ℂ ↦ (1 : ℂ) - w * z₀) :=
          contDiff_const.sub (contDiff_id.mul contDiff_const)
        exact hmul.restrict_scalars ℝ
      have hG : ContDiffAt ℝ (⊤ : ℕ∞) G 0 := by
        have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (‖1 - w * z₀‖ ^ 2)) 0 :=
          contDiffAt_const.mul
            (((contDiff_norm_sq.comp haff).contDiffAt).log (by norm_num))
        have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun _ : ℂ ↦ (1 / 2 : ℝ) * Real.log (1 + ‖z₀‖ ^ 2)) 0 := contDiffAt_const
        simpa only [G] using
          (h1.sub h2).sub contDiff_half_log_one_add_norm_sq.contDiffAt
      refine hG.congr_of_eventuallyEq ?_
      have hopen : IsOpen {w : ℂ | 1 - w * z₀ ≠ 0} :=
        isOpen_ne.preimage haff.continuous
      filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℂ) - 0 * z₀ ≠ 0)] with w hw
      exact sphericalLogKernel_coe_invChart_symm hw

/-- `Complex.sphericalLogKernel p` has a single logarithmic singularity of weight `1` at `p`. -/
theorem hasLogarithmicSingularities_sphericalLogKernel (p : OnePoint ℂ) :
    HasLogarithmicSingularities ![p] ![1] (sphericalLogKernel p) := by
  refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · fin_cases i; exact one_ne_zero
  · simpa [Set.range_const] using isSmoothOnOnePoint_sphericalLogKernel p
  · rw [Fin.fin_one_eq_zero i]
    dsimp only [Matrix.cons_val_zero]
    induction p using OnePoint.rec with
    | infty =>
      rw [hasLogarithmicSingularityAt_infty_iff]
      refine ⟨univ, isOpen_univ, mem_univ _,
        fun z ↦ -(1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2), ?_, fun z hz ↦ ?_⟩
      · exact contDiff_half_log_one_add_norm_sq.neg.contDiffOn.congr fun w _ ↦ by ring
      · rw [sphericalLogKernel_infty_inv hz.2]
        ring
    | coe z₀ =>
      rw [hasLogarithmicSingularityAt_coe_iff]
      refine ⟨univ, isOpen_univ, mem_univ _,
        fun z ↦ sphericalLogKernel ∞ z - (1 / 2 : ℝ) * Real.log (1 + ‖z₀‖ ^ 2), ?_,
        fun z hz ↦ ?_⟩
      · refine (contDiff_half_log_one_add_norm_sq.neg.sub
          (contDiff_const (c := (1 / 2 : ℝ) * Real.log (1 + ‖z₀‖ ^ 2)))).contDiffOn.congr ?_
        intro w _; rw [sphericalLogKernel_infty_coe]; ring
      · rw [log_norm_sub_eq_sphericalLogKernel z₀ z hz.2, one_mul]
        ring

/-! ### Global decomposition characterization -/

private lemma contDiff_invChart_comp {h : OnePoint ℂ → ℝ} (hh : IsSmoothOnePoint h) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ h (OnePoint.invChart.symm w)) := by
  rw [isSmoothOnePoint_iff] at hh
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · subst hw; exact hh.2
  · have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ z⁻¹) w :=
      (contDiffAt_inv ℂ hw).restrict_scalars ℝ
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ h ((z⁻¹ : ℂ) : OnePoint ℂ)) w :=
      (hh.1.contDiffAt univ_mem).comp w hinv
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    rw [OnePoint.invChart_symm_of_ne_zero hz]

private lemma isOpen_avoid_range {k : ℕ} (p : Fin k → OnePoint ℂ) :
    IsOpen ({q : OnePoint ℂ | q ∉ Set.range p}) :=
  (Set.finite_range p).isClosed.isOpen_compl

private lemma isOpen_avoid_others {k : ℕ} (p : Fin k → OnePoint ℂ) (i : Fin k) :
    IsOpen {q : OnePoint ℂ | ∀ j, j ≠ i → q ≠ p j} := by
  have heq : {q : OnePoint ℂ | ∀ j, j ≠ i → q ≠ p j} =
      ⋂ j ∈ Finset.univ.erase i, ({p j}ᶜ : Set (OnePoint ℂ)) := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter, Finset.mem_erase, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h j hj ↦ h j hj.1, fun h j hj ↦ h j ⟨hj, Finset.mem_univ j⟩⟩
  rw [heq]
  exact isOpen_biInter_finset fun j _ ↦ isOpen_compl_singleton

private noncomputable def localExtendAt {k : ℕ} {p : Fin k → OnePoint ℂ} {c : Fin k → ℝ}
    {f : OnePoint ℂ → ℝ} (hf : HasLogarithmicSingularities p c f) (i : Fin k) : ℝ := by
  classical
  exact if hpi : p i = (∞ : OnePoint ℂ) then
    let hsing := (hasLogarithmicSingularityAt_infty_iff f (c i)).mp (hpi ▸ hf.2.2.2 i)
    let g := Classical.choose (Classical.choose_spec hsing).2.2
    g 0 - ∑ j ∈ Finset.univ.erase i, c j * sphericalLogKernel (p j) ∞
  else
    let z₀ := Classical.choose (OnePoint.ne_infty_iff_exists.mp hpi)
    let hsing := (hasLogarithmicSingularityAt_coe_iff f z₀ (c i)).mp
      ((Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp hpi)).symm ▸ hf.2.2.2 i)
    let g := Classical.choose (Classical.choose_spec hsing).2.2
    g z₀ + c i * Real.log (1 + ‖z₀‖ ^ 2) -
      ∑ j ∈ Finset.univ.erase i, c j * sphericalLogKernel (p j) z₀

private lemma localExtendAt_infty {k : ℕ} {p : Fin k → OnePoint ℂ} {c : Fin k → ℝ}
    {f : OnePoint ℂ → ℝ} (hf : HasLogarithmicSingularities p c f) {i : Fin k}
    (hi : p i = (∞ : OnePoint ℂ)) :
    localExtendAt hf i =
      let hsing := (hasLogarithmicSingularityAt_infty_iff f (c i)).mp (hi ▸ hf.2.2.2 i)
      let g := Classical.choose (Classical.choose_spec hsing).2.2
      g 0 - ∑ j ∈ Finset.univ.erase i, c j * sphericalLogKernel (p j) ∞ := by
  dsimp only [localExtendAt]
  split_ifs
  rfl

private lemma localExtendAt_coe {k : ℕ} {p : Fin k → OnePoint ℂ} {c : Fin k → ℝ}
    {f : OnePoint ℂ → ℝ} (hf : HasLogarithmicSingularities p c f) {i : Fin k}
    (hpi : p i ≠ (∞ : OnePoint ℂ)) :
    localExtendAt hf i =
      let z₀ := Classical.choose (OnePoint.ne_infty_iff_exists.mp hpi)
      let hsing := (hasLogarithmicSingularityAt_coe_iff f z₀ (c i)).mp
        ((Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp hpi)).symm ▸ hf.2.2.2 i)
      let g := Classical.choose (Classical.choose_spec hsing).2.2
      g z₀ + c i * Real.log (1 + ‖z₀‖ ^ 2) -
        ∑ j ∈ Finset.univ.erase i, c j * sphericalLogKernel (p j) z₀ := by
  dsimp only [localExtendAt]
  split_ifs with hpi'
  · exact absurd hpi' hpi
  · rfl

/-- Characterization of functions with logarithmic singularities: `f` has logarithmic
singularities at `p` with weights `c` if and only if there exists a globally smooth function
`h : OnePoint ℂ → ℝ` such that `f q = h q + ∑ i, c i * sphericalLogKernel (p i) q` away from
`Set.range p`. -/
theorem hasLogarithmicSingularities_iff_exists_smooth_add_sum {k : ℕ}
    {p : Fin k → OnePoint ℂ} {c : Fin k → ℝ} (hp : Function.Injective p) (hc : ∀ i, c i ≠ 0)
    (f : OnePoint ℂ → ℝ) :
    HasLogarithmicSingularities p c f ↔
      ∃ h : OnePoint ℂ → ℝ, IsSmoothOnePoint h ∧
        ∀ q, q ∉ Set.range p → f q = h q + ∑ i, c i * sphericalLogKernel (p i) q := by
  classical
  have hinv_cont : Continuous (OnePoint.invChart.symm : ℂ → OnePoint ℂ) :=
    continuous_invChart_symm
  constructor
  · intro hf
    let h : OnePoint ℂ → ℝ := fun q ↦
      if hq : ∃ i, p i = q then localExtendAt hf (Classical.choose hq)
      else f q - ∑ i, c i * sphericalLogKernel (p i) q
    refine ⟨h, ?_, ?_⟩
    · rw [isSmoothOnePoint_iff]
      constructor
      · refine contDiffOn_of_locally_contDiffOn fun z₁ _ ↦ ?_
        by_cases hrange : (z₁ : OnePoint ℂ) ∈ Set.range p
        · obtain ⟨i, hi⟩ := hrange
          have hpi : p i ≠ (∞ : OnePoint ℂ) := hi ▸ OnePoint.coe_ne_infty z₁
          set z₀ : ℂ := Classical.choose (OnePoint.ne_infty_iff_exists.mp hpi)
          have hz₀_eq : z₀ = z₁ :=
            OnePoint.coe_injective
              ((Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp hpi)).trans hi)
          have hsing := (hasLogarithmicSingularityAt_coe_iff f z₀ (c i)).mp
            ((Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp hpi)).symm ▸ hf.2.2.2 i)
          set U : Set ℂ := Classical.choose hsing
          have hU := Classical.choose_spec hsing
          set g : ℂ → ℝ := Classical.choose hU.2.2
          have hg := Classical.choose_spec hU.2.2
          let V : Set ℂ :=
            U ∩ ((↑) : ℂ → OnePoint ℂ) ⁻¹' {q : OnePoint ℂ | ∀ j, j ≠ i → q ≠ p j}
          have hVo : IsOpen V :=
            hU.1.inter ((isOpen_avoid_others p i).preimage OnePoint.continuous_coe)
          have hz₁V : z₁ ∈ V := by
            refine ⟨hz₀_eq ▸ hU.2.1, fun j hj hqp ↦ hj (hp ?_)⟩
            exact (hi.trans hqp).symm
          let G : ℂ → ℝ := fun z ↦
            g z + c i * ((1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2) +
                (1 / 2 : ℝ) * Real.log (1 + ‖z₀‖ ^ 2)) -
              ∑ j ∈ Finset.univ.erase i, c j * sphericalLogKernel (p j) z
          have hG : ContDiffOn ℝ (⊤ : ℕ∞) G V := by
            have hgV : ContDiffOn ℝ (⊤ : ℕ∞) g V := hg.1.mono inter_subset_left
            have hlogV : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦
                c i * ((1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2) +
                  (1 / 2 : ℝ) * Real.log (1 + ‖z₀‖ ^ 2))) V :=
              (contDiff_const.mul
                (contDiff_half_log_one_add_norm_sq.add contDiff_const)).contDiffOn
            have hsumV : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦
                ∑ j ∈ Finset.univ.erase i, c j * sphericalLogKernel (p j) z) V := by
              refine ContDiffOn.sum fun j hj ↦ ?_
              have hjne : j ≠ i := Finset.ne_of_mem_erase hj
              have hsub : V ⊆ {z : ℂ | (z : OnePoint ℂ) ∈ ({p j}ᶜ : Set (OnePoint ℂ))} :=
                fun z hz ↦ hz.2 j hjne
              exact contDiffOn_const.mul
                ((isSmoothOnOnePoint_sphericalLogKernel (p j)).1.mono hsub)
            exact (hgV.add hlogV).sub hsumV
          refine ⟨V, hVo, hz₁V, ?_⟩
          rw [univ_inter]
          refine hG.congr fun z hz ↦ ?_
          by_cases hzz₁ : z = z₁
          · have hz_eq : z = z₀ := hzz₁.trans hz₀_eq.symm
            rw [hz_eq]
            have hi₀ : p i = (z₀ : OnePoint ℂ) :=
              (Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp hpi)).symm
            have h_eq : h (z₀ : OnePoint ℂ) = localExtendAt hf i := by
              dsimp only [h]
              split_ifs with hq'
              · exact congrArg _ (hp ((Classical.choose_spec hq').trans hi₀.symm))
              · exact absurd ⟨i, hi₀⟩ hq'
            rw [h_eq, localExtendAt_coe hf hpi]
            dsimp only [G]
            ring
          · have hnot : ¬ ∃ j, p j = (z : OnePoint ℂ) := by
              rintro ⟨j, hj⟩
              by_cases hji : j = i
              · exact hzz₁ (OnePoint.coe_injective ((hji ▸ hj).symm.trans hi))
              · exact hz.2 j hji hj.symm
            have hfz : f z - c i * Real.log ‖z - z₀‖ = g z :=
              hg.2 z ⟨hz.1, hz₀_eq ▸ hzz₁⟩
            have hbridge : Real.log ‖z - z₀‖ =
                sphericalLogKernel z₀ z - sphericalLogKernel ∞ z +
                  (1 / 2 : ℝ) * Real.log (1 + ‖z₀‖ ^ 2) :=
              log_norm_sub_eq_sphericalLogKernel z₀ z (hz₀_eq ▸ hzz₁)
            have hpi_eq : (z₀ : OnePoint ℂ) = p i :=
              Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp hpi)
            rw [show h (z : OnePoint ℂ) = f z - ∑ i, c i * sphericalLogKernel (p i) z from
              dite_eq_right_iff.mpr fun hq ↦ absurd hq hnot]
            dsimp only [G]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            rw [sphericalLogKernel_infty_coe] at hbridge
            have heq_f : f (z : OnePoint ℂ) = g z + c i * Real.log ‖z - z₀‖ := by linarith
            rw [heq_f, hbridge, ← hpi_eq]
            ring
        · let V : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' (Set.range p)ᶜ
          have hVo : IsOpen V := (isOpen_avoid_range p).preimage OnePoint.continuous_coe
          have hV_sub : V ⊆ {z : ℂ | (z : OnePoint ℂ) ∈ (Set.range p)ᶜ} := fun _ hz ↦ hz
          have hfV : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ f z) V := hf.2.2.1.1.mono hV_sub
          have hsumV : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun z : ℂ ↦ ∑ i, c i * sphericalLogKernel (p i) z) V := by
            refine ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul ?_
            exact (isSmoothOnOnePoint_sphericalLogKernel (p i)).1.mono
              fun z hz hmem ↦ hz ⟨i, hmem.symm⟩
          refine ⟨V, hVo, hrange, ?_⟩
          rw [univ_inter]
          refine (hfV.sub hsumV).congr fun z hz ↦ ?_
          have hnot : ¬ ∃ i, p i = (z : OnePoint ℂ) := fun ⟨i, hi⟩ ↦ hz ⟨i, hi⟩
          exact dite_eq_right_iff.mpr fun hq ↦ absurd hq hnot
      · by_cases hinf : (∞ : OnePoint ℂ) ∈ Set.range p
        · obtain ⟨i, hi⟩ := hinf
          have hsing := (hasLogarithmicSingularityAt_infty_iff f (c i)).mp (hi ▸ hf.2.2.2 i)
          set U : Set ℂ := Classical.choose hsing
          have hU := Classical.choose_spec hsing
          set g : ℂ → ℝ := Classical.choose hU.2.2
          have hg := Classical.choose_spec hU.2.2
          let V : Set ℂ :=
            U ∩ OnePoint.invChart.symm ⁻¹' {q : OnePoint ℂ | ∀ j, j ≠ i → q ≠ p j}
          have hVo : IsOpen V :=
            hU.1.inter ((isOpen_avoid_others p i).preimage hinv_cont)
          have h0V : (0 : ℂ) ∈ V := by
            refine ⟨hU.2.1, fun j hj hqp ↦ hj (hp ?_)⟩
            rw [OnePoint.invChart_symm_zero] at hqp
            exact (hi.trans hqp).symm
          let G : ℂ → ℝ := fun w ↦
            g w + c i * ((1 / 2 : ℝ) * Real.log (1 + ‖w‖ ^ 2)) -
              ∑ j ∈ Finset.univ.erase i,
                c j * sphericalLogKernel (p j) (OnePoint.invChart.symm w)
          have hG : ContDiffAt ℝ (⊤ : ℕ∞) G 0 := by
            have hg0 : ContDiffAt ℝ (⊤ : ℕ∞) g 0 := hg.1.contDiffAt (hU.1.mem_nhds hU.2.1)
            have hsum0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ ↦
                ∑ j ∈ Finset.univ.erase i,
                  c j * sphericalLogKernel (p j) (OnePoint.invChart.symm w)) 0 := by
              refine ContDiffAt.sum fun j hj ↦ contDiffAt_const.mul ?_
              have hjne : j ≠ i := Finset.ne_of_mem_erase hj
              have hinf_mem : (∞ : OnePoint ℂ) ∈ ({p j}ᶜ : Set (OnePoint ℂ)) :=
                fun hmem ↦ hjne (hp (hi.trans hmem).symm)
              exact (isSmoothOnOnePoint_sphericalLogKernel (p j)).2 hinf_mem
            exact (hg0.add (contDiffAt_const.mul
              contDiff_half_log_one_add_norm_sq.contDiffAt)).sub hsum0
          refine hG.congr_of_eventuallyEq ?_
          filter_upwards [hVo.mem_nhds h0V] with w hw
          by_cases hw0 : w = 0
          · subst hw0
            rw [OnePoint.invChart_symm_zero]
            have h_eq : h (∞ : OnePoint ℂ) = localExtendAt hf i := by
              dsimp only [h]
              split_ifs with hq'
              · exact congrArg _ (hp ((Classical.choose_spec hq').trans hi.symm))
              · exact absurd ⟨i, hi⟩ hq'
            rw [h_eq, localExtendAt_infty hf hi]
            dsimp only [G]
            simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              add_zero, Real.log_one, mul_zero, OnePoint.invChart_symm_zero]
            ring
          · have hnot : ¬ ∃ j, p j = OnePoint.invChart.symm w := by
              rintro ⟨j, hj⟩
              by_cases hji : j = i
              · have heq : OnePoint.invChart.symm w = (∞ : OnePoint ℂ) :=
                  hj.symm.trans (hji ▸ hi)
                rw [OnePoint.invChart_symm_of_ne_zero hw0] at heq
                exact OnePoint.coe_ne_infty _ heq
              · exact hw.2 j hji hj.symm
            have hfw : f ((w⁻¹ : ℂ) : OnePoint ℂ) - c i * Real.log ‖w‖ = g w :=
              hg.2 w ⟨hw.1, hw0⟩
            have heq_f : f ((w⁻¹ : ℂ) : OnePoint ℂ) = g w + c i * Real.log ‖w‖ := by linarith
            rw [show h (OnePoint.invChart.symm w) =
                f (OnePoint.invChart.symm w) -
                  ∑ j, c j * sphericalLogKernel (p j) (OnePoint.invChart.symm w) from
              dite_eq_right_iff.mpr fun hq ↦ absurd hq hnot]
            dsimp only [G]
            rw [OnePoint.invChart_symm_of_ne_zero hw0,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, heq_f,
              sphericalLogKernel_infty_inv hw0]
            ring
        · have hfin_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ ↦
              f (OnePoint.invChart.symm w) -
                ∑ i, c i * sphericalLogKernel (p i) (OnePoint.invChart.symm w)) 0 := by
            refine (hf.2.2.1.2 hinf).sub (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ?_)
            exact (isSmoothOnOnePoint_sphericalLogKernel (p i)).2
              fun hmem ↦ hinf ⟨i, hmem.symm⟩
          refine hfin_smooth.congr_of_eventuallyEq ?_
          have hopen : IsOpen (OnePoint.invChart.symm ⁻¹' (Set.range p)ᶜ) :=
            (isOpen_avoid_range p).preimage hinv_cont
          filter_upwards [hopen.mem_nhds (by simpa [OnePoint.invChart_symm_zero] using hinf)]
            with w hw
          have hnot_w : ¬ ∃ i, p i = OnePoint.invChart.symm w := fun ⟨i, hi⟩ ↦ hw ⟨i, hi⟩
          exact dite_eq_right_iff.mpr fun hq ↦ absurd hq hnot_w
    · intro q hq
      have hnot : ¬ ∃ i, p i = q := fun ⟨i, hi⟩ ↦ hq ⟨i, hi⟩
      rw [show h q = f q - ∑ i, c i * sphericalLogKernel (p i) q from
        dite_eq_right_iff.mpr fun hq' ↦ absurd hq' hnot]
      ring
  · rintro ⟨h, hh, hrepr⟩
    refine ⟨hp, hc, ?_, fun i ↦ ?_⟩
    · have hsum_smooth : IsSmoothOnOnePoint
          (fun q : OnePoint ℂ ↦ ∑ i, c i * sphericalLogKernel (p i) q) (Set.range p)ᶜ := by
        rw [isSmoothOnOnePoint_iff]
        constructor
        · refine ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul ?_
          exact (isSmoothOnOnePoint_sphericalLogKernel (p i)).1.mono
            fun z hz hmem ↦ hz ⟨i, hmem.symm⟩
        · intro hinf
          refine ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ?_
          exact (isSmoothOnOnePoint_sphericalLogKernel (p i)).2
            fun hmem ↦ hinf ⟨i, hmem.symm⟩
      exact ((hh.isSmoothOnOnePoint (Set.range p)ᶜ).add hsum_smooth).congr_of_isOpen
        (isOpen_avoid_range p) hrepr
    · induction hpi : p i using OnePoint.rec with
      | infty =>
        rw [hasLogarithmicSingularityAt_infty_iff]
        let U : Set ℂ := OnePoint.invChart.symm ⁻¹' {q : OnePoint ℂ | ∀ j, j ≠ i → q ≠ p j}
        have hUo : IsOpen U := (isOpen_avoid_others p i).preimage hinv_cont
        have h0U : (0 : ℂ) ∈ U := by
          intro j hj hqp
          rw [OnePoint.invChart_symm_zero] at hqp
          exact hj (hp (hpi.trans hqp).symm)
        let g : ℂ → ℝ := fun w ↦
          h (OnePoint.invChart.symm w) -
            c i * ((1 / 2 : ℝ) * Real.log (1 + ‖w‖ ^ 2)) +
            ∑ j ∈ Finset.univ.erase i,
              c j * sphericalLogKernel (p j) (OnePoint.invChart.symm w)
        refine ⟨U, hUo, h0U, g, ?_, fun z hz ↦ ?_⟩
        · have hh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ h (OnePoint.invChart.symm w)) U :=
            (contDiff_invChart_comp hh).contDiffOn
          have hsum_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℂ ↦
              ∑ j ∈ Finset.univ.erase i,
                c j * sphericalLogKernel (p j) (OnePoint.invChart.symm w)) U := by
            rw [hUo.contDiffOn_iff]
            intro w hw
            refine ContDiffAt.sum fun j hj ↦ contDiffAt_const.mul ?_
            have hjne : j ≠ i := Finset.ne_of_mem_erase hj
            by_cases hw0 : w = 0
            · subst hw0
              exact (isSmoothOnOnePoint_sphericalLogKernel (p j)).2
                fun hmem ↦ hjne (hp (hpi.trans hmem).symm)
            · have hne : OnePoint.invChart.symm w ≠ p j := hw j hjne
              rw [OnePoint.invChart_symm_of_ne_zero hw0] at hne
              have hcd_coe : ContDiffAt ℝ (⊤ : ℕ∞)
                  (fun u : ℂ ↦ sphericalLogKernel (p j) ((u⁻¹ : ℂ) : OnePoint ℂ)) w := by
                have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℂ ↦ u⁻¹) w :=
                  (contDiffAt_inv ℂ hw0).restrict_scalars ℝ
                have hkern : ContDiffAt ℝ (⊤ : ℕ∞)
                    (fun u : ℂ ↦ sphericalLogKernel (p j) u) w⁻¹ := by
                  refine (isSmoothOnOnePoint_sphericalLogKernel (p j)).1.contDiffAt ?_
                  exact (isOpen_compl_singleton.preimage OnePoint.continuous_coe).mem_nhds hne
                exact hkern.comp w hinv
              refine hcd_coe.congr_of_eventuallyEq ?_
              filter_upwards [isOpen_ne.mem_nhds hw0] with u hu
              rw [OnePoint.invChart_symm_of_ne_zero hu]
          exact (hh_cd.sub
            (contDiff_const.mul contDiff_half_log_one_add_norm_sq).contDiffOn).add hsum_cd
        · have hnot : ((z⁻¹ : ℂ) : OnePoint ℂ) ∉ Set.range p := by
            rintro ⟨j, hj⟩
            by_cases hji : j = i
            · exact OnePoint.coe_ne_infty _ (hj.symm.trans (hji ▸ hpi))
            · have hzU := hz.1 j hji
              rw [OnePoint.invChart_symm_of_ne_zero hz.2] at hzU
              exact hzU hj.symm
          rw [hrepr _ hnot, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hpi,
            sphericalLogKernel_infty_inv hz.2]
          dsimp only [g]
          simp only [OnePoint.invChart_symm_of_ne_zero hz.2]
          ring
      | coe z₀ =>
        rw [hasLogarithmicSingularityAt_coe_iff]
        let U : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' {q : OnePoint ℂ | ∀ j, j ≠ i → q ≠ p j}
        have hUo : IsOpen U := (isOpen_avoid_others p i).preimage OnePoint.continuous_coe
        have hz₀U : z₀ ∈ U := by
          intro j hj hqp
          exact hj (hp (hpi.trans hqp).symm)
        let g : ℂ → ℝ := fun z ↦
          h z - c i * ((1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2) +
              (1 / 2 : ℝ) * Real.log (1 + ‖z₀‖ ^ 2)) +
            ∑ j ∈ Finset.univ.erase i, c j * sphericalLogKernel (p j) z
        refine ⟨U, hUo, hz₀U, g, ?_, fun z hz ↦ ?_⟩
        · have hh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ h z) U :=
            ((isSmoothOnePoint_iff h).mp hh).1.mono (subset_univ U)
          have hlog_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦
              c i * ((1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2) +
                (1 / 2 : ℝ) * Real.log (1 + ‖z₀‖ ^ 2))) U :=
            (contDiff_const.mul
              (contDiff_half_log_one_add_norm_sq.add contDiff_const)).contDiffOn
          have hsum_cd : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun z : ℂ ↦ ∑ j ∈ Finset.univ.erase i, c j * sphericalLogKernel (p j) z) U := by
            refine ContDiffOn.sum fun j hj ↦ contDiffOn_const.mul ?_
            exact (isSmoothOnOnePoint_sphericalLogKernel (p j)).1.mono
              fun z hz' ↦ hz' j (Finset.ne_of_mem_erase hj)
          exact (hh_cd.sub hlog_cd).add hsum_cd
        · have hnot : (z : OnePoint ℂ) ∉ Set.range p := by
            rintro ⟨j, hj⟩
            by_cases hji : j = i
            · exact hz.2 (OnePoint.coe_injective (hj.symm.trans (hji ▸ hpi)))
            · exact hz.1 j hji hj.symm
          rw [hrepr _ hnot, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hpi,
            log_norm_sub_eq_sphericalLogKernel z₀ z hz.2, sphericalLogKernel_infty_coe]
          dsimp only [g]
          ring

/-! ### Continuity, boundedness, and chordal Lipschitzness of smooth functions -/

/-- Every globally smooth function on `OnePoint ℂ` is continuous. -/
theorem IsSmoothOnePoint.continuous {h : OnePoint ℂ → ℝ} (hh : IsSmoothOnePoint h) :
    Continuous h := by
  rw [isSmoothOnePoint_iff] at hh
  rw [continuous_iff_continuousAt]
  intro q
  induction q using OnePoint.rec with
  | infty =>
    have hcont : ContinuousAt (fun z : ℂ ↦ h (OnePoint.invChart.symm z)) 0 := hh.2.continuousAt
    rw [← OnePoint.invChart_infty (𝕜 := ℂ)] at hcont
    have h1 : ContinuousAt (OnePoint.invChart : OnePoint ℂ → ℂ) (∞ : OnePoint ℂ) :=
      OnePoint.invChart.continuousAt (by simp [OnePoint.invChart_source])
    have hcomp : ContinuousAt
        (fun u : OnePoint ℂ ↦ h (OnePoint.invChart.symm (OnePoint.invChart u)))
        (∞ : OnePoint ℂ) := hcont.comp h1
    refine hcomp.congr ?_
    filter_upwards [OnePoint.invChart.open_source.mem_nhds
      (by simp [OnePoint.invChart_source] : (∞ : OnePoint ℂ) ∈ OnePoint.invChart.source)]
      with u hu
    rw [OnePoint.invChart.left_inv hu]
  | coe z =>
    exact OnePoint.continuousAt_coe.mpr (hh.1.continuousOn.continuousAt univ_mem)

/-- Every globally smooth function on `OnePoint ℂ` has uniformly bounded absolute value. -/
theorem IsSmoothOnePoint.bddAbove_abs {h : OnePoint ℂ → ℝ} (hh : IsSmoothOnePoint h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : OnePoint ℂ, |h q| ≤ M := by
  have hcont : Continuous (fun q : OnePoint ℂ ↦ |h q|) := hh.continuous.abs
  obtain ⟨q₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨(∞ : OnePoint ℂ), mem_univ _⟩
    hcont.continuousOn
  exact ⟨|h q₀|, abs_nonneg _, fun q ↦ hmax (mem_univ q)⟩

private lemma exists_closedBall_lip {F : ℂ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (R : ℝ)
    (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ closedBall (0 : ℂ) R, ∀ w ∈ closedBall (0 : ℂ) R,
      |F z - F w| ≤ L * ‖z - w‖ := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (mod_cast le_top)
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) R, DifferentiableAt ℝ F z := fun z _ ↦
    hF1.differentiable one_ne_zero z
  have hcont : Continuous (fun z : ℂ ↦ ‖fderiv ℝ F z‖) :=
    (hF1.continuous_fderiv one_ne_zero).norm
  obtain ⟨z₀, _, hmax⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨(0 : ℂ), mem_closedBall_self hR⟩ hcont.continuousOn
  refine ⟨‖fderiv ℝ F z₀‖, norm_nonneg _, fun z hz w hw ↦ ?_⟩
  simpa only [Real.norm_eq_abs, abs_sub_comm] using
    (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_fderiv_le
      hdiff (fun x hx ↦ hmax hx) hw hz

private lemma chordalDist_invChart_symm_le {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ closedBall (0 : ℂ) 1) (hw₂ : w₂ ∈ closedBall (0 : ℂ) 1) :
    ‖w₁ - w₂‖ ≤ 2 * onePointChordalDist (OnePoint.invChart.symm w₁) (OnePoint.invChart.symm w₂)
      := by
  have hnorm_le : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) 1 →
      Real.sqrt (1 + ‖w‖ ^ 2) ≤ Real.sqrt 2 := by
    intro w hw
    refine Real.sqrt_le_sqrt ?_
    have : ‖w‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hw
    nlinarith [norm_nonneg w]
  have h11 := hnorm_le hw₁
  have h12 := hnorm_le hw₂
  have hmul_le : Real.sqrt (1 + ‖w₁‖ ^ 2) * Real.sqrt (1 + ‖w₂‖ ^ 2) ≤ 2 := by
    calc Real.sqrt (1 + ‖w₁‖ ^ 2) * Real.sqrt (1 + ‖w₂‖ ^ 2)
        ≤ Real.sqrt 2 * Real.sqrt 2 :=
            mul_le_mul h11 h12 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 := Real.mul_self_sqrt zero_le_two
  have hzero_case : ∀ {w : ℂ}, w ≠ 0 → Real.sqrt (1 + ‖w‖ ^ 2) ≤ Real.sqrt 2 →
      ‖w‖ ≤ 2 * onePointChordalDist (∞ : OnePoint ℂ) (OnePoint.invChart.symm w) := by
    intro w hw hsq
    rw [OnePoint.invChart_symm_of_ne_zero hw, onePointChordalDist_comm]
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1w : 0 < 1 + ‖w‖ ^ 2 := by positivity
    have hcd : onePointChordalDist ((w⁻¹ : ℂ) : OnePoint ℂ) ∞ = ‖w‖ / Real.sqrt (1 + ‖w‖ ^ 2) := by
      rw [chordalDist_coe_infty, norm_inv, inv_pow,
        show 1 + (‖w‖ ^ 2)⁻¹ = (1 + ‖w‖ ^ 2) / ‖w‖ ^ 2 by field_simp [hnw.ne']; ring,
        Real.sqrt_div h1w.le, Real.sqrt_sq hnw.le, one_div_div]
    rw [hcd]
    have hsq2 : Real.sqrt (1 + ‖w‖ ^ 2) ≤ 2 := hsq.trans <| by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg 2) zero_le_two, Real.sq_sqrt zero_le_two]
      norm_num
    calc ‖w‖ = Real.sqrt (1 + ‖w‖ ^ 2) * (‖w‖ / Real.sqrt (1 + ‖w‖ ^ 2)) := by
          field_simp [(Real.sqrt_pos.mpr h1w).ne']
      _ ≤ 2 * (‖w‖ / Real.sqrt (1 + ‖w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hsq2 (by positivity)
  by_cases h1 : w₁ = 0 <;> by_cases h2 : w₂ = 0
  · subst h1; subst h2; simp
  · subst h1
    rw [OnePoint.invChart_symm_zero, zero_sub, norm_neg]
    exact hzero_case h2 h12
  · subst h2
    rw [OnePoint.invChart_symm_zero, sub_zero, onePointChordalDist_comm]
    exact hzero_case h1 h11
  · rw [OnePoint.invChart_symm_of_ne_zero h1, OnePoint.invChart_symm_of_ne_zero h2,
      norm_sub_eq_chordalDist_div, chordalDist_coe_infty, chordalDist_coe_infty,
      div_mul_div_comm, one_mul, div_div_eq_mul_div, div_one, ← chordalDist_coe_inv h1 h2]
    exact (mul_le_mul_of_nonneg_left hmul_le (onePointChordalDist_nonneg _ _)).trans_eq
      (mul_comm _ _)

private lemma chordalDist_ge_one_sixth_of_sep {z : ℂ} (hz : ‖z‖ < 1) {v : OnePoint ℂ}
    (hv : v = (∞ : OnePoint ℂ) ∨ ∃ w : ℂ, 2 < ‖w‖ ∧ v = w) :
    (1 / 6 : ℝ) ≤ onePointChordalDist (z : OnePoint ℂ) v := by
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv2 : (2 / 3 : ℝ) < 1 / Real.sqrt 2 :=
    (lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr (by linarith)
  have h1z : 1 + ‖z‖ ^ 2 < 2 := by nlinarith [norm_nonneg z]
  have hdz_inf : (2 / 3 : ℝ) < onePointChordalDist (z : OnePoint ℂ) (∞ : OnePoint ℂ) := by
    rw [chordalDist_coe_infty]
    refine hinv2.trans (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) ?_)
    exact Real.sqrt_lt_sqrt (by positivity) h1z
  rcases hv with rfl | ⟨w, hw, rfl⟩
  · linarith
  · have hsqrt5 : 2 < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h1w : 5 < 1 + ‖w‖ ^ 2 := by nlinarith
    have hdw_inf : onePointChordalDist (w : OnePoint ℂ) (∞ : OnePoint ℂ) < 1 / 2 := by
      rw [chordalDist_coe_infty, div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hsq : 2 < Real.sqrt (1 + ‖w‖ ^ 2) :=
        hsqrt5.trans (Real.sqrt_lt_sqrt (by positivity) h1w)
      linarith
    have htri := onePointChordalDist_triangle (z : OnePoint ℂ) (w : OnePoint ℂ) (∞ : OnePoint ℂ)
    linarith

/-- Every globally smooth function on `OnePoint ℂ` is globally Lipschitz with respect to
`Complex.onePointChordalDist`. -/
theorem IsSmoothOnePoint.exists_chordalDist_lipschitz {h : OnePoint ℂ → ℝ}
    (hh : IsSmoothOnePoint h) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : OnePoint ℂ, |h u - h v| ≤ L * onePointChordalDist u v := by
  have hfin : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ h z) :=
    contDiffOn_univ.mp ((isSmoothOnePoint_iff h).mp hh).1
  have hinf : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ h (OnePoint.invChart.symm w)) :=
    contDiff_invChart_comp hh
  obtain ⟨L₁, hL₁, hLip₁⟩ := exists_closedBall_lip hfin 2 zero_le_two
  obtain ⟨L₂, hL₂, hLip₂⟩ := exists_closedBall_lip hinf 1 zero_le_one
  obtain ⟨M, hM, hBdd⟩ := hh.bddAbove_abs
  let L : ℝ := max (5 * L₁) (max (2 * L₂) (12 * M))
  refine ⟨L, by positivity, fun u v ↦ ?_⟩
  have hK₁ : ∀ {a b : ℂ}, ‖a‖ ≤ 2 → ‖b‖ ≤ 2 → |h a - h b| ≤ L * onePointChordalDist a b := by
    intro a b ha hb
    have hlip := hLip₁ a (mem_closedBall_zero_iff.mpr ha) b (mem_closedBall_zero_iff.mpr hb)
    rw [norm_sub_eq_chordalDist_div, chordalDist_coe_infty, chordalDist_coe_infty,
      div_mul_div_comm, one_mul, div_div_eq_mul_div, div_one] at hlip
    have hsq : Real.sqrt (1 + ‖a‖ ^ 2) * Real.sqrt (1 + ‖b‖ ^ 2) ≤ 5 := by
      have ha' : Real.sqrt (1 + ‖a‖ ^ 2) ≤ Real.sqrt 5 :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg a])
      have hb' : Real.sqrt (1 + ‖b‖ ^ 2) ≤ Real.sqrt 5 :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg b])
      calc Real.sqrt (1 + ‖a‖ ^ 2) * Real.sqrt (1 + ‖b‖ ^ 2)
          ≤ Real.sqrt 5 * Real.sqrt 5 :=
              mul_le_mul ha' hb' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 5 := Real.mul_self_sqrt (by norm_num)
    have h5 : |h a - h b| ≤ 5 * L₁ * onePointChordalDist (a : OnePoint ℂ) b := by
      calc |h a - h b| ≤ L₁ * (onePointChordalDist (a : OnePoint ℂ) b *
              (Real.sqrt (1 + ‖a‖ ^ 2) * Real.sqrt (1 + ‖b‖ ^ 2))) := hlip
        _ ≤ L₁ * (onePointChordalDist (a : OnePoint ℂ) b * 5) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsq (onePointChordalDist_nonneg _ _)) hL₁
        _ = 5 * L₁ * onePointChordalDist (a : OnePoint ℂ) b := by ring
    exact h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (onePointChordalDist_nonneg _ _))
  have hK₂ : ∀ {w₁ w₂ : ℂ}, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 →
      |h (OnePoint.invChart.symm w₁) - h (OnePoint.invChart.symm w₂)| ≤
        L * onePointChordalDist (OnePoint.invChart.symm w₁) (OnePoint.invChart.symm w₂) := by
    intro w₁ w₂ hw₁ hw₂
    have hlip := hLip₂ w₁ (mem_closedBall_zero_iff.mpr hw₁) w₂ (mem_closedBall_zero_iff.mpr hw₂)
    have hcd := chordalDist_invChart_symm_le
      (mem_closedBall_zero_iff.mpr hw₁) (mem_closedBall_zero_iff.mpr hw₂)
    have h2 : |h (OnePoint.invChart.symm w₁) - h (OnePoint.invChart.symm w₂)| ≤
        2 * L₂ * onePointChordalDist (OnePoint.invChart.symm w₁) (OnePoint.invChart.symm w₂) := by
      calc |h (OnePoint.invChart.symm w₁) - h (OnePoint.invChart.symm w₂)|
          ≤ L₂ * ‖w₁ - w₂‖ := hlip
        _ ≤ L₂ * (2 * onePointChordalDist (OnePoint.invChart.symm w₁) (OnePoint.invChart.symm w₂))
          :=
            mul_le_mul_of_nonneg_left hcd hL₂
        _ = 2 * L₂ * onePointChordalDist (OnePoint.invChart.symm w₁) (OnePoint.invChart.symm w₂)
          := by
            ring
    exact h2.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (onePointChordalDist_nonneg _ _))
  have hsep : ∀ {z : ℂ} {q : OnePoint ℂ}, ‖z‖ < 1 →
      (q = (∞ : OnePoint ℂ) ∨ ∃ w : ℂ, 2 < ‖w‖ ∧ q = w) →
      |h z - h q| ≤ L * onePointChordalDist (z : OnePoint ℂ) q := by
    intro z q hz hq
    have hcd := chordalDist_ge_one_sixth_of_sep hz hq
    have h12 : |h z - h q| ≤ 12 * M * onePointChordalDist (z : OnePoint ℂ) q := by
      calc |h z - h q| ≤ |h z| + |h q| := abs_sub _ _
        _ ≤ M + M := add_le_add (hBdd z) (hBdd q)
        _ = 2 * M := by ring
        _ ≤ 12 * M * onePointChordalDist (z : OnePoint ℂ) q := by nlinarith
    exact h12.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (onePointChordalDist_nonneg _ _))
  have h_coe_infty : ∀ z : ℂ, |h z - h ∞| ≤ L * onePointChordalDist (z : OnePoint ℂ) ∞ := by
    intro z
    by_cases hz : ‖z‖ < 1
    · exact hsep hz (Or.inl rfl)
    · push Not at hz
      have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; norm_num at hz
      have hzi : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz
      have hle := hK₂ hzi (norm_zero.le.trans zero_le_one)
      rwa [OnePoint.invChart_symm_zero, OnePoint.invChart_symm_of_ne_zero (inv_ne_zero hz0),
        inv_inv] at hle
  have h_coe_coe : ∀ {a b : ℂ}, ‖a‖ ≤ ‖b‖ → |h a - h b| ≤ L * onePointChordalDist a b := by
    intro a b hab
    by_cases hb2 : ‖b‖ ≤ 2
    · exact hK₁ (hab.trans hb2) hb2
    · push Not at hb2
      by_cases ha1 : ‖a‖ < 1
      · exact hsep ha1 (Or.inr ⟨b, hb2, rfl⟩)
      · push Not at ha1
        have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ha1; norm_num at ha1
        have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hb2; norm_num at hb2
        have hai : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ ha1
        have hbi : ‖b⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (by linarith)
        have hle := hK₂ hai hbi
        rwa [OnePoint.invChart_symm_of_ne_zero (inv_ne_zero ha0),
          OnePoint.invChart_symm_of_ne_zero (inv_ne_zero hb0), inv_inv, inv_inv] at hle
  induction u using OnePoint.rec with
  | infty =>
    induction v using OnePoint.rec with
    | infty => simp
    | coe w => rw [abs_sub_comm, onePointChordalDist_comm]; exact h_coe_infty w
  | coe z =>
    induction v using OnePoint.rec with
    | infty => exact h_coe_infty z
    | coe w =>
      rcases le_total ‖z‖ ‖w‖ with hzw | hwz
      · exact h_coe_coe hzw
      · rw [abs_sub_comm, onePointChordalDist_comm]; exact h_coe_coe hwz

/-! ### $L^q$ integrability of `sphericalLogKernel` under `Complex.sphericalMeasure` -/

private lemma abs_log_rpow_le_mul_inv {s r : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hr : 1 ≤ r) :
    |Real.log s| ^ r ≤ r ^ r * s ^ (-1 : ℝ) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hlog_nonpos : Real.log s ≤ 0 := Real.log_nonpos hs0.le hs1
  have habs : |Real.log s| = -Real.log s := abs_of_nonpos hlog_nonpos
  have hpow_pos : 0 < s ^ (-(1 / r)) := Real.rpow_pos_of_pos hs0 _
  have hlog_bound : Real.log (s ^ (-(1 / r))) ≤ s ^ (-(1 / r)) :=
    (Real.log_le_sub_one_of_pos hpow_pos).trans (sub_le_self _ zero_le_one)
  rw [Real.log_rpow hs0] at hlog_bound
  have h1 : -Real.log s ≤ r * s ^ (-(1 / r)) := by
    have hmul : -((1 / r) * Real.log s) = (1 / r) * (-Real.log s) := by ring
    have h2 : (1 / r) * (-Real.log s) ≤ s ^ (-(1 / r)) := by linarith
    calc -Real.log s = r * ((1 / r) * (-Real.log s)) := by field_simp [hr_pos.ne']
      _ ≤ r * s ^ (-(1 / r)) := mul_le_mul_of_nonneg_left h2 hr_pos.le
  rw [habs]
  calc (-Real.log s) ^ r ≤ (r * s ^ (-(1 / r))) ^ r :=
        Real.rpow_le_rpow (neg_nonneg.mpr hlog_nonpos) h1 hr_pos.le
    _ = r ^ r * (s ^ (-(1 / r))) ^ r := Real.mul_rpow hr_pos.le (Real.rpow_nonneg hs0.le _)
    _ = r ^ r * s ^ (-1 : ℝ) := by
        rw [← Real.rpow_mul hs0.le]; congr 2; field_simp [hr_pos.ne']

/-- For every `p : OnePoint ℂ` and finite exponent `q < ∞`, `fun z : ℂ ↦ sphericalLogKernel p z`
belongs to $L^q(\mathbb{C}, \mu_{\mathrm{sph}})$. -/
theorem memLp_sphericalLogKernel (p : OnePoint ℂ) {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    MemLp (fun z : ℂ ↦ sphericalLogKernel p z) q sphericalMeasure := by
  have := isFiniteMeasure_sphericalMeasure
  let r : ℝ := max q.toReal 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  let qr : ℝ≥0∞ := ENNReal.ofReal r
  have hqr0 : qr ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hqr_top : qr ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_le : q ≤ qr := by
    calc q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq).symm
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ sphericalLogKernel p z) sphericalMeasure :=
    (measurable_sphericalLogKernel_coe p).aestronglyMeasurable
  have hmem_qr : MemLp (fun z : ℂ ↦ sphericalLogKernel p z) qr sphericalMeasure := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hqr0 hqr_top hmeas]
    simp only [qr, ENNReal.toReal_ofReal hr_pos.le]
    have hbnd := spherical_annulus_bound_pos p (b := 1) (γ := -1) zero_le_one (by norm_num)
    have hint_le : (∫⁻ z : ℂ, ‖sphericalLogKernel p z‖ₑ ^ r ∂sphericalMeasure) ≤
        ENNReal.ofReal (r ^ r) *
          ∫⁻ z : ℂ, ({z : ℂ | 0 < onePointChordalDist z p ∧ onePointChordalDist z p ≤ 1}).indicator
            (fun z ↦ ENNReal.ofReal (onePointChordalDist z p ^ (-1 : ℝ))) z ∂sphericalMeasure := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z ↦ ?_
      rw [sphericalLogKernel_comm p _, sphericalLogKernel_apply, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
      by_cases hpos : 0 < onePointChordalDist (z : OnePoint ℂ) p
      · have hle1 : onePointChordalDist (z : OnePoint ℂ) p ≤ 1 := onePointChordalDist_le_one _ _
        have hmem : z ∈ {z : ℂ |
            0 < onePointChordalDist (z : OnePoint ℂ) p ∧
              onePointChordalDist (z : OnePoint ℂ) p ≤ 1} :=
          ⟨hpos, hle1⟩
        rw [indicator_of_mem hmem, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _)]
        exact ENNReal.ofReal_le_ofReal (abs_log_rpow_le_mul_inv hpos hle1 hr1)
      · have hzero : onePointChordalDist (z : OnePoint ℂ) p = 0 :=
          le_antisymm (not_lt.mp hpos) (onePointChordalDist_nonneg _ _)
        simp [hzero, Real.zero_rpow hr_pos.ne']
    exact (hint_le.trans (mul_le_mul_of_nonneg_left hbnd (by simp))).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  exact hmem_qr.mono_exponent hq_le

/-- For every `p : OnePoint ℂ`, `fun z : ℂ ↦ sphericalLogKernel p z` is integrable under
`Complex.sphericalMeasure`. -/
theorem integrable_sphericalLogKernel (p : OnePoint ℂ) :
    Integrable (fun z : ℂ ↦ sphericalLogKernel p z) sphericalMeasure :=
  memLp_one_iff_integrable.mp (memLp_sphericalLogKernel p ENNReal.one_ne_top)

/-! ### Explicit two-pole witness -/

/-- Explicit witness: the function `OnePoint.rec 0 (fun w ↦ Real.log ‖w‖)` has logarithmic
singularities at `0` and `∞` with weights `1` and `-1`. -/
theorem hasLogarithmicSingularities_log_norm :
    HasLogarithmicSingularities
      ![((0 : ℂ) : OnePoint ℂ), ∞]
      ![1, -1]
      (OnePoint.rec 0 (fun w ↦ Real.log ‖w‖)) := by
  refine ⟨fun i j h ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h (OnePoint.coe_ne_infty 0)
    · exact absurd h.symm (OnePoint.coe_ne_infty 0)
    · rfl
  · fin_cases i <;> norm_num
  · rw [isSmoothOnOnePoint_iff]
    refine ⟨?_, fun hinf ↦ absurd ?_ hinf⟩
    · have hset : {z : ℂ | (z : OnePoint ℂ) ∈
          (Set.range ![((0 : ℂ) : OnePoint ℂ), ∞])ᶜ} = {(0 : ℂ)}ᶜ := by
        ext z
        simp only [mem_ofPred_eq, mem_compl_iff, mem_range, Fin.exists_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, not_or,
          OnePoint.coe_injective.eq_iff, mem_singleton_iff]
        exact ⟨fun h ↦ Ne.symm h.1, fun h ↦ ⟨Ne.symm h, (OnePoint.coe_ne_infty z).symm⟩⟩
      rw [hset]
      have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (1 / 2 : ℝ) * Real.log (‖z‖ ^ 2))
          {(0 : ℂ)}ᶜ :=
        contDiffOn_const.mul
          (contDiff_norm_sq.contDiffOn.log fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
      refine hcd.congr fun z (hz : z ≠ 0) ↦ ?_
      change Real.log ‖z‖ = (1 / 2 : ℝ) * Real.log (‖z‖ ^ 2)
      rw [Real.log_pow]; push_cast; ring
    · exact ⟨1, by simp⟩
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        hasLogarithmicSingularityAt_coe_iff]
      refine ⟨univ, isOpen_univ, mem_univ _, fun _ ↦ 0, contDiffOn_const, fun z _ ↦ ?_⟩
      change Real.log ‖z‖ - 1 * Real.log ‖z - 0‖ = 0
      simp
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hasLogarithmicSingularityAt_infty_iff]
      refine ⟨univ, isOpen_univ, mem_univ _, fun _ ↦ 0, contDiffOn_const, fun z _ ↦ ?_⟩
      change Real.log ‖z⁻¹‖ - (-1) * Real.log ‖z‖ = 0
      rw [norm_inv, Real.log_inv]
      ring

end Complex
