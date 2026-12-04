/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.CubicForwardMap

import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Linearized Variable-Coefficient Wave Operators and Compact Coefficient Bounds

This module develops the whole-space linear variable-coefficient wave Cauchy problem
`□u + V u = F` on `(0, T) × ℝ³` with vanishing past data `u ≡ 0` for `t ≤ 0`, its superposition
and Duhamel/potential-perturbation algebra relative to `IsCubicWaveSolution`, the linear forward
selector and active-observation source-to-solution operator, compact spacetime cylinder inclusions
and uniform `C^k` / non-vanishing bounds on compact subsets of Minkowski spacetime, and explicit
standard Lean axioms manufactured solutions and initial-velocity sharpness counterexamples:

1. **Linear Variable-Coefficient Wave Solutions & Duhamel Perturbation Algebra
   (`IsLinearWaveSolution`, `IsCubicWaveSolution.isLinearWaveSolution_duhamel_defect`,
   `IsLinearWaveSolution.sub_free_eq_rem`)**:
   characterizes `IsLinearWaveSolution V hs F u` as the `h = 0` specialization of
   `IsCubicWaveSolution V 0 hs F u`, proves vector-space closure (`add`, `neg`, `sub`, `smul`,
   `sub_of_same_source`), past vanishing on `{t ≤ 0}`, the Duhamel defect PDE identity showing that
   `u - (u_lin - u_nl)` solves the homogeneous linear equation `(□ + V) w = 0` whenever `u` solves
   `□u + V u + h u^3 = F`, `(□ + V) u_lin = F`, and `(□ + V) u_nl = h u^3`, and the potential
   perturbation remainder identity `(□ + V)(u - u_fre) = (F - F_fre) - V u_fre` against a free wave
   `□u_fre = F_fre`.
2. **Uniqueness, Linear Forward Selector, Observation Map & Exterior Support Vanishing
   (`HasUniqueLinearWaveSolution`, `linearWaveSolution`, `linearSourceToSolutionMap`,
   `obsSourceSubmodule_continuousRep_eq_zero`)**:
   reduces inhomogeneous uniqueness to homogeneous uniqueness `(□ + V) w = 0 ⇒ w = 0`, defines
   `linearWaveSolution` and the observation-restricted operator `linearSourceToSolutionMap`, proves
   their linearity under homogeneous uniqueness, and establishes pointwise vanishing
   `u.1.continuousRep hs p = 0` outside `closedBall 0 R` (`R < ‖p.fst‖`) for active sources
   `u : obsSourceSubmodule R s T`.
3. **Compact Spacetime Cylinders & `C^k` / Admissibility Bounds
   (`spacetimeCylinderCompact`, `HasCompactCkBound`, `exists_hasCompactCkBound_of_contDiff`,
   `exists_pos_lower_bound_of_isAdmissibleCubicWavePair`)**:
   proves compactness of `[0, T] × closedBall 0 R` in `Spacetime3`, shows that
   `closure (causalDiamond T ρ) ⊆ spacetimeCylinderCompact T (ρ + T)`, establishes finite positive
   uniform `C^k` bounds on compact sets for smooth functions, and proves uniform positive lower
   bounds `c_h ≤ |h p|` on compact sets for admissible cubic wave pairs.
4. **Manufactured Constant-Potential Base Case & Initial-Velocity Sharpness Counterexample
   (`exists_nonzero_linearWaveSolution_constPotential`,
   `exists_nonzero_zeroInitialPos_homogeneous_wave`)**:
   constructs for every `ρ > 0`, `T > 0`, `s ≥ 2`, and `V₀ : ℝ` a nonzero active source
   `F ∈ obsSourceSubmodule ρ s T` and nonzero wave `u` solving `(□ + V₀) u = F`, and constructs a
   smooth potential `V ∈ C^∞(ℝ^{1+3})` and nonzero standing Gaussian wave
   `u(t, x) = sin(t) e^{-‖x‖²}` solving `(□ + V) u = 0` with `u(0) = 0` and `∂_t u(0) ≠ 0`,
   proving sharpness of the initial velocity hypothesis in homogeneous wave uniqueness.

## Main declarations

* `TauCeti.IsLinearWaveSolution`
* `TauCeti.isLinearWaveSolution_iff_isCubicWaveSolution_zero`
* `TauCeti.IsCubicWaveSolution.isLinearWaveSolution_duhamel_defect`
* `TauCeti.IsLinearWaveSolution.sub_free_eq_rem`
* `TauCeti.HasUniqueLinearWaveSolution`
* `TauCeti.IsLinearWaveSolution.eq_of_unique_homogeneous`
* `TauCeti.linearWaveSolution`
* `TauCeti.linearSourceToSolutionMap`
* `TauCeti.obsSourceSubmodule_continuousRep_eq_zero`
* `TauCeti.spacetimeCylinderCompact`
* `TauCeti.isCompact_spacetimeCylinderCompact`
* `TauCeti.closure_causalDiamond_subset_spacetimeCylinderCompact`
* `TauCeti.HasCompactCkBound`
* `TauCeti.exists_hasCompactCkBound_of_contDiff`
* `TauCeti.exists_pos_lower_bound_of_isAdmissibleCubicWavePair`
* `TauCeti.exists_nonzero_linearWaveSolution_constPotential`
* `TauCeti.exists_nonzero_zeroInitialPos_homogeneous_wave`

## Source correspondence

* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), Ch. 4
  and §6.3 (linear variable-coefficient wave Cauchy problem and Duhamel decomposition).
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions RealInnerProductSpace SchwartzMap

namespace TauCeti

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Linearized variable-coefficient wave solutions & Duhamel perturbation algebra -/

section LinearWavePDE

private lemma lp_top_zero_ae :
    ((0 : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) : E3 → ℝ)
      =ᵐ[volume] 0 := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))

private lemma lp_top_add_ae
    (a b : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) :
    ((a + b : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) : E3 → ℝ)
      =ᵐ[volume] fun x ↦ (a : E3 → ℝ) x + (b : E3 → ℝ) x := by
  have h := Lp.coeFn_add a b
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  rw [hx, Pi.add_apply]

private lemma lp_top_sub_ae
    (a b : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) :
    ((a - b : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) : E3 → ℝ)
      =ᵐ[volume] fun x ↦ (a : E3 → ℝ) x - (b : E3 → ℝ) x := by
  have h := Lp.coeFn_sub a b
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  rw [hx, Pi.sub_apply]

private lemma lp_top_smul_ae (c : ℝ)
    (a : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) :
    ((c • a : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) : E3 → ℝ)
      =ᵐ[volume] fun x ↦ c * (a : E3 → ℝ) x := by
  have h := Lp.coeFn_smul c a
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]

/-- Strong spacetime Sobolev solution predicate for the linear variable-coefficient wave Cauchy
problem `□u + V u = F` on `(0, T) × ℝ³` with vanishing initial data `u(0) = ∂_t u(0) = 0`. -/
def IsLinearWaveSolution (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F u : SpacetimeSobolev ⊤ s T) : Prop :=
  u.evalTime 0 = 0 ∧
    u.dt1 (Nat.le_of_succ_le hs) 0 = 0 ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume,
      (u.boxSlice hs t : EuclideanSpace ℝ (Fin 3) → ℝ) x +
          V (mkSpacetime t x) * u.continuousRep hs (mkSpacetime t x) =
        (Wkp.value s (F.evalTime t) : EuclideanSpace ℝ (Fin 3) → ℝ) x

/-- Definitional unfolding of `TauCeti.IsLinearWaveSolution`. -/
theorem isLinearWaveSolution_def (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F u : SpacetimeSobolev ⊤ s T) :
    IsLinearWaveSolution V hs F u =
      (u.evalTime 0 = 0 ∧
        u.dt1 (Nat.le_of_succ_le hs) 0 = 0 ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ᵐ x : E3 ∂volume,
          (u.boxSlice hs t : E3 → ℝ) x +
              V (mkSpacetime t x) * u.continuousRep hs (mkSpacetime t x) =
            (Wkp.value s (F.evalTime t) : E3 → ℝ) x) := (rfl)

/-- Equivalence characterization of `TauCeti.IsLinearWaveSolution`. -/
@[grind =]
theorem isLinearWaveSolution_iff (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F u : SpacetimeSobolev ⊤ s T) :
    IsLinearWaveSolution V hs F u ↔
      u.evalTime 0 = 0 ∧
        u.dt1 (Nat.le_of_succ_le hs) 0 = 0 ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ᵐ x : E3 ∂volume,
          (u.boxSlice hs t : E3 → ℝ) x +
              V (mkSpacetime t x) * u.continuousRep hs (mkSpacetime t x) =
            (Wkp.value s (F.evalTime t) : E3 → ℝ) x := Iff.rfl

/-- `IsLinearWaveSolution V hs F u` holds if and only if `u` solves the cubic wave Cauchy problem
`IsCubicWaveSolution V 0 hs F u` with vanishing cubic nonlinearity coefficient `h = 0`. -/
theorem isLinearWaveSolution_iff_isCubicWaveSolution_zero (V : Spacetime3 → ℝ) {s : ℕ}
    (hs : 2 ≤ s) {T : ℝ} (F u : SpacetimeSobolev ⊤ s T) :
    IsLinearWaveSolution V hs F u ↔ IsCubicWaveSolution V 0 hs F u := by
  rw [isLinearWaveSolution_iff, isCubicWaveSolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.zero_apply, zero_mul, add_zero]

/-- Zero wave `u = 0` solves the homogeneous linear wave equation `□u + V u = 0` for every
potential `V`. -/
theorem isLinearWaveSolution_zero (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ} :
    IsLinearWaveSolution V hs (0 : SpacetimeSobolev ⊤ s T) 0 :=
  (isLinearWaveSolution_iff_isCubicWaveSolution_zero V hs 0 0).mpr (isCubicWaveSolution_zero V 0 hs)

/-- `IsLinearWaveSolution` is invariant under almost-everywhere equality of the source slices on
`(0, T)`. -/
theorem IsLinearWaveSolution.congr_source_ae {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s} {T : ℝ}
    {F₁ F₂ u : SpacetimeSobolev ⊤ s T} (hu : IsLinearWaveSolution V hs F₁ u)
    (hF : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      (Wkp.value s (F₁.evalTime t) : E3 → ℝ) =ᵐ[volume]
        (Wkp.value s (F₂.evalTime t) : E3 → ℝ)) :
    IsLinearWaveSolution V hs F₂ u := by
  refine ⟨hu.1, hu.2.1, fun t ht ↦ ?_⟩
  filter_upwards [hu.2.2 t ht, hF t ht] with x hx hFx
  rw [hx, hFx]

/-- Superposition principle for `IsLinearWaveSolution`: sums of solutions solve the linear wave
equation for the sum of their sources. -/
theorem IsLinearWaveSolution.add {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s} {T : ℝ}
    {F₁ F₂ u₁ u₂ : SpacetimeSobolev ⊤ s T} (hu₁ : IsLinearWaveSolution V hs F₁ u₁)
    (hu₂ : IsLinearWaveSolution V hs F₂ u₂) :
    IsLinearWaveSolution V hs (F₁ + F₂) (u₁ + u₂) := by
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · rw [SpacetimeSobolev.add_evalTime, hu₁.1, hu₂.1, add_zero]
  · rw [SpacetimeSobolev.add_dt1, hu₁.2.1, hu₂.2.1, add_zero]
  · have hbox : (u₁ + u₂).boxSlice hs t = u₁.boxSlice hs t + u₂.boxSlice hs t :=
      SpacetimeSobolev.add_boxSlice u₁ u₂ hs t
    have hval : Wkp.value s ((F₁ + F₂).evalTime t) =
        Wkp.value s (F₁.evalTime t) + Wkp.value s (F₂.evalTime t) := by
      rw [SpacetimeSobolev.add_evalTime, ← Wkp.valueL_apply, map_add, Wkp.valueL_apply,
        Wkp.valueL_apply]
    rw [hbox, hval, SpacetimeSobolev.add_continuousRep]
    filter_upwards [hu₁.2.2 t ht, hu₂.2.2 t ht,
      lp_top_add_ae (u₁.boxSlice hs t) (u₂.boxSlice hs t),
      lp_top_add_ae (Wkp.value s (F₁.evalTime t)) (Wkp.value s (F₂.evalTime t))]
      with x hx₁ hx₂ hb hf
    rw [hb, hf, Pi.add_apply]
    linear_combination hx₁ + hx₂

/-- Scalar homogeneity of `IsLinearWaveSolution`. -/
theorem IsLinearWaveSolution.smul {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s} {T : ℝ}
    {F u : SpacetimeSobolev ⊤ s T} (c : ℝ) (hu : IsLinearWaveSolution V hs F u) :
    IsLinearWaveSolution V hs (c • F) (c • u) := by
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · rw [SpacetimeSobolev.smul_evalTime, hu.1, smul_zero]
  · rw [SpacetimeSobolev.smul_dt1, hu.2.1, smul_zero]
  · have hbox : (c • u).boxSlice hs t = c • u.boxSlice hs t :=
      SpacetimeSobolev.smul_boxSlice c u hs t
    have hval : Wkp.value s ((c • F).evalTime t) = c • Wkp.value s (F.evalTime t) := by
      rw [SpacetimeSobolev.smul_evalTime, ← Wkp.valueL_apply, map_smul, Wkp.valueL_apply]
    rw [hbox, hval, SpacetimeSobolev.smul_continuousRep]
    filter_upwards [hu.2.2 t ht, lp_top_smul_ae c (u.boxSlice hs t),
      lp_top_smul_ae c (Wkp.value s (F.evalTime t))] with x hx hb hf
    rw [hb, hf, Pi.smul_apply, smul_eq_mul]
    linear_combination c * hx

/-- Negation closure of `IsLinearWaveSolution`. -/
theorem IsLinearWaveSolution.neg {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s} {T : ℝ}
    {F u : SpacetimeSobolev ⊤ s T} (hu : IsLinearWaveSolution V hs F u) :
    IsLinearWaveSolution V hs (-F) (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1 : ℝ)

/-- Subtraction closure of `IsLinearWaveSolution`. -/
theorem IsLinearWaveSolution.sub {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s} {T : ℝ}
    {F₁ F₂ u₁ u₂ : SpacetimeSobolev ⊤ s T} (hu₁ : IsLinearWaveSolution V hs F₁ u₁)
    (hu₂ : IsLinearWaveSolution V hs F₂ u₂) :
    IsLinearWaveSolution V hs (F₁ - F₂) (u₁ - u₂) := by
  simpa only [sub_eq_add_neg] using hu₁.add hu₂.neg

/-- Difference of two solutions of `IsLinearWaveSolution V hs F` with the same source `F` solves
the homogeneous linear wave equation `IsLinearWaveSolution V hs 0 (u₁ - u₂)`. -/
theorem IsLinearWaveSolution.sub_of_same_source {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s} {T : ℝ}
    {F u₁ u₂ : SpacetimeSobolev ⊤ s T} (hu₁ : IsLinearWaveSolution V hs F u₁)
    (hu₂ : IsLinearWaveSolution V hs F u₂) :
    IsLinearWaveSolution V hs 0 (u₁ - u₂) := by
  simpa only [sub_self] using hu₁.sub hu₂

/-- Any solution `u` of `IsLinearWaveSolution V hs F u` vanishes identically for all past times
`t ≤ 0`. -/
theorem IsLinearWaveSolution.evalTime_eq_zero_of_nonpos {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s}
    {T : ℝ} {F u : SpacetimeSobolev ⊤ s T} (hu : IsLinearWaveSolution V hs F u) {t : ℝ}
    (ht : t ≤ 0) :
    u.evalTime t = 0 :=
  ((isLinearWaveSolution_iff_isCubicWaveSolution_zero V hs F u).mp hu).evalTime_eq_zero_of_nonpos ht

/-- The continuous representative `u.continuousRep hs` of any linear wave solution vanishes on the
past half-space `{z : Spacetime3 | z.snd ≤ 0}`. -/
theorem IsLinearWaveSolution.continuousRep_eq_zero_of_timeCoord_nonpos {V : Spacetime3 → ℝ}
    {s : ℕ} {hs : 2 ≤ s} {T : ℝ} {F u : SpacetimeSobolev ⊤ s T}
    (hu : IsLinearWaveSolution V hs F u) {z : Spacetime3} (hz : z.snd ≤ 0) :
    u.continuousRep hs z = 0 :=
  ((isLinearWaveSolution_iff_isCubicWaveSolution_zero V hs F u).mp
    hu).continuousRep_eq_zero_of_timeCoord_nonpos hz

/-- Non-tautology witness: `u = 0` cannot solve `IsLinearWaveSolution V hs F 0` when `F.evalTime t₀`
is nonzero at some interior time `t₀ ∈ (0, T)`. -/
theorem not_isLinearWaveSolution_zero_of_evalTime_ne_zero {V : Spacetime3 → ℝ} {s : ℕ}
    (hs : 2 ≤ s) {T t₀ : ℝ} {F : SpacetimeSobolev ⊤ s T} (ht₀ : t₀ ∈ Set.Ioo 0 T)
    (hF : F.evalTime t₀ ≠ 0) :
    ¬ IsLinearWaveSolution V hs F 0 := by
  rw [isLinearWaveSolution_iff_isCubicWaveSolution_zero]
  exact not_isCubicWaveSolution_zero_of_evalTime_ne_zero hs ht₀ hF

/-- **Duhamel defect identity**: if `u` solves the cubic wave equation `□u + V u + h u^3 = F`,
`u_lin` solves the linear wave equation `(□ + V) u_lin = F`, and `u_nl` solves the linear wave
equation `(□ + V) u_nl = G` where `G(t)` agrees almost everywhere with `x ↦ h(t, x) u(t, x)^3` for
all `t ∈ (0, T)`, then the defect `u - (u_lin - u_nl)` solves the homogeneous linear wave equation
`(□ + V)(u - (u_lin - u_nl)) = 0`. -/
theorem IsCubicWaveSolution.isLinearWaveSolution_duhamel_defect {V h : Spacetime3 → ℝ} {s : ℕ}
    {hs : 2 ≤ s} {T : ℝ} {F G u u_lin u_nl : SpacetimeSobolev ⊤ s T}
    (hu : IsCubicWaveSolution V h hs F u)
    (hlin : IsLinearWaveSolution V hs F u_lin)
    (hnl : IsLinearWaveSolution V hs G u_nl)
    (hG : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      (Wkp.value s (G.evalTime t) : E3 → ℝ) =ᵐ[volume]
        fun x ↦ h (mkSpacetime t x) * (u.continuousRep hs (mkSpacetime t x)) ^ 3) :
    IsLinearWaveSolution V hs 0 (u - (u_lin - u_nl)) := by
  have hu_lin_fg : IsLinearWaveSolution V hs (F - G) u := by
    rw [isCubicWaveSolution_iff] at hu
    refine ⟨hu.1, hu.2.1, fun t ht ↦ ?_⟩
    have hval : Wkp.value s ((F - G).evalTime t) =
        Wkp.value s (F.evalTime t) - Wkp.value s (G.evalTime t) := by
      rw [SpacetimeSobolev.sub_evalTime, ← Wkp.valueL_apply, map_sub, Wkp.valueL_apply,
        Wkp.valueL_apply]
    rw [hval]
    filter_upwards [hu.2.2 t ht, hG t ht,
      lp_top_sub_ae (Wkp.value s (F.evalTime t)) (Wkp.value s (G.evalTime t))]
      with x hux hGx hsub
    rw [hsub, hGx]
    linarith
  exact hu_lin_fg.sub_of_same_source (hlin.sub hnl)

/-- Two-potential difference identity: if `(□ + V₁) u₁ = F₁` and `(□ + V₂) u₂ = F₂`, then
`u₁ - u₂` solves `(□ + V₁)(u₁ - u₂) = G` whenever `G` represents `(F₁ - F₂) - (V₁ - V₂) u₂`. -/
theorem IsLinearWaveSolution.sub_potential_diff {V₁ V₂ : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s}
    {T : ℝ} {F₁ F₂ G u₁ u₂ : SpacetimeSobolev ⊤ s T}
    (hu₁ : IsLinearWaveSolution V₁ hs F₁ u₁)
    (hu₂ : IsLinearWaveSolution V₂ hs F₂ u₂)
    (hG : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      (Wkp.value s (G.evalTime t) : E3 → ℝ) =ᵐ[volume]
        fun x ↦ (Wkp.value s ((F₁ - F₂).evalTime t) : E3 → ℝ) x -
          (V₁ (mkSpacetime t x) - V₂ (mkSpacetime t x)) *
            u₂.continuousRep hs (mkSpacetime t x)) :
    IsLinearWaveSolution V₁ hs G (u₁ - u₂) := by
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · rw [SpacetimeSobolev.sub_evalTime, hu₁.1, hu₂.1, sub_zero]
  · rw [SpacetimeSobolev.sub_dt1, hu₁.2.1, hu₂.2.1, sub_zero]
  · have hbox : (u₁ - u₂).boxSlice hs t = u₁.boxSlice hs t - u₂.boxSlice hs t :=
      SpacetimeSobolev.sub_boxSlice u₁ u₂ hs t
    have hval : Wkp.value s ((F₁ - F₂).evalTime t) =
        Wkp.value s (F₁.evalTime t) - Wkp.value s (F₂.evalTime t) := by
      rw [SpacetimeSobolev.sub_evalTime, ← Wkp.valueL_apply, map_sub, Wkp.valueL_apply,
        Wkp.valueL_apply]
    rw [hbox, SpacetimeSobolev.sub_continuousRep]
    filter_upwards [hu₁.2.2 t ht, hu₂.2.2 t ht, hG t ht,
      lp_top_sub_ae (u₁.boxSlice hs t) (u₂.boxSlice hs t),
      lp_top_sub_ae (Wkp.value s (F₁.evalTime t)) (Wkp.value s (F₂.evalTime t))]
      with x hx₁ hx₂ hGx hb hf
    have hf' : (Wkp.value s ((F₁ - F₂).evalTime t) : E3 → ℝ) x =
        (Wkp.value s (F₁.evalTime t) : E3 → ℝ) x -
          (Wkp.value s (F₂.evalTime t) : E3 → ℝ) x := by
      rw [hval]
      exact hf
    rw [hb, Pi.sub_apply, hGx, hf']
    linarith

/-- **Potential perturbation / sub-leading remainder PDE identity**: if `u` solves `(□ + V) u = F`
and `u_fre` solves the free wave equation `□u_fre = F_fre`, then `u - u_fre` solves
`(□ + V)(u - u_fre) = G_rem` for any source `G_rem` agreeing almost everywhere on `(0, T)` with
`(F - F_fre) - V u_fre`. -/
theorem IsLinearWaveSolution.sub_free_eq_rem {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s} {T : ℝ}
    {F F_fre G_rem u u_fre : SpacetimeSobolev ⊤ s T}
    (hu : IsLinearWaveSolution V hs F u)
    (hufre : IsLinearWaveSolution 0 hs F_fre u_fre)
    (hG : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      (Wkp.value s (G_rem.evalTime t) : E3 → ℝ) =ᵐ[volume]
        fun x ↦ (Wkp.value s ((F - F_fre).evalTime t) : E3 → ℝ) x -
          V (mkSpacetime t x) * u_fre.continuousRep hs (mkSpacetime t x)) :
    IsLinearWaveSolution V hs G_rem (u - u_fre) := by
  refine hu.sub_potential_diff hufre fun t ht ↦ ?_
  simpa only [Pi.zero_apply, sub_zero] using hG t ht

end LinearWavePDE

/-! ### 2. Uniqueness, linear forward selector, observation map & exterior support vanishing -/

section LinearForwardMap

/-- Uniqueness predicate `∃! u, IsLinearWaveSolution V hs F u` for a whole-space source `F`. -/
def HasUniqueLinearWaveSolution (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F : SpacetimeSobolev ⊤ s T) : Prop :=
  ∃! u : SpacetimeSobolev ⊤ s T, IsLinearWaveSolution V hs F u

/-- Definitional unfolding of `TauCeti.HasUniqueLinearWaveSolution`. -/
theorem hasUniqueLinearWaveSolution_def (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F : SpacetimeSobolev ⊤ s T) :
    HasUniqueLinearWaveSolution V hs F =
      (∃! u : SpacetimeSobolev ⊤ s T, IsLinearWaveSolution V hs F u) := (rfl)

/-- Equivalence characterization of `TauCeti.HasUniqueLinearWaveSolution`. -/
@[grind =]
theorem hasUniqueLinearWaveSolution_iff (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F : SpacetimeSobolev ⊤ s T) :
    HasUniqueLinearWaveSolution V hs F ↔
      ∃! u : SpacetimeSobolev ⊤ s T, IsLinearWaveSolution V hs F u := Iff.rfl

/-- `HasUniqueLinearWaveSolution V hs F` coincides with `HasUniqueCubicWaveSolution V 0 hs F`. -/
theorem hasUniqueLinearWaveSolution_iff_hasUniqueCubicWaveSolution_zero (V : Spacetime3 → ℝ)
    {s : ℕ} (hs : 2 ≤ s) {T : ℝ} (F : SpacetimeSobolev ⊤ s T) :
    HasUniqueLinearWaveSolution V hs F ↔ HasUniqueCubicWaveSolution V 0 hs F := by
  rw [hasUniqueLinearWaveSolution_def, hasUniqueCubicWaveSolution_def]
  exact existsUnique_congr fun u ↦ isLinearWaveSolution_iff_isCubicWaveSolution_zero V hs F u

/-- **Homogeneous uniqueness implies general uniqueness**: if `(□ + V) w = 0` has a unique solution
(necessarily `w = 0`), then any two solutions `u₁, u₂` of `IsLinearWaveSolution V hs F` with the
same source `F` coincide. -/
theorem IsLinearWaveSolution.eq_of_unique_homogeneous {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s}
    {T : ℝ} {F u₁ u₂ : SpacetimeSobolev ⊤ s T}
    (huniq0 : HasUniqueLinearWaveSolution V hs (0 : SpacetimeSobolev ⊤ s T))
    (hu₁ : IsLinearWaveSolution V hs F u₁)
    (hu₂ : IsLinearWaveSolution V hs F u₂) :
    u₁ = u₂ :=
  sub_eq_zero.mp (huniq0.unique (hu₁.sub_of_same_source hu₂) (isLinearWaveSolution_zero V hs))

/-- Homogeneous uniqueness upgrades any existence witness `IsLinearWaveSolution V hs F u` to
`HasUniqueLinearWaveSolution V hs F`. -/
theorem HasUniqueLinearWaveSolution.of_homogeneous {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s}
    {T : ℝ} {F u : SpacetimeSobolev ⊤ s T}
    (huniq0 : HasUniqueLinearWaveSolution V hs (0 : SpacetimeSobolev ⊤ s T))
    (hu : IsLinearWaveSolution V hs F u) :
    HasUniqueLinearWaveSolution V hs F :=
  ⟨u, hu, fun _ hv ↦ hv.eq_of_unique_homogeneous huniq0 hu⟩

/-- Under homogeneous uniqueness `HasUniqueLinearWaveSolution V hs 0`, any cubic wave solution `u`
admits the exact Duhamel decomposition `u = u_lin - u_nl`. -/
theorem IsCubicWaveSolution.eq_duhamel_of_unique_homogeneous {V h : Spacetime3 → ℝ} {s : ℕ}
    {hs : 2 ≤ s} {T : ℝ} {F G u u_lin u_nl : SpacetimeSobolev ⊤ s T}
    (huniq0 : HasUniqueLinearWaveSolution V hs (0 : SpacetimeSobolev ⊤ s T))
    (hu : IsCubicWaveSolution V h hs F u)
    (hlin : IsLinearWaveSolution V hs F u_lin)
    (hnl : IsLinearWaveSolution V hs G u_nl)
    (hG : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      (Wkp.value s (G.evalTime t) : E3 → ℝ) =ᵐ[volume]
        fun x ↦ h (mkSpacetime t x) * (u.continuousRep hs (mkSpacetime t x)) ^ 3) :
    u = u_lin - u_nl :=
  sub_eq_zero.mp
    ((hu.isLinearWaveSolution_duhamel_defect hlin hnl hG).eq_of_unique_homogeneous huniq0
      (isLinearWaveSolution_zero V hs))

/-- Forward linear wave selector `linearWaveSolution V hs F : SpacetimeSobolev ⊤ s T` returning a
solution of `IsLinearWaveSolution V hs F u` when one exists, and `0` otherwise. -/
def linearWaveSolution (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F : SpacetimeSobolev ⊤ s T) : SpacetimeSobolev ⊤ s T :=
  @dite _ (∃ u : SpacetimeSobolev ⊤ s T, IsLinearWaveSolution V hs F u)
    (Classical.propDecidable _) (fun hex ↦ hex.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `TauCeti.linearWaveSolution`. -/
theorem linearWaveSolution_def (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F : SpacetimeSobolev ⊤ s T) :
    linearWaveSolution V hs F =
      @dite _ (∃ u : SpacetimeSobolev ⊤ s T, IsLinearWaveSolution V hs F u)
        (Classical.propDecidable _) (fun hex ↦ hex.choose) (fun _ ↦ 0) := (rfl)

/-- Whenever `IsLinearWaveSolution V hs F u` holds for some `u`, `linearWaveSolution V hs F` is
itself a genuine solution of `IsLinearWaveSolution V hs F`. -/
theorem linearWaveSolution_spec {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s} {T : ℝ}
    {F : SpacetimeSobolev ⊤ s T} (hex : ∃ u, IsLinearWaveSolution V hs F u) :
    IsLinearWaveSolution V hs F (linearWaveSolution V hs F) := by
  rw [linearWaveSolution_def]
  split
  · next h' => exact h'.choose_spec
  · next h' => exact False.elim (h' hex)

/-- Under uniqueness `HasUniqueLinearWaveSolution V hs F`, `linearWaveSolution V hs F` equals any
verified solution `u` of `IsLinearWaveSolution V hs F u`. -/
theorem IsLinearWaveSolution.linearWaveSolution_eq {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s}
    {T : ℝ} {F u : SpacetimeSobolev ⊤ s T} (hu : IsLinearWaveSolution V hs F u)
    (huniq : HasUniqueLinearWaveSolution V hs F) :
    linearWaveSolution V hs F = u :=
  huniq.unique (linearWaveSolution_spec ⟨u, hu⟩) hu

/-- Under homogeneous uniqueness `HasUniqueLinearWaveSolution V hs 0`, `linearWaveSolution V hs F`
equals any verified solution `u` of `IsLinearWaveSolution V hs F u`. -/
theorem IsLinearWaveSolution.linearWaveSolution_eq_of_unique_homogeneous {V : Spacetime3 → ℝ}
    {s : ℕ} {hs : 2 ≤ s} {T : ℝ} {F u : SpacetimeSobolev ⊤ s T}
    (huniq0 : HasUniqueLinearWaveSolution V hs (0 : SpacetimeSobolev ⊤ s T))
    (hu : IsLinearWaveSolution V hs F u) :
    linearWaveSolution V hs F = u :=
  hu.linearWaveSolution_eq (huniq0.of_homogeneous hu)

/-- Unconditionally at zero source `F = 0`, `linearWaveSolution V hs 0` solves the homogeneous
linear wave equation `IsLinearWaveSolution V hs 0`. -/
theorem isLinearWaveSolution_linearWaveSolution_zero (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s)
    {T : ℝ} :
    IsLinearWaveSolution V hs 0 (linearWaveSolution V hs (0 : SpacetimeSobolev ⊤ s T)) :=
  linearWaveSolution_spec ⟨0, isLinearWaveSolution_zero V hs⟩

/-- Under homogeneous uniqueness, `linearWaveSolution V hs 0 = 0`. -/
theorem linearWaveSolution_zero_of_unique_homogeneous {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s}
    {T : ℝ} (huniq0 : HasUniqueLinearWaveSolution V hs (0 : SpacetimeSobolev ⊤ s T)) :
    linearWaveSolution V hs (0 : SpacetimeSobolev ⊤ s T) = 0 :=
  (isLinearWaveSolution_zero V hs).linearWaveSolution_eq huniq0

/-- **Linearized source-to-solution operator** `ℒ_V`: maps an active source
`f : obsSourceSubmodule ρ s T` to the observation-cylinder restriction
`u|_{℧} ∈ SpacetimeSobolev (spatialBallOpens ρ) s T` of `linearWaveSolution V hs f.1`. -/
def linearSourceToSolutionMap (ρ : ℝ) (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (f : obsSourceSubmodule ρ s T) : SpacetimeSobolev (spatialBallOpens ρ) s T :=
  SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤)
    (linearWaveSolution V hs (f : SpacetimeSobolev ⊤ s T))

/-- Definitional unfolding of `TauCeti.linearSourceToSolutionMap`. -/
theorem linearSourceToSolutionMap_def (ρ : ℝ) (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (f : obsSourceSubmodule ρ s T) :
    linearSourceToSolutionMap ρ V hs f =
      SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤)
        (linearWaveSolution V hs (f : SpacetimeSobolev ⊤ s T)) := (rfl)

/-- Under uniqueness, `linearSourceToSolutionMap ρ V hs f` equals `restrictSpatial le_top u` for
any verified whole-space solution `u` of `IsLinearWaveSolution V hs f.1 u`. -/
theorem linearSourceToSolutionMap_eq_of_unique {ρ : ℝ} {V : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s}
    {T : ℝ} {f : obsSourceSubmodule ρ s T} {u : SpacetimeSobolev ⊤ s T}
    (hu : IsLinearWaveSolution V hs (f : SpacetimeSobolev ⊤ s T) u)
    (huniq : HasUniqueLinearWaveSolution V hs (f : SpacetimeSobolev ⊤ s T)) :
    linearSourceToSolutionMap ρ V hs f =
      SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤) u := by
  rw [linearSourceToSolutionMap_def, hu.linearWaveSolution_eq huniq]

/-- Under homogeneous uniqueness, `linearSourceToSolutionMap ρ V hs 0 = 0`. -/
theorem linearSourceToSolutionMap_zero_of_unique_homogeneous (ρ : ℝ) {V : Spacetime3 → ℝ} {s : ℕ}
    {hs : 2 ≤ s} {T : ℝ}
    (huniq0 : HasUniqueLinearWaveSolution V hs (0 : SpacetimeSobolev ⊤ s T)) :
    linearSourceToSolutionMap ρ V hs (0 : obsSourceSubmodule ρ s T) = 0 := by
  rw [linearSourceToSolutionMap_def, Submodule.coe_zero,
    linearWaveSolution_zero_of_unique_homogeneous huniq0, map_zero]

/-- Additivity of `linearSourceToSolutionMap` on solvable active sources under homogeneous
uniqueness. -/
theorem linearSourceToSolutionMap_add_of_unique_homogeneous (ρ : ℝ) {V : Spacetime3 → ℝ} {s : ℕ}
    {hs : 2 ≤ s} {T : ℝ}
    (huniq0 : HasUniqueLinearWaveSolution V hs (0 : SpacetimeSobolev ⊤ s T))
    {f₁ f₂ : obsSourceSubmodule ρ s T}
    (hex₁ : ∃ u, IsLinearWaveSolution V hs (f₁ : SpacetimeSobolev ⊤ s T) u)
    (hex₂ : ∃ u, IsLinearWaveSolution V hs (f₂ : SpacetimeSobolev ⊤ s T) u) :
    linearSourceToSolutionMap ρ V hs (f₁ + f₂) =
      linearSourceToSolutionMap ρ V hs f₁ + linearSourceToSolutionMap ρ V hs f₂ := by
  have hu₁ := linearWaveSolution_spec hex₁
  have hu₂ := linearWaveSolution_spec hex₂
  have hsum : IsLinearWaveSolution V hs ((f₁ + f₂ : obsSourceSubmodule ρ s T) :
      SpacetimeSobolev ⊤ s T)
      (linearWaveSolution V hs f₁.1 + linearWaveSolution V hs f₂.1) := by
    rw [Submodule.coe_add]
    exact hu₁.add hu₂
  rw [linearSourceToSolutionMap_def, linearSourceToSolutionMap_def, linearSourceToSolutionMap_def,
    hsum.linearWaveSolution_eq_of_unique_homogeneous huniq0, map_add]

/-- Scalar homogeneity of `linearSourceToSolutionMap` on solvable active sources under homogeneous
uniqueness. -/
theorem linearSourceToSolutionMap_smul_of_unique_homogeneous (ρ : ℝ) {V : Spacetime3 → ℝ} {s : ℕ}
    {hs : 2 ≤ s} {T : ℝ}
    (huniq0 : HasUniqueLinearWaveSolution V hs (0 : SpacetimeSobolev ⊤ s T))
    (c : ℝ) {f : obsSourceSubmodule ρ s T}
    (hex : ∃ u, IsLinearWaveSolution V hs (f : SpacetimeSobolev ⊤ s T) u) :
    linearSourceToSolutionMap ρ V hs (c • f) =
      c • linearSourceToSolutionMap ρ V hs f := by
  have hu := linearWaveSolution_spec hex
  have hsmul : IsLinearWaveSolution V hs ((c • f : obsSourceSubmodule ρ s T) :
      SpacetimeSobolev ⊤ s T) (c • linearWaveSolution V hs f.1) := by
    rw [Submodule.coe_smul]
    exact hu.smul c
  rw [linearSourceToSolutionMap_def, linearSourceToSolutionMap_def,
    hsmul.linearWaveSolution_eq_of_unique_homogeneous huniq0, map_smul]

/-- Pointwise exterior vanishing of `u.continuousRep hs`: any whole-space field `u` belonging to
`obsSourceSubmodule R s T` (`s ≥ 2`) vanishes identically at every spacetime point `p : Spacetime3`
outside `closedBall 0 R` (`R < ‖p.fst‖`). -/
theorem continuousRep_eq_zero_of_mem_obsSourceSubmodule {R : ℝ} {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    {u : SpacetimeSobolev ⊤ s T} (hu : u ∈ obsSourceSubmodule R s T) {p : Spacetime3}
    (hp : R < ‖p.fst‖) :
    u.continuousRep hs p = 0 := by
  let hclosed := Metric.isClosed_closedBall (x := (0 : E3)) (ε := R)
  let W : Opens E3 := extComplOpens (⊤ : Opens E3) hclosed
  let hle : W ≤ ⊤ := extComplOpens_le (⊤ : Opens E3) hclosed
  have hres0 : SpacetimeSobolev.restrictSpatial hle u = 0 :=
    (mem_obsSourceSubmodule_iff u).mp hu
  have heval0 : Wkp.restrictL hle s (u.evalTime p.snd) = 0 := by
    rw [← SpacetimeSobolev.restrictSpatial_evalTime hle u p.snd, hres0,
      SpacetimeSobolev.zero_evalTime]
  have hval0 : Wkp.value s (Wkp.restrictL hle s (u.evalTime p.snd)) = 0 := by
    rw [heval0, ← Wkp.valueL_apply, map_zero]
  have hae_W : ∀ᵐ x ∂(volume : Measure E3).restrict (W : Set E3),
      u.continuousRep hs (mkSpacetime p.snd x) = 0 := by
    filter_upwards [ae_restrict_of_ae (u.evalTime_ae_eq_continuousRep hs p.snd),
      Wkp.value_restrictL_ae (mu := volume) (p := 2) hle s (u.evalTime p.snd),
      Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict (W : Set E3))] with x hrep hres hz0
    rw [← hrep, ← hres, hval0, hz0, Pi.zero_apply]
  have hae_vol : ∀ᵐ x ∂(volume : Measure E3), x ∈ (W : Set E3) →
      u.continuousRep hs (mkSpacetime p.snd x) = 0 :=
    (ae_restrict_iff' W.isOpen.measurableSet).mp hae_W
  have hpW : p.fst ∈ (W : Set E3) := by
    change p.fst ∈ (extComplOpens (⊤ : Opens E3) hclosed : Set E3)
    rw [coe_extComplOpens]
    refine ⟨?_, trivial⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]
    exact not_le.mpr hp
  have hcont_slice : Continuous (fun x : E3 ↦ u.continuousRep hs (mkSpacetime p.snd x)) := by
    have hmk : (fun x : E3 ↦ mkSpacetime p.snd x) =
        fun x : E3 ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm (x, p.snd) :=
      funext fun x ↦ mkSpacetime_def p.snd x
    have hcont_mk : Continuous (fun x : E3 ↦ mkSpacetime p.snd x) := by
      rw [hmk]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact (u.continuous_continuousRep hs).comp hcont_mk
  by_contra hne
  have hne' : u.continuousRep hs (mkSpacetime p.snd p.fst) ≠ 0 := by
    rwa [mkSpacetime_snd_fst]
  let U : Set E3 := {x : E3 | u.continuousRep hs (mkSpacetime p.snd x) ≠ 0} ∩ (W : Set E3)
  have hU_open : IsOpen U := (isOpen_ne_fun hcont_slice continuous_const).inter W.isOpen
  have hU_nonempty : U.Nonempty := ⟨p.fst, hne', hpW⟩
  have hae_false : ∀ᵐ _x ∂(volume : Measure E3).restrict U, False := by
    filter_upwards [ae_restrict_of_ae hae_vol, ae_restrict_mem hU_open.measurableSet] with x hx hxU
    exact hxU.1 (hx hxU.2)
  rw [eventually_false_iff_eq_bot, MeasureTheory.ae_eq_bot, Measure.restrict_eq_zero] at hae_false
  exact hU_open.measure_ne_zero volume hU_nonempty hae_false

/-- Subtype form of exterior continuous-representative vanishing: for any active source
`u : obsSourceSubmodule R s T` (`s ≥ 2`) and `p : Spacetime3` with `R < ‖p.fst‖`,
`u.1.continuousRep hs p = 0`. -/
theorem obsSourceSubmodule_continuousRep_eq_zero {R : ℝ} {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : obsSourceSubmodule R s T) {p : Spacetime3} (hp : R < ‖p.fst‖) :
    u.1.continuousRep hs p = 0 :=
  continuousRep_eq_zero_of_mem_obsSourceSubmodule hs u.2 hp

end LinearForwardMap

/-! ### 3. Compact spacetime cylinders & `C^k` / admissibility bounds -/

section CompactSpacetimeBounds

/-- Closed compact spacetime cylinder `[0, T] × closedBall 0 R` in `Spacetime3`:
`{p : Spacetime3 | p.snd ∈ Set.Icc 0 T ∧ ‖p.fst‖ ≤ R}`. -/
def spacetimeCylinderCompact (T R : ℝ) : Set Spacetime3 :=
  {p : Spacetime3 | p.snd ∈ Set.Icc 0 T ∧ ‖p.fst‖ ≤ R}

/-- Definitional unfolding of `TauCeti.spacetimeCylinderCompact`. -/
theorem spacetimeCylinderCompact_def (T R : ℝ) :
    spacetimeCylinderCompact T R =
      {p : Spacetime3 | p.snd ∈ Set.Icc 0 T ∧ ‖p.fst‖ ≤ R} := (rfl)

/-- Membership characterization for `TauCeti.spacetimeCylinderCompact`. -/
@[simp, grind =]
theorem mem_spacetimeCylinderCompact_iff {T R : ℝ} {p : Spacetime3} :
    p ∈ spacetimeCylinderCompact T R ↔ p.snd ∈ Set.Icc 0 T ∧ ‖p.fst‖ ≤ R := Iff.rfl

/-- Monotonicity of `spacetimeCylinderCompact` in the time horizon `T` and spatial radius `R`. -/
theorem spacetimeCylinderCompact_mono {T₁ T₂ R₁ R₂ : ℝ} (hT : T₁ ≤ T₂) (hR : R₁ ≤ R₂) :
    spacetimeCylinderCompact T₁ R₁ ⊆ spacetimeCylinderCompact T₂ R₂ := by
  intro p hp
  rw [mem_spacetimeCylinderCompact_iff] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans hT⟩, hp.2.trans hR⟩

/-- The spacetime origin `0` belongs to `spacetimeCylinderCompact T R` whenever `0 ≤ T` and
`0 ≤ R`. -/
theorem zero_mem_spacetimeCylinderCompact {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    (0 : Spacetime3) ∈ spacetimeCylinderCompact T R := by
  simp [hT, hR]

/-- The open observation cylinder `obsCylinder T ρ` is contained in
`spacetimeCylinderCompact T ρ`. -/
theorem obsCylinder_subset_spacetimeCylinderCompact (T ρ : ℝ) :
    obsCylinder T ρ ⊆ spacetimeCylinderCompact T ρ := by
  intro p hp
  rw [mem_obsCylinder_iff] at hp
  exact ⟨⟨hp.1.le, hp.2.1.le⟩, hp.2.2.le⟩

/-- `spacetimeCylinderCompact T R` is closed in `Spacetime3`. -/
theorem isClosed_spacetimeCylinderCompact (T R : ℝ) :
    IsClosed (spacetimeCylinderCompact T R) := by
  have h1 : IsClosed {p : Spacetime3 | 0 ≤ p.snd} :=
    isClosed_le continuous_const (WithLp.sndL 2 ℝ E3 ℝ).continuous
  have h2 : IsClosed {p : Spacetime3 | p.snd ≤ T} :=
    isClosed_le (WithLp.sndL 2 ℝ E3 ℝ).continuous continuous_const
  have h3 : IsClosed {p : Spacetime3 | ‖p.fst‖ ≤ R} :=
    isClosed_le (WithLp.fstL 2 ℝ E3 ℝ).continuous.norm continuous_const
  have heq : spacetimeCylinderCompact T R =
      ({p : Spacetime3 | 0 ≤ p.snd} ∩ {p : Spacetime3 | p.snd ≤ T}) ∩
        {p : Spacetime3 | ‖p.fst‖ ≤ R} := by
    ext p
    simp [spacetimeCylinderCompact_def]
  rw [heq]
  exact (h1.inter h2).inter h3

/-- `spacetimeCylinderCompact T R` is compact in `Spacetime3` for all `T, R : ℝ`. -/
theorem isCompact_spacetimeCylinderCompact (T R : ℝ) :
    IsCompact (spacetimeCylinderCompact T R) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_spacetimeCylinderCompact T R) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨|R| + |T|, fun p hp ↦ ?_⟩
  rw [mem_spacetimeCylinderCompact_iff] at hp
  have hfst : ‖p.fst‖ ≤ |R| := hp.2.trans (le_abs_self R)
  have hsnd : ‖p.snd‖ ≤ |T| := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_nonpos.mpr (abs_nonneg T)).trans hp.1.1, hp.1.2.trans (le_abs_self T)⟩
  have hprod : ‖p‖ ≤ ‖p.fst‖ + ‖p.snd‖ := WithLp.prod_norm_le_norm_fst_add_norm_snd p
  linarith

/-- The closure of `obsCylinder T ρ` is contained in `spacetimeCylinderCompact T ρ`. -/
theorem closure_obsCylinder_subset_spacetimeCylinderCompact (T ρ : ℝ) :
    closure (obsCylinder T ρ) ⊆ spacetimeCylinderCompact T ρ :=
  closure_minimal (obsCylinder_subset_spacetimeCylinderCompact T ρ)
    (isClosed_spacetimeCylinderCompact T ρ)

/-- Finite-speed-of-propagation domain enclosure: when `0 < T` and `0 < ρ`, the closed causal
diamond `closure (causalDiamond T ρ)` lies inside `spacetimeCylinderCompact T (ρ + T)`. -/
theorem closure_causalDiamond_subset_spacetimeCylinderCompact {T ρ : ℝ} (hT : 0 < T)
    (hρ : 0 < ρ) :
    closure (causalDiamond T ρ) ⊆ spacetimeCylinderCompact T (ρ + T) := by
  rw [closure_causalDiamond_eq hT hρ]
  intro p hp
  rcases hp with ⟨ht0, htT, hx1, _⟩
  exact ⟨⟨ht0, htT⟩, by linarith⟩

/-- Uniform `C^k` derivative norm bound on a subset `K ⊆ Spacetime3`: `0 ≤ M` and all iterated
Fréchet derivatives of `f` up to order `k` have operator norm at most `M` on `K`. -/
def HasCompactCkBound (k : ℕ) (K : Set Spacetime3) (M : ℝ) (f : Spacetime3 → ℝ) : Prop :=
  0 ≤ M ∧ ∀ j ≤ k, ∀ p ∈ K, ‖iteratedFDeriv ℝ j f p‖ ≤ M

/-- Definitional unfolding of `TauCeti.HasCompactCkBound`. -/
theorem hasCompactCkBound_def (k : ℕ) (K : Set Spacetime3) (M : ℝ) (f : Spacetime3 → ℝ) :
    HasCompactCkBound k K M f =
      (0 ≤ M ∧ ∀ j ≤ k, ∀ p ∈ K, ‖iteratedFDeriv ℝ j f p‖ ≤ M) := (rfl)

/-- Equivalence characterization of `TauCeti.HasCompactCkBound`. -/
@[simp, grind =]
theorem hasCompactCkBound_iff {k : ℕ} {K : Set Spacetime3} {M : ℝ} {f : Spacetime3 → ℝ} :
    HasCompactCkBound k K M f ↔
      0 ≤ M ∧ ∀ j ≤ k, ∀ p ∈ K, ‖iteratedFDeriv ℝ j f p‖ ≤ M := Iff.rfl

/-- Antitonicity of `HasCompactCkBound` in the derivative order `k₁ ≤ k₂`. -/
theorem HasCompactCkBound.mono_order {k₁ k₂ : ℕ} {K : Set Spacetime3} {M : ℝ}
    {f : Spacetime3 → ℝ} (hf : HasCompactCkBound k₂ K M f) (hk : k₁ ≤ k₂) :
    HasCompactCkBound k₁ K M f :=
  ⟨hf.1, fun j hj p hp ↦ hf.2 j (hj.trans hk) p hp⟩

/-- Antitonicity of `HasCompactCkBound` in the domain `K₁ ⊆ K₂`. -/
theorem HasCompactCkBound.mono_set {k : ℕ} {K₁ K₂ : Set Spacetime3} {M : ℝ}
    {f : Spacetime3 → ℝ} (hf : HasCompactCkBound k K₂ M f) (hK : K₁ ⊆ K₂) :
    HasCompactCkBound k K₁ M f :=
  ⟨hf.1, fun j hj p hp ↦ hf.2 j hj p (hK hp)⟩

/-- Monotonicity of `HasCompactCkBound` in the upper bound `M₁ ≤ M₂`. -/
theorem HasCompactCkBound.mono_bound {k : ℕ} {K : Set Spacetime3} {M₁ M₂ : ℝ}
    {f : Spacetime3 → ℝ} (hf : HasCompactCkBound k K M₁ f) (hM : M₁ ≤ M₂) :
    HasCompactCkBound k K M₂ f :=
  ⟨hf.1.trans hM, fun j hj p hp ↦ (hf.2 j hj p hp).trans hM⟩

/-- Pointwise `C⁰` extraction (`j = 0`) from `HasCompactCkBound`: `|f p| ≤ M` for every `p ∈ K`. -/
theorem HasCompactCkBound.abs_apply_le {k : ℕ} {K : Set Spacetime3} {M : ℝ} {f : Spacetime3 → ℝ}
    (hf : HasCompactCkBound k K M f) {p : Spacetime3} (hp : p ∈ K) :
    |f p| ≤ M := by
  have h0 := hf.2 0 (Nat.zero_le k) p hp
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0

/-- First-derivative extraction (`j = 1`) from `HasCompactCkBound` when `1 ≤ k`:
`‖fderiv ℝ f p‖ ≤ M` for every `p ∈ K`. -/
theorem HasCompactCkBound.norm_fderiv_le {k : ℕ} {K : Set Spacetime3} {M : ℝ} {f : Spacetime3 → ℝ}
    (hf : HasCompactCkBound k K M f) (hk : 1 ≤ k) {p : Spacetime3} (hp : p ∈ K) :
    ‖fderiv ℝ f p‖ ≤ M := by
  have h1 := hf.2 1 hk p hp
  rwa [norm_iteratedFDeriv_one] at h1

/-- The zero function satisfies `HasCompactCkBound k K M 0` for every `0 ≤ M`. -/
theorem hasCompactCkBound_zero (k : ℕ) (K : Set Spacetime3) {M : ℝ} (hM : 0 ≤ M) :
    HasCompactCkBound k K M 0 := by
  refine ⟨hM, fun j _ p _ ↦ ?_⟩
  have hcomp := (0 : ℝ →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left
    (contDiffAt_const (c := (0 : ℝ)) (x := p) (n := ∞)) (mod_cast le_top : (j : ℕ∞ω) ≤ ∞)
  have hfun : (⇑(0 : ℝ →L[ℝ] ℝ) ∘ fun _ : Spacetime3 ↦ (0 : ℝ)) = (0 : Spacetime3 → ℝ) := rfl
  rw [hfun, norm_zero, zero_mul] at hcomp
  exact hcomp.trans hM

/-- Every smooth function `f ∈ C^∞(Spacetime3, ℝ)` admits a strictly positive uniform `C^k` bound
`HasCompactCkBound k K M f` on any compact subset `K ⊆ Spacetime3`. -/
theorem exists_hasCompactCkBound_of_contDiff {K : Set Spacetime3} (hK : IsCompact K)
    {f : Spacetime3 → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ HasCompactCkBound k K M f := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, zero_le_one, fun _ _ _ hp ↦ False.elim hp⟩
  · have hsum_cont : ∀ s : Finset ℕ,
        Continuous (fun p : Spacetime3 ↦ ∑ j ∈ s, ‖iteratedFDeriv ℝ j f p‖) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa only [Finset.sum_empty] using continuous_const
      | cons j s _hj ih =>
        have hterm : Continuous (fun p : Spacetime3 ↦ ‖iteratedFDeriv ℝ j f p‖) :=
          (hf.continuous_iteratedFDeriv (mod_cast le_top)).norm
        have hadd : Continuous
            (fun p : Spacetime3 ↦ ‖iteratedFDeriv ℝ j f p‖ +
              ∑ i ∈ s, ‖iteratedFDeriv ℝ i f p‖) := Continuous.add hterm ih
        simpa only [Finset.sum_cons] using hadd
    let Φ : Spacetime3 → ℝ :=
      fun p ↦ 1 + ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f p‖
    have hΦ_cont : Continuous Φ := continuous_const.add (hsum_cont (Finset.range (k + 1)))
    obtain ⟨p₀, hp₀K, hp₀_max⟩ := hK.exists_isMaxOn hKne hΦ_cont.continuousOn
    have hΦ_ge_one : ∀ p : Spacetime3, 1 ≤ Φ p := fun p ↦ by
      have hsum : 0 ≤ ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f p‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    have hM_pos : 0 < Φ p₀ := lt_of_lt_of_le zero_lt_one (hΦ_ge_one p₀)
    refine ⟨Φ p₀, hM_pos, hM_pos.le, fun j hj p hp ↦ ?_⟩
    have hj_mem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hle_sum : ‖iteratedFDeriv ℝ j f p‖ ≤
        ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i f p‖ :=
      Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ i f p‖)
        (fun _ _ ↦ norm_nonneg _) hj_mem
    have hle_Φ : ‖iteratedFDeriv ℝ j f p‖ ≤ Φ p := by
      dsimp only [Φ]
      linarith
    exact hle_Φ.trans (isMaxOn_iff.mp hp₀_max p hp)

/-- For any admissible cubic wave pair `(V, h)` and any compact subset `K ⊆ Spacetime3`, both `V`
and `h` admit positive `C^k` bounds on `K`. -/
theorem exists_hasCompactCkBound_of_isAdmissibleCubicWavePair (V h : Spacetime3 → ℝ)
    [IsAdmissibleCubicWavePair V h] {K : Set Spacetime3} (hK : IsCompact K) (k : ℕ) :
    (∃ M_V : ℝ, 0 < M_V ∧ HasCompactCkBound k K M_V V) ∧
      (∃ M_h : ℝ, 0 < M_h ∧ HasCompactCkBound k K M_h h) :=
  ⟨exists_hasCompactCkBound_of_contDiff hK
      (IsAdmissibleCubicWavePair.contDiff_potential (h := h)) k,
    exists_hasCompactCkBound_of_contDiff hK
      (IsAdmissibleCubicWavePair.contDiff_cubic (V := V)) k⟩

/-- For any admissible cubic wave pair `(V, h)` and any compact subset `K ⊆ Spacetime3`, the smooth
nowhere-vanishing cubic coefficient `h` satisfies a uniform positive lower bound `c_h ≤ |h p|`
across all `p ∈ K`. -/
theorem exists_pos_lower_bound_of_isAdmissibleCubicWavePair (V h : Spacetime3 → ℝ)
    [IsAdmissibleCubicWavePair V h] {K : Set Spacetime3} (hK : IsCompact K) :
    ∃ c_h : ℝ, 0 < c_h ∧ ∀ p ∈ K, c_h ≤ |h p| := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ hp ↦ False.elim hp⟩
  · have hcont : Continuous (fun p : Spacetime3 ↦ |h p|) :=
      (IsAdmissibleCubicWavePair.contDiff_cubic (V := V) (h := h)).continuous.abs
    obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    have hpos : 0 < |h p₀| :=
      abs_pos.mpr (IsAdmissibleCubicWavePair.cubic_ne_zero (V := V) p₀)
    exact ⟨|h p₀|, hpos, fun p hp ↦ isMinOn_iff.mp hp₀_min p hp⟩

end CompactSpacetimeBounds

/-! ### 4. constant-potential base case & initial-velocity sharpness counterexample (under standard
  Lean axioms) -/

section BaseCaseAndSharpness

private lemma testFunctionLp_top_ae' (φ : 𝓓((⊤ : Opens E3), ℝ)) :
    (testFunctionLp (mu := volume) (Omega := (⊤ : Opens E3)) 2 φ : E3 → ℝ) =ᵐ[volume]
      (φ : E3 → ℝ) := by
  have h := (ae_restrict_iff' (⊤ : Opens E3).isOpen.measurableSet).mp
    (testFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens E3)) 2 φ)
  filter_upwards [h] with x hx
  exact hx trivial

private lemma restrictL_ofTestFunctionₗ_extCompl_eq_zero' {K : Set E3} (hK : IsClosed K) (s : ℕ)
    (φ : 𝓓((⊤ : Opens E3), ℝ)) (hsupp : tsupport (φ : E3 → ℝ) ⊆ K) :
    Wkp.restrictL (extComplOpens_le (⊤ : Opens E3) hK) s
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φ) = 0 := by
  let W := extComplOpens (⊤ : Opens E3) hK
  let hle := extComplOpens_le (⊤ : Opens E3) hK
  apply Wkp.ext s
  have hval0 : Wkp.value s (0 : Wkp (volume : Measure E3) W 2 s) = 0 := by
    rw [← Wkp.valueL_apply, map_zero]
  rw [hval0]
  apply Lp.ext
  have hae : (Wkp.value s (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φ) : E3 → ℝ) =ᵐ[volume]
      (φ : E3 → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_top_ae' φ
  filter_upwards [Wkp.value_restrictL_ae (mu := volume) (p := 2) hle s _, ae_restrict_of_ae hae,
    Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict (W : Set E3)),
    ae_restrict_mem W.isOpen.measurableSet] with x hx1 hx2 hx0 hxW
  rw [hx1, hx2, hx0, Pi.zero_apply]
  have hx_not_K : x ∉ K := ((coe_extComplOpens (⊤ : Opens E3) hK).subset hxW).1
  exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx_not_K (hsupp hmem)

private lemma ofTimeProfile_mem_obsSourceSubmodule' {ρ T : ℝ} (hT : 0 < T) {s : ℕ} (g : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (φ : 𝓓((⊤ : Opens E3), ℝ))
    (hsupp : tsupport (φ : E3 → ℝ) ⊆ Metric.closedBall 0 ρ) :
    SpacetimeSobolev.ofTimeProfile (T := T) g hg
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φ) ∈ obsSourceSubmodule ρ s T := by
  rw [mem_obsSourceSubmodule_iff]
  refine SpacetimeSobolev.eq_zero_of_evalTime_eq_zero hT _ fun t ht ↦ ?_
  have ht_max : t ∈ Set.Icc 0 (max 0 T) := by rwa [max_eq_right hT.le]
  rw [SpacetimeSobolev.restrictSpatial_evalTime,
    SpacetimeSobolev.ofTimeProfile_evalTime_of_mem g hg _ ht_max, map_smul,
    restrictL_ofTestFunctionₗ_extCompl_eq_zero' Metric.isClosed_closedBall s φ hsupp, smul_zero]

private lemma contDiff_laplacian_of_contDiff {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Δ f) := by
  have heq : Δ f = (traceCLM ℝ E3) ∘ iteratedGradientChain f 1 := by
    ext x
    rw [Function.comp_apply, traceCLM_apply, laplacian_eq_trace_iteratedGradientChain_one]
  rw [heq]
  refine (traceCLM ℝ E3).contDiff.comp (contDiff_iff_contDiffAt.mpr fun x ↦ ?_)
  exact contDiffAt_iteratedGradientChain (m := ∞) (n := ∞) hf.contDiffAt 1 (by simp)

private lemma continuousRep_ofTimeProfile_of_value_ae {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) {w : Wkp (volume : Measure E3) ⊤ 2 s}
    {f : E3 → ℝ} (hf_cont : Continuous f)
    (hw_ae : (Wkp.value s w : E3 → ℝ) =ᵐ[volume] f) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (max 0 T)) (x : E3) :
    (SpacetimeSobolev.ofTimeProfile (T := T) g hg w).continuousRep hs (mkSpacetime t x) =
      g t * f x := by
  let u : SpacetimeSobolev ⊤ s T := SpacetimeSobolev.ofTimeProfile g hg w
  have hae_u : (Wkp.value s (u.evalTime t) : E3 → ℝ) =ᵐ[volume] fun y ↦ g t * f y := by
    rw [SpacetimeSobolev.ofTimeProfile_evalTime_of_mem g hg w ht, ← Wkp.valueL_apply,
      map_smul, Wkp.valueL_apply]
    filter_upwards [lp_top_smul_ae (g t) (Wkp.value s w), hw_ae] with y hy1 hy2
    rw [hy1, hy2]
  have hcont_mk : Continuous (fun y : E3 ↦ mkSpacetime t y) := by
    have hmk : (fun y : E3 ↦ mkSpacetime t y) =
        fun y : E3 ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm (y, t) :=
      funext fun y ↦ mkSpacetime_def t y
    rw [hmk]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hcont_l : Continuous (fun y : E3 ↦ u.continuousRep hs (mkSpacetime t y)) :=
    (u.continuous_continuousRep hs).comp hcont_mk
  have hcont_r : Continuous (fun y : E3 ↦ g t * f y) := continuous_const.mul hf_cont
  exact congrFun ((hcont_l.ae_eq_iff_eq volume hcont_r).mp
    ((u.evalTime_ae_eq_continuousRep hs t).symm.trans hae_u)) x

private lemma boxSlice_ofTimeProfile_of_contDiff_ae {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) {w : Wkp (volume : Measure E3) ⊤ 2 s}
    {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hw_ae : (Wkp.value s w : E3 → ℝ) =ᵐ[volume] f) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (max 0 T)) :
    ((SpacetimeSobolev.ofTimeProfile (T := T) g hg w).boxSlice hs t : E3 → ℝ) =ᵐ[volume]
      fun x ↦ iteratedDeriv 2 g t * f x - g t * Δ f x := by
  let u : SpacetimeSobolev ⊤ s T := SpacetimeSobolev.ofTimeProfile g hg w
  have hbox_eq : u.boxSlice hs t =
      iteratedDeriv 2 g t • Wkp.value (s - 2) (Wkp.lowerOrderIter (Nat.sub_le s 2) w) -
        g t • Wkp.weakLaplacianL (Wkp.lowerOrderIter hs w) := by
    rw [SpacetimeSobolev.boxSlice_def,
      SpacetimeSobolev.ofTimeProfile_dt2_of_mem g hg w hs ht,
      ← Wkp.valueL_apply, map_smul, Wkp.valueL_apply,
      SpacetimeSobolev.spatialLaplacianSlice_def,
      SpacetimeSobolev.ofTimeProfile_evalTime_of_mem g hg w ht,
      ← Wkp.lowerOrderIterL_apply (j := 2) hs, map_smul, map_smul, Wkp.lowerOrderIterL_apply]
  have hae_s2 : (Wkp.value (s - 2) (Wkp.lowerOrderIter (Nat.sub_le s 2) w) : E3 → ℝ)
      =ᵐ[volume] f := by
    rwa [Wkp.value_lowerOrderIter (Nat.sub_le s 2) w]
  have hw2_ae : (Wkp.value 2 (Wkp.lowerOrderIter hs w) : E3 → ℝ)
      =ᵐ[(volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)] f := by
    rw [Wkp.value_lowerOrderIter hs w]
    simpa only [Opens.coe_top, Measure.restrict_univ] using hw_ae
  have hgrad_ae : (Wkp.iteratedGradient 1 (Wkp.lowerOrderIter hs w) :
      E3 → IteratedGradient E3 1) =ᵐ[volume] iteratedGradientChain f 1 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 (Wkp.lowerOrderIter hs w)
        (hf.of_le (by simp)).contDiffOn hw2_ae
  have hae_lap : (Wkp.weakLaplacianL (Wkp.lowerOrderIter hs w) : E3 → ℝ)
      =ᵐ[volume] Δ f := by
    have hcoe_tr : (Wkp.weakLaplacianL (Wkp.lowerOrderIter hs w) : E3 → ℝ) =ᵐ[volume]
        fun x ↦ LinearMap.trace ℝ E3 (Wkp.iteratedGradient 1 (Wkp.lowerOrderIter hs w) x) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Wkp.coeFn_weakLaplacianL (Wkp.lowerOrderIter hs w)
    filter_upwards [hcoe_tr, hgrad_ae] with x hx1 hx2
    rw [hx1, hx2, ← laplacian_eq_trace_iteratedGradientChain_one]
  rw [hbox_eq]
  filter_upwards [
    lp_top_sub_ae
      (iteratedDeriv 2 g t • Wkp.value (s - 2) (Wkp.lowerOrderIter (Nat.sub_le s 2) w))
      (g t • Wkp.weakLaplacianL (Wkp.lowerOrderIter hs w)),
    lp_top_smul_ae (iteratedDeriv 2 g t)
      (Wkp.value (s - 2) (Wkp.lowerOrderIter (Nat.sub_le s 2) w)),
    lp_top_smul_ae (g t) (Wkp.weakLaplacianL (Wkp.lowerOrderIter hs w)),
    hae_s2, hae_lap] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

/-- **Constant-potential base case (under standard Lean axioms)**: for every spatial observation
  radius `0 < ρ`, time
horizon `0 < T`, Sobolev order `2 ≤ s`, and constant potential `V₀ : ℝ`, there exist an explicit
nonzero active source `F ∈ obsSourceSubmodule ρ s T` (`F ≠ 0`) and a nonzero genuinely
time-evolving wave `u : SpacetimeSobolev ⊤ s T` (`u ≠ 0`,
`0 < u.continuousRep hs (mkSpacetime (T / 2) 0)`) solving `(□ + V₀) u = F` with vanishing past data.
-/
theorem exists_nonzero_linearWaveSolution_constPotential {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    {s : ℕ} (hs : 2 ≤ s) (V₀ : ℝ) :
    ∃ (F : obsSourceSubmodule ρ s T) (u : SpacetimeSobolev ⊤ s T),
      F ≠ 0 ∧ u ≠ 0 ∧
      0 < u.continuousRep hs (mkSpacetime (T / 2) 0) ∧
      IsLinearWaveSolution (fun _ ↦ V₀) hs (F : SpacetimeSobolev ⊤ s T) u := by
  let bump : ContDiffBump (0 : E3) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  have hbump_smooth : ContDiff ℝ ∞ (bump : E3 → ℝ) := bump.contDiff
  have htsupp_eq : tsupport (bump : E3 → ℝ) = Metric.closedBall 0 (ρ / 2) := bump.tsupport_eq
  have htsupp_bump : tsupport (bump : E3 → ℝ) ⊆ Metric.closedBall 0 ρ :=
    htsupp_eq.trans_subset (Metric.closedBall_subset_closedBall (by linarith))
  let φ : 𝓓((⊤ : Opens E3), ℝ) :=
    ⟨bump, hbump_smooth, bump.hasCompactSupport, subset_univ _⟩
  have hsupp_lap : Function.support (Δ (bump : E3 → ℝ)) ⊆ tsupport (bump : E3 → ℝ) := by
    intro x hx
    by_contra hx_not
    apply hx
    have hev : (bump : E3 → ℝ) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hx_not
    exact (laplacian_congr_nhds hev).eq_of_nhds.trans (congrFun laplacian_const x)
  let φLap : 𝓓((⊤ : Opens E3), ℝ) :=
    ⟨Δ (bump : E3 → ℝ), contDiff_laplacian_of_contDiff hbump_smooth,
      HasCompactSupport.of_support_subset_isCompact bump.hasCompactSupport.isCompact hsupp_lap,
      subset_univ _⟩
  let g3 : ℝ → ℝ := fun t ↦ t ^ 3
  let gV : ℝ → ℝ := fun t ↦ 6 * t + V₀ * t ^ 3
  have hg3 : ContDiff ℝ ∞ g3 := contDiff_id.pow 3
  have hgV : ContDiff ℝ ∞ gV :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_id.pow 3))
  let wφ := Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φ
  let wLap := Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φLap
  let u : SpacetimeSobolev ⊤ s T := SpacetimeSobolev.ofTimeProfile g3 hg3 wφ
  let F1 : SpacetimeSobolev ⊤ s T := SpacetimeSobolev.ofTimeProfile gV hgV wφ
  let F2 : SpacetimeSobolev ⊤ s T := SpacetimeSobolev.ofTimeProfile g3 hg3 wLap
  have hF_mem : F1 - F2 ∈ obsSourceSubmodule ρ s T :=
    Submodule.sub_mem _
      (ofTimeProfile_mem_obsSourceSubmodule' hT gV hgV φ htsupp_bump)
      (ofTimeProfile_mem_obsSourceSubmodule' hT g3 hg3 φLap
        ((closure_minimal hsupp_lap (isClosed_tsupport _)).trans htsupp_bump))
  let F : obsSourceSubmodule ρ s T := ⟨F1 - F2, hF_mem⟩
  have hmax : max 0 T = T := max_eq_right hT.le
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (max 0 T) := ⟨le_rfl, le_max_left 0 T⟩
  have hg3_deriv : ∀ t : ℝ, deriv g3 t = 3 * t ^ 2 := fun t ↦ by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using (hasDerivAt_pow 3 t).deriv
  have hg3_iter2 : ∀ t : ℝ, iteratedDeriv 2 g3 t = 6 * t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, (funext hg3_deriv : deriv g3 = fun τ ↦ 3 * τ ^ 2)]
    have hd := ((hasDerivAt_pow 2 t).const_mul 3).deriv
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hd
    linarith [hd]
  have hae_φ : (Wkp.value s wφ : E3 → ℝ) =ᵐ[volume] (bump : E3 → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_top_ae' φ
  have hae_lap : (Wkp.value s wLap : E3 → ℝ) =ᵐ[volume] Δ (bump : E3 → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_top_ae' φLap
  have hsol : IsLinearWaveSolution (fun _ ↦ V₀) hs F.1 u := by
    refine ⟨?_, ?_, fun t ht ↦ ?_⟩
    · rw [SpacetimeSobolev.ofTimeProfile_evalTime_of_mem g3 hg3 wφ h0_mem]; simp [g3]
    · rw [SpacetimeSobolev.ofTimeProfile_dt1_of_mem g3 hg3 wφ (Nat.le_of_succ_le hs) h0_mem,
        hg3_deriv 0]; simp
    · have ht_icc : t ∈ Set.Icc 0 (max 0 T) := by rw [hmax]; exact ⟨ht.1.le, ht.2.le⟩
      have hF_eval : Wkp.value s (F.1.evalTime t) =
          gV t • Wkp.value s wφ - g3 t • Wkp.value s wLap := by
        change Wkp.value s ((F1 - F2).evalTime t) = _
        rw [SpacetimeSobolev.sub_evalTime,
          SpacetimeSobolev.ofTimeProfile_evalTime_of_mem gV hgV wφ ht_icc,
          SpacetimeSobolev.ofTimeProfile_evalTime_of_mem g3 hg3 wLap ht_icc]
        simp only [← Wkp.valueL_apply, map_sub, map_smul]
      have hbox_ae := boxSlice_ofTimeProfile_of_contDiff_ae hs g3 hg3 hbump_smooth hae_φ ht_icc
      rw [hF_eval]
      filter_upwards [hbox_ae,
        lp_top_sub_ae (gV t • Wkp.value s wφ) (g3 t • Wkp.value s wLap),
        lp_top_smul_ae (gV t) (Wkp.value s wφ),
        lp_top_smul_ae (g3 t) (Wkp.value s wLap),
        hae_φ, hae_lap] with x hbx hsub hs1 hs2 hφx hlapx
      have hrep := continuousRep_ofTimeProfile_of_value_ae hs g3 hg3 hbump_smooth.continuous
        hae_φ ht_icc x
      rw [hbx, hsub, hs1, hs2, hφx, hlapx, hrep, hg3_iter2 t]
      dsimp only [gV, g3]
      ring
  have ht_mid_icc : T / 2 ∈ Set.Icc 0 (max 0 T) := by rw [hmax]; exact ⟨by linarith, by linarith⟩
  have hpos_mid : 0 < u.continuousRep hs (mkSpacetime (T / 2) 0) := by
    rw [show u.continuousRep hs (mkSpacetime (T / 2) 0) = g3 (T / 2) * bump 0 from
      continuousRep_ofTimeProfile_of_value_ae hs g3 hg3 hbump_smooth.continuous hae_φ
        ht_mid_icc 0]
    rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), mul_one]
    dsimp only [g3]
    positivity
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    rw [hu0, SpacetimeSobolev.zero_continuousRep] at hpos_mid
    exact lt_irrefl 0 hpos_mid
  have hF_ne : F ≠ 0 := by
    intro hF0
    have hF1_zero : (F : SpacetimeSobolev ⊤ s T) = 0 := congrArg Subtype.val hF0
    rw [hF1_zero] at hsol
    have hvanish : ∀ t ∈ Set.Ioo (0 : ℝ) T, 6 * t + V₀ * t ^ 3 = 0 := by
      intro t ht
      have ht_icc : t ∈ Set.Icc 0 (max 0 T) := by rw [hmax]; exact ⟨ht.1.le, ht.2.le⟩
      by_contra hne_t
      have hae_ball : ∀ᵐ _x ∂(volume : Measure E3).restrict (Metric.ball 0 (ρ / 4)), False := by
        filter_upwards [ae_restrict_of_ae (hsol.2.2 t ht),
          ae_restrict_of_ae (boxSlice_ofTimeProfile_of_contDiff_ae hs g3 hg3 hbump_smooth
            hae_φ ht_icc),
          ae_restrict_of_ae lp_top_zero_ae,
          ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hpde hbx hz0 hxm
        have hbump1 : bump x = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hxm)
        have hev1 : (bump : E3 → ℝ) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hxm] with y hy
          exact bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
        have hlap0 : Δ (bump : E3 → ℝ) x = 0 :=
          (laplacian_congr_nhds hev1).eq_of_nhds.trans (congrFun laplacian_const x)
        have hrep := continuousRep_ofTimeProfile_of_value_ae hs g3 hg3 hbump_smooth.continuous
          hae_φ ht_icc x
        rw [SpacetimeSobolev.zero_evalTime, ← Wkp.valueL_apply, map_zero, hz0, hbx, hrep,
          hg3_iter2 t, hbump1, hlap0] at hpde
        dsimp only [g3, Pi.zero_apply] at hpde
        exact hne_t (by linarith)
      rw [eventually_false_iff_eq_bot, MeasureTheory.ae_eq_bot,
        Measure.restrict_eq_zero] at hae_ball
      exact (Metric.measure_ball_pos volume (0 : E3) (by positivity)).ne' hae_ball
    have h1 := hvanish (T / 4) ⟨by linarith, by linarith⟩
    have h2 := hvanish (T / 2) ⟨by linarith, by linarith⟩
    have h9T : 9 * T = 0 := by linear_combination 8 * h1 - h2
    linarith
  exact ⟨F, u, hF_ne, hu_ne, hpos_mid, hsol⟩

private lemma schwartz_memLp_two (ψ : 𝓢(E3, ℝ)) (i : ℕ) :
    MemLp (iteratedFDeriv ℝ i (ψ : E3 → ℝ)) 2
      ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := by
  let g := iteratedFDeriv ℝ i (ψ : E3 → ℝ)
  have hg_meas : AEStronglyMeasurable g volume :=
    ((ψ.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).aestronglyMeasurable
  have hmem_vol : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg_meas]
    let C := SchwartzMap.seminorm ℝ 0 i ψ
    refine ((ψ.integrable_norm_iteratedFDeriv (μ := volume) i).const_mul C).mono'
      (hg_meas.norm.pow 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ψ i x)
      (norm_nonneg _)
  exact hmem_vol.restrict _

/-- **Sharpness of the initial-velocity vanishing condition `u.dt1 _ 0 = 0`**:
for every time horizon `0 < T` and Sobolev order `2 ≤ s`, there exist a smooth potential
`V : Spacetime3 → ℝ` (`ContDiff ℝ ∞ V`) and a nonzero wave `u : SpacetimeSobolev ⊤ s T` (`u ≠ 0`)
such that `u.evalTime 0 = 0` and `(□ + V) u = 0` almost everywhere on `(0, T) × ℝ³`, while
`u.dt1 _ 0 ≠ 0` and `u.continuousRep hs` takes strictly positive values inside `(0, T)`. Thus
dropping `u.dt1 _ 0 = 0` from `IsLinearWaveSolution` destroys uniqueness for the homogeneous linear
wave equation. -/
theorem exists_nonzero_zeroInitialPos_homogeneous_wave {T : ℝ} (hT : 0 < T) {s : ℕ}
    (hs : 2 ≤ s) :
    ∃ (V : Spacetime3 → ℝ) (u : SpacetimeSobolev ⊤ s T),
      ContDiff ℝ ∞ V ∧
      u ≠ 0 ∧
      (∃ t₀ ∈ Set.Ioo (0 : ℝ) T, 0 < u.continuousRep hs (mkSpacetime t₀ 0)) ∧
      u.evalTime 0 = 0 ∧
      u.dt1 (Nat.le_of_succ_le hs) 0 ≠ 0 ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ᵐ x : E3 ∂volume,
        (u.boxSlice hs t : E3 → ℝ) x +
          V (mkSpacetime t x) * u.continuousRep hs (mkSpacetime t x) = 0 := by
  let ψC : 𝓢(E3, ℂ) := SchwartzMap.gaussian (V := E3) (b := 1) (by simp)
  let ψ : 𝓢(E3, ℝ) := ψC.postcompCLM Complex.reCLM
  have hψ_apply : ∀ x : E3, (ψ : E3 → ℝ) x = Real.exp (-‖x‖ ^ 2) := fun x ↦ by
    change Complex.reCLM (ψC x) = Real.exp (-‖x‖ ^ 2)
    rw [Complex.reCLM_apply, SchwartzMap.gaussian_apply]
    have hexp : (-1 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, Complex.exp_ofReal_re]
  have hψ_pos : ∀ x : E3, 0 < (ψ : E3 → ℝ) x := fun x ↦ by
    rw [hψ_apply]
    exact Real.exp_pos _
  have hψ_smooth : ContDiff ℝ ∞ (ψ : E3 → ℝ) := ψ.smooth ⊤
  obtain ⟨wψ, hwψ_ae_top⟩ :=
    Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := (⊤ : Opens E3)) (p := 2) s
      (hψ_smooth.of_le (mod_cast le_top)).contDiffOn (fun i _ ↦ schwartz_memLp_two ψ i)
  have hwψ_ae : (Wkp.value s wψ : E3 → ℝ) =ᵐ[volume] (ψ : E3 → ℝ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hwψ_ae_top
  let V : Spacetime3 → ℝ := fun z ↦ 1 + Δ (ψ : E3 → ℝ) z.fst / (ψ : E3 → ℝ) z.fst
  have hV_smooth : ContDiff ℝ ∞ V := by
    have hfst_smooth : ContDiff ℝ ∞ (fun z : Spacetime3 ↦ z.fst) :=
      (WithLp.fstL 2 ℝ E3 ℝ).contDiff
    exact contDiff_const.add
      (((contDiff_laplacian_of_contDiff hψ_smooth).comp hfst_smooth).div
        (hψ_smooth.comp hfst_smooth) (fun z ↦ (hψ_pos z.fst).ne'))
  let u : SpacetimeSobolev ⊤ s T :=
    SpacetimeSobolev.ofTimeProfile Real.sin Real.contDiff_sin wψ
  have hmax : max 0 T = T := max_eq_right hT.le
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (max 0 T) := ⟨le_rfl, le_max_left 0 T⟩
  have hsin_iter2 : ∀ t : ℝ, iteratedDeriv 2 Real.sin t = -Real.sin t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]
  have hu_eval0 : u.evalTime 0 = 0 := by
    rw [SpacetimeSobolev.ofTimeProfile_evalTime_of_mem Real.sin Real.contDiff_sin wψ h0_mem,
      Real.sin_zero, zero_smul]
  have hu_dt1_ne : u.dt1 (Nat.le_of_succ_le hs) 0 ≠ 0 := by
    rw [SpacetimeSobolev.ofTimeProfile_dt1_of_mem Real.sin Real.contDiff_sin wψ
      (Nat.le_of_succ_le hs) h0_mem, Real.deriv_sin, Real.cos_zero, one_smul]
    intro hw0
    have hval0 : Wkp.value (s - 1) (Wkp.lowerOrderIter (Nat.sub_le s 1) wψ) = 0 := by
      rw [hw0, ← Wkp.valueL_apply, map_zero]
    rw [Wkp.value_lowerOrderIter (Nat.sub_le s 1) wψ] at hval0
    have hae0 : (ψ : E3 → ℝ) =ᵐ[volume] (0 : E3 → ℝ) := by
      refine hwψ_ae.symm.trans ?_
      rw [hval0]
      exact lp_top_zero_ae
    have h0_eq := congrFun ((hψ_smooth.continuous.ae_eq_iff_eq volume continuous_const).mp hae0) 0
    exact (hψ_pos 0).ne' h0_eq
  let t₀ : ℝ := min (T / 2) 1
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) zero_lt_one
  have ht₀_ioo : t₀ ∈ Set.Ioo (0 : ℝ) T :=
    ⟨ht₀_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have ht₀_icc : t₀ ∈ Set.Icc 0 (max 0 T) := by rw [hmax]; exact ⟨ht₀_ioo.1.le, ht₀_ioo.2.le⟩
  have hsin_t₀_pos : 0 < Real.sin t₀ :=
    Real.sin_pos_of_pos_of_lt_pi ht₀_pos
      (lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le one_lt_two Real.two_le_pi))
  have hu_t₀_pos : 0 < u.continuousRep hs (mkSpacetime t₀ 0) := by
    rw [show u.continuousRep hs (mkSpacetime t₀ 0) = Real.sin t₀ * (ψ : E3 → ℝ) 0 from
      continuousRep_ofTimeProfile_of_value_ae hs Real.sin Real.contDiff_sin hψ_smooth.continuous
        hwψ_ae ht₀_icc 0]
    exact mul_pos hsin_t₀_pos (hψ_pos 0)
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    rw [hu0, SpacetimeSobolev.zero_continuousRep] at hu_t₀_pos
    exact lt_irrefl 0 hu_t₀_pos
  refine ⟨V, u, hV_smooth, hu_ne, ⟨t₀, ht₀_ioo, hu_t₀_pos⟩, hu_eval0, hu_dt1_ne, fun t ht ↦ ?_⟩
  have ht_icc : t ∈ Set.Icc 0 (max 0 T) := by rw [hmax]; exact ⟨ht.1.le, ht.2.le⟩
  filter_upwards [boxSlice_ofTimeProfile_of_contDiff_ae hs Real.sin Real.contDiff_sin hψ_smooth
    hwψ_ae ht_icc] with x hbx
  have hrep := continuousRep_ofTimeProfile_of_value_ae hs Real.sin Real.contDiff_sin
    hψ_smooth.continuous hwψ_ae ht_icc x
  rw [hbx, hrep, hsin_iter2 t]
  simp only [V, mkSpacetime_fst]
  have hne_x : (ψ : E3 → ℝ) x ≠ 0 := (hψ_pos x).ne'
  field_simp [hne_x]
  ring

end BaseCaseAndSharpness

end TauCeti
