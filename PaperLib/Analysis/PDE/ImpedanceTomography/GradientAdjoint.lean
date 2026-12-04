module

public import PaperLib.Analysis.PDE.ImpedanceTomography.NeumannDirichlet
public import PaperLib.Analysis.PDE.ImpedanceTomography.PiecewiseHarmonic

import TauCeti.MeasureTheory.Function.L2Space

/-!
# Gradient-Restriction Operators, Adjoint Traces, and Cumulative Partitions

This module develops the variational gradient-restriction operators, Hilbert-space adjoint trace
identifications, and cumulative partition topology on bounded Lipschitz domains in
`WithLp 2 (ℝ × E)` (`[Nontrivial E]`), formalized under standard Lean axioms.

First, we define the bounded linear gradient-restriction operator `w1pGradientRestrictL` sending
`u ∈ H^1(Ω)` to `(∇u)|_S ∈ L^2(S; ℝ × E)` for any subset `S ⊆ Ω`, and compose it with the
Lax--Milgram potential maps `potentialMap` and `conductorPotentialMap` to form the exterior and
target-cell gradient-restriction operators `conductorExteriorGradientL`, `conductorCellGradientL`,
`insulatorExteriorGradientL`, and `insulatorCellGradientL`, recording their `L^2` norm-squared
identities.

Second, using Lax--Milgram coercivity of `conductivityFormL`, we identify the Hilbert-space
adjoints of these gradient-restriction operators with the mean-free boundary traces of weak
source potentials solving `∫_{Ω \setminus D} σ ⟪∇v, ∇ψ⟫ = ∫_S ⟪G, ∇ψ⟫`.

Third, for any finite family `P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))` of subdomains, we
define the cumulative closures `cumulClosure P k`, cumulative interiors `cumulInterior P k`, and
full exterior `cumulExterior Ω P`, and establish subdomain restriction of relatively open
boundary patches `IsOpenBoundaryPatch.restrict_subdomain` together with Lipschitz interior
inclusions.

## Main declarations

* `PaperLib.ImpedanceTomography.w1pGradientRestrictL`,
  `PaperLib.ImpedanceTomography.conductorExteriorGradientL`,
  `PaperLib.ImpedanceTomography.conductorCellGradientL`,
  `PaperLib.ImpedanceTomography.insulatorExteriorGradientL`,
  `PaperLib.ImpedanceTomography.insulatorCellGradientL`: bounded linear gradient-restriction
  operators and `L^2` norm-squared identities.
* `PaperLib.ImpedanceTomography.existsUnique_conductorSourcePotential`,
  `PaperLib.ImpedanceTomography.adjoint_conductorCellGradientL_eq`,
  `PaperLib.ImpedanceTomography.adjoint_conductorExteriorGradientL_eq`,
  `PaperLib.ImpedanceTomography.adjoint_insulatorExteriorGradientL_eq`,
  `PaperLib.ImpedanceTomography.adjoint_insulatorCellGradientL_eq`: Lax--Milgram source problems
  and adjoint trace identifications.
* `PaperLib.ImpedanceTomography.cumulClosure`, `PaperLib.ImpedanceTomography.cumulInterior`,
  `PaperLib.ImpedanceTomography.cumulExterior`,
  `PaperLib.ImpedanceTomography.IsOpenBoundaryPatch.restrict_subdomain`,
  `PaperLib.ImpedanceTomography.cumulInterior_le`,
  `PaperLib.ImpedanceTomography.cumulInterior_zero`: cumulative partition topology and subdomain
  boundary-patch restriction.
-/

public section

noncomputable section

namespace PaperLib.ImpedanceTomography

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Bounded linear gradient-restriction operators -/

section GradientRestriction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Bounded linear gradient-restriction operator `u ↦ (∇u)|_S` from `H^1(Ω)` to
`L^2(S; ℝ × E)` for any subset `S ⊆ Ω`. -/
def w1pGradientRestrictL (Ω : Opens (WithLp 2 (ℝ × E)))
    (S : Set (WithLp 2 (ℝ × E))) (hSΩ : S ⊆ (Ω : Set (WithLp 2 (ℝ × E)))) :
    W1p volume Ω 2 →L[ℝ] Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict S) :=
  (Lp.LpToLpOfMeasureLeSMul (p := 2) ENNReal.one_ne_top
    (by simpa only [one_smul] using Measure.restrict_mono hSΩ le_rfl)).comp
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))

/-- Definitional formula for `PaperLib.ImpedanceTomography.w1pGradientRestrictL`. -/
theorem w1pGradientRestrictL_def (Ω : Opens (WithLp 2 (ℝ × E)))
    (S : Set (WithLp 2 (ℝ × E))) (hSΩ : S ⊆ (Ω : Set (WithLp 2 (ℝ × E)))) :
    w1pGradientRestrictL Ω S hSΩ =
      (Lp.LpToLpOfMeasureLeSMul (p := 2) ENNReal.one_ne_top
        (by simpa only [one_smul] using Measure.restrict_mono hSΩ le_rfl)).comp
        (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) := by rfl

/-- Gradient restriction of a constant `H^1(Ω)` function vanishes. -/
@[simp, grind =] theorem w1pGradientRestrictL_const (Ω : Opens (WithLp 2 (ℝ × E)))
    (S : Set (WithLp 2 (ℝ × E))) (hSΩ : S ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    [IsFiniteMeasure (volume.restrict (SetLike.coe Ω))] (c : ℝ) :
    w1pGradientRestrictL Ω S hSΩ (W1p.const c) = 0 := by
  rw [w1pGradientRestrictL_def, ContinuousLinearMap.comp_apply, W1p.gradientL_apply,
    W1p.gradient_const, map_zero]

/-- Almost-everywhere agreement on `S` between `w1pGradientRestrictL` and `W1p.gradient`. -/
theorem w1pGradientRestrictL_coeFn_ae (Ω : Opens (WithLp 2 (ℝ × E)))
    (S : Set (WithLp 2 (ℝ × E))) (hSΩ : S ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    (u : W1p volume Ω 2) :
    (w1pGradientRestrictL Ω S hSΩ u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[volume.restrict S] W1p.gradient u := by
  rw [w1pGradientRestrictL_def, ContinuousLinearMap.comp_apply, W1p.gradientL_apply]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
    (by simpa only [one_smul] using Measure.restrict_mono hSΩ le_rfl) (W1p.gradient u)

private lemma lp2_inner_w1pGradientRestrictL_eq (Ω : Opens (WithLp 2 (ℝ × E)))
    (S : Set (WithLp 2 (ℝ × E))) (hSΩ : S ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    (G : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict S)) (u : W1p volume Ω 2) :
    ⟪G, w1pGradientRestrictL Ω S hSΩ u⟫_ℝ = ∫ x in S, ⟪G x, W1p.gradient u x⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [w1pGradientRestrictL_coeFn_ae Ω S hSΩ u] with x hx; rw [hx]

/-- `L^2` norm-squared identity `‖w1pGradientRestrictL Ω S hSΩ u‖ ^ 2 = ∫ x in S, ‖∇u x‖ ^ 2`. -/
theorem norm_w1pGradientRestrictL_sq (Ω : Opens (WithLp 2 (ℝ × E)))
    (S : Set (WithLp 2 (ℝ × E))) (hSΩ : S ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    (u : W1p volume Ω 2) :
    ‖w1pGradientRestrictL Ω S hSΩ u‖ ^ 2 = ∫ x in S, ‖W1p.gradient u x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp2_inner_w1pGradientRestrictL_eq]
  refine integral_congr_ae ?_
  filter_upwards [w1pGradientRestrictL_coeFn_ae Ω S hSΩ u] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

variable {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]

/-- Exterior gradient-restriction operator `f ↦ (∇u_f)|_{S_ext}` for the unperturbed full-domain
Lax--Milgram potential `u_f = potentialMap ... σ f`. -/
def conductorExteriorGradientL
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (S_ext : Set (WithLp 2 (ℝ × E))) (hS_ext : S_ext ⊆ (SetLike.coe Ω)) :
    l2MeanZeroSubmodule Γ →L[ℝ] Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict S_ext) :=
  (w1pGradientRestrictL Ω S_ext hS_ext).comp
    ((h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet ⊥ bot_le).subtypeL.comp
      (potentialMap hΩ hb hconn hpatch hσ))

/-- Definitional formula for `PaperLib.ImpedanceTomography.conductorExteriorGradientL`. -/
theorem conductorExteriorGradientL_def
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (S_ext : Set (WithLp 2 (ℝ × E))) (hS_ext : S_ext ⊆ (SetLike.coe Ω)) :
    conductorExteriorGradientL hΩ hb hconn hpatch hσ S_ext hS_ext =
      (w1pGradientRestrictL Ω S_ext hS_ext).comp
        ((h1ConductorSubmodule hΩ hb hpatch.subset_frontier
          hpatch.measurableSet ⊥ bot_le).subtypeL.comp
          (potentialMap hΩ hb hconn hpatch hσ)) := by rfl

/-- Pointwise evaluation of `PaperLib.ImpedanceTomography.conductorExteriorGradientL`. -/
@[simp, grind =] theorem conductorExteriorGradientL_apply
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (S_ext : Set (WithLp 2 (ℝ × E))) (hS_ext : S_ext ⊆ (SetLike.coe Ω))
    (f : l2MeanZeroSubmodule Γ) :
    conductorExteriorGradientL hΩ hb hconn hpatch hσ S_ext hS_ext f =
      w1pGradientRestrictL Ω S_ext hS_ext (potentialMap hΩ hb hconn hpatch hσ f).1 := by rfl

/-- `L^2` norm-squared formula for `conductorExteriorGradientL`. -/
theorem norm_conductorExteriorGradientL_sq
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (S_ext : Set (WithLp 2 (ℝ × E))) (hS_ext : S_ext ⊆ (SetLike.coe Ω))
    (f : l2MeanZeroSubmodule Γ) :
    ‖conductorExteriorGradientL hΩ hb hconn hpatch hσ S_ext hS_ext f‖ ^ 2 =
      ∫ x in S_ext, ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2 :=
  norm_w1pGradientRestrictL_sq Ω S_ext hS_ext (potentialMap hΩ hb hconn hpatch hσ f).1

/-- Target-cell gradient-restriction operator `f ↦ (∇û_f)|_{S_cell}` for the perfectly conducting
Lax--Milgram potential `û_f = conductorPotentialMap ... D ... f`. -/
def conductorCellGradientL
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ)
    (S_cell : Set (WithLp 2 (ℝ × E))) (hS_cell : S_cell ⊆ (SetLike.coe Ω)) :
    l2MeanZeroSubmodule Γ →L[ℝ] Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict S_cell) :=
  (w1pGradientRestrictL Ω S_cell hS_cell).comp
    ((h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD).subtypeL.comp
      (conductorPotentialMap hΩ hb hconn hpatch D hD hσ))

/-- Definitional formula for `PaperLib.ImpedanceTomography.conductorCellGradientL`. -/
theorem conductorCellGradientL_def
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ)
    (S_cell : Set (WithLp 2 (ℝ × E))) (hS_cell : S_cell ⊆ (SetLike.coe Ω)) :
    conductorCellGradientL hΩ hb hconn hpatch D hD hσ S_cell hS_cell =
      (w1pGradientRestrictL Ω S_cell hS_cell).comp
        ((h1ConductorSubmodule hΩ hb hpatch.subset_frontier
          hpatch.measurableSet D hD).subtypeL.comp
          (conductorPotentialMap hΩ hb hconn hpatch D hD hσ)) := by rfl

/-- Pointwise evaluation of `PaperLib.ImpedanceTomography.conductorCellGradientL`. -/
@[simp, grind =] theorem conductorCellGradientL_apply
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ)
    (S_cell : Set (WithLp 2 (ℝ × E))) (hS_cell : S_cell ⊆ (SetLike.coe Ω))
    (f : l2MeanZeroSubmodule Γ) :
    conductorCellGradientL hΩ hb hconn hpatch D hD hσ S_cell hS_cell f =
      w1pGradientRestrictL Ω S_cell hS_cell
        (conductorPotentialMap hΩ hb hconn hpatch D hD hσ f).1 := by rfl

/-- `L^2` norm-squared formula for `conductorCellGradientL`. -/
theorem norm_conductorCellGradientL_sq
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ)
    (S_cell : Set (WithLp 2 (ℝ × E))) (hS_cell : S_cell ⊆ (SetLike.coe Ω))
    (f : l2MeanZeroSubmodule Γ) :
    ‖conductorCellGradientL hΩ hb hconn hpatch D hD hσ S_cell hS_cell f‖ ^ 2 =
      ∫ x in S_cell,
        ‖W1p.gradient (conductorPotentialMap hΩ hb hconn hpatch D hD hσ f).1 x‖ ^ 2 :=
  norm_w1pGradientRestrictL_sq Ω S_cell hS_cell
    (conductorPotentialMap hΩ hb hconn hpatch D hD hσ f).1

/-- Insulator exterior gradient-restriction operator `f ↦ (∇u_f)|_{Ω \setminus U}` for the
full-domain Lax--Milgram potential `u_f = potentialMap ... σ f`. -/
def insulatorExteriorGradientL
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (U : Opens (WithLp 2 (ℝ × E))) :
    l2MeanZeroSubmodule Γ →L[ℝ]
      Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe Ω \ SetLike.coe U)) :=
  conductorExteriorGradientL hΩ hb hconn hpatch hσ (SetLike.coe Ω \ SetLike.coe U) sdiff_subset

/-- Definitional formula for `PaperLib.ImpedanceTomography.insulatorExteriorGradientL`. -/
theorem insulatorExteriorGradientL_def
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (U : Opens (WithLp 2 (ℝ × E))) :
    insulatorExteriorGradientL hΩ hb hconn hpatch hσ U =
      conductorExteriorGradientL hΩ hb hconn hpatch hσ
        (SetLike.coe Ω \ SetLike.coe U) sdiff_subset := by rfl

/-- Pointwise evaluation of `PaperLib.ImpedanceTomography.insulatorExteriorGradientL`. -/
@[simp, grind =] theorem insulatorExteriorGradientL_apply
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (U : Opens (WithLp 2 (ℝ × E))) (f : l2MeanZeroSubmodule Γ) :
    insulatorExteriorGradientL hΩ hb hconn hpatch hσ U f =
      w1pGradientRestrictL Ω (SetLike.coe Ω \ SetLike.coe U) sdiff_subset
        (potentialMap hΩ hb hconn hpatch hσ f).1 := by rfl

/-- `L^2` norm-squared formula for `insulatorExteriorGradientL`. -/
theorem norm_insulatorExteriorGradientL_sq
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (U : Opens (WithLp 2 (ℝ × E))) (f : l2MeanZeroSubmodule Γ) :
    ‖insulatorExteriorGradientL hΩ hb hconn hpatch hσ U f‖ ^ 2 =
      ∫ x in SetLike.coe Ω \ SetLike.coe U,
        ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2 :=
  norm_conductorExteriorGradientL_sq hΩ hb hconn hpatch hσ
    (SetLike.coe Ω \ SetLike.coe U) sdiff_subset f

/-- Insulator target-cell gradient-restriction operator `f ↦ (∇ǔ_f)|_{S_cell}` for the
subdomain Lax--Milgram potential `ǔ_f = potentialMap hU hbU hconnU hpatchU (hσ.mono hUΩ) f` on
`U ≤ Ω`. -/
def insulatorCellGradientL {U : Opens (WithLp 2 (ℝ × E))} {LU : ℝ≥0}
    (hU : (SetLike.coe U).IsLipschitzDomainWith LU) (hbU : IsBounded (SetLike.coe U))
    (hconnU : IsPreconnected (SetLike.coe U)) (hpatchU : IsOpenBoundaryPatch (SetLike.coe U) Γ)
    (hUΩ : U ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (S_cell : Set (WithLp 2 (ℝ × E))) (hS_cell : S_cell ⊆ (SetLike.coe U)) :
    l2MeanZeroSubmodule Γ →L[ℝ] Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict S_cell) :=
  conductorExteriorGradientL hU hbU hconnU hpatchU (hσ.mono hUΩ) S_cell hS_cell

/-- Definitional formula for `PaperLib.ImpedanceTomography.insulatorCellGradientL`. -/
theorem insulatorCellGradientL_def {U : Opens (WithLp 2 (ℝ × E))} {LU : ℝ≥0}
    (hU : (SetLike.coe U).IsLipschitzDomainWith LU) (hbU : IsBounded (SetLike.coe U))
    (hconnU : IsPreconnected (SetLike.coe U)) (hpatchU : IsOpenBoundaryPatch (SetLike.coe U) Γ)
    (hUΩ : U ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (S_cell : Set (WithLp 2 (ℝ × E))) (hS_cell : S_cell ⊆ (SetLike.coe U)) :
    insulatorCellGradientL hU hbU hconnU hpatchU hUΩ hσ S_cell hS_cell =
      conductorExteriorGradientL hU hbU hconnU hpatchU (hσ.mono hUΩ) S_cell hS_cell := by rfl

/-- Pointwise evaluation of `PaperLib.ImpedanceTomography.insulatorCellGradientL`. -/
@[simp, grind =] theorem insulatorCellGradientL_apply {U : Opens (WithLp 2 (ℝ × E))} {LU : ℝ≥0}
    (hU : (SetLike.coe U).IsLipschitzDomainWith LU) (hbU : IsBounded (SetLike.coe U))
    (hconnU : IsPreconnected (SetLike.coe U)) (hpatchU : IsOpenBoundaryPatch (SetLike.coe U) Γ)
    (hUΩ : U ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (S_cell : Set (WithLp 2 (ℝ × E))) (hS_cell : S_cell ⊆ (SetLike.coe U))
    (f : l2MeanZeroSubmodule Γ) :
    insulatorCellGradientL hU hbU hconnU hpatchU hUΩ hσ S_cell hS_cell f =
      w1pGradientRestrictL U S_cell hS_cell
        (potentialMap hU hbU hconnU hpatchU (hσ.mono hUΩ) f).1 := by rfl

/-- `L^2` norm-squared formula for `insulatorCellGradientL`. -/
theorem norm_insulatorCellGradientL_sq {U : Opens (WithLp 2 (ℝ × E))} {LU : ℝ≥0}
    (hU : (SetLike.coe U).IsLipschitzDomainWith LU) (hbU : IsBounded (SetLike.coe U))
    (hconnU : IsPreconnected (SetLike.coe U)) (hpatchU : IsOpenBoundaryPatch (SetLike.coe U) Γ)
    (hUΩ : U ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (S_cell : Set (WithLp 2 (ℝ × E))) (hS_cell : S_cell ⊆ (SetLike.coe U))
    (f : l2MeanZeroSubmodule Γ) :
    ‖insulatorCellGradientL hU hbU hconnU hpatchU hUΩ hσ S_cell hS_cell f‖ ^ 2 =
      ∫ x in S_cell,
        ‖W1p.gradient (potentialMap hU hbU hconnU hpatchU (hσ.mono hUΩ) f).1 x‖ ^ 2 :=
  norm_conductorExteriorGradientL_sq hU hbU hconnU hpatchU (hσ.mono hUΩ) S_cell hS_cell f

end GradientRestriction

/-! ### 2. Adjoint identifications via Lax--Milgram source problems -/

section AdjointIdentification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]

/-- Unique solvability of the weak interior dipole source problem on `H_{\diamond, D}^1(Ω)` for
any `G ∈ L^2(S; ℝ × E)` with `S ⊆ Ω`. -/
theorem existsUnique_conductorSourcePotential
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ)
    {S : Set (WithLp 2 (ℝ × E))} (hSΩ : S ⊆ (SetLike.coe Ω))
    (G : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict S)) :
    ∃! v : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD,
      ∀ ψ : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD,
        ∫ x in SetLike.coe Ω \ SetLike.coe D,
          σ x * ⟪W1p.gradient v.1 x, W1p.gradient ψ.1 x⟫_ℝ =
        ∫ x in S, ⟪G x, W1p.gradient ψ.1 x⟫_ℝ := by
  let hB := isCoercive_conductivityFormL hΩ hb hconn hpatch D hD hσ
  let ℓ : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD →L[ℝ] ℝ :=
    (innerSL ℝ G).comp ((w1pGradientRestrictL Ω S hSΩ).comp
      (h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD).subtypeL)
  refine ⟨IsCoercive.formSolutionMap hB ℓ 1, fun ψ ↦ ?_, fun v hv ↦ ?_⟩
  · have hsol := IsCoercive.apply_formSolutionMap hB ℓ 1 ψ
    simp only [conductivityFormL_apply, RCLike.inner_apply, conj_trivial, mul_one] at hsol
    exact hsol.trans (lp2_inner_w1pGradientRestrictL_eq Ω S hSΩ G ψ.1)
  · refine IsCoercive.eq_formSolutionMap hB ℓ fun ψ ↦ ?_
    simp only [conductivityFormL_apply, RCLike.inner_apply, conj_trivial, mul_one]
    exact (hv ψ).trans (lp2_inner_w1pGradientRestrictL_eq Ω S hSΩ G ψ.1).symm

/-- **Adjoint identification for `conductorCellGradientL`**. If `v ∈ H_{\diamond, D}^1(Ω)` solves
`∫_{Ω \setminus D} σ ⟪∇v, ∇ψ⟫ = ∫_S ⟪G, ∇ψ⟫` for all `ψ ∈ H_{\diamond, D}^1(Ω)`, then
`(conductorCellGradientL ... G).adjoint = meanZeroConductorTraceL ... v`. -/
theorem adjoint_conductorCellGradientL_eq
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ)
    {S : Set (WithLp 2 (ℝ × E))} (hSΩ : S ⊆ (SetLike.coe Ω))
    (G : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict S))
    (v : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD)
    (hv : ∀ ψ : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD,
      ∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ⟪W1p.gradient v.1 x, W1p.gradient ψ.1 x⟫_ℝ =
      ∫ x in S, ⟪G x, W1p.gradient ψ.1 x⟫_ℝ) :
    (conductorCellGradientL hΩ hb hconn hpatch D hD hσ S hSΩ).adjoint G =
      meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD v := by
  refine ext_inner_right ℝ fun f ↦ ?_
  let uf := conductorPotentialMap hΩ hb hconn hpatch D hD hσ f
  rw [ContinuousLinearMap.adjoint_inner_left]
  calc ⟪G, conductorCellGradientL hΩ hb hconn hpatch D hD hσ S hSΩ f⟫_ℝ
      = ∫ x in S, ⟪G x, W1p.gradient uf.1 x⟫_ℝ :=
          lp2_inner_w1pGradientRestrictL_eq Ω S hSΩ G uf.1
    _ = ∫ x in SetLike.coe Ω \ SetLike.coe D,
          σ x * ⟪W1p.gradient v.1 x, W1p.gradient uf.1 x⟫_ℝ := (hv uf).symm
    _ = conductivityFormL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD hσ.memLp_top
          v uf := (conductivityFormL_apply _ _ _ _ _ _ _ v uf).symm
    _ = conductivityFormL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD hσ.memLp_top
          uf v := conductivityFormL_symm _ _ _ _ _ _ _ v uf
    _ = ⟪f, meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD v⟫_ℝ :=
          conductivityFormL_conductorPotentialMap_eq hΩ hb hconn hpatch D hD hσ f v
    _ = ⟪meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD v, f⟫_ℝ :=
          real_inner_comm _ _

/-- **Adjoint identification for `conductorExteriorGradientL`**. If `v₁ ∈ H_\diamond^1(Ω)` solves
`∫_Ω σ ⟪∇v₁, ∇ψ⟫ = ∫_{S_ext} ⟪G₁, ∇ψ⟫` for all `ψ ∈ H_\diamond^1(Ω)`, then
`(conductorExteriorGradientL ...).adjoint G₁ = meanZeroConductorTraceL ... ⊥ bot_le ⟨v₁.1, ...⟩`. -/
theorem adjoint_conductorExteriorGradientL_eq
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    {S_ext : Set (WithLp 2 (ℝ × E))} (hS_ext : S_ext ⊆ (SetLike.coe Ω))
    (G₁ : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict S_ext))
    (v₁ : h1MeanZeroSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet)
    (hv₁ : ∀ ψ : h1MeanZeroSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet,
      ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient v₁.1 x, W1p.gradient ψ.1 x⟫_ℝ =
        ∫ x in S_ext, ⟪G₁ x, W1p.gradient ψ.1 x⟫_ℝ) :
    (conductorExteriorGradientL hΩ hb hconn hpatch hσ S_ext hS_ext).adjoint G₁ =
      meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet ⊥ bot_le
        ⟨v₁.1, (h1ConductorSubmodule_bot hΩ hb hpatch.subset_frontier
          hpatch.measurableSet).ge v₁.2⟩ := by
  refine ext_inner_right ℝ fun f ↦ ?_
  let uf := potentialMap hΩ hb hconn hpatch hσ f
  let v₁' : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet ⊥ bot_le :=
    ⟨v₁.1, (h1ConductorSubmodule_bot hΩ hb hpatch.subset_frontier
      hpatch.measurableSet).ge v₁.2⟩
  let uf₀ := conductorPotentialMap hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset) f
  have h1 : ⟪G₁, conductorExteriorGradientL hΩ hb hconn hpatch hσ S_ext hS_ext f⟫_ℝ =
      ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient v₁.1 x, W1p.gradient uf.1 x⟫_ℝ :=
    (lp2_inner_w1pGradientRestrictL_eq Ω S_ext hS_ext G₁ uf.1).trans
      (hv₁ ⟨uf.1, (h1ConductorSubmodule_bot hΩ hb hpatch.subset_frontier
        hpatch.measurableSet).le uf.2⟩).symm
  have huf_eq : uf.1 = uf₀.1 :=
    congrArg Subtype.val (DFunLike.congr_fun (potentialMap_def hΩ hb hconn hpatch hσ) f)
  have hs : SetLike.coe Ω \ SetLike.coe (⊥ : Opens (WithLp 2 (ℝ × E))) = SetLike.coe Ω := by
    simp only [Opens.coe_bot, sdiff_empty]
  have h2 : ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient v₁.1 x, W1p.gradient uf.1 x⟫_ℝ =
      ∫ x in SetLike.coe Ω \ SetLike.coe (⊥ : Opens (WithLp 2 (ℝ × E))),
        σ x * ⟪W1p.gradient uf₀.1 x, W1p.gradient v₁'.1 x⟫_ℝ := by
    rw [hs]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [v₁']
    rw [huf_eq, real_inner_comm]
  have h3 : ∫ x in SetLike.coe Ω \ SetLike.coe (⊥ : Opens (WithLp 2 (ℝ × E))),
      σ x * ⟪W1p.gradient uf₀.1 x, W1p.gradient v₁'.1 x⟫_ℝ =
      ⟪f, meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet
        ⊥ bot_le v₁'⟫_ℝ :=
    (conductivityFormL_apply hΩ hb hpatch.subset_frontier hpatch.measurableSet ⊥ bot_le
      (hσ.mono sdiff_subset).memLp_top uf₀ v₁').symm.trans
      (conductivityFormL_conductorPotentialMap_eq hΩ hb hconn hpatch ⊥ bot_le
        (hσ.mono sdiff_subset) f v₁')
  exact ((conductorExteriorGradientL hΩ hb hconn hpatch hσ S_ext hS_ext).adjoint_inner_left
    f G₁).trans (h1.trans (h2.trans (h3.trans (real_inner_comm _ f))))

/-- **Adjoint identification for `insulatorExteriorGradientL`**. -/
theorem adjoint_insulatorExteriorGradientL_eq
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (U : Opens (WithLp 2 (ℝ × E)))
    (G₁ : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe Ω \ SetLike.coe U)))
    (v₁ : h1MeanZeroSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet)
    (hv₁ : ∀ ψ : h1MeanZeroSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet,
      ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient v₁.1 x, W1p.gradient ψ.1 x⟫_ℝ =
        ∫ x in SetLike.coe Ω \ SetLike.coe U, ⟪G₁ x, W1p.gradient ψ.1 x⟫_ℝ) :
    (insulatorExteriorGradientL hΩ hb hconn hpatch hσ U).adjoint G₁ =
      meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet ⊥ bot_le
        ⟨v₁.1, (h1ConductorSubmodule_bot hΩ hb hpatch.subset_frontier
          hpatch.measurableSet).ge v₁.2⟩ :=
  adjoint_conductorExteriorGradientL_eq hΩ hb hconn hpatch hσ sdiff_subset G₁ v₁ hv₁

/-- **Adjoint identification for `insulatorCellGradientL`**. -/
theorem adjoint_insulatorCellGradientL_eq
    {U : Opens (WithLp 2 (ℝ × E))} {LU : ℝ≥0}
    (hU : (SetLike.coe U).IsLipschitzDomainWith LU) (hbU : IsBounded (SetLike.coe U))
    (hconnU : IsPreconnected (SetLike.coe U)) (hpatchU : IsOpenBoundaryPatch (SetLike.coe U) Γ)
    (hUΩ : U ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    {S_cell : Set (WithLp 2 (ℝ × E))} (hS_cell : S_cell ⊆ (SetLike.coe U))
    (G₂ : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict S_cell))
    (v₂ : h1MeanZeroSubmodule hU hbU hpatchU.subset_frontier hpatchU.measurableSet)
    (hv₂ : ∀ ψ : h1MeanZeroSubmodule hU hbU hpatchU.subset_frontier hpatchU.measurableSet,
      ∫ x in SetLike.coe U, σ x * ⟪W1p.gradient v₂.1 x, W1p.gradient ψ.1 x⟫_ℝ =
        ∫ x in S_cell, ⟪G₂ x, W1p.gradient ψ.1 x⟫_ℝ) :
    (insulatorCellGradientL hU hbU hconnU hpatchU hUΩ hσ S_cell hS_cell).adjoint G₂ =
      meanZeroConductorTraceL hU hbU hpatchU.subset_frontier hpatchU.measurableSet ⊥ bot_le
        ⟨v₂.1, (h1ConductorSubmodule_bot hU hbU hpatchU.subset_frontier
          hpatchU.measurableSet).ge v₂.2⟩ :=
  adjoint_conductorExteriorGradientL_eq hU hbU hconnU hpatchU (hσ.mono hUΩ) hS_cell G₂ v₂ hv₂

end AdjointIdentification

/-! ### 3. Cumulative partition topology and subdomain restriction -/

section CumulativeTopology

variable {E : Type*} [NormedAddCommGroup E]

/-- Cumulative closure `Q_k = ⋃_{j ≤ k} closure P_j` of the first `k + 1` partition cells. -/
def cumulClosure {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) (k : Fin (m + 1)) :
    Set (WithLp 2 (ℝ × E)) :=
  ⋃ (j : Fin (m + 1)) (_ : j.1 ≤ k.1), closure (SetLike.coe (P j))

/-- Definitional formula for `PaperLib.ImpedanceTomography.cumulClosure`. -/
theorem cumulClosure_def {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) (k : Fin (m + 1)) :
    cumulClosure P k = ⋃ (j : Fin (m + 1)) (_ : j.1 ≤ k.1), closure (SetLike.coe (P j)) := by rfl

/-- Membership in `PaperLib.ImpedanceTomography.cumulClosure`. -/
@[grind =] theorem mem_cumulClosure_iff {m : ℕ}
    (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) (k : Fin (m + 1))
    (x : WithLp 2 (ℝ × E)) :
    x ∈ cumulClosure P k ↔ ∃ j : Fin (m + 1), j.1 ≤ k.1 ∧ x ∈ closure (SetLike.coe (P j)) := by
  simp [cumulClosure_def]

/-- Cumulative interior `U_k = interior Q_k` of the first `k + 1` partition cells. -/
def cumulInterior {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) (k : Fin (m + 1)) :
    Opens (WithLp 2 (ℝ × E)) :=
  ⟨interior (cumulClosure P k), isOpen_interior⟩

/-- Definitional formula for `PaperLib.ImpedanceTomography.cumulInterior`. -/
theorem cumulInterior_def {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) (k : Fin (m + 1)) :
    cumulInterior P k = ⟨interior (cumulClosure P k), isOpen_interior⟩ := by rfl

/-- Underlying open set of `PaperLib.ImpedanceTomography.cumulInterior`. -/
@[simp, grind =] theorem coe_cumulInterior {m : ℕ}
    (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) (k : Fin (m + 1)) :
    (cumulInterior P k : Set (WithLp 2 (ℝ × E))) = interior (cumulClosure P k) := by rfl

/-- Every cumulative closure `cumulClosure P k` is closed. -/
theorem isClosed_cumulClosure {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E)))
    (k : Fin (m + 1)) : IsClosed (cumulClosure P k) :=
  isClosed_iUnion_of_finite fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure

/-- Exterior open set `Ω \setminus Q_m` of the full cumulative closure `Q_m`. -/
def cumulExterior (Ω : Opens (WithLp 2 (ℝ × E))) {m : ℕ}
    (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) : Opens (WithLp 2 (ℝ × E)) :=
  ⟨SetLike.coe Ω \ cumulClosure P (Fin.last m),
    Ω.isOpen.sdiff (isClosed_cumulClosure P (Fin.last m))⟩

/-- Definitional formula for `PaperLib.ImpedanceTomography.cumulExterior`. -/
theorem cumulExterior_def (Ω : Opens (WithLp 2 (ℝ × E))) {m : ℕ}
    (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) :
    cumulExterior Ω P =
      ⟨SetLike.coe Ω \ cumulClosure P (Fin.last m),
        Ω.isOpen.sdiff (isClosed_cumulClosure P (Fin.last m))⟩ := by rfl

/-- Underlying open set of `PaperLib.ImpedanceTomography.cumulExterior`. -/
@[simp, grind =] theorem coe_cumulExterior (Ω : Opens (WithLp 2 (ℝ × E))) {m : ℕ}
    (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) :
    (cumulExterior Ω P : Set (WithLp 2 (ℝ × E))) =
      SetLike.coe Ω \ cumulClosure P (Fin.last m) := by rfl

/-- The exterior open set `cumulExterior Ω P` is contained in `Ω`. -/
theorem cumulExterior_le (Ω : Opens (WithLp 2 (ℝ × E))) {m : ℕ}
    (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) : cumulExterior Ω P ≤ Ω :=
  sdiff_subset

/-- Set inclusion `SetLike.coe (cumulExterior Ω P) ⊆ SetLike.coe Ω`. -/
theorem cumulExterior_subset (Ω : Opens (WithLp 2 (ℝ × E))) {m : ℕ}
    (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) :
    SetLike.coe (cumulExterior Ω P) ⊆ SetLike.coe Ω :=
  sdiff_subset

/-- Each cell `P j` with `j ≤ k` is contained in `cumulInterior P k`. -/
theorem cell_le_cumulInterior {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E)))
    {j k : Fin (m + 1)} (hjk : j.1 ≤ k.1) : P j ≤ cumulInterior P k :=
  interior_maximal (subset_closure.trans (subset_iUnion₂_of_subset j hjk Subset.rfl)) (P j).isOpen

/-- Frontier preservation for a relatively open boundary patch `Γ` of `Ω` disjoint from
`closure (Ω \setminus U)`. -/
theorem IsOpenBoundaryPatch.restrict_subdomain
    {Ω U : Opens (WithLp 2 (ℝ × E))} {Γ : Set (WithLp 2 (ℝ × E))}
    (hUΩ : U ≤ Ω) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (hdisj : Disjoint Γ (closure (SetLike.coe Ω \ SetLike.coe U))) :
    IsOpenBoundaryPatch (SetLike.coe U) Γ := by
  rw [isOpenBoundaryPatch_iff] at hpatch ⊢
  obtain ⟨hΓF, hΓne, W, hWo, hΓeq⟩ := hpatch
  refine ⟨subset_frontier_of_disjoint_closure_diff hUΩ hΓF hdisj, hΓne,
    W \ closure (SetLike.coe Ω \ SetLike.coe U), hWo.sdiff isClosed_closure, ?_⟩
  ext x; simp only [mem_inter_iff, Set.mem_sdiff]; constructor
  · intro hx
    exact ⟨subset_frontier_of_disjoint_closure_diff hUΩ hΓF hdisj hx,
      (hΓeq ▸ hx).2, hdisj.notMem_of_mem_left hx⟩
  · rintro ⟨hxFU, hxW, hx_not_cl⟩
    have hxclΩ : x ∈ closure (SetLike.coe Ω) := closure_mono hUΩ (frontier_subset_closure hxFU)
    have hx_not_U : x ∉ SetLike.coe U := (U.isOpen.frontier_eq ▸ hxFU).2
    have hx_not_Ω : x ∉ SetLike.coe Ω := fun hxΩ ↦ hx_not_cl (subset_closure ⟨hxΩ, hx_not_U⟩)
    rw [hΓeq, Ω.isOpen.frontier_eq]; exact ⟨⟨hxclΩ, hx_not_Ω⟩, hxW⟩

end CumulativeTopology

section CumulativeLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every cumulative interior `cumulInterior P k` is contained in `Ω` whenever `P j ≤ Ω` for all `j`
and `Ω` is a Lipschitz domain. -/
theorem cumulInterior_le {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L)
    {m : ℕ} {P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))}
    (hP_le : ∀ j : Fin (m + 1), P j ≤ Ω) (k : Fin (m + 1)) :
    cumulInterior P k ≤ Ω := by
  have hsub : cumulClosure P k ⊆ closure (SetLike.coe Ω) :=
    iUnion₂_subset fun j _ ↦ closure_mono (hP_le j)
  calc (SetLike.coe (cumulInterior P k)) = interior (cumulClosure P k) := rfl
    _ ⊆ interior (closure (SetLike.coe Ω)) := interior_mono hsub
    _ = SetLike.coe Ω := interior_closure_eq_of_isLipschitzDomainWith hΩ

/-- At `k = 0`, the cumulative interior `cumulInterior P 0` coincides with `P 0` when `P 0` is a
Lipschitz domain. -/
theorem cumulInterior_zero {m : ℕ} {P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))} {L₀ : ℝ≥0}
    (hP₀ : (SetLike.coe (P 0)).IsLipschitzDomainWith L₀) : cumulInterior P 0 = P 0 := by
  apply Opens.ext
  have hcl0 : cumulClosure P 0 = closure (SetLike.coe (P 0)) := by
    ext x
    simp only [cumulClosure_def, Fin.val_zero, nonpos_iff_eq_zero, Fin.val_eq_zero_iff,
      mem_iUnion, exists_prop, exists_eq_left]
  change interior (cumulClosure P 0) = SetLike.coe (P 0)
  rw [hcl0, interior_closure_eq_of_isLipschitzDomainWith hP₀]

end CumulativeLipschitz

end PaperLib.ImpedanceTomography

end
