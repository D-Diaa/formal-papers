module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

import TauCeti.Analysis.Sobolev.WeakDeriv.Translation

/-!
# First-Order Homogeneous Vector-Valued Sobolev Spaces and Classical Regularity Bridges

This module defines the first-order homogeneous vector-valued Sobolev predicate
`PaperLib.MeasureTheory.MemHomogeneousW1p` (`\dot{W}^{1,p}(\Omega, \mu; F)`) and the canonical
weak Fréchet derivative representative `PaperLib.MeasureTheory.weakFDerivOn` on an open subset
`Ω` of a real normed space `E`, built directly on `TauCeti.HasWeakFDerivOn`. Requiring `L^p`
integrability solely on the weak Fréchet derivative field (without imposing global `L^p` decay on
`u` itself) captures constant far-field limits, globally Lipschitz maps, and critical homogeneous
Sobolev deformations on unbounded domains.

## Main definitions

* `PaperLib.MeasureTheory.MemHomogeneousW1p`, `PaperLib.MeasureTheory.memHomogeneousW1p_def`,
  `PaperLib.MeasureTheory.memHomogeneousW1p_iff`: first-order homogeneous Sobolev membership
  `u ∈ \dot{W}^{1,p}(Ω, μ; F)`.
* `PaperLib.MeasureTheory.weakFDerivOn`, `PaperLib.MeasureTheory.weakFDerivOn_def`,
  `PaperLib.MeasureTheory.weakFDerivOn_of_not_exists`: canonical weak Fréchet derivative
  representative on `Ω`.

## Main results

* `PaperLib.MeasureTheory.HasWeakFDerivOn.hasWeakFDerivOn_weakFDerivOn`,
  `PaperLib.MeasureTheory.HasWeakFDerivOn.weakFDerivOn_ae_eq`,
  `PaperLib.MeasureTheory.HasWeakFDerivOn.memLp_of_memHomogeneousW1p`,
  `PaperLib.MeasureTheory.HasWeakFDerivOn.eLpNorm_eq_weakFDerivOn`,
  `PaperLib.MeasureTheory.MemHomogeneousW1p.hasWeakFDerivOn_weakFDerivOn`,
  `PaperLib.MeasureTheory.MemHomogeneousW1p.memLp_weakFDerivOn`,
  `PaperLib.MeasureTheory.memHomogeneousW1p_iff_weakFDerivOn`: almost-everywhere uniqueness and
  canonical `L^p` characterization of `\dot{W}^{1,p}(Ω, μ; F)`.
* `PaperLib.MeasureTheory.LocallyLipschitzOn.weakFDerivOn_ae_eq_fderiv`,
  `PaperLib.MeasureTheory.LocallyLipschitzOn.memHomogeneousW1p_of_memLp_fderiv`,
  `PaperLib.MeasureTheory.LipschitzWith.hasWeakFDerivOn_fderiv`,
  `PaperLib.MeasureTheory.LipschitzWith.weakFDerivOn_ae_eq_fderiv`,
  `PaperLib.MeasureTheory.LipschitzWith.memHomogeneousW1p_of_memLp_fderiv`,
  `PaperLib.MeasureTheory.LipschitzWith.memHomogeneousW1p_top_of_memLp_fderiv`,
  `PaperLib.MeasureTheory.LipschitzWith.memHomogeneousW1p_infty`: Rademacher locally Lipschitz
  and global Lipschitz bridges.
* `PaperLib.MeasureTheory.ContDiffOn.weakFDerivOn_ae_eq_fderiv`,
  `PaperLib.MeasureTheory.ContDiffOn.memHomogeneousW1p_of_memLp_fderiv`,
  `PaperLib.MeasureTheory.ContDiff.hasWeakFDerivOn_fderiv`,
  `PaperLib.MeasureTheory.ContDiff.weakFDerivOn_ae_eq_fderiv`,
  `PaperLib.MeasureTheory.ContDiff.memHomogeneousW1p_of_memLp_fderiv`,
  `PaperLib.MeasureTheory.ContDiff.memHomogeneousW1p_top_of_memLp_fderiv`,
  `PaperLib.MeasureTheory.ContDiff.memHomogeneousW1p_of_hasCompactSupport`: classical `C¹` and
  `C_c¹` bridges.
* `PaperLib.MeasureTheory.hasWeakFDerivOn_const`, `PaperLib.MeasureTheory.memHomogeneousW1p_zero`,
  `PaperLib.MeasureTheory.memHomogeneousW1p_const`,
  `PaperLib.MeasureTheory.weakFDerivOn_zero_ae_eq`,
  `PaperLib.MeasureTheory.weakFDerivOn_const_ae_eq`, `PaperLib.MeasureTheory.MemHomogeneousW1p.neg`,
  `PaperLib.MeasureTheory.MemHomogeneousW1p.const_smul`,
  `PaperLib.MeasureTheory.MemHomogeneousW1p.add`, `PaperLib.MeasureTheory.MemHomogeneousW1p.sub`,
  `PaperLib.MeasureTheory.MemHomogeneousW1p.clm_comp`,
  `PaperLib.MeasureTheory.MemHomogeneousW1p.mono`,
  `PaperLib.MeasureTheory.MemHomogeneousW1p.congr_ae`,
  `PaperLib.MeasureTheory.MemHomogeneousW1p.comp_add_right_of_mapsTo`,
  `PaperLib.MeasureTheory.MemHomogeneousW1p.comp_add_right`,
  `PaperLib.MeasureTheory.MemHomogeneousW1p.comp_sub_const`: vector-space closure, continuous
  linear post-composition, congruence, and translation invariance.
* `PaperLib.MeasureTheory.memHomogeneousW1p_const_one_euclideanFinTwo`,
  `PaperLib.MeasureTheory.not_memLp_const_one_euclideanFinTwo`,
  `PaperLib.MeasureTheory.memHomogeneousW1p_and_not_memLp_const_one_euclideanFinTwo`: separation of
  `\dot{W}^{1,p}(\mathbb{R}^2)` from `L^p(\mathbb{R}^2)` by the nonzero constant map `1` for
  all `0 < p < ∞`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, DOI `10.1007/978-0-387-70914-7`.
* G. Leoni, *A First Course in Sobolev Spaces*, American Mathematical Society, 2017,
  DOI `10.1090/gsm/181`.
* V. Maz'ya, *Sobolev Spaces*, Springer, 2011, DOI `10.1007/978-3-642-15564-2`.
* W. P. Ziemer, *Weakly Differentiable Functions*, Springer, 1989,
  DOI `10.1007/978-1-4612-1015-3`.
-/

public section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Definitions and Canonical Weak Fréchet Derivative Representative -/

section Defs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {u : E → F}

/-- Membership of `u : E → F` in the first-order homogeneous Sobolev class
`\dot{W}^{1,p}(Ω, μ; F)`: `u` admits a weak Fréchet derivative `U : E → E →L[ℝ] F` on `Ω` relative
to `μ` such that `U ∈ L^p(Ω, μ; E →L[ℝ] F)`. -/
def MemHomogeneousW1p (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞) (u : E → F) : Prop :=
  ∃ U : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω u U ∧ MemLp U p (μ.restrict Ω)

/-- Definitional unfolding of `PaperLib.MeasureTheory.MemHomogeneousW1p`. -/
theorem memHomogeneousW1p_def (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞) (u : E → F) :
    MemHomogeneousW1p μ Ω p u ↔
      ∃ U : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω u U ∧ MemLp U p (μ.restrict Ω) := by
  rfl

@[grind =]
theorem memHomogeneousW1p_iff :
    MemHomogeneousW1p μ Ω p u ↔
      ∃ U : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω u U ∧ MemLp U p (μ.restrict Ω) := by
  rfl

/-- Canonical weak Fréchet derivative representative of `u : E → F` on `Ω` relative to `μ`, equal
to a chosen weak Fréchet derivative of `u` on `Ω` when one exists and `0` otherwise. -/
noncomputable def weakFDerivOn (μ : Measure E) (Ω : Opens E) (u : E → F) : E → E →L[ℝ] F := by
  classical exact if h : ∃ U, HasWeakFDerivOn μ Ω u U then h.choose else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.weakFDerivOn`. -/
theorem weakFDerivOn_def (μ : Measure E) (Ω : Opens E) (u : E → F) :
    weakFDerivOn μ Ω u =
      by classical exact if h : ∃ U, HasWeakFDerivOn μ Ω u U then h.choose else 0 := by
  rfl

/-- When `u` admits no weak Fréchet derivative on `Ω` relative to `μ`, `weakFDerivOn μ Ω u` is
identically `0`. -/
theorem weakFDerivOn_of_not_exists (h : ¬∃ U, HasWeakFDerivOn μ Ω u U) :
    weakFDerivOn μ Ω u = 0 := by
  classical
  simp [weakFDerivOn_def, h]

/-- If `u` has a weak Fréchet derivative `U` on `Ω` relative to `μ`, then the canonical
representative `weakFDerivOn μ Ω u` is itself a weak Fréchet derivative of `u` on `Ω`. -/
theorem HasWeakFDerivOn.hasWeakFDerivOn_weakFDerivOn {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u U) :
    HasWeakFDerivOn μ Ω u (weakFDerivOn μ Ω u) := by
  classical
  have hex : ∃ W, HasWeakFDerivOn μ Ω u W := ⟨U, h⟩
  simp only [weakFDerivOn_def, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Every map in `\dot{W}^{1,p}(Ω, μ; F)` has `weakFDerivOn μ Ω u` as a weak Fréchet derivative on
`Ω` relative to `μ`. -/
theorem MemHomogeneousW1p.hasWeakFDerivOn_weakFDerivOn (hu : MemHomogeneousW1p μ Ω p u) :
    HasWeakFDerivOn μ Ω u (weakFDerivOn μ Ω u) := by
  obtain ⟨U, hU, -⟩ := hu
  exact HasWeakFDerivOn.hasWeakFDerivOn_weakFDerivOn hU

end Defs

/-! ### 2. Uniqueness and Canonical `L^p` Characterization in Finite Dimension -/

section Uniqueness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {u : E → F}

/-- On a finite-dimensional Borel normed space `E`, the canonical representative
`weakFDerivOn μ Ω u` agrees `μ`-almost everywhere on `Ω` with any weak Fréchet derivative `U` of
`u`. -/
theorem HasWeakFDerivOn.weakFDerivOn_ae_eq {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u U) :
    weakFDerivOn μ Ω u =ᵐ[μ.restrict Ω] U :=
  (HasWeakFDerivOn.hasWeakFDerivOn_weakFDerivOn h).ae_eq h

/-- Any weak Fréchet derivative `U` of `u ∈ \dot{W}^{1,p}(Ω, μ; F)` automatically belongs to
`L^p(Ω, μ; E →L[ℝ] F)`. -/
theorem HasWeakFDerivOn.memLp_of_memHomogeneousW1p {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u U) (hu : MemHomogeneousW1p μ Ω p u) :
    MemLp U p (μ.restrict Ω) := by
  obtain ⟨W, hW, hWLp⟩ := hu
  exact hWLp.ae_eq (hW.ae_eq h)

/-- Any weak Fréchet derivative `U` of `u` has the same `L^p(Ω, μ)` extended seminorm as the
canonical representative `weakFDerivOn μ Ω u`. -/
theorem HasWeakFDerivOn.eLpNorm_eq_weakFDerivOn {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u U) :
    eLpNorm U p (μ.restrict Ω) = eLpNorm (weakFDerivOn μ Ω u) p (μ.restrict Ω) :=
  eLpNorm_congr_ae (HasWeakFDerivOn.weakFDerivOn_ae_eq h).symm

/-- For every `u ∈ \dot{W}^{1,p}(Ω, μ; F)`, the canonical weak Fréchet derivative representative
`weakFDerivOn μ Ω u` belongs to `L^p(Ω, μ; E →L[ℝ] F)`. -/
theorem MemHomogeneousW1p.memLp_weakFDerivOn (hu : MemHomogeneousW1p μ Ω p u) :
    MemLp (weakFDerivOn μ Ω u) p (μ.restrict Ω) := by
  obtain ⟨U, hU, hULp⟩ := hu
  exact hULp.ae_eq (HasWeakFDerivOn.weakFDerivOn_ae_eq hU).symm

/-- Canonical characterization of `\dot{W}^{1,p}(Ω, μ; F)`: `u` belongs to `\dot{W}^{1,p}` if and
only if `u` admits a weak Fréchet derivative on `Ω` and `weakFDerivOn μ Ω u ∈ L^p(Ω, μ)`. -/
theorem memHomogeneousW1p_iff_weakFDerivOn :
    MemHomogeneousW1p μ Ω p u ↔
      (∃ U, HasWeakFDerivOn μ Ω u U) ∧ MemLp (weakFDerivOn μ Ω u) p (μ.restrict Ω) :=
  ⟨fun hu ↦ ⟨⟨_, hu.hasWeakFDerivOn_weakFDerivOn⟩, hu.memLp_weakFDerivOn⟩,
    fun ⟨⟨_, hU⟩, hLp⟩ ↦
      ⟨weakFDerivOn μ Ω u, HasWeakFDerivOn.hasWeakFDerivOn_weakFDerivOn hU, hLp⟩⟩

end Uniqueness

/-! ### 3. Locally Lipschitz and Globally Lipschitz Regularity Bridges -/

section LipschitzBridges

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} {u : E → F} {K : ℝ≥0}

/-- **Locally Lipschitz Rademacher consistency.** For a map `u : E → F` between finite-dimensional
real normed spaces that is locally Lipschitz on `Ω`, `weakFDerivOn μ Ω u` agrees `μ`-almost
everywhere on `Ω` with the classical Fréchet derivative `fderiv ℝ u`. -/
theorem LocallyLipschitzOn.weakFDerivOn_ae_eq_fderiv (hu : LocallyLipschitzOn Ω u) :
    weakFDerivOn μ Ω u =ᵐ[μ.restrict Ω] fderiv ℝ u :=
  HasWeakFDerivOn.weakFDerivOn_ae_eq (hu.hasWeakFDerivOn_fderiv (μ := μ))

/-- A locally Lipschitz map on `Ω` whose classical Fréchet derivative belongs to `L^p(Ω, μ)` lies
in `\dot{W}^{1,p}(Ω, μ; F)`. -/
theorem LocallyLipschitzOn.memHomogeneousW1p_of_memLp_fderiv
    (hu : LocallyLipschitzOn Ω u) (hf : MemLp (fderiv ℝ u) p (μ.restrict Ω)) :
    MemHomogeneousW1p μ Ω p u :=
  ⟨fderiv ℝ u, hu.hasWeakFDerivOn_fderiv, hf⟩

/-- A globally Lipschitz map between finite-dimensional real normed spaces has `fderiv ℝ u` as its
weak Fréchet derivative on every open set `Ω`. -/
theorem LipschitzWith.hasWeakFDerivOn_fderiv (hu : LipschitzWith K u) :
    HasWeakFDerivOn μ Ω u (fderiv ℝ u) :=
  hu.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv

/-- For a globally Lipschitz map `u : E → F` between finite-dimensional real normed spaces,
`weakFDerivOn μ Ω u` agrees `μ`-almost everywhere on `Ω` with `fderiv ℝ u`. -/
theorem LipschitzWith.weakFDerivOn_ae_eq_fderiv (hu : LipschitzWith K u) :
    weakFDerivOn μ Ω u =ᵐ[μ.restrict Ω] fderiv ℝ u :=
  HasWeakFDerivOn.weakFDerivOn_ae_eq
    (LipschitzWith.hasWeakFDerivOn_fderiv (μ := μ) (Ω := Ω) hu)

/-- A globally Lipschitz map `u : E → F` whose classical Fréchet derivative belongs to `L^p(Ω, μ)`
lies in `\dot{W}^{1,p}(Ω, μ; F)`. -/
theorem LipschitzWith.memHomogeneousW1p_of_memLp_fderiv (hu : LipschitzWith K u)
    (hf : MemLp (fderiv ℝ u) p (μ.restrict Ω)) :
    MemHomogeneousW1p μ Ω p u :=
  ⟨fderiv ℝ u, LipschitzWith.hasWeakFDerivOn_fderiv hu, hf⟩

/-- Whole-space Lipschitz bridge: a globally Lipschitz map `u : E → F` with `fderiv ℝ u ∈ L^p(E, μ)`
belongs to `\dot{W}^{1,p}(⊤, μ; F)`. -/
theorem LipschitzWith.memHomogeneousW1p_top_of_memLp_fderiv (hu : LipschitzWith K u)
    (hf : MemLp (fderiv ℝ u) p μ) :
    MemHomogeneousW1p μ ⊤ p u := by
  refine LipschitzWith.memHomogeneousW1p_of_memLp_fderiv hu ?_
  rwa [Opens.coe_top, Measure.restrict_univ]

/-- Every globally `K`-Lipschitz map between finite-dimensional real normed spaces belongs to
`\dot{W}^{1,∞}(Ω, μ; F)` on every open set `Ω`. -/
theorem LipschitzWith.memHomogeneousW1p_infty (hu : LipschitzWith K u) :
    MemHomogeneousW1p μ Ω ∞ u := by
  have hwk : HasWeakFDerivOn μ Ω u (fderiv ℝ u) := LipschitzWith.hasWeakFDerivOn_fderiv hu
  have haesm : AEStronglyMeasurable (fderiv ℝ u) (μ.restrict Ω) :=
    hwk.locallyIntegrableOn_deriv.aestronglyMeasurable
  exact ⟨fderiv ℝ u, hwk,
    memLp_top_of_bound haesm K (Eventually.of_forall fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hu)⟩

end LipschitzBridges

/-! ### 4. Classical `C¹` and Compact-Support Bridges -/

section ContDiffBridges

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {u : E → F}

/-- For `u ∈ C¹(Ω; F)`, the canonical representative `weakFDerivOn μ Ω u` agrees `μ`-almost
everywhere on `Ω` with `fderiv ℝ u`. -/
theorem ContDiffOn.weakFDerivOn_ae_eq_fderiv (hu : ContDiffOn ℝ 1 u Ω) :
    weakFDerivOn μ Ω u =ᵐ[μ.restrict Ω] fderiv ℝ u :=
  HasWeakFDerivOn.weakFDerivOn_ae_eq (hu.hasWeakFDerivOn_fderiv (μ := μ))

/-- If `u ∈ C¹(Ω; F)` and `fderiv ℝ u ∈ L^p(Ω, μ; E →L[ℝ] F)`, then `u ∈ \dot{W}^{1,p}(Ω, μ; F)`. -/
theorem ContDiffOn.memHomogeneousW1p_of_memLp_fderiv (hu : ContDiffOn ℝ 1 u Ω)
    (hf : MemLp (fderiv ℝ u) p (μ.restrict Ω)) :
    MemHomogeneousW1p μ Ω p u :=
  ⟨fderiv ℝ u, hu.hasWeakFDerivOn_fderiv, hf⟩

/-- A globally `C¹` map `u : E → F` has `fderiv ℝ u` as a weak Fréchet derivative on every open set
`Ω`. -/
theorem ContDiff.hasWeakFDerivOn_fderiv (hu : ContDiff ℝ 1 u) :
    HasWeakFDerivOn μ Ω u (fderiv ℝ u) :=
  hu.contDiffOn.hasWeakFDerivOn_fderiv

/-- For a globally `C¹` map `u : E → F`, `weakFDerivOn μ Ω u` agrees `μ`-almost everywhere on `Ω`
with `fderiv ℝ u`. -/
theorem ContDiff.weakFDerivOn_ae_eq_fderiv (hu : ContDiff ℝ 1 u) :
    weakFDerivOn μ Ω u =ᵐ[μ.restrict Ω] fderiv ℝ u :=
  HasWeakFDerivOn.weakFDerivOn_ae_eq
    (ContDiff.hasWeakFDerivOn_fderiv (μ := μ) (Ω := Ω) hu)

/-- If `u : E → F` is `C¹` and `fderiv ℝ u ∈ L^p(Ω, μ; E →L[ℝ] F)`, then
`u ∈ \dot{W}^{1,p}(Ω, μ; F)`. -/
theorem ContDiff.memHomogeneousW1p_of_memLp_fderiv (hu : ContDiff ℝ 1 u)
    (hf : MemLp (fderiv ℝ u) p (μ.restrict Ω)) :
    MemHomogeneousW1p μ Ω p u :=
  ⟨fderiv ℝ u, ContDiff.hasWeakFDerivOn_fderiv hu, hf⟩

/-- Whole-space `C¹` bridge: if `u : E → F` is `C¹` and `fderiv ℝ u ∈ L^p(E, μ; E →L[ℝ] F)`, then
`u ∈ \dot{W}^{1,p}(⊤, μ; F)`. -/
theorem ContDiff.memHomogeneousW1p_top_of_memLp_fderiv (hu : ContDiff ℝ 1 u)
    (hf : MemLp (fderiv ℝ u) p μ) :
    MemHomogeneousW1p μ ⊤ p u := by
  refine ContDiff.memHomogeneousW1p_of_memLp_fderiv hu ?_
  rwa [Opens.coe_top, Measure.restrict_univ]

/-- Every compactly supported `C¹` map `u : E → F` belongs to `\dot{W}^{1,p}(Ω, μ; F)` for every
exponent `p : ℝ≥0∞` and every open set `Ω`. -/
theorem ContDiff.memHomogeneousW1p_of_hasCompactSupport (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport u) :
    MemHomogeneousW1p μ Ω p u := by
  have hfLp : MemLp (fderiv ℝ u) p μ :=
    (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hsupp.fderiv ℝ)
  exact ContDiff.memHomogeneousW1p_of_memLp_fderiv hu (hfLp.restrict Ω)

end ContDiffBridges

/-! ### 5. Vector-Space Closure, Post-Composition, Congruence, and Translation Invariance -/

section Closure

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure E} {Ω Ω' : Opens E} {p : ℝ≥0∞} {u u₁ u₂ w : E → F}

/-- The zero map belongs to `\dot{W}^{1,p}(Ω, μ; F)` for every measure `μ`, open set `Ω`, and
exponent `p : ℝ≥0∞`. -/
theorem memHomogeneousW1p_zero [CompleteSpace F] :
    MemHomogeneousW1p μ Ω p (0 : E → F) :=
  ⟨0, hasWeakFDerivOn_zero, MemLp.zero⟩

/-- Against an additive Haar measure on a finite-dimensional Borel normed space `E`, every constant
map `x ↦ c` into a Banach space `F` has weak Fréchet derivative `0` on `Ω`. -/
theorem hasWeakFDerivOn_const [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    [CompleteSpace F] (c : F) :
    HasWeakFDerivOn μ Ω (fun _ : E ↦ c) 0 :=
  hasWeakFDerivOn_iff.2 fun _ ↦ hasWeakLineDerivOn_const c

/-- Against an additive Haar measure on a finite-dimensional Borel normed space `E`, every constant
map `x ↦ c` into a Banach space `F` belongs to `\dot{W}^{1,p}(Ω, μ; F)` for every `p : ℝ≥0∞`. -/
theorem memHomogeneousW1p_const [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    [CompleteSpace F] (c : F) :
    MemHomogeneousW1p μ Ω p (fun _ : E ↦ c) :=
  ⟨0, hasWeakFDerivOn_const c, MemLp.zero⟩

/-- On a finite-dimensional Borel normed space `E`, the canonical weak Fréchet derivative of `0`
vanishes `μ`-almost everywhere on `Ω`. -/
theorem weakFDerivOn_zero_ae_eq [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] :
    weakFDerivOn μ Ω (0 : E → F) =ᵐ[μ.restrict Ω] 0 :=
  HasWeakFDerivOn.weakFDerivOn_ae_eq (hasWeakFDerivOn_zero (μ := μ) (Ω := Ω) (F := F))

/-- On a finite-dimensional Borel normed space `E` with additive Haar measure `μ`, the canonical
weak Fréchet derivative of a constant map vanishes `μ`-almost everywhere on `Ω`. -/
theorem weakFDerivOn_const_ae_eq [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    [CompleteSpace F] (c : F) :
    weakFDerivOn μ Ω (fun _ : E ↦ c) =ᵐ[μ.restrict Ω] 0 :=
  HasWeakFDerivOn.weakFDerivOn_ae_eq (hasWeakFDerivOn_const (μ := μ) (Ω := Ω) c)

/-- `\dot{W}^{1,p}(Ω, μ; F)` is closed under negation. -/
theorem MemHomogeneousW1p.neg (hu : MemHomogeneousW1p μ Ω p u) :
    MemHomogeneousW1p μ Ω p (-u) := by
  obtain ⟨U, hU, hULp⟩ := hu
  exact ⟨-U, hU.neg, hULp.neg⟩

/-- `\dot{W}^{1,p}(Ω, μ; F)` is closed under real scalar multiplication. -/
theorem MemHomogeneousW1p.const_smul (hu : MemHomogeneousW1p μ Ω p u) (c : ℝ) :
    MemHomogeneousW1p μ Ω p (c • u) := by
  obtain ⟨U, hU, hULp⟩ := hu
  exact ⟨c • U, hU.const_smul c, hULp.const_smul c⟩

/-- `\dot{W}^{1,p}(Ω, μ; F)` is closed under addition. -/
theorem MemHomogeneousW1p.add [OpensMeasurableSpace E] (hu₁ : MemHomogeneousW1p μ Ω p u₁)
    (hu₂ : MemHomogeneousW1p μ Ω p u₂) :
    MemHomogeneousW1p μ Ω p (u₁ + u₂) := by
  obtain ⟨U₁, hU₁, hU₁Lp⟩ := hu₁
  obtain ⟨U₂, hU₂, hU₂Lp⟩ := hu₂
  exact ⟨U₁ + U₂, hU₁.add hU₂, hU₁Lp.add hU₂Lp⟩

/-- `\dot{W}^{1,p}(Ω, μ; F)` is closed under subtraction. -/
theorem MemHomogeneousW1p.sub [OpensMeasurableSpace E] (hu₁ : MemHomogeneousW1p μ Ω p u₁)
    (hu₂ : MemHomogeneousW1p μ Ω p u₂) :
    MemHomogeneousW1p μ Ω p (u₁ - u₂) := by
  obtain ⟨U₁, hU₁, hU₁Lp⟩ := hu₁
  obtain ⟨U₂, hU₂, hU₂Lp⟩ := hu₂
  exact ⟨U₁ - U₂, hU₁.sub hU₂, hU₁Lp.sub hU₂Lp⟩

/-- Post-composing `u ∈ \dot{W}^{1,p}(Ω, μ; F)` with a continuous linear map `L : F →L[ℝ] G` into
a Banach space `G` produces an element of `\dot{W}^{1,p}(Ω, μ; G)`. -/
theorem MemHomogeneousW1p.clm_comp [OpensMeasurableSpace E] [CompleteSpace G]
    (hu : MemHomogeneousW1p μ Ω p u) (L : F →L[ℝ] G) :
    MemHomogeneousW1p μ Ω p (fun x ↦ L (u x)) := by
  obtain ⟨U, hU, hULp⟩ := hu
  exact ⟨fun x ↦ L.comp (U x), hU.clm_comp L,
    (ContinuousLinearMap.compL ℝ E F G L).comp_memLp' hULp⟩

/-- Domain monotonicity: `\dot{W}^{1,p}(Ω, μ; F) ⊆ \dot{W}^{1,p}(Ω', μ; F)` whenever `Ω' ≤ Ω`. -/
theorem MemHomogeneousW1p.mono (hu : MemHomogeneousW1p μ Ω p u) (hΩ : Ω' ≤ Ω) :
    MemHomogeneousW1p μ Ω' p u := by
  obtain ⟨U, hU, hULp⟩ := hu
  exact ⟨U, hU.mono hΩ, hULp.mono_measure (Measure.restrict_mono hΩ le_rfl)⟩

/-- Membership in `\dot{W}^{1,p}(Ω, μ; F)` is invariant under `μ`-almost-everywhere equality on
`Ω`. -/
theorem MemHomogeneousW1p.congr_ae (hu : MemHomogeneousW1p μ Ω p u) (hw : u =ᵐ[μ.restrict Ω] w) :
    MemHomogeneousW1p μ Ω p w := by
  obtain ⟨U, hU, hULp⟩ := hu
  exact ⟨U, hU.congr_ae hw, hULp⟩

/-- Local translation invariance: if `u ∈ \dot{W}^{1,p}(Ω, μ; F)` and `V + x₀ ⊆ Ω`, then
`x ↦ u (x + x₀)` belongs to `\dot{W}^{1,p}(V, μ; F)`. -/
theorem MemHomogeneousW1p.comp_add_right_of_mapsTo [BorelSpace E] [μ.IsAddHaarMeasure]
    {V : Opens E} {x₀ : E} (hu : MemHomogeneousW1p μ Ω p u) (hVΩ : MapsTo (· + x₀) V Ω) :
    MemHomogeneousW1p μ V p (fun x ↦ u (x + x₀)) := by
  obtain ⟨U, hU, hULp⟩ := hu
  exact ⟨fun x ↦ U (x + x₀), hU.comp_add_right hVΩ, hULp.comp_add_right_restrict_of_mapsTo hVΩ⟩

/-- Whole-space right-translation invariance: if `u ∈ \dot{W}^{1,p}(⊤, μ; F)`, then
`x ↦ u (x + x₀)` belongs to `\dot{W}^{1,p}(⊤, μ; F)` for every `x₀ : E`. -/
theorem MemHomogeneousW1p.comp_add_right [BorelSpace E] [μ.IsAddHaarMeasure]
    (hu : MemHomogeneousW1p μ ⊤ p u) (x₀ : E) :
    MemHomogeneousW1p μ ⊤ p (fun x ↦ u (x + x₀)) :=
  hu.comp_add_right_of_mapsTo fun _ _ ↦ trivial

/-- Whole-space shift invariance: if `u ∈ \dot{W}^{1,p}(⊤, μ; F)`, then `x ↦ u (x - x₀)` belongs
to `\dot{W}^{1,p}(⊤, μ; F)` for every `x₀ : E`. -/
theorem MemHomogeneousW1p.comp_sub_const [BorelSpace E] [μ.IsAddHaarMeasure]
    (hu : MemHomogeneousW1p μ ⊤ p u) (x₀ : E) :
    MemHomogeneousW1p μ ⊤ p (fun x ↦ u (x - x₀)) := by
  simpa only [sub_eq_add_neg] using hu.comp_add_right (-x₀)

end Closure

/-! ### 6. Separation of `\dot{W}^{1,p}(\mathbb{R}^2)` and `L^p(\mathbb{R}^2)` by Constants -/

section SeparationWitness

/-- On `ℝ²`, the nonzero constant map `x ↦ 1` belongs to `\dot{W}^{1,p}(ℝ², volume; ℝ)` for every
exponent `p : ℝ≥0∞`. -/
theorem memHomogeneousW1p_const_one_euclideanFinTwo (p : ℝ≥0∞) :
    MemHomogeneousW1p volume ⊤ p (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) :=
  memHomogeneousW1p_const 1

/-- On `ℝ²`, the nonzero constant map `x ↦ 1` does not belong to `L^p(ℝ², volume; ℝ)` for any
exponent `p` with `p ≠ 0` and `p ≠ ∞`. -/
theorem not_memLp_const_one_euclideanFinTwo {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    ¬MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) p volume := by
  rw [memLp_const_iff hp0 hp_top]
  rintro (h1 | hfin)
  · exact one_ne_zero h1
  · exact not_lt_of_ge (le_of_eq (measure_univ_of_isAddLeftInvariant
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))).symm) hfin

/-- **Separation of `\dot{W}^{1,p}(ℝ²)` from `L^p(ℝ²)` (and hence `W^{1,p}(ℝ²)`).** For every
`p : ℝ≥0∞` with `p ≠ 0` and `p ≠ ∞`, the constant function `1` on `ℝ²` belongs to
`\dot{W}^{1,p}(ℝ², volume; ℝ)` but not to `L^p(ℝ², volume; ℝ)`. -/
theorem memHomogeneousW1p_and_not_memLp_const_one_euclideanFinTwo {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    MemHomogeneousW1p volume ⊤ p (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∧
      ¬MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) p volume :=
  ⟨memHomogeneousW1p_const_one_euclideanFinTwo p, not_memLp_const_one_euclideanFinTwo hp0 hp_top⟩

end SeparationWitness

end PaperLib.MeasureTheory
