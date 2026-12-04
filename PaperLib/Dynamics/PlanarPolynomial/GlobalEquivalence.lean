/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.PlanarPolynomial.PoincareCompactification
public import PaperLib.Topology.FiberBundle.IntervalTrivial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Global Topological Equivalence, Parallel Pullbacks, and Fibration Bifurcation Sets

Domain-agnostic topological dynamics infrastructure for planar vector fields `X : ℝ × ℝ → ℝ × ℝ`,
pullbacks under planar local diffeomorphisms, first integrals, inseparable orbits, and general
fibration local triviality / bifurcation sets:

1. **Planar integral curves, maximal orbits, and topological equivalence**:
   `Dynamics.IsPlanarIntegralCurveOn`, `Dynamics.IsPlanarMaximalIntegralCurve`,
   `Dynamics.IsPlanarOrbit`, `Dynamics.IsPlanarTopologicallyEquivalent`,
   `Dynamics.IsPlanarAnnular`, `Dynamics.IsPlanarRadial`, `Dynamics.IsPlanarStrip`,
   `Dynamics.IsPlanarParallel`, `Dynamics.IsPlanarAnnularSurrounding`, and
   `Dynamics.IsPlanarRadialSurrounding`.
2. **Pullbacks and global diffeomorphisms**:
   `Dynamics.planarPullbackVF`, `Dynamics.IsPlanarGlobalDiffeomorphism`, local conjugation,
   global conjugation `(b) → (a)`, polynomial Jacobian invertibility and `pullbackField` bridges,
   and global diffeomorphism obstructions.
3. **Locally trivial fibrations, bifurcation sets, and component counts**:
   `Topology.IsFiberLocallyTrivialAt`, `Topology.fibrationBifurcationSet`,
   `Topology.IsCompactComponent`, `Topology.connectedComponentsEquiv`, `Topology.componentCount`,
   `Topology.unboundedComponentCount`, `Topology.compactComponentCount`, local constancy, and
   bifurcation criteria.
4. **Inseparable orbits, first integrals, and Hamiltonian monotonicity**:
   `Dynamics.PlanarInseparableOrbits`, `Dynamics.IsPlanarFirstIntegral`,
   `Dynamics.planarInseparableOrbits_subset_same_fiber`, `Dynamics.planarGradVec`,
   `Dynamics.planarHamVec`, and transverse monotonicity along curves.

## Main declarations

* `Dynamics.IsPlanarIntegralCurveOn`, `Dynamics.IsPlanarMaximalIntegralCurve`,
  `Dynamics.IsPlanarOrbit`, `Dynamics.IsPlanarTopologicallyEquivalent`,
  `Dynamics.IsPlanarAnnular`, `Dynamics.IsPlanarRadial`, `Dynamics.IsPlanarStrip`,
  `Dynamics.IsPlanarParallel`, `Dynamics.IsPlanarAnnularSurrounding`,
  `Dynamics.IsPlanarRadialSurrounding`.
* `Dynamics.planarPullbackVF`, `Dynamics.IsPlanarGlobalDiffeomorphism`,
  `Dynamics.exists_localConjugation_planarPullbackVF`,
  `Dynamics.IsPlanarGlobalDiffeomorphism.isPlanarTopologicallyEquivalent_planarPullbackVF`,
  `Dynamics.isInvertible_fderiv_eval_iff_planarJacobian_ne_zero`,
  `Dynamics.planarPullbackVF_poly_eq_pullbackField`.
* `Topology.IsFiberLocallyTrivialAt`, `Topology.fibrationBifurcationSet`,
  `Topology.IsCompactComponent`, `Topology.connectedComponentsEquiv`, `Topology.componentCount`,
  `Topology.unboundedComponentCount`, `Topology.compactComponentCount`.
* `Dynamics.PlanarInseparableOrbits`, `Dynamics.IsPlanarFirstIntegral`,
  `Dynamics.planarInseparableOrbits_subset_same_fiber`, `Dynamics.planarGradVec`,
  `Dynamics.planarHamVec`, `Dynamics.strictMonoOn_comp_of_transverse_pos`.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Dynamics

private lemma hasDerivAt_prod_fst {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun s ↦ (γ s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_prod_snd {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun s ↦ (γ s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private lemma is_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hd : ∀ t ∈ I, HasDerivAt f 0 t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    f t₁ = f t₂ :=
  hIo.is_const_of_deriv_eq_zero hIc.isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-! ### 1. Planar integral curves, orbits, and topological equivalence -/

section OrbitsAndEquivalence

/-- An integral curve `γ` of a planar vector field `X` in `U` on an open convex interval `I`. -/
@[expose] def IsPlanarIntegralCurveOn (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ))
    (γ : ℝ → ℝ × ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ Convex ℝ I ∧ ∀ t ∈ I, γ t ∈ U ∧ HasDerivAt γ (X (γ t)) t

/-- A maximal integral curve `(γ, I)` of `X` in `U`: `I` is nonempty and admits no proper
extension to a larger open convex interval in `U`. -/
@[expose] def IsPlanarMaximalIntegralCurve (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ))
    (γ : ℝ → ℝ × ℝ) (I : Set ℝ) : Prop :=
  IsPlanarIntegralCurveOn X U γ I ∧ I.Nonempty ∧
  ∀ (γ' : ℝ → ℝ × ℝ) (I' : Set ℝ), IsPlanarIntegralCurveOn X U γ' I' →
    I ⊆ I' → (∀ t ∈ I, γ' t = γ t) → I' = I

/-- A global integral curve defined on all of `ℝ` is maximal. -/
theorem isPlanarMaximalIntegralCurve_univ {X : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    {γ : ℝ → ℝ × ℝ} (hγ : ∀ t : ℝ, γ t ∈ U ∧ HasDerivAt γ (X (γ t)) t) :
    IsPlanarMaximalIntegralCurve X U γ Set.univ :=
  ⟨⟨isOpen_univ, convex_univ, fun t _ ↦ hγ t⟩, ⟨0, trivial⟩,
    fun _ _ _ hsub _ ↦ Set.eq_univ_of_univ_subset hsub⟩

/-- A subset `Γ ⊆ ℝ × ℝ` is an orbit of `X` on `U` if it is the image of a maximal integral
curve. -/
@[expose] def IsPlanarOrbit (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ (γ : ℝ → ℝ × ℝ) (I : Set ℝ), IsPlanarMaximalIntegralCurve X U γ I ∧ Γ = γ '' I

theorem isPlanarIntegralCurveOn_def (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ))
    (γ : ℝ → ℝ × ℝ) (I : Set ℝ) :
    IsPlanarIntegralCurveOn X U γ I ↔
      IsOpen I ∧ Convex ℝ I ∧ ∀ t ∈ I, γ t ∈ U ∧ HasDerivAt γ (X (γ t)) t := Iff.rfl

theorem isPlanarOrbit_def (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) (Γ : Set (ℝ × ℝ)) :
    IsPlanarOrbit X U Γ ↔
      ∃ (γ : ℝ → ℝ × ℝ) (I : Set ℝ), IsPlanarMaximalIntegralCurve X U γ I ∧ Γ = γ '' I :=
  Iff.rfl

/-- Every orbit of `X` on `U` is nonempty. -/
theorem IsPlanarOrbit.nonempty {X : ℝ × ℝ → ℝ × ℝ} {U Γ : Set (ℝ × ℝ)}
    (h : IsPlanarOrbit X U Γ) : Γ.Nonempty :=
  let ⟨γ, _, hmax, hΓ⟩ := h; hΓ ▸ hmax.2.1.image γ

/-- Every orbit of `X` on `U` is contained in `U`. -/
theorem IsPlanarOrbit.subset {X : ℝ × ℝ → ℝ × ℝ} {U Γ : Set (ℝ × ℝ)}
    (h : IsPlanarOrbit X U Γ) : Γ ⊆ U := by
  rcases h with ⟨γ, I, hmax, rfl⟩; rintro _ ⟨t, ht, rfl⟩; exact (hmax.1.2.2 t ht).1

/-- A singleton `{p}` is an orbit of `X` on `U` if and only if `p ∈ U` is a singular point. -/
theorem isPlanarOrbit_singleton_iff {X : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    IsPlanarOrbit X U {p} ↔ p ∈ U ∧ X p = 0 := by
  constructor
  · rintro ⟨γ, I, ⟨⟨hIo, _, hI⟩, ⟨t₀, ht₀⟩, _⟩, hΓ⟩
    have hγ_eq : ∀ t ∈ I, γ t = p := fun t ht ↦ Set.mem_singleton_iff.mp (hΓ ▸ ⟨t, ht, rfl⟩)
    have hd0 := (hasDerivAt_const t₀ p).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hIo.mem_nhds ht₀) hγ_eq)
    exact ⟨hγ_eq t₀ ht₀ ▸ (hI t₀ ht₀).1, (hγ_eq t₀ ht₀ ▸ (hI t₀ ht₀).2).unique hd0⟩
  · rintro ⟨hp, hXp⟩
    exact ⟨fun _ ↦ p, Set.univ, isPlanarMaximalIntegralCurve_univ fun t ↦
      ⟨hp, by simpa [hXp] using hasDerivAt_const t p⟩, by ext q; simp [eq_comm]⟩

/-- Orientation-preserving topological equivalence between planar vector fields `X` on `U` and
`Y` on `V` via a homeomorphism `h : U ≃ₜ V` preserving maximal integral curves and
orientation. -/
@[expose] def IsPlanarTopologicallyEquivalent (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ))
    (Y : ℝ × ℝ → ℝ × ℝ) (V : Set (ℝ × ℝ)) : Prop :=
  ∃ h : U ≃ₜ V,
    (∀ (γ : ℝ → ℝ × ℝ) (I : Set ℝ) (hγ : IsPlanarMaximalIntegralCurve X U γ I),
      ∃ (δ : ℝ → ℝ × ℝ) (J : Set ℝ) (τ : ℝ → ℝ),
        IsPlanarMaximalIntegralCurve Y V δ J ∧ StrictMonoOn τ I ∧ Set.BijOn τ I J ∧
        ∀ t (ht : t ∈ I), (h ⟨γ t, (hγ.1.2.2 t ht).1⟩ : ℝ × ℝ) = δ (τ t)) ∧
    (∀ (δ : ℝ → ℝ × ℝ) (J : Set ℝ) (hδ : IsPlanarMaximalIntegralCurve Y V δ J),
      ∃ (γ : ℝ → ℝ × ℝ) (I : Set ℝ) (σ : ℝ → ℝ),
        IsPlanarMaximalIntegralCurve X U γ I ∧ StrictMonoOn σ J ∧ Set.BijOn σ J I ∧
        ∀ s (hs : s ∈ J), (h.symm ⟨δ s, (hδ.1.2.2 s hs).1⟩ : ℝ × ℝ) = γ (σ s))

/-- Topological equivalence of planar vector fields is reflexive. -/
theorem isPlanarTopologicallyEquivalent_refl (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) :
    IsPlanarTopologicallyEquivalent X U X U :=
  ⟨Homeomorph.refl U,
    fun γ I h ↦ ⟨γ, I, id, h, strictMonoOn_id, Set.bijOn_id I, fun _ _ ↦ rfl⟩,
    fun δ J h ↦ ⟨δ, J, id, h, strictMonoOn_id, Set.bijOn_id J, fun _ _ ↦ rfl⟩⟩

/-- Topological equivalence of planar vector fields is symmetric. -/
theorem IsPlanarTopologicallyEquivalent.symm {X Y : ℝ × ℝ → ℝ × ℝ} {U V : Set (ℝ × ℝ)}
    (h : IsPlanarTopologicallyEquivalent X U Y V) : IsPlanarTopologicallyEquivalent Y V X U :=
  let ⟨e, hfwd, hbwd⟩ := h; ⟨e.symm, hbwd, hfwd⟩

/-- Topological equivalence of planar vector fields is transitive. -/
theorem IsPlanarTopologicallyEquivalent.trans {X Y Z : ℝ × ℝ → ℝ × ℝ} {U V W : Set (ℝ × ℝ)}
    (h₁ : IsPlanarTopologicallyEquivalent X U Y V)
    (h₂ : IsPlanarTopologicallyEquivalent Y V Z W) :
    IsPlanarTopologicallyEquivalent X U Z W := by
  rcases h₁ with ⟨e₁, hfwd₁, hbwd₁⟩; rcases h₂ with ⟨e₂, hfwd₂, hbwd₂⟩
  refine ⟨e₁.trans e₂, fun γ I hγ ↦ ?_, fun η K hη ↦ ?_⟩
  · obtain ⟨δ, J, τ₁, hδ, hm₁, hb₁, hc₁⟩ := hfwd₁ γ I hγ
    obtain ⟨η, K, τ₂, hη, hm₂, hb₂, hc₂⟩ := hfwd₂ δ J hδ
    refine ⟨η, K, τ₂ ∘ τ₁, hη, hm₂.comp hm₁ hb₁.mapsTo, hb₂.comp hb₁, fun t ht ↦ ?_⟩
    have hEq : e₁ ⟨γ t, (hγ.1.2.2 t ht).1⟩ =
        ⟨δ (τ₁ t), (hδ.1.2.2 (τ₁ t) (hb₁.mapsTo ht)).1⟩ := Subtype.ext (hc₁ t ht)
    simpa [Homeomorph.trans_apply, hEq] using hc₂ (τ₁ t) (hb₁.mapsTo ht)
  · obtain ⟨δ, J, σ₂, hδ, hm₂, hb₂, hc₂⟩ := hbwd₂ η K hη
    obtain ⟨γ, I, σ₁, hγ, hm₁, hb₁, hc₁⟩ := hbwd₁ δ J hδ
    refine ⟨γ, I, σ₁ ∘ σ₂, hγ, hm₁.comp hm₂ hb₂.mapsTo, hb₁.comp hb₂, fun s hs ↦ ?_⟩
    have hEq : e₂.symm ⟨η s, (hη.1.2.2 s hs).1⟩ =
        ⟨δ (σ₂ s), (hδ.1.2.2 (σ₂ s) (hb₂.mapsTo hs)).1⟩ := Subtype.ext (hc₂ s hs)
    simpa [Homeomorph.symm_trans_apply, hEq] using hc₁ (σ₂ s) (hb₂.mapsTo hs)

/-- `X` on `U` is annular if topologically equivalent to `annularField` on `ℝ² \ {(0, 0)}`. -/
@[expose] def IsPlanarAnnular (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsPlanarTopologicallyEquivalent X U annularField {(0, 0)}ᶜ

/-- `X` on `U` is radial if topologically equivalent to `radialField` on `ℝ² \ {(0, 0)}`. -/
@[expose] def IsPlanarRadial (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsPlanarTopologicallyEquivalent X U radialField {(0, 0)}ᶜ

/-- `X` on `U` is strip if topologically equivalent to `stripField` on `ℝ²`. -/
@[expose] def IsPlanarStrip (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsPlanarTopologicallyEquivalent X U stripField Set.univ

/-- `X` on `U` is parallel if it is annular, radial, or strip. -/
@[expose] def IsPlanarParallel (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsPlanarAnnular X U ∨ IsPlanarRadial X U ∨ IsPlanarStrip X U

/-- `X` on `U` is annular surrounding `p` if `X` on `U \ {p}` is annular. -/
@[expose] def IsPlanarAnnularSurrounding (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ))
    (p : ℝ × ℝ) : Prop :=
  IsPlanarAnnular X (U \ {p})

/-- `X` on `U` is radial surrounding `p` if `X` on `U \ {p}` is radial. -/
@[expose] def IsPlanarRadialSurrounding (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ))
    (p : ℝ × ℝ) : Prop :=
  IsPlanarRadial X (U \ {p})

@[simp, grind =] theorem isPlanarAnnular_iff (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) :
    IsPlanarAnnular X U ↔ IsPlanarTopologicallyEquivalent X U annularField {(0, 0)}ᶜ := Iff.rfl

@[simp, grind =] theorem isPlanarRadial_iff (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) :
    IsPlanarRadial X U ↔ IsPlanarTopologicallyEquivalent X U radialField {(0, 0)}ᶜ := Iff.rfl

@[simp, grind =] theorem isPlanarStrip_iff (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) :
    IsPlanarStrip X U ↔ IsPlanarTopologicallyEquivalent X U stripField Set.univ := Iff.rfl

@[simp, grind =] theorem isPlanarParallel_iff (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) :
    IsPlanarParallel X U ↔ IsPlanarAnnular X U ∨ IsPlanarRadial X U ∨ IsPlanarStrip X U :=
  Iff.rfl

@[simp, grind =] theorem isPlanarAnnularSurrounding_iff (X : ℝ × ℝ → ℝ × ℝ)
    (U : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    IsPlanarAnnularSurrounding X U p ↔ IsPlanarAnnular X (U \ {p}) := Iff.rfl

@[simp, grind =] theorem isPlanarRadialSurrounding_iff (X : ℝ × ℝ → ℝ × ℝ)
    (U : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    IsPlanarRadialSurrounding X U p ↔ IsPlanarRadial X (U \ {p}) := Iff.rfl

theorem annularField_eq_zero_iff (p : ℝ × ℝ) : (annularField p : ℝ × ℝ) = 0 ↔ p = 0 :=
  ⟨fun h ↦ Prod.ext (congrArg Prod.snd h) (neg_eq_zero.mp (congrArg Prod.fst h)),
    by rintro rfl; rw [annularField_def]; simp⟩

theorem radialField_eq_zero_iff (p : ℝ × ℝ) : (radialField p : ℝ × ℝ) = 0 ↔ p = 0 :=
  ⟨fun h ↦ Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h),
    by rintro rfl; rw [radialField_def]⟩

theorem stripField_ne_zero (p : ℝ × ℝ) : (stripField p : ℝ × ℝ) ≠ 0 :=
  fun h ↦ one_ne_zero (congrArg Prod.snd h)

/-- Positive witness: `annularField` is annular on `ℝ² \ {(0, 0)}`. -/
theorem isPlanarAnnular_annularField : IsPlanarAnnular annularField {(0, 0)}ᶜ :=
  isPlanarTopologicallyEquivalent_refl _ _

/-- Positive witness: `radialField` is radial on `ℝ² \ {(0, 0)}`. -/
theorem isPlanarRadial_radialField : IsPlanarRadial radialField {(0, 0)}ᶜ :=
  isPlanarTopologicallyEquivalent_refl _ _

/-- Positive witness: `stripField` is strip on `ℝ²`. -/
theorem isPlanarStrip_stripField : IsPlanarStrip stripField Set.univ :=
  isPlanarTopologicallyEquivalent_refl _ _

/-- Positive witness: `annularField` is annular surrounding `(0, 0)`. -/
theorem isPlanarAnnularSurrounding_annularField :
    IsPlanarAnnularSurrounding annularField Set.univ (0, 0) := by
  simpa [IsPlanarAnnularSurrounding, Set.compl_eq_univ_sdiff] using isPlanarAnnular_annularField

/-- Positive witness: `radialField` is radial surrounding `(0, 0)`. -/
theorem isPlanarRadialSurrounding_radialField :
    IsPlanarRadialSurrounding radialField Set.univ (0, 0) := by
  simpa [IsPlanarRadialSurrounding, Set.compl_eq_univ_sdiff] using isPlanarRadial_radialField

/-- Every orbit of `annularField` on `ℝ² \ {(0, 0)}` is a circle centered at the origin, hence
compact. -/
theorem isCompact_of_isPlanarOrbit_annularField {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPlanarOrbit annularField {(0, 0)}ᶜ Γ) : IsCompact Γ := by
  rcases hΓ with ⟨γ, I, ⟨⟨hIo, hIc, hI⟩, ⟨t₀, ht₀⟩, hmax⟩, rfl⟩
  let w : ℝ → ℝ × ℝ := fun t ↦
    (Real.cos t * (γ t).1 + Real.sin t * (γ t).2, -Real.sin t * (γ t).1 + Real.cos t * (γ t).2)
  have hw_const : ∀ t ∈ I, w t = w t₀ := fun t ht ↦ is_const_of_hasDerivAt_zero hIo hIc
    (fun s hs ↦ by
      have h1 := hasDerivAt_prod_fst (hI s hs).2; have h2 := hasDerivAt_prod_snd (hI s hs).2
      have hw1 : HasDerivAt (fun r ↦ Real.cos r * (γ r).1 + Real.sin r * (γ r).2) 0 s := by
        convert ((Real.hasDerivAt_cos s).mul h1).add ((Real.hasDerivAt_sin s).mul h2) using 1
        simp only [annularField_fst, annularField_snd]; ring
      have hw2 : HasDerivAt (fun r ↦ -Real.sin r * (γ r).1 + Real.cos r * (γ r).2) 0 s := by
        have h' : HasDerivAt (fun r ↦ -(Real.sin r * (γ r).1) + Real.cos r * (γ r).2) 0 s := by
          convert (((Real.hasDerivAt_sin s).mul h1).neg).add ((Real.hasDerivAt_cos s).mul h2)
            using 1; simp only [annularField_fst, annularField_snd]; ring
        simpa only [neg_mul] using h'
      exact hw1.prodMk hw2) ht ht₀
  set a := (w t₀).1; set b := (w t₀).2
  let γ' : ℝ → ℝ × ℝ := fun t ↦ (Real.cos t * a - Real.sin t * b, Real.sin t * a + Real.cos t * b)
  have hγ'_eq : ∀ t ∈ I, γ' t = γ t := fun t ht ↦ by
    have h1 : Real.cos t * (γ t).1 + Real.sin t * (γ t).2 = a := congrArg Prod.fst (hw_const t ht)
    have h2 : -Real.sin t * (γ t).1 + Real.cos t * (γ t).2 = b := congrArg Prod.snd (hw_const t ht)
    have hcs := Real.cos_sq_add_sin_sq t
    exact Prod.ext
      (by change Real.cos t * a - Real.sin t * b = (γ t).1
          rw [← h1, ← h2]; linear_combination (γ t).1 * hcs)
      (by change Real.sin t * a + Real.cos t * b = (γ t).2
          rw [← h1, ← h2]; linear_combination (γ t).2 * hcs)
  have hne : (a, b) ≠ (0, 0) := fun hab ↦ (hI t₀ ht₀).1 (by
    have ha : a = 0 := congrArg Prod.fst hab; have hb : b = 0 := congrArg Prod.snd hab
    rw [← hγ'_eq t₀ ht₀]; simp [γ', ha, hb])
  have hγ'_curve : IsPlanarIntegralCurveOn annularField {(0, 0)}ᶜ γ' Set.univ :=
    ⟨isOpen_univ, convex_univ, fun t _ ↦ ⟨fun h0 ↦ hne (by
      have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
      have hcs := Real.cos_sq_add_sin_sq t
      exact Prod.ext (by linear_combination Real.cos t * h1 + Real.sin t * h2 - a * hcs)
        (by linear_combination -Real.sin t * h1 + Real.cos t * h2 - b * hcs)), by
      have hd1 : HasDerivAt (fun s ↦ Real.cos s * a - Real.sin s * b)
          (-(Real.sin t * a + Real.cos t * b)) t := by
        convert ((Real.hasDerivAt_cos t).mul_const a).sub ((Real.hasDerivAt_sin t).mul_const b)
          using 1; ring
      have hd2 : HasDerivAt (fun s ↦ Real.sin s * a + Real.cos s * b)
          (Real.cos t * a - Real.sin t * b) t := by
        convert ((Real.hasDerivAt_sin t).mul_const a).add ((Real.hasDerivAt_cos t).mul_const b)
          using 1; ring
      exact hd1.prodMk hd2⟩⟩
  have hI_univ : Set.univ = I := hmax γ' Set.univ hγ'_curve (Set.subset_univ I) hγ'_eq
  rw [← hI_univ, show γ = γ' from funext fun t ↦ (hγ'_eq t (hI_univ ▸ Set.mem_univ t)).symm]
  have himg : γ' '' Set.univ = γ' '' Set.Icc 0 (2 * Real.pi) := by
    refine Set.Subset.antisymm (fun _ ⟨t, _, ht⟩ ↦ ?_) (Set.image_mono (Set.subset_univ _))
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊t / (2 * Real.pi)⌋; let s := t - (k : ℝ) * (2 * Real.pi)
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · have := mul_le_mul_of_nonneg_right (Int.floor_le (t / (2 * Real.pi))) h2pi.le
      rw [div_mul_cancel₀ _ h2pi.ne'] at this; linarith
    · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / (2 * Real.pi))) h2pi
      rw [div_mul_cancel₀ _ h2pi.ne'] at this; linarith
    · have hts : t = s + (k : ℝ) * (2 * Real.pi) := by ring
      rw [← ht]; simp only [γ', hts, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rw [himg]; exact isCompact_Icc.image (by fun_prop)

/-- Every orbit of `annularField` on `Set.univ` is compact (either `{(0, 0)}` or a circle). -/
theorem isCompact_of_isPlanarOrbit_annularField_univ {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPlanarOrbit annularField Set.univ Γ) : IsCompact Γ := by
  by_cases h0 : (0, 0) ∈ Γ
  · obtain ⟨γ₁, I₁, h₁, rfl⟩ := hΓ
    rcases h0 with ⟨t₀, ht₀, hγ0⟩
    let w : ℝ → ℝ × ℝ := fun t ↦
      (Real.cos t * (γ₁ t).1 + Real.sin t * (γ₁ t).2,
       -Real.sin t * (γ₁ t).1 + Real.cos t * (γ₁ t).2)
    have hw_const : ∀ t ∈ I₁, w t = w t₀ := fun t ht ↦
      is_const_of_hasDerivAt_zero h₁.1.1 h₁.1.2.1 (fun s hs ↦ by
        have hd := (h₁.1.2.2 s hs).2
        have h1 : HasDerivAt (fun r ↦ (γ₁ r).1) (-(γ₁ s).2) s :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
        have h2 : HasDerivAt (fun r ↦ (γ₁ r).2) (γ₁ s).1 s :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
        have hw1 : HasDerivAt (fun r ↦ Real.cos r * (γ₁ r).1 + Real.sin r * (γ₁ r).2) 0 s := by
          convert ((Real.hasDerivAt_cos s).mul h1).add ((Real.hasDerivAt_sin s).mul h2) using 1
          ring
        have hw2 : HasDerivAt (fun r ↦ -Real.sin r * (γ₁ r).1 + Real.cos r * (γ₁ r).2) 0 s := by
          have h' : HasDerivAt (fun r ↦ -(Real.sin r * (γ₁ r).1) + Real.cos r * (γ₁ r).2) 0 s :=
            by convert (((Real.hasDerivAt_sin s).mul h1).neg).add
                ((Real.hasDerivAt_cos s).mul h2) using 1; ring
          simpa only [neg_mul] using h'
        exact hw1.prodMk hw2) ht ht₀
    have hall0 : ∀ t ∈ I₁, γ₁ t = (0, 0) := fun t ht ↦ by
      have hw := hw_const t ht; dsimp only [w] at hw; rw [hγ0] at hw
      have h1 : Real.cos t * (γ₁ t).1 + Real.sin t * (γ₁ t).2 = 0 := by
        simpa using congrArg Prod.fst hw
      have h2 : -Real.sin t * (γ₁ t).1 + Real.cos t * (γ₁ t).2 = 0 := by
        simpa using congrArg Prod.snd hw
      have hcs := Real.cos_sq_add_sin_sq t
      exact Prod.ext (by linear_combination Real.cos t * h1 - Real.sin t * h2 - (γ₁ t).1 * hcs)
        (by linear_combination Real.sin t * h1 + Real.cos t * h2 - (γ₁ t).2 * hcs)
    have hsub : γ₁ '' I₁ = {(0, 0)} := by
      ext p; exact ⟨fun ⟨t, ht, hp⟩ ↦ hp ▸ hall0 t ht, fun hp ↦ hp ▸ ⟨t₀, ht₀, hγ0⟩⟩
    rw [hsub]; exact isCompact_singleton
  · obtain ⟨γ, I, hmax, rfl⟩ := hΓ
    have hne : ∀ t ∈ I, γ t ≠ (0, 0) := fun t ht heq ↦ h0 ⟨t, ht, heq⟩
    have hcompl : IsPlanarOrbit annularField {(0, 0)}ᶜ (γ '' I) :=
      ⟨γ, I, ⟨⟨hmax.1.1, hmax.1.2.1, fun t ht ↦ ⟨hne t ht, (hmax.1.2.2 t ht).2⟩⟩, hmax.2.1,
        fun γ' I' hγ' hsub heq ↦ hmax.2.2 γ' I'
          ⟨hγ'.1, hγ'.2.1, fun t ht ↦ ⟨trivial, (hγ'.2.2 t ht).2⟩⟩ hsub heq⟩, rfl⟩
    exact isCompact_of_isPlanarOrbit_annularField hcompl

private lemma isCompact_orbit_transport {X Y : ℝ × ℝ → ℝ × ℝ} {U V : Set (ℝ × ℝ)} {e : U ≃ₜ V}
    (hfwd : ∀ (γ : ℝ → ℝ × ℝ) (I : Set ℝ) (hγ : IsPlanarMaximalIntegralCurve X U γ I),
      ∃ (δ : ℝ → ℝ × ℝ) (J : Set ℝ) (τ : ℝ → ℝ),
        IsPlanarMaximalIntegralCurve Y V δ J ∧ StrictMonoOn τ I ∧ Set.BijOn τ I J ∧
        ∀ t (ht : t ∈ I), (e ⟨γ t, (hγ.1.2.2 t ht).1⟩ : ℝ × ℝ) = δ (τ t))
    {Γ : Set (ℝ × ℝ)} (hΓ : IsPlanarOrbit X U Γ) :
    ∃ Δ, IsPlanarOrbit Y V Δ ∧ (IsCompact Γ ↔ IsCompact Δ) := by
  rcases hΓ with ⟨γ, I, hmax, rfl⟩
  obtain ⟨δ, J, τ, hδ, _, hbij, hconj⟩ := hfwd γ I hmax
  have hsub : γ '' I ⊆ U := IsPlanarOrbit.subset ⟨γ, I, hmax, rfl⟩
  have hsubΔ : δ '' J ⊆ V := IsPlanarOrbit.subset ⟨δ, J, hδ, rfl⟩
  have himg : Subtype.val '' (e '' (Subtype.val ⁻¹' (γ '' I))) = δ '' J := by
    ext q; constructor
    · rintro ⟨_, ⟨⟨p, _⟩, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩; exact ⟨τ t, hbij.mapsTo ht, (hconj t ht).symm⟩
    · rintro ⟨s, hs, rfl⟩; obtain ⟨t, ht, rfl⟩ := hbij.surjOn hs
      exact ⟨e ⟨γ t, (hmax.1.2.2 t ht).1⟩,
        ⟨⟨γ t, (hmax.1.2.2 t ht).1⟩, ⟨t, ht, rfl⟩, rfl⟩, hconj t ht⟩
  have hpre : e '' (Subtype.val ⁻¹' (γ '' I)) = Subtype.val ⁻¹' (δ '' J) :=
    Subtype.val_injective.image_injective
      (by rw [himg, Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hsubΔ)])
  have hΓc : IsCompact (γ '' I) ↔ IsCompact (Subtype.val ⁻¹' (γ '' I) : Set U) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff,
      Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hsub)]
  have hΔc : IsCompact (δ '' J) ↔ IsCompact (Subtype.val ⁻¹' (δ '' J) : Set V) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff,
      Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hsubΔ)]
  exact ⟨δ '' J, ⟨δ, J, hδ, rfl⟩, by rw [hΓc, hΔc, ← hpre, e.isInducing.isCompact_iff]⟩

/-- A topological equivalence preserves compactness of all orbits. -/
theorem IsPlanarTopologicallyEquivalent.forall_isCompact_orbit_iff {X Y : ℝ × ℝ → ℝ × ℝ}
    {U V : Set (ℝ × ℝ)} (h : IsPlanarTopologicallyEquivalent X U Y V) :
    (∀ Γ, IsPlanarOrbit X U Γ → IsCompact Γ) ↔ (∀ Δ, IsPlanarOrbit Y V Δ → IsCompact Δ) := by
  rcases h with ⟨e, hfwd, hbwd⟩
  exact ⟨fun hall Δ hΔ ↦ let ⟨Γ, hΓ, hi⟩ := isCompact_orbit_transport hbwd hΔ; hi.mpr (hall Γ hΓ),
    fun hall Γ hΓ ↦ let ⟨Δ, hΔ, hi⟩ := isCompact_orbit_transport hfwd hΓ; hi.mpr (hall Δ hΔ)⟩

/-- Obstruction to being annular: a vector field on `U` with a non-compact orbit is not
annular. -/
theorem not_isPlanarAnnular_of_noncompact_orbit {X : ℝ × ℝ → ℝ × ℝ} {U Γ : Set (ℝ × ℝ)}
    (hΓ : IsPlanarOrbit X U Γ) (hnc : ¬ IsCompact Γ) : ¬ IsPlanarAnnular X U :=
  fun hann ↦
    hnc ((hann.forall_isCompact_orbit_iff.mpr fun _ ↦ isCompact_of_isPlanarOrbit_annularField)
      Γ hΓ)

private lemma not_isCompact_image_univ {γ : ℝ → ℝ × ℝ}
    (hunb : ∀ C : ℝ, ∃ t : ℝ, C < ‖γ t‖) : ¬ IsCompact (γ '' Set.univ) := fun hcomp ↦ by
  obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨t, ht⟩ := hunb C
  have hle : ‖γ t‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨t, trivial, rfl⟩
  linarith

/-- Negative witness: `radialField` on the punctured plane is not annular. -/
theorem not_isPlanarAnnular_radialField : ¬ IsPlanarAnnular radialField {(0, 0)}ᶜ := by
  let γ : ℝ → ℝ × ℝ := fun t ↦ (Real.exp t, 0)
  have hmax : IsPlanarMaximalIntegralCurve radialField {(0, 0)}ᶜ γ Set.univ :=
    isPlanarMaximalIntegralCurve_univ fun t ↦
      ⟨fun h0 ↦ (Real.exp_pos t).ne' (congrArg Prod.fst h0),
        (Real.hasDerivAt_exp t).prodMk (hasDerivAt_const t 0)⟩
  refine not_isPlanarAnnular_of_noncompact_orbit ⟨γ, Set.univ, hmax, rfl⟩
    (not_isCompact_image_univ fun C ↦ ⟨max C 0 + 1, ?_⟩)
  have hnorm : Real.exp (max C 0 + 1) ≤ ‖γ (max C 0 + 1)‖ := by
    simp [γ, Real.norm_of_nonneg (Real.exp_pos _).le]
  linarith [Real.add_one_le_exp (max C 0 + 1), le_max_left C 0]

/-- Negative witness: `annularField` on the punctured plane is not radial. -/
theorem not_isPlanarRadial_annularField : ¬ IsPlanarRadial annularField {(0, 0)}ᶜ :=
  fun h ↦ not_isPlanarAnnular_radialField h.symm

/-- Negative witness: `stripField` on `ℝ²` is not annular. -/
theorem not_isPlanarAnnular_stripField : ¬ IsPlanarAnnular stripField Set.univ := by
  let γ : ℝ → ℝ × ℝ := fun t ↦ (0, t)
  have hmax : IsPlanarMaximalIntegralCurve stripField Set.univ γ Set.univ :=
    isPlanarMaximalIntegralCurve_univ fun t ↦
      ⟨trivial, (hasDerivAt_const t 0).prodMk (hasDerivAt_id t)⟩
  refine not_isPlanarAnnular_of_noncompact_orbit ⟨γ, Set.univ, hmax, rfl⟩
    (not_isCompact_image_univ fun C ↦ ⟨max C 0 + 1, ?_⟩)
  have hpos : 0 ≤ max C 0 + 1 := by linarith [le_max_right C 0]
  have hnorm : max C 0 + 1 ≤ ‖γ (max C 0 + 1)‖ := by simp [γ, Real.norm_of_nonneg hpos]
  linarith [le_max_left C 0]

/-- A topological equivalence induces a bijection between the singular points of the two fields. -/
theorem IsPlanarTopologicallyEquivalent.exists_singular_equiv {X Y : ℝ × ℝ → ℝ × ℝ}
    {U V : Set (ℝ × ℝ)} (h : IsPlanarTopologicallyEquivalent X U Y V) :
    Nonempty ({p : U // X p = 0} ≃ {q : V // Y q = 0}) := by
  rcases h with ⟨e, hfwd, hbwd⟩
  have hmap : ∀ {X Y : ℝ × ℝ → ℝ × ℝ} {U V : Set (ℝ × ℝ)} (f : U ≃ₜ V),
      (∀ (γ : ℝ → ℝ × ℝ) (I : Set ℝ) (hγ : IsPlanarMaximalIntegralCurve X U γ I),
        ∃ (δ : ℝ → ℝ × ℝ) (J : Set ℝ) (τ : ℝ → ℝ),
          IsPlanarMaximalIntegralCurve Y V δ J ∧ StrictMonoOn τ I ∧ Set.BijOn τ I J ∧
          ∀ t (ht : t ∈ I), (f ⟨γ t, (hγ.1.2.2 t ht).1⟩ : ℝ × ℝ) = δ (τ t)) →
      ∀ p : U, X p = 0 → Y (f p) = 0 := by
    intro X Y U V f hf p hp
    have hmax := isPlanarMaximalIntegralCurve_univ (X := X) (U := U) (γ := fun _ ↦ p.1) fun t ↦
      ⟨p.2, by simpa [hp] using hasDerivAt_const t p.1⟩
    obtain ⟨δ, J, τ, hδ, _, hbij, hconj⟩ := hf _ Set.univ hmax
    have hJ : δ '' J = {(f p : ℝ × ℝ)} := by
      ext q; constructor
      · rintro ⟨s, hs, rfl⟩; obtain ⟨t, -, rfl⟩ := hbij.surjOn hs; exact (hconj t trivial).symm
      · rintro rfl; exact ⟨τ 0, hbij.mapsTo trivial, (hconj 0 trivial).symm⟩
    exact (isPlanarOrbit_singleton_iff.mp ⟨δ, J, hδ, hJ.symm⟩).2
  exact ⟨⟨fun p ↦ ⟨e p.1, hmap e hfwd p.1 p.2⟩, fun q ↦ ⟨e.symm q.1, hmap e.symm hbwd q.1 q.2⟩,
    fun p ↦ Subtype.ext (e.symm_apply_apply p.1), fun q ↦ Subtype.ext (e.apply_symm_apply q.1)⟩⟩

/-- Negative witness: `annularField` on `ℝ²` (which has a singular point at `0`) is not strip. -/
theorem not_isPlanarStrip_annularField_univ : ¬ IsPlanarStrip annularField Set.univ := fun h ↦
  let ⟨e⟩ := h.exists_singular_equiv
  stripField_ne_zero _ (e ⟨⟨0, trivial⟩, (annularField_eq_zero_iff 0).mpr rfl⟩).2

end OrbitsAndEquivalence

/-! ### 2. Pullbacks, global diffeomorphisms, and polynomial bridges -/

section PullbackAndDiffeomorphism

/-- The pullback `Y_X(z) = DF(z)⁻¹ X(F(z))` of a planar vector field `X` under `F : ℝ² → ℝ²`. -/
@[expose] noncomputable def planarPullbackVF (F X : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ F z).inverse (X (F z))

theorem planarPullbackVF_def (F X : ℝ × ℝ → ℝ × ℝ) :
    planarPullbackVF F X = fun z ↦ (fderiv ℝ F z).inverse (X (F z)) := rfl

@[simp] theorem planarPullbackVF_apply (F X : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    planarPullbackVF F X z = (fderiv ℝ F z).inverse (X (F z)) := rfl

/-- When `DF(z)` is invertible, `DF(z) (planarPullbackVF F X z) = X (F z)`. -/
theorem fderiv_planarPullbackVF {F X : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hinv : (fderiv ℝ F z).IsInvertible) :
    fderiv ℝ F z (planarPullbackVF F X z) = X (F z) := by
  obtain ⟨e, he⟩ := hinv
  rw [planarPullbackVF_apply, ← he, ContinuousLinearMap.inverse_equiv]; exact e.apply_symm_apply _

/-- When `DF(z)` is invertible, singular points of `planarPullbackVF F X` are
`F ⁻¹' (X ⁻¹' {0})`. -/
theorem planarPullbackVF_eq_zero_iff {F X : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hinv : (fderiv ℝ F z).IsInvertible) : planarPullbackVF F X z = 0 ↔ X (F z) = 0 := by
  obtain ⟨e, he⟩ := hinv
  rw [planarPullbackVF_apply, ← he, ContinuousLinearMap.inverse_equiv]
  exact map_eq_zero_iff e.symm e.symm.injective

/-- For a local diffeomorphism `F`, the pullback of `stripField` has no singular points. -/
theorem planarPullbackVF_stripField_ne_zero {F : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hinv : (fderiv ℝ F z).IsInvertible) : planarPullbackVF F stripField z ≠ 0 := by
  rw [ne_eq, planarPullbackVF_eq_zero_iff hinv]; exact stripField_ne_zero (F z)

/-- A map `F : ℝ² → ℝ²` is a global `C¹` diffeomorphism if it is `C¹`, has everywhere invertible
Fréchet derivative, and is bijective. -/
@[expose] def IsPlanarGlobalDiffeomorphism (F : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ 1 F ∧ (∀ z, (fderiv ℝ F z).IsInvertible) ∧ Function.Bijective F

theorem isPlanarGlobalDiffeomorphism_iff (F : ℝ × ℝ → ℝ × ℝ) :
    IsPlanarGlobalDiffeomorphism F ↔
      ContDiff ℝ 1 F ∧ (∀ z, (fderiv ℝ F z).IsInvertible) ∧ Function.Bijective F := Iff.rfl

/-- An `OpenPartialHomeomorph` `Θ` that is `C¹` with invertible derivative on its source
conjugates `planarPullbackVF Θ X` on `Θ.source` to `X` on `Θ.target`. -/
theorem isPlanarTopologicallyEquivalent_planarPullbackVF_openPartialHomeomorph
    (Θ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) {X : ℝ × ℝ → ℝ × ℝ}
    (hΘ : ContDiffOn ℝ 1 Θ Θ.source) (hinv : ∀ z ∈ Θ.source, (fderiv ℝ Θ z).IsInvertible) :
    IsPlanarTopologicallyEquivalent (planarPullbackVF Θ X) Θ.source X Θ.target := by
  have hsymm_c1 := Θ.contDiffOn_symm_of_isInvertible_fderiv hΘ hinv
  have hfderiv_symm : ∀ w ∈ Θ.target, HasFDerivAt Θ.symm (fderiv ℝ Θ (Θ.symm w)).inverse w := by
    intro w hw; have hz := Θ.map_target hw; obtain ⟨e, he⟩ := hinv _ hz
    have hF : HasFDerivAt Θ (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (Θ.symm w) :=
      he ▸ ((hΘ.contDiffAt (Θ.open_source.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    have hS := ((hsymm_c1.contDiffAt (Θ.open_target.mem_nhds hw)).differentiableAt
      one_ne_zero).hasFDerivAt
    have hS' : HasFDerivAt Θ.symm (fderiv ℝ Θ.symm w) (Θ (Θ.symm w)) := by rwa [Θ.right_inv hw]
    have hid : Θ.symm ∘ Θ =ᶠ[𝓝 (Θ.symm w)] id :=
      Filter.eventually_of_mem (Θ.open_source.mem_nhds hz) fun x hx ↦ Θ.left_inv hx
    have heq := ((hS'.comp (Θ.symm w) hF).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id _)
    have hinv_eq : fderiv ℝ Θ.symm w = (fderiv ℝ Θ (Θ.symm w)).inverse := by
      rw [← he, ContinuousLinearMap.inverse_equiv]; apply ContinuousLinearMap.ext; intro v
      simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L (e.symm v)) heq
    exact hinv_eq ▸ hS
  have fwd : ∀ {γ I}, IsPlanarIntegralCurveOn (planarPullbackVF Θ X) Θ.source γ I →
      IsPlanarIntegralCurveOn X Θ.target (Θ ∘ γ) I := fun ⟨hIo, hIc, hI⟩ ↦
    ⟨hIo, hIc, fun t ht ↦ by
      obtain ⟨hm, hd⟩ := hI t ht
      have hF := ((hΘ.contDiffAt (Θ.open_source.mem_nhds hm)).differentiableAt
        one_ne_zero).hasFDerivAt
      refine ⟨Θ.map_source hm, ?_⟩
      have hc := hF.comp_hasDerivAt t hd; rwa [fderiv_planarPullbackVF (hinv _ hm)] at hc⟩
  have bwd : ∀ {δ J}, IsPlanarIntegralCurveOn X Θ.target δ J →
      IsPlanarIntegralCurveOn (planarPullbackVF Θ X) Θ.source (Θ.symm ∘ δ) J := fun ⟨hJo, hJc, hJ⟩ ↦
    ⟨hJo, hJc, fun s hs ↦ by
      obtain ⟨hm, hd⟩ := hJ s hs
      exact ⟨Θ.map_target hm, by
        simpa [planarPullbackVF_apply, Θ.right_inv hm] using
          (hfderiv_symm _ hm).comp_hasDerivAt s hd⟩⟩
  refine ⟨Θ.toHomeomorphSourceTarget,
    fun γ I ⟨hγ, hIne, hmax⟩ ↦ ⟨Θ ∘ γ, I, id, ⟨fwd hγ, hIne, fun δ' I' hδ' hsub heq ↦
      hmax (Θ.symm ∘ δ') I' (bwd hδ') hsub fun t ht ↦ by
        simp [heq t ht, Θ.left_inv (hγ.2.2 t ht).1]⟩,
      strictMonoOn_id, Set.bijOn_id I, fun _ _ ↦ rfl⟩,
    fun δ J ⟨hδ, hJne, hmax⟩ ↦ ⟨Θ.symm ∘ δ, J, id, ⟨bwd hδ, hJne, fun γ' J' hγ' hsub heq ↦
      hmax (Θ ∘ γ') J' (fwd hγ') hsub fun s hs ↦ by
        simp [heq s hs, Θ.right_inv (hδ.2.2 s hs).1]⟩,
      strictMonoOn_id, Set.bijOn_id J, fun _ _ ↦ rfl⟩⟩

/-- **Local conjugation of a vector field and its pullback**: if `F` is `C¹` on an open set `U`
with invertible derivative at `z₀ ∈ U`, then `F` restricts to a `C¹` local diffeomorphism `Θ`
around `z₀` conjugating `planarPullbackVF F X` on `Θ.source` to `X` on `Θ.target`. -/
theorem exists_localConjugation_planarPullbackVF {F X : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    {z₀ : ℝ × ℝ} (hF : ContDiffOn ℝ 1 F U) (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hinv : (fderiv ℝ F z₀).IsInvertible) :
    ∃ Θ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Θ : ℝ × ℝ → ℝ × ℝ) = F ∧ z₀ ∈ Θ.source ∧ Θ.source ⊆ U ∧
      ContDiffOn ℝ 1 Θ.symm Θ.target ∧
      IsPlanarTopologicallyEquivalent (planarPullbackVF F X) Θ.source X Θ.target := by
  obtain ⟨e, he⟩ := hinv
  have hF_at := hF.contDiffAt (hU.mem_nhds hz₀)
  have hstrict := hF_at.hasStrictFDerivAt
    (he ▸ (hF_at.differentiableAt one_ne_zero).hasFDerivAt) one_ne_zero
  let Θ := (hstrict.toOpenPartialHomeomorph F).restrOpen U hU
  have hΘ_c1 : ContDiffOn ℝ 1 Θ Θ.source := hF.mono fun _ hz ↦ hz.2
  have hΘ_inv : ∀ z ∈ Θ.source, (fderiv ℝ Θ z).IsInvertible := fun z hz ↦
    hstrict.isInvertible_of_mem_toOpenPartialHomeomorph_source hz.1
      ((hF.contDiffAt (hU.mem_nhds hz.2)).differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨Θ, rfl, ⟨hstrict.mem_toOpenPartialHomeomorph_source, hz₀⟩, fun _ hz ↦ hz.2,
    Θ.contDiffOn_symm_of_isInvertible_fderiv hΘ_c1 hΘ_inv,
    isPlanarTopologicallyEquivalent_planarPullbackVF_openPartialHomeomorph Θ hΘ_c1 hΘ_inv⟩

/-- A global `C¹` diffeomorphism induces a homeomorphism `ℝ² ≃ₜ ℝ²`. -/
@[expose] noncomputable def IsPlanarGlobalDiffeomorphism.toHomeomorph {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsPlanarGlobalDiffeomorphism F) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := by
  have hopen : IsOpenMap F :=
    isOpenMap_of_hasStrictFDerivAt_equiv (f' := fun z ↦ (hF.2.1 z).choose) fun z ↦ by
      have hd : HasFDerivAt F (fderiv ℝ F z) z :=
        ((hF.1.contDiffAt (x := z)).differentiableAt one_ne_zero).hasFDerivAt
      rw [← (hF.2.1 z).choose_spec] at hd; exact hF.1.contDiffAt.hasStrictFDerivAt hd one_ne_zero
  let e : (ℝ × ℝ) ≃ (ℝ × ℝ) := Equiv.ofBijective F hF.2.2
  exact { e with
    continuous_toFun := hF.1.continuous
    continuous_invFun := continuous_def.mpr fun U hU ↦ by
      have hpre : e.invFun ⁻¹' U = F '' U := by
        ext y; exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
          fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by change e.symm (e x) ∈ U; simpa using hx⟩
      rw [hpre]; exact hopen U hU }

@[simp] theorem IsPlanarGlobalDiffeomorphism.toHomeomorph_apply {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsPlanarGlobalDiffeomorphism F) (z : ℝ × ℝ) : hF.toHomeomorph z = F z := rfl

/-- **Global conjugation under a global diffeomorphism**: if `F` is a global `C¹` diffeomorphism
of `ℝ²`, then `planarPullbackVF F X` and `X` are topologically equivalent on `ℝ²`. -/
theorem IsPlanarGlobalDiffeomorphism.isPlanarTopologicallyEquivalent_planarPullbackVF
    {F : ℝ × ℝ → ℝ × ℝ} (hF : IsPlanarGlobalDiffeomorphism F) (X : ℝ × ℝ → ℝ × ℝ) :
    IsPlanarTopologicallyEquivalent (planarPullbackVF F X) Set.univ X Set.univ :=
  isPlanarTopologicallyEquivalent_planarPullbackVF_openPartialHomeomorph
    hF.toHomeomorph.toOpenPartialHomeomorph hF.1.contDiffOn fun z _ ↦ hF.2.1 z

/-- A global `C¹` diffeomorphism conjugates `planarPullbackVF F X` on `ℝ² \ {F⁻¹(p)}` to `X` on
`ℝ² \ {p}`. -/
theorem IsPlanarGlobalDiffeomorphism.isPlanarTopologicallyEquivalent_planarPullbackVF_compl
    {F : ℝ × ℝ → ℝ × ℝ} (hF : IsPlanarGlobalDiffeomorphism F) (X : ℝ × ℝ → ℝ × ℝ)
    (p : ℝ × ℝ) :
    IsPlanarTopologicallyEquivalent (planarPullbackVF F X)
      {hF.toHomeomorph.symm p}ᶜ X {p}ᶜ := by
  let Θ := hF.toHomeomorph.toOpenPartialHomeomorph.restrOpen {hF.toHomeomorph.symm p}ᶜ
    isOpen_compl_singleton
  have hcoe : (Θ : ℝ × ℝ → ℝ × ℝ) = F := funext hF.toHomeomorph_apply
  have hsrc : Θ.source = {hF.toHomeomorph.symm p}ᶜ := by simp [Θ]
  have htgt : Θ.target = {p}ᶜ := by
    ext y
    change (y ∈ Set.univ ∧ hF.toHomeomorph.symm y ∈ ({hF.toHomeomorph.symm p}ᶜ : Set (ℝ × ℝ))) ↔
      y ∈ ({p}ᶜ : Set (ℝ × ℝ))
    simp
  have h := isPlanarTopologicallyEquivalent_planarPullbackVF_openPartialHomeomorph Θ (X := X)
    (hcoe ▸ hF.1.contDiffOn) (fun z _ ↦ hcoe ▸ hF.2.1 z)
  rwa [hcoe, hsrc, htgt] at h

/-- Obstruction 1: a non-injective map is not a global diffeomorphism. -/
theorem not_isPlanarGlobalDiffeomorphism_of_not_injective {F : ℝ × ℝ → ℝ × ℝ}
    (h : ¬ Function.Injective F) : ¬ IsPlanarGlobalDiffeomorphism F := fun hF ↦ h hF.2.2.1

/-- Obstruction 2: if `X` has at most one singular point on `ℝ²`, while `F` has everywhere
invertible derivative and two distinct points mapping to singular points of `X`, then
`planarPullbackVF F X` is not topologically equivalent to `X` on `ℝ²`. -/
theorem not_isPlanarTopologicallyEquivalent_of_two_zeros {F X : ℝ × ℝ → ℝ × ℝ}
    (hinv : ∀ z, (fderiv ℝ F z).IsInvertible)
    (hXuniq : ∀ p q, X p = 0 → X q = 0 → p = q)
    {z₁ z₂ : ℝ × ℝ} (hne : z₁ ≠ z₂) (hz₁ : X (F z₁) = 0) (hz₂ : X (F z₂) = 0) :
    ¬ IsPlanarTopologicallyEquivalent (planarPullbackVF F X) Set.univ X Set.univ := by
  intro heq; obtain ⟨e⟩ := heq.exists_singular_equiv
  let a₁ : {p : (Set.univ : Set (ℝ × ℝ)) // planarPullbackVF F X p = 0} :=
    ⟨⟨z₁, trivial⟩, (planarPullbackVF_eq_zero_iff (hinv z₁)).mpr hz₁⟩
  let a₂ : {p : (Set.univ : Set (ℝ × ℝ)) // planarPullbackVF F X p = 0} :=
    ⟨⟨z₂, trivial⟩, (planarPullbackVF_eq_zero_iff (hinv z₂)).mpr hz₂⟩
  exact hne (congrArg (fun x ↦ x.1.1)
    (e.injective (Subtype.ext (Subtype.ext (hXuniq _ _ (e a₁).2 (e a₂).2)))))

private lemma isCompact_circle_center (a b r : ℝ) :
    IsCompact ({w : ℝ × ℝ | (w.1 - a) ^ 2 + (w.2 - b) ^ 2 = r} : Set (ℝ × ℝ)) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
  rw [Metric.isBounded_iff_subset_closedBall (a, b)]
  refine ⟨Real.sqrt (max r 0), fun p hp ↦ ?_⟩
  simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq]
  have hp' : (p.1 - a) ^ 2 + (p.2 - b) ^ 2 = r := hp
  constructor <;> rw [← Real.sqrt_sq_eq_abs]
  · exact Real.sqrt_le_sqrt (le_trans (by nlinarith [sq_nonneg (p.2 - b)]) (le_max_left r 0))
  · exact Real.sqrt_le_sqrt (le_trans (by nlinarith [sq_nonneg (p.1 - a)]) (le_max_left r 0))

private lemma isConnected_circle {r : ℝ} (hr : 0 < r) :
    IsConnected ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 = r} : Set (ℝ × ℝ)) := by
  set s := Real.sqrt r; have hs2 : s ^ 2 = r := Real.sq_sqrt hr.le
  let up : ℝ → ℝ × ℝ := fun x ↦ (x, Real.sqrt (r - x ^ 2))
  let dn : ℝ → ℝ × ℝ := fun x ↦ (x, -Real.sqrt (r - x ^ 2))
  have hunion : ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 = r} : Set (ℝ × ℝ)) =
      up '' Set.Icc (-s) s ∪ dn '' Set.Icc (-s) s := by
    ext ⟨u, v⟩; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_Icc]
    constructor
    · intro huv
      have hu : -s ≤ u ∧ u ≤ s := abs_le.mp (by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v]))
      have hv2 : r - u ^ 2 = v ^ 2 := by linarith
      rcases le_total 0 v with hv | hv
      · exact Or.inl ⟨u, hu, Prod.ext rfl (by dsimp only [up]; rw [hv2, Real.sqrt_sq hv])⟩
      · exact Or.inr ⟨u, hu, Prod.ext rfl
          (by dsimp only [dn]; rw [hv2, Real.sqrt_sq_eq_abs, abs_of_nonpos hv, neg_neg])⟩
    · rintro (⟨x, ⟨hx1, hx2⟩, h⟩ | ⟨x, ⟨hx1, hx2⟩, h⟩) <;>
      · have hle : x ^ 2 ≤ r := by nlinarith [hs2]
        have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
        dsimp only [up, dn] at hx hy; rw [← hx, ← hy]
        simp only [even_two.neg_pow, Real.sq_sqrt (sub_nonneg.mpr hle)]; ring
  have hIcc := isConnected_Icc (by linarith [Real.sqrt_nonneg r] : -s ≤ s)
  have hmeet : (up '' Set.Icc (-s) s ∩ dn '' Set.Icc (-s) s).Nonempty :=
    ⟨(s, 0), ⟨s, ⟨by linarith [Real.sqrt_nonneg r], le_rfl⟩, by simp [up, hs2]⟩,
      ⟨s, ⟨by linarith [Real.sqrt_nonneg r], le_rfl⟩, by simp [dn, hs2]⟩⟩
  exact hunion ▸ IsConnected.union hmeet (hIcc.image up (by fun_prop)) (hIcc.image dn (by fun_prop))

/-- For a global diffeomorphism `F`, every positive level set of `H(z) = (F₁(z)² + F₂(z)²) / 2`
is compact and connected. -/
theorem IsPlanarGlobalDiffeomorphism.normSq_fiber_isCompact_and_isConnected
    {F : ℝ × ℝ → ℝ × ℝ} (hF : IsPlanarGlobalDiffeomorphism F) {c : ℝ} (hc : 0 < c) :
    let H : ℝ × ℝ → ℝ := fun z ↦ ((F z).1 ^ 2 + (F z).2 ^ 2) / 2
    IsCompact (H ⁻¹' {c}) ∧ IsConnected (H ⁻¹' {c}) := by
  intro H; let S : Set (ℝ × ℝ) := {w | w.1 ^ 2 + w.2 ^ 2 = 2 * c}
  have hpre : H ⁻¹' {c} = hF.toHomeomorph.symm '' S := by
    ext z; simp only [H, S, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image,
      Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨F z, by linarith, hF.toHomeomorph.symm_apply_apply z⟩,
      fun ⟨w, hw, hzw⟩ ↦ hzw ▸ by
        have hFw : F (hF.toHomeomorph.symm w) = w := hF.toHomeomorph.apply_symm_apply w
        rw [hFw]; linarith⟩
  have hcomp : IsCompact S := by simpa [S] using isCompact_circle_center 0 0 (2 * c)
  rw [hpre]
  exact ⟨hcomp.image hF.toHomeomorph.symm.continuous,
    (isConnected_circle (by linarith)).image _ hF.toHomeomorph.symm.continuous.continuousOn⟩

/-- Obstruction 3: if some positive level set of `H(z) = (F₁(z)² + F₂(z)²) / 2` is disconnected
or non-compact, then `F` is not a global diffeomorphism. -/
theorem not_isPlanarGlobalDiffeomorphism_of_disconnected_normSq_fiber {F : ℝ × ℝ → ℝ × ℝ}
    {c : ℝ} (hc : 0 < c)
    (hbad : ¬ IsConnected ((fun z ↦ ((F z).1 ^ 2 + (F z).2 ^ 2) / 2) ⁻¹' {c}) ∨
            ¬ IsCompact ((fun z ↦ ((F z).1 ^ 2 + (F z).2 ^ 2) / 2) ⁻¹' {c})) :
    ¬ IsPlanarGlobalDiffeomorphism F := fun hF ↦
  let ⟨hcomp, hconn⟩ := hF.normSq_fiber_isCompact_and_isConnected hc
  hbad.elim (fun h ↦ h hconn) (fun h ↦ h hcomp)

private def fin2ProdEquiv : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) where
  toLinearEquiv :=
    { toFun := fun q ↦ ![q.1, q.2]
      invFun := fun v ↦ (v 0, v 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1)

private lemma hasFDerivAt_eval_fin2 (P : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] P)
      (MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 0 P) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 1 P) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h1 := (P.hasFDerivAt_eval ![z.1, z.2]).comp z fin2ProdEquiv.hasFDerivAt
  have hEq : (MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 0 P) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
        MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 1 P) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (∑ j, MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv j P) •
        (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ)).comp
        fin2ProdEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext; intro v
    simp [Fin.sum_univ_two, fin2ProdEquiv]
  exact hEq ▸ h1

private lemma hasFDerivAt_eval_pair (P Q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦
        (MvPolynomial.eval ![x.1, x.2] P, MvPolynomial.eval ![x.1, x.2] Q))
      ((MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 0 P) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 1 P) •
            ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 0 Q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 1 Q) •
            ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
  (hasFDerivAt_eval_fin2 P z).prodMk (hasFDerivAt_eval_fin2 Q z)

private def linear2x2CLM (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma linear2x2CLM_apply (a b c d : ℝ) (v : ℝ × ℝ) :
    linear2x2CLM a b c d v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := by
  simp [linear2x2CLM, smul_eq_mul]

private noncomputable def linear2x2Equiv {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let j := (a * d - b * c)⁻¹
  { toLinearEquiv :=
      { toFun := linear2x2CLM a b c d
        invFun := linear2x2CLM (j * d) (-j * b) (-j * c) (j * a)
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun v ↦ by
          simp only [linear2x2CLM_apply]
          apply Prod.ext
          · calc (j * d) * (a * v.1 + b * v.2) + (-j * b) * (c * v.1 + d * v.2)
                = ((a * d - b * c) * j) * v.1 := by ring
              _ = v.1 := by simp only [j]; rw [mul_inv_cancel₀ hdet, one_mul]
          · calc (-j * c) * (a * v.1 + b * v.2) + (j * a) * (c * v.1 + d * v.2)
                = ((a * d - b * c) * j) * v.2 := by ring
              _ = v.2 := by simp only [j]; rw [mul_inv_cancel₀ hdet, one_mul]
        right_inv := fun w ↦ by
          simp only [linear2x2CLM_apply]
          apply Prod.ext
          · calc a * ((j * d) * w.1 + (-j * b) * w.2) + b * ((-j * c) * w.1 + (j * a) * w.2)
                = ((a * d - b * c) * j) * w.1 := by ring
              _ = w.1 := by simp only [j]; rw [mul_inv_cancel₀ hdet, one_mul]
          · calc c * ((j * d) * w.1 + (-j * b) * w.2) + d * ((-j * c) * w.1 + (j * a) * w.2)
                = ((a * d - b * c) * j) * w.2 := by ring
              _ = w.2 := by simp only [j]; rw [mul_inv_cancel₀ hdet, one_mul] }
    continuous_toFun := (linear2x2CLM a b c d).continuous
    continuous_invFun := (linear2x2CLM (j * d) (-j * b) (-j * c) (j * a)).continuous }

private lemma linear2x2Equiv_symm_apply {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) (w : ℝ × ℝ) :
    (linear2x2Equiv hdet).symm w =
      let j := (a * d - b * c)⁻¹
      (j * d * w.1 + -j * b * w.2, -j * c * w.1 + j * a * w.2) :=
  linear2x2CLM_apply _ _ _ _ w

private lemma linear2x2CLM_isInvertible_iff (a b c d : ℝ) :
    (linear2x2CLM a b c d).IsInvertible ↔ a * d - b * c ≠ 0 := by
  constructor
  · rintro ⟨e, he⟩ hdet
    have hinj : Function.Injective (linear2x2CLM a b c d) := he ▸ e.injective
    by_cases hab : d ≠ 0 ∨ c ≠ 0
    · have hv : (d, -c) ≠ (0, 0) := by
        intro h; rcases hab with h1 | h1
        · exact h1 (congrArg Prod.fst h)
        · exact h1 (neg_eq_zero.mp (congrArg Prod.snd h))
      have h0 : linear2x2CLM a b c d (d, -c) = linear2x2CLM a b c d (0, 0) := by
        rw [linear2x2CLM_apply, linear2x2CLM_apply]; ext <;> [linarith; ring]
      exact hv (hinj h0)
    · push Not at hab
      by_cases hba : b ≠ 0 ∨ a ≠ 0
      · have hv : (-b, a) ≠ (0, 0) := by
          intro h; rcases hba with h1 | h1
          · exact h1 (neg_eq_zero.mp (congrArg Prod.fst h))
          · exact h1 (congrArg Prod.snd h)
        have h0 : linear2x2CLM a b c d (-b, a) = linear2x2CLM a b c d (0, 0) := by
          rw [linear2x2CLM_apply, linear2x2CLM_apply]; ext <;> [ring; linarith]
        exact hv (hinj h0)
      · push Not at hba
        have h0 : linear2x2CLM a b c d (1, 0) = linear2x2CLM a b c d (0, 0) := by
          simp [linear2x2CLM_apply, hab.1, hab.2, hba.1, hba.2]
        exact absurd (hinj h0) (by simp)
  · intro hdet
    exact ⟨linear2x2Equiv hdet, rfl⟩

/-- Any bivariate polynomial map `F(x, y) = (P(x, y), Q(x, y))` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_eval_planarPolyPair {P Q : MvPolynomial (Fin 2) ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    (hF : ∀ z, F z = (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q))
    {n : WithTop ℕ∞} : ContDiff ℝ n F := by
  have heq : F = fun z ↦ (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q) :=
    funext hF
  rw [heq]
  have hp : ∀ R : MvPolynomial (Fin 2) ℝ,
      ContDiff ℝ n (fun z : ℝ × ℝ ↦ MvPolynomial.eval ![z.1, z.2] R) := by
    intro R; induction R using MvPolynomial.induction_on with
    | C a => simpa using contDiff_const
    | add p q hp hq => convert hp.add hq using 1; ext z; simp
    | mul_X p i hp =>
      fin_cases i
      · convert hp.mul contDiff_fst using 1; ext z; simp
      · convert hp.mul contDiff_snd using 1; ext z; simp
  exact (hp P).prodMk (hp Q)

/-- Invertibility of `fderiv ℝ F z` for a polynomial pair `(P, Q)` is equivalent to nonvanishing
of `MvPolynomial.planarJacobian P Q` at `z`. -/
theorem isInvertible_fderiv_eval_iff_planarJacobian_ne_zero {P Q : MvPolynomial (Fin 2) ℝ}
    {F : ℝ × ℝ → ℝ × ℝ}
    (hF : ∀ z, F z = (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q))
    (z : ℝ × ℝ) :
    (fderiv ℝ F z).IsInvertible ↔
      MvPolynomial.eval ![z.1, z.2] (MvPolynomial.planarJacobian P Q) ≠ 0 := by
  have heq : F = fun x ↦ (MvPolynomial.eval ![x.1, x.2] P, MvPolynomial.eval ![x.1, x.2] Q) :=
    funext hF
  rw [heq, (hasFDerivAt_eval_pair P Q z).fderiv]
  change (linear2x2CLM (MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 0 P))
    (MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 1 P))
    (MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 0 Q))
    (MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 1 Q))).IsInvertible ↔ _
  rw [linear2x2CLM_isInvertible_iff, MvPolynomial.eval_planarJacobian]

/-- Wherever `J(P, Q)(z) ≠ 0`, `planarPullbackVF F X z` agrees with `Dynamics.pullbackField`. -/
theorem planarPullbackVF_poly_eq_pullbackField {P Q : MvPolynomial (Fin 2) ℝ}
    {F : ℝ × ℝ → ℝ × ℝ}
    (hF : ∀ z, F z = (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q))
    (X : ℝ × ℝ → ℝ × ℝ) {z : ℝ × ℝ}
    (hJ : MvPolynomial.eval ![z.1, z.2] (MvPolynomial.planarJacobian P Q) ≠ 0) :
    planarPullbackVF F X z = Dynamics.pullbackField P Q X ![z.1, z.2] := by
  have heq : F = fun x ↦ (MvPolynomial.eval ![x.1, x.2] P, MvPolynomial.eval ![x.1, x.2] Q) :=
    funext hF
  have hdet : MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 0 P) *
        MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 1 Q) -
      MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 1 P) *
        MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 0 Q) ≠ 0 := by
    simpa [MvPolynomial.eval_planarJacobian] using hJ
  have hf : fderiv ℝ F z = (linear2x2Equiv hdet : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    rw [heq, (hasFDerivAt_eval_pair P Q z).fderiv]; rfl
  rw [planarPullbackVF_apply, hf, ContinuousLinearMap.inverse_equiv]
  change (linear2x2Equiv hdet).symm (X (F z)) = _
  rw [linear2x2Equiv_symm_apply, Dynamics.pullbackField_def, MvPolynomial.eval_planarJacobian, hF z]
  apply Prod.ext <;> ring

end PullbackAndDiffeomorphism

/-! ### 3. Inseparable orbits, first integrals, and Hamiltonian monotonicity -/

section InseparableOrbitsAndHamiltonian

/-- Two orbits `Γ₁, Γ₂` of `X` on `U` are inseparable if for every `p₁ ∈ Γ₁`, `p₂ ∈ Γ₂`, and
neighborhoods `V₁ ∈ 𝓝 p₁`, `V₂ ∈ 𝓝 p₂`, some orbit `Γ₃` of `X` on `U` meets both `V₁` and
`V₂`. -/
@[expose] def PlanarInseparableOrbits (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ))
    (Γ₁ Γ₂ : Set (ℝ × ℝ)) : Prop :=
  IsPlanarOrbit X U Γ₁ ∧ IsPlanarOrbit X U Γ₂ ∧
  ∀ p₁ ∈ Γ₁, ∀ p₂ ∈ Γ₂, ∀ V₁ ∈ 𝓝 p₁, ∀ V₂ ∈ 𝓝 p₂,
    ∃ Γ₃, IsPlanarOrbit X U Γ₃ ∧ (Γ₃ ∩ V₁).Nonempty ∧ (Γ₃ ∩ V₂).Nonempty

theorem planarInseparableOrbits_def (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ))
    (Γ₁ Γ₂ : Set (ℝ × ℝ)) :
    PlanarInseparableOrbits X U Γ₁ Γ₂ ↔
      IsPlanarOrbit X U Γ₁ ∧ IsPlanarOrbit X U Γ₂ ∧
      ∀ p₁ ∈ Γ₁, ∀ p₂ ∈ Γ₂, ∀ V₁ ∈ 𝓝 p₁, ∀ V₂ ∈ 𝓝 p₂,
        ∃ Γ₃, IsPlanarOrbit X U Γ₃ ∧ (Γ₃ ∩ V₁).Nonempty ∧ (Γ₃ ∩ V₂).Nonempty := Iff.rfl

/-- `PlanarInseparableOrbits` is symmetric. -/
theorem PlanarInseparableOrbits.symm {X : ℝ × ℝ → ℝ × ℝ} {U Γ₁ Γ₂ : Set (ℝ × ℝ)}
    (h : PlanarInseparableOrbits X U Γ₁ Γ₂) : PlanarInseparableOrbits X U Γ₂ Γ₁ :=
  ⟨h.2.1, h.1, fun p₂ hp₂ p₁ hp₁ V₂ hV₂ V₁ hV₁ ↦
    let ⟨Γ₃, hΓ₃, h1, h2⟩ := h.2.2 p₁ hp₁ p₂ hp₂ V₁ hV₁ V₂ hV₂; ⟨Γ₃, hΓ₃, h2, h1⟩⟩

/-- A continuous function `H : ℝ² → ℝ` on `U` is a first integral of `X` on `U` if `H` is
constant along every orbit of `X` on `U`. -/
@[expose] def IsPlanarFirstIntegral (H : ℝ × ℝ → ℝ) (X : ℝ × ℝ → ℝ × ℝ)
    (U : Set (ℝ × ℝ)) : Prop :=
  ContinuousOn H U ∧ ∀ Γ, IsPlanarOrbit X U Γ → ∃ c : ℝ, Γ ⊆ H ⁻¹' {c}

theorem isPlanarFirstIntegral_def (H : ℝ × ℝ → ℝ) (X : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) :
    IsPlanarFirstIntegral H X U ↔
      ContinuousOn H U ∧ ∀ Γ, IsPlanarOrbit X U Γ → ∃ c : ℝ, Γ ⊆ H ⁻¹' {c} := Iff.rfl

/-- **First-integral fiber containment for inseparable orbits**: if `H` is a first integral of
`X` on an open set `U` and `Γ₁, Γ₂` are inseparable orbits of `X` on `U`, then `Γ₁` and `Γ₂`
lie in the same fiber `H ⁻¹' {c}`. -/
theorem planarInseparableOrbits_subset_same_fiber {H : ℝ × ℝ → ℝ} {X : ℝ × ℝ → ℝ × ℝ}
    {U Γ₁ Γ₂ : Set (ℝ × ℝ)} (hU : IsOpen U) (hH : IsPlanarFirstIntegral H X U)
    (hinsep : PlanarInseparableOrbits X U Γ₁ Γ₂) :
    ∃ c : ℝ, Γ₁ ⊆ H ⁻¹' {c} ∧ Γ₂ ⊆ H ⁻¹' {c} := by
  obtain ⟨c₁, hc₁⟩ := hH.2 Γ₁ hinsep.1; obtain ⟨c₂, hc₂⟩ := hH.2 Γ₂ hinsep.2.1
  obtain ⟨p₁, hp₁⟩ := hinsep.1.nonempty; obtain ⟨p₂, hp₂⟩ := hinsep.2.1.nonempty
  have h12 : c₁ = c₂ := by
    by_contra hne
    obtain ⟨W₁, W₂, hW₁, hW₂, hc₁W₁, hc₂W₂, hdisj⟩ := t2_separation hne
    have hV₁ : U ∩ H ⁻¹' W₁ ∈ 𝓝 p₁ :=
      Filter.inter_mem (hU.mem_nhds (hinsep.1.subset hp₁))
        ((hH.1.continuousAt (hU.mem_nhds (hinsep.1.subset hp₁))).preimage_mem_nhds
          (hW₁.mem_nhds (by simpa [show H p₁ = c₁ from hc₁ hp₁] using hc₁W₁)))
    have hV₂ : U ∩ H ⁻¹' W₂ ∈ 𝓝 p₂ :=
      Filter.inter_mem (hU.mem_nhds (hinsep.2.1.subset hp₂))
        ((hH.1.continuousAt (hU.mem_nhds (hinsep.2.1.subset hp₂))).preimage_mem_nhds
          (hW₂.mem_nhds (by simpa [show H p₂ = c₂ from hc₂ hp₂] using hc₂W₂)))
    obtain ⟨Γ₃, hΓ₃, ⟨q₁, hq₁Γ, _, hq₁W⟩, ⟨q₂, hq₂Γ, _, hq₂W⟩⟩ :=
      hinsep.2.2 p₁ hp₁ p₂ hp₂ _ hV₁ _ hV₂
    obtain ⟨c₃, hc₃⟩ := hH.2 Γ₃ hΓ₃
    have hq₁c : H q₁ = c₃ := hc₃ hq₁Γ; have hq₂c : H q₂ = c₃ := hc₃ hq₂Γ
    exact Set.disjoint_left.mp hdisj
      (hq₁c ▸ Set.mem_preimage.mp hq₁W) (hq₂c ▸ Set.mem_preimage.mp hq₂W)
  exact ⟨c₁, hc₁, h12 ▸ hc₂⟩

/-- Positive witness of two distinct inseparable orbits: for the saddle `X(x, y) = (x, -y)`, the
positive y-axis and positive x-axis are distinct inseparable orbits. -/
theorem planarInseparableOrbits_saddle_witness :
    let X : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
    let Γ₁ : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ 0 < p.2}
    let Γ₂ : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = 0}
    PlanarInseparableOrbits X Set.univ Γ₁ Γ₂ ∧ Γ₁ ≠ Γ₂ := by
  intro X Γ₁ Γ₂
  have hneg_exp : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦ by
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    rwa [show Real.exp ∘ Neg.neg = fun s ↦ Real.exp (-s) from rfl, mul_neg_one] at h
  have hΓ₁ : IsPlanarOrbit X Set.univ Γ₁ := by
    refine ⟨fun t ↦ (0, Real.exp (-t)), Set.univ, isPlanarMaximalIntegralCurve_univ fun t ↦
      ⟨trivial, (hasDerivAt_const t (0 : ℝ)).prodMk (hneg_exp t)⟩, ?_⟩
    ext ⟨x, y⟩; simp only [Γ₁, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and,
      Prod.mk.injEq]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨-Real.log y, hx.symm, by rw [neg_neg, Real.exp_log hy]⟩,
      fun ⟨t, hx, hy⟩ ↦ ⟨hx.symm, hy ▸ Real.exp_pos _⟩⟩
  have hΓ₂ : IsPlanarOrbit X Set.univ Γ₂ := by
    refine ⟨fun t ↦ (Real.exp t, 0), Set.univ, isPlanarMaximalIntegralCurve_univ fun t ↦ ⟨trivial,
      by have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (-0) t := by
          simpa using hasDerivAt_const t (0 : ℝ)
         exact (Real.hasDerivAt_exp t).prodMk h0⟩, ?_⟩
    ext ⟨x, y⟩; simp only [Γ₂, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and,
      Prod.mk.injEq]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨Real.log x, Real.exp_log hx, hy.symm⟩,
      fun ⟨t, hx, hy⟩ ↦ ⟨hx ▸ Real.exp_pos _, hy.symm⟩⟩
  refine ⟨⟨hΓ₁, hΓ₂, fun p₁ hp₁ p₂ hp₂ V₁ hV₁ V₂ hV₂ ↦ ?_⟩, fun heq ↦ ?_⟩
  · obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hV₁
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hV₂
    have hy₁ : 0 < p₁.2 := hp₁.2; have hx₂ : 0 < p₂.1 := hp₂.1
    let ε : ℝ := min (r₁ / 2) (r₂ * p₂.1 / (2 * p₁.2))
    have hε : 0 < ε := lt_min (half_pos hr₁) (by positivity)
    let γ₃ : ℝ → ℝ × ℝ := fun t ↦ (ε * Real.exp t, p₁.2 * Real.exp (-t))
    have hγ₃ : IsPlanarOrbit X Set.univ (γ₃ '' Set.univ) :=
      ⟨γ₃, Set.univ, isPlanarMaximalIntegralCurve_univ fun t ↦ ⟨trivial, by
        have h2 : HasDerivAt (fun s ↦ p₁.2 * Real.exp (-s)) (-(p₁.2 * Real.exp (-t))) t := by
          simpa only [mul_neg] using (hneg_exp t).const_mul p₁.2
        exact ((Real.hasDerivAt_exp t).const_mul ε).prodMk h2⟩, rfl⟩
    refine ⟨γ₃ '' Set.univ, hγ₃, ⟨γ₃ 0, ⟨0, trivial, rfl⟩, hball₁ ?_⟩,
      ⟨γ₃ (Real.log (p₂.1 / ε)), ⟨_, trivial, rfl⟩, hball₂ ?_⟩⟩
    · rw [Metric.mem_ball, Prod.dist_eq]
      simp only [γ₃, Real.exp_zero, mul_one, neg_zero, hp₁.1, Real.dist_eq, sub_zero, sub_self,
        abs_zero, abs_of_pos hε]
      exact max_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁)) hr₁
    · rw [Metric.mem_ball, Prod.dist_eq]
      have h1 : ε * Real.exp (Real.log (p₂.1 / ε)) = p₂.1 := by
        rw [Real.exp_log (div_pos hx₂ hε), mul_div_cancel₀ _ hε.ne']
      have h2 : p₁.2 * Real.exp (-Real.log (p₂.1 / ε)) = p₁.2 * ε / p₂.1 := by
        rw [Real.exp_neg, Real.exp_log (div_pos hx₂ hε), inv_div]; ring
      rw [show (γ₃ _).1 = p₂.1 from h1, show (γ₃ _).2 = p₁.2 * ε / p₂.1 from h2, hp₂.2,
        Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero, abs_of_pos (by positivity)]
      refine max_lt hr₂ ?_
      have hmul : p₁.2 * ε / p₂.1 ≤ r₂ / 2 := by
        rw [div_le_iff₀ hx₂]
        have := mul_le_mul_of_nonneg_left (min_le_right (r₁ / 2) (r₂ * p₂.1 / (2 * p₁.2))) hy₁.le
        have hEq : p₁.2 * (r₂ * p₂.1 / (2 * p₁.2)) = r₂ / 2 * p₂.1 := by field_simp [hy₁.ne']
        linarith
      linarith
  · have hmem : (0, 1) ∈ Γ₁ := ⟨rfl, zero_lt_one⟩; rw [heq] at hmem; exact lt_irrefl 0 hmem.1

/-- Negative witness: two distinct vertical-line orbits of `stripField` are not inseparable. -/
theorem not_planarInseparableOrbits_stripField :
    ¬ PlanarInseparableOrbits stripField Set.univ {p : ℝ × ℝ | p.1 = 0} {p : ℝ × ℝ | p.1 = 1} := by
  intro hinsep
  have hV₁ : {p : ℝ × ℝ | p.1 < 1 / 2} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds (by norm_num)
  have hV₂ : {p : ℝ × ℝ | 1 / 2 < p.1} ∈ 𝓝 ((1 : ℝ), (0 : ℝ)) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds (by norm_num)
  obtain ⟨_, ⟨γ, I, ⟨⟨hIo, hIc, hI⟩, _, _⟩, rfl⟩, ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩,
    ⟨_, ⟨t₂, ht₂, rfl⟩, hgt⟩⟩ := hinsep.2.2 (0, 0) rfl (1, 0) rfl _ hV₁ _ hV₂
  have hconst : (γ t₁).1 = (γ t₂).1 :=
    is_const_of_hasDerivAt_zero hIo hIc (fun s hs ↦ hasDerivAt_prod_fst (hI s hs).2) ht₁ ht₂
  change (γ t₁).1 < 1 / 2 at hlt; change 1 / 2 < (γ t₂).1 at hgt; linarith

/-- The gradient vector `∇H(p) = (H_x(p), H_y(p))` of `H : ℝ² → ℝ` at `p`. -/
@[expose] noncomputable def planarGradVec (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ H p (1, 0), fderiv ℝ H p (0, 1))

/-- The Hamiltonian vector field `∇H^⊥(p) = (-H_y(p), H_x(p))` associated to `H : ℝ² → ℝ`. -/
@[expose] noncomputable def planarHamVec (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-fderiv ℝ H p (0, 1), fderiv ℝ H p (1, 0))

theorem planarGradVec_def (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarGradVec H p = (fderiv ℝ H p (1, 0), fderiv ℝ H p (0, 1)) := rfl

theorem planarHamVec_def (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarHamVec H p = (-fderiv ℝ H p (0, 1), fderiv ℝ H p (1, 0)) := rfl

@[simp] theorem planarGradVec_fst (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (planarGradVec H p).1 = fderiv ℝ H p (1, 0) := rfl

@[simp] theorem planarGradVec_snd (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (planarGradVec H p).2 = fderiv ℝ H p (0, 1) := rfl

@[simp] theorem planarHamVec_fst (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (planarHamVec H p).1 = -fderiv ℝ H p (0, 1) := rfl

@[simp] theorem planarHamVec_snd (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (planarHamVec H p).2 = fderiv ℝ H p (1, 0) := rfl

/-- The Fréchet derivative of `H : ℝ² → ℝ` acts as the Euclidean dot product with
`planarGradVec`. -/
theorem fderiv_apply_eq_dot_planarGradVec (H : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ H p v = (planarGradVec H p).1 * v.1 + (planarGradVec H p).2 * v.2 := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by apply Prod.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]; simp only [planarGradVec_fst, planarGradVec_snd, smul_eq_mul]
  ring

/-- The Fréchet derivative of `H` vanishes on `planarHamVec H p`. -/
@[simp] theorem fderiv_apply_planarHamVec (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fderiv ℝ H p (planarHamVec H p) = 0 := by
  rw [fderiv_apply_eq_dot_planarGradVec]
  simp only [planarGradVec_fst, planarGradVec_snd, planarHamVec_fst, planarHamVec_snd]; ring

/-- The determinant of the frame `[∇H(p), ∇H^⊥(p)]` is `H_x(p)² + H_y(p)²`. -/
theorem det_planarGradVec_planarHamVec (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (planarGradVec H p).1 * (planarHamVec H p).2 -
      (planarGradVec H p).2 * (planarHamVec H p).1 =
    (planarGradVec H p).1 ^ 2 + (planarGradVec H p).2 ^ 2 := by
  simp only [planarGradVec_fst, planarGradVec_snd, planarHamVec_fst, planarHamVec_snd]; ring

/-- At any regular point (`fderiv ℝ H p ≠ 0`), `{∇H(p), ∇H^⊥(p)}` is positively oriented. -/
theorem det_planarGradVec_planarHamVec_pos {H : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hreg : fderiv ℝ H p ≠ 0) :
    0 < (planarGradVec H p).1 * (planarHamVec H p).2 -
      (planarGradVec H p).2 * (planarHamVec H p).1 := by
  rw [det_planarGradVec_planarHamVec]; by_contra hle; push Not at hle
  have h1 : (planarGradVec H p).1 = 0 := by
    nlinarith [sq_nonneg (planarGradVec H p).1, sq_nonneg (planarGradVec H p).2]
  have h2 : (planarGradVec H p).2 = 0 := by
    nlinarith [sq_nonneg (planarGradVec H p).1, sq_nonneg (planarGradVec H p).2]
  apply hreg; apply ContinuousLinearMap.ext; intro v
  rw [fderiv_apply_eq_dot_planarGradVec, h1, h2]; simp

/-- Any `H : ℝ² → ℝ` differentiable on `U` is constant along every integral curve of
`planarHamVec H`. -/
theorem const_comp_of_planarIntegralCurve_hamVec {H : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hH : ∀ p ∈ U, DifferentiableAt ℝ H p) {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hγ : IsPlanarIntegralCurveOn (planarHamVec H) U γ I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : H (γ t₁) = H (γ t₂) :=
  is_const_of_hasDerivAt_zero hγ.1 hγ.2.1 (fun t ht ↦ by
    simpa [fderiv_apply_planarHamVec] using
      (hH (γ t) (hγ.2.2 t ht).1).hasFDerivAt.comp_hasDerivAt t (hγ.2.2 t ht).2) ht₁ ht₂

/-- Any `H : ℝ² → ℝ` differentiable on `U` is a first integral of `planarHamVec H` on `U`. -/
theorem isPlanarFirstIntegral_hamVec {H : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hH : ∀ p ∈ U, DifferentiableAt ℝ H p) : IsPlanarFirstIntegral H (planarHamVec H) U :=
  ⟨fun p hp ↦ (hH p hp).continuousAt.continuousWithinAt,
    fun _ ⟨γ, I, ⟨hγ, ⟨t₀, ht₀⟩, _⟩, hΓ⟩ ↦ ⟨H (γ t₀), fun _ hp ↦ by
      rcases hΓ ▸ hp with ⟨t, ht, rfl⟩
      exact const_comp_of_planarIntegralCurve_hamVec hH hγ ht ht₀⟩⟩

/-- **Separatrix-level monotonicity (positive transversality)**: along any curve `γ` on a convex
set `I` whose velocity has strictly positive pairing with `∇H(γ t)`, `H ∘ γ` is strictly
increasing on `I`. -/
theorem strictMonoOn_comp_of_transverse_pos {H : ℝ × ℝ → ℝ} {γ γ' : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hH : ∀ t ∈ I, DifferentiableAt ℝ H (γ t))
    (hγ : ∀ t ∈ I, HasDerivAt γ (γ' t) t)
    (hpos : ∀ t ∈ I,
      0 < (planarGradVec H (γ t)).1 * (γ' t).1 + (planarGradVec H (γ t)).2 * (γ' t).2) :
    StrictMonoOn (H ∘ γ) I := by
  have hd : ∀ t ∈ I, HasDerivAt (H ∘ γ) (fderiv ℝ H (γ t) (γ' t)) t := fun t ht ↦
    (hH t ht).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
  refine strictMonoOn_of_deriv_pos hI (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [(hd t (interior_subset ht)).deriv, fderiv_apply_eq_dot_planarGradVec]
  exact hpos t (interior_subset ht)

/-- **Separatrix-level monotonicity (negative transversality)**: along any curve `γ` on a convex
set `I` whose velocity has strictly negative pairing with `∇H(γ t)`, `H ∘ γ` is strictly
decreasing on `I`. -/
theorem strictAntiOn_comp_of_transverse_neg {H : ℝ × ℝ → ℝ} {γ γ' : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hH : ∀ t ∈ I, DifferentiableAt ℝ H (γ t))
    (hγ : ∀ t ∈ I, HasDerivAt γ (γ' t) t)
    (hneg : ∀ t ∈ I,
      (planarGradVec H (γ t)).1 * (γ' t).1 + (planarGradVec H (γ t)).2 * (γ' t).2 < 0) :
    StrictAntiOn (H ∘ γ) I := by
  have hd : ∀ t ∈ I, HasDerivAt (H ∘ γ) (fderiv ℝ H (γ t) (γ' t)) t := fun t ht ↦
    (hH t ht).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
  refine strictAntiOn_of_deriv_neg hI (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [(hd t (interior_subset ht)).deriv, fderiv_apply_eq_dot_planarGradVec]
  exact hneg t (interior_subset ht)

end InseparableOrbitsAndHamiltonian

end Dynamics

/-! ### 4. Locally trivial fibrations, bifurcation sets, and component counts -/

namespace Topology

section FibrationsAndBifurcation

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]

/-- `H : X → B` is a locally trivial fibration at `c ∈ B` if there exists an open neighborhood
`U` of `c` over which `H ⁻¹' U → U` is a trivial fiber bundle with model fiber `H ⁻¹' {c}`. -/
@[expose] def IsFiberLocallyTrivialAt (H : X → B) (c : B) : Prop :=
  ∃ (U : Set B) (_ : IsOpen U) (_ : c ∈ U),
    IsTrivialFiberBundle (fun x : H ⁻¹' U ↦ (⟨H x.1, x.2⟩ : U)) (H ⁻¹' {c})

/-- The bifurcation set `B(H)` of `H : X → B`: values where `H` is not locally trivial. -/
@[expose] def fibrationBifurcationSet (H : X → B) : Set B := {c | ¬ IsFiberLocallyTrivialAt H c}

theorem isFiberLocallyTrivialAt_def (H : X → B) (c : B) :
    IsFiberLocallyTrivialAt H c ↔
      ∃ (U : Set B) (_ : IsOpen U) (_ : c ∈ U),
        IsTrivialFiberBundle (fun x : H ⁻¹' U ↦ (⟨H x.1, x.2⟩ : U)) (H ⁻¹' {c}) := Iff.rfl

@[simp, grind =] theorem mem_fibrationBifurcationSet_iff (H : X → B) (c : B) :
    c ∈ fibrationBifurcationSet H ↔ ¬ IsFiberLocallyTrivialAt H c := Iff.rfl

/-- A local trivialization `e : H ⁻¹' U ≃ₜ U × H ⁻¹' {c}` restricts to a fiber homeomorphism
`H ⁻¹' {c'} ≃ₜ H ⁻¹' {c}` for every `c' ∈ U`. -/
def fiberHomeomorphOfTrivialization {H : X → B} {U : Set B} {c c' : B}
    (e : (H ⁻¹' U : Set X) ≃ₜ U × (H ⁻¹' {c} : Set X))
    (hcomm : ∀ x : H ⁻¹' U, (e x).1 = ⟨H x.1, x.2⟩) (hc' : c' ∈ U) :
    (H ⁻¹' {c'} : Set X) ≃ₜ (H ⁻¹' {c} : Set X) where
  toFun x := (e ⟨x.1, Set.mem_preimage.mpr ((Set.mem_singleton_iff.mp x.2).symm ▸ hc')⟩).2
  invFun y := ⟨(e.symm (⟨c', hc'⟩, y)).1, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (by
    have hc'' : (⟨H (e.symm (⟨c', hc'⟩, y)).1, (e.symm (⟨c', hc'⟩, y)).2⟩ : U) = ⟨c', hc'⟩ := by
      rw [← hcomm (e.symm (⟨c', hc'⟩, y)), e.apply_symm_apply]
    exact congrArg Subtype.val hc''))⟩
  left_inv x := by
    apply Subtype.ext
    let xU : H ⁻¹' U := ⟨x.1, Set.mem_preimage.mpr ((Set.mem_singleton_iff.mp x.2).symm ▸ hc')⟩
    have h1 : (e xU).1 = ⟨c', hc'⟩ := (hcomm xU).trans (Subtype.ext (Set.mem_singleton_iff.mp x.2))
    have h2 : (⟨c', hc'⟩, (e xU).2) = e xU := Prod.ext h1.symm rfl
    change (e.symm (⟨c', hc'⟩, (e xU).2)).1 = x.1; rw [h2, e.symm_apply_apply]
  right_inv y := by change (e (e.symm (⟨c', hc'⟩, y))).2 = y; simp
  continuous_toFun :=
    continuous_snd.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
  continuous_invFun :=
    (continuous_subtype_val.comp
      (e.symm.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _

/-- If `H` is locally trivial at `c`, nearby fibers `H ⁻¹' {c'}` are homeomorphic to
`H ⁻¹' {c}`. -/
theorem IsFiberLocallyTrivialAt.eventually_nonempty_fiberHomeomorph {H : X → B} {c : B}
    (h : IsFiberLocallyTrivialAt H c) :
    ∀ᶠ c' in 𝓝 c, Nonempty ((H ⁻¹' {c'} : Set X) ≃ₜ (H ⁻¹' {c} : Set X)) :=
  let ⟨_, hU, hcU, e, hcomm⟩ := h
  Filter.eventually_of_mem (hU.mem_nhds hcU) fun _ hc' ↦
    ⟨fiberHomeomorphOfTrivialization e hcomm hc'⟩

/-- A connected component `k : ConnectedComponents α` is compact if `mk ⁻¹' {k}` is compact. -/
@[expose] def IsCompactComponent {α : Type*} [TopologicalSpace α]
    (k : ConnectedComponents α) : Prop :=
  IsCompact (ConnectedComponents.mk ⁻¹' {k})

@[simp] theorem isCompactComponent_mk_iff {α : Type*} [TopologicalSpace α] (x : α) :
    IsCompactComponent (ConnectedComponents.mk x) ↔ IsCompact (connectedComponent x) := by
  have heq : ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} = connectedComponent x :=
    Set.ext fun _ ↦ ConnectedComponents.coe_eq_coe'
  rw [IsCompactComponent, heq]

/-- A homeomorphism `φ : α ≃ₜ β` induces an equivalence
`ConnectedComponents α ≃ ConnectedComponents β`. -/
@[expose] def connectedComponentsEquiv {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (φ : α ≃ₜ β) : ConnectedComponents α ≃ ConnectedComponents β where
  toFun := Quotient.lift (fun x ↦ ConnectedComponents.mk (φ x)) fun x y hxy ↦
    ConnectedComponents.coe_eq_coe'.mpr
      ((isConnected_connectedComponent.image φ φ.continuous.continuousOn).subset_connectedComponent
        ⟨y, mem_connectedComponent, rfl⟩ ⟨x, hxy ▸ mem_connectedComponent, rfl⟩)
  invFun := Quotient.lift (fun y ↦ ConnectedComponents.mk (φ.symm y)) fun x y hxy ↦
    ConnectedComponents.coe_eq_coe'.mpr
      ((isConnected_connectedComponent.image φ.symm
        φ.symm.continuous.continuousOn).subset_connectedComponent
        ⟨y, mem_connectedComponent, rfl⟩ ⟨x, hxy ▸ mem_connectedComponent, rfl⟩)
  left_inv k := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
    change ConnectedComponents.mk (φ.symm (φ x)) = ConnectedComponents.mk x; simp
  right_inv k := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe k
    change ConnectedComponents.mk (φ (φ.symm y)) = ConnectedComponents.mk y; simp

@[simp] theorem connectedComponentsEquiv_mk {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (φ : α ≃ₜ β) (x : α) :
    connectedComponentsEquiv φ (ConnectedComponents.mk x) = ConnectedComponents.mk (φ x) := rfl

/-- A homeomorphism preserves compactness of connected components. -/
theorem isCompactComponent_connectedComponentsEquiv_iff {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (φ : α ≃ₜ β) (k : ConnectedComponents α) :
    IsCompactComponent (connectedComponentsEquiv φ k) ↔ IsCompactComponent k := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
  rw [connectedComponentsEquiv_mk, isCompactComponent_mk_iff, isCompactComponent_mk_iff]
  have himg : φ '' connectedComponent x = connectedComponent (φ x) :=
    Set.Subset.antisymm
      ((isConnected_connectedComponent.image φ φ.continuous.continuousOn).subset_connectedComponent
        ⟨x, mem_connectedComponent, rfl⟩)
      fun y hy ↦ ⟨φ.symm y, (isConnected_connectedComponent.image φ.symm
        φ.symm.continuous.continuousOn).subset_connectedComponent
        ⟨φ x, mem_connectedComponent, φ.symm_apply_apply x⟩ ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩
  rw [← himg]
  exact ⟨fun hc ↦ by simpa [Set.image_image] using hc.image φ.symm.continuous,
    fun hc ↦ hc.image φ.continuous⟩

/-- The number of connected components of `A ⊆ X` (returning `0` if infinite). -/
@[expose] noncomputable def componentCount (A : Set X) : ℕ := Nat.card (ConnectedComponents A)

/-- The number of non-compact connected components of `A ⊆ X`. -/
@[expose] noncomputable def unboundedComponentCount (A : Set X) : ℕ :=
  Nat.card {k : ConnectedComponents A // ¬ IsCompactComponent k}

/-- The number of compact connected components of `A ⊆ X`. -/
@[expose] noncomputable def compactComponentCount (A : Set X) : ℕ :=
  Nat.card {k : ConnectedComponents A // IsCompactComponent k}

theorem componentCount_def (A : Set X) : componentCount A = Nat.card (ConnectedComponents A) := rfl

theorem unboundedComponentCount_def (A : Set X) :
    unboundedComponentCount A = Nat.card {k : ConnectedComponents A // ¬ IsCompactComponent k} :=
  rfl

theorem compactComponentCount_def (A : Set X) :
    compactComponentCount A = Nat.card {k : ConnectedComponents A // IsCompactComponent k} := rfl

/-- Any compact subset `A` has `0` non-compact connected components. -/
theorem unboundedComponentCount_of_isCompact {A : Set X} (hA : IsCompact A) :
    unboundedComponentCount A = 0 := by
  rw [unboundedComponentCount]
  have _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have _ : IsEmpty {k : ConnectedComponents A // ¬ IsCompactComponent k} :=
    ⟨fun ⟨k, hk⟩ ↦ by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
      exact hk ((isCompactComponent_mk_iff x).mpr isClosed_connectedComponent.isCompact)⟩
  simp

/-- Homeomorphic subsets have the same total connected component count. -/
theorem componentCount_eq_of_homeomorph {Y : Type*} [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (φ : A ≃ₜ B) : componentCount A = componentCount B :=
  Nat.card_congr (connectedComponentsEquiv φ)

/-- Homeomorphic subsets have the same non-compact connected component count. -/
theorem unboundedComponentCount_eq_of_homeomorph {Y : Type*} [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (φ : A ≃ₜ B) :
    unboundedComponentCount A = unboundedComponentCount B :=
  Nat.card_congr ((connectedComponentsEquiv φ).subtypeEquiv fun k ↦
    (isCompactComponent_connectedComponentsEquiv_iff φ k).not.symm)

/-- Homeomorphic subsets have the same compact connected component count. -/
theorem compactComponentCount_eq_of_homeomorph {Y : Type*} [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (φ : A ≃ₜ B) :
    compactComponentCount A = compactComponentCount B :=
  Nat.card_congr ((connectedComponentsEquiv φ).subtypeEquiv fun k ↦
    (isCompactComponent_connectedComponentsEquiv_iff φ k).symm)

/-- At a locally trivial value `c`, `componentCount (H ⁻¹' {c'})` is locally constant. -/
theorem IsFiberLocallyTrivialAt.componentCount_eventuallyEq {H : X → B} {c : B}
    (h : IsFiberLocallyTrivialAt H c) :
    (fun c' ↦ componentCount (H ⁻¹' {c'})) =ᶠ[𝓝 c] fun _ ↦ componentCount (H ⁻¹' {c}) :=
  h.eventually_nonempty_fiberHomeomorph.mono fun _ ⟨φ⟩ ↦ componentCount_eq_of_homeomorph φ

/-- At a locally trivial value `c`, `unboundedComponentCount (H ⁻¹' {c'})` is locally constant. -/
theorem IsFiberLocallyTrivialAt.unboundedComponentCount_eventuallyEq {H : X → B} {c : B}
    (h : IsFiberLocallyTrivialAt H c) :
    (fun c' ↦ unboundedComponentCount (H ⁻¹' {c'})) =ᶠ[𝓝 c]
      fun _ ↦ unboundedComponentCount (H ⁻¹' {c}) :=
  h.eventually_nonempty_fiberHomeomorph.mono fun _ ⟨φ⟩ ↦
    unboundedComponentCount_eq_of_homeomorph φ

/-- At a locally trivial value `c`, `compactComponentCount (H ⁻¹' {c'})` is locally constant. -/
theorem IsFiberLocallyTrivialAt.compactComponentCount_eventuallyEq {H : X → B} {c : B}
    (h : IsFiberLocallyTrivialAt H c) :
    (fun c' ↦ compactComponentCount (H ⁻¹' {c'})) =ᶠ[𝓝 c]
      fun _ ↦ compactComponentCount (H ⁻¹' {c}) :=
  h.eventually_nonempty_fiberHomeomorph.mono fun _ ⟨φ⟩ ↦ compactComponentCount_eq_of_homeomorph φ

private lemma mem_fibrationBifurcationSet_of_forall_pos_exists_ne {H : X → ℝ} {c : ℝ}
    {inv : Set X → ℕ}
    (hinv : IsFiberLocallyTrivialAt H c →
      (fun t ↦ inv (H ⁻¹' {t})) =ᶠ[𝓝 c] fun _ ↦ inv (H ⁻¹' {c}))
    (h : ∀ ε > 0, ∃ c', |c' - c| < ε ∧ inv (H ⁻¹' {c'}) ≠ inv (H ⁻¹' {c})) :
    c ∈ fibrationBifurcationSet H := fun hlt ↦ by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hinv hlt)
  obtain ⟨c', hdist, hne⟩ := h ε hε
  exact hne (hball (by simpa [Real.dist_eq] using hdist))

/-- If `componentCount (H ⁻¹' {c'})` is not locally constant at `c`, then `c ∈ B(H)`. -/
theorem mem_fibrationBifurcationSet_of_not_eventuallyEq_componentCount {H : X → B} {c : B}
    (h : ¬ ((fun c' ↦ componentCount (H ⁻¹' {c'})) =ᶠ[𝓝 c]
      fun _ ↦ componentCount (H ⁻¹' {c}))) :
    c ∈ fibrationBifurcationSet H := fun hlt ↦ h hlt.componentCount_eventuallyEq

/-- If `unboundedComponentCount (H ⁻¹' {c'})` is not locally constant at `c`, `c ∈ B(H)`. -/
theorem mem_fibrationBifurcationSet_of_not_eventuallyEq_unboundedComponentCount {H : X → B}
    {c : B}
    (h : ¬ ((fun c' ↦ unboundedComponentCount (H ⁻¹' {c'})) =ᶠ[𝓝 c]
      fun _ ↦ unboundedComponentCount (H ⁻¹' {c}))) :
    c ∈ fibrationBifurcationSet H := fun hlt ↦ h hlt.unboundedComponentCount_eventuallyEq

/-- If arbitrarily close to `c` there is `c'` with different unbounded component count,
`c ∈ B(H)`. -/
theorem mem_fibrationBifurcationSet_of_forall_pos_exists_unboundedComponentCount_ne
    {H : X → ℝ} {c : ℝ}
    (h : ∀ ε > 0, ∃ c', |c' - c| < ε ∧
      unboundedComponentCount (H ⁻¹' {c'}) ≠ unboundedComponentCount (H ⁻¹' {c})) :
    c ∈ fibrationBifurcationSet H :=
  mem_fibrationBifurcationSet_of_forall_pos_exists_ne
    (fun hlt ↦ hlt.unboundedComponentCount_eventuallyEq) h

/-- If arbitrarily close to `c` there is `c'` with different total component count, `c ∈ B(H)`. -/
theorem mem_fibrationBifurcationSet_of_forall_pos_exists_componentCount_ne
    {H : X → ℝ} {c : ℝ}
    (h : ∀ ε > 0, ∃ c', |c' - c| < ε ∧
      componentCount (H ⁻¹' {c'}) ≠ componentCount (H ⁻¹' {c})) :
    c ∈ fibrationBifurcationSet H :=
  mem_fibrationBifurcationSet_of_forall_pos_exists_ne
    (fun hlt ↦ hlt.componentCount_eventuallyEq) h

/-- If arbitrarily close to `c` there is `c'` with different compact component count,
`c ∈ B(H)`. -/
theorem mem_fibrationBifurcationSet_of_forall_pos_exists_compactComponentCount_ne
    {H : X → ℝ} {c : ℝ}
    (h : ∀ ε > 0, ∃ c', |c' - c| < ε ∧
      compactComponentCount (H ⁻¹' {c'}) ≠ compactComponentCount (H ⁻¹' {c})) :
    c ∈ fibrationBifurcationSet H :=
  mem_fibrationBifurcationSet_of_forall_pos_exists_ne
    (fun hlt ↦ hlt.compactComponentCount_eventuallyEq) h

/-- If `H ⁻¹' {c}` is nonempty while arbitrarily close values have empty fibers, `c ∈ B(H)`. -/
theorem mem_fibrationBifurcationSet_of_nonempty_and_forall_pos_exists_empty
    {H : X → ℝ} {c : ℝ} (hne : (H ⁻¹' {c}).Nonempty)
    (hempty : ∀ ε > 0, ∃ c', |c' - c| < ε ∧ H ⁻¹' {c'} = ∅) :
    c ∈ fibrationBifurcationSet H := fun hlt ↦ by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hlt.eventually_nonempty_fiberHomeomorph
  obtain ⟨c', hdist, hc'⟩ := hempty ε hε; obtain ⟨φ⟩ := hball (by simpa [Real.dist_eq] using hdist)
  obtain ⟨x, hx⟩ := hne
  have hmem : (φ.symm ⟨x, hx⟩).1 ∈ (∅ : Set X) := hc' ▸ (φ.symm ⟨x, hx⟩).2
  exact hmem

/-- If `H ⁻¹' {c}` is a subsingleton while arbitrarily close fibers are nontrivial, `c ∈ B(H)`. -/
theorem mem_fibrationBifurcationSet_of_subsingleton_and_forall_pos_exists_nontrivial
    {H : X → ℝ} {c : ℝ} (hsub : (H ⁻¹' {c}).Subsingleton)
    (hnt : ∀ ε > 0, ∃ c', |c' - c| < ε ∧ (H ⁻¹' {c'}).Nontrivial) :
    c ∈ fibrationBifurcationSet H := fun hlt ↦ by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hlt.eventually_nonempty_fiberHomeomorph
  obtain ⟨c', hdist, ⟨x, hx, y, hy, hxy⟩⟩ := hnt ε hε
  obtain ⟨φ⟩ := hball (by simpa [Real.dist_eq] using hdist)
  exact hxy (congrArg Subtype.val (φ.injective (Subtype.ext (hsub (φ ⟨x, hx⟩).2 (φ ⟨y, hy⟩).2))))

/-- Positive witness: `Prod.fst : ℝ × ℝ → ℝ` is locally trivial everywhere
(`fibrationBifurcationSet Prod.fst = ∅`). -/
theorem fibrationBifurcationSet_fst : fibrationBifurcationSet (Prod.fst : ℝ × ℝ → ℝ) = ∅ := by
  ext c; simp only [mem_fibrationBifurcationSet_iff, Set.mem_empty_iff_false, iff_false, not_not]
  let e : ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.univ : Set (ℝ × ℝ)) ≃ₜ
      Set.univ × ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {c} : Set (ℝ × ℝ)) :=
    { toFun := fun x ↦ (⟨x.1.1, trivial⟩, ⟨(c, x.1.2), rfl⟩)
      invFun := fun y ↦ ⟨(y.1.1, y.2.1.2), trivial⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, hx⟩⟩ ↦ by cases hx; rfl
      continuous_toFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _ }
  exact ⟨Set.univ, isOpen_univ, trivial, e, fun _ ↦ Subtype.ext rfl⟩

/-- Nontrivial witness: `0` lies in the bifurcation set of `(x, y) ↦ x² + y²`. -/
theorem zero_mem_fibrationBifurcationSet_normSq :
    (0 : ℝ) ∈ fibrationBifurcationSet (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) :=
  mem_fibrationBifurcationSet_of_nonempty_and_forall_pos_exists_empty ⟨(0, 0), by simp⟩
    fun ε hε ↦ ⟨-(ε / 2), by rw [sub_zero, abs_neg, abs_of_pos (half_pos hε)]; linarith, by
      ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]⟩

end FibrationsAndBifurcation

end Topology
