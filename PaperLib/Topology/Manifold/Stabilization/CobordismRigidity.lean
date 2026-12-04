/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.Manifold.HCobordism.Basic
public import PaperLib.Topology.Manifold.HCobordism.ProductHomeomorph
public import PaperLib.Topology.ManifoldStabilization.MoiseMunkresUniqueness
public import PaperLib.Topology.Manifold.Stabilization.ThreeManifolds

import PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.Basic
import PaperLib.Topology.Manifold.HighDimPoincare
import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Closed Orientable 3-Manifold Topological $h$-Cobordism Rigidity (Turaev--Perelman)

This module provides standard Lean axioms low-dimensional base cases (`n ≤ 1`), standard Lean
axioms topological $h$-cobordism invariance under homeomorphisms, standard Lean axioms
`[Nontrivial]` hypothesis-sharpness counterexamples, and the canonical missing-pillar `megatheorem`
for Turaev--Perelman closed orientable `3`-manifold topological $h$-cobordism rigidity
(`ClosedOrientableHCobordismRigidity 3`), together with `@[megatheorem_corollary]` consequences
combining Turaev--Perelman rigidity with Moise--Munkres smooth structure uniqueness and
carved-region `× ℝ` cancellation.

## Main results

* **Unmarked base cases (under standard Lean axioms) & hypothesis-sharpness counterexamples**:
  - `PaperLib.Topology.Manifold.closedOrientableHCobordismRigidity_le_one`: unified proof (under
    standard Lean axioms) of `ClosedOrientableHCobordismRigidity.{u} n` for `n ≤ 1`.
  - `PaperLib.Topology.Manifold.areTopologicallyHCobordant_of_homeomorph_closed` and
    `PaperLib.Topology.Manifold.areTopologicallyHCobordant_refl_closed`: every homeomorphism
    between compact connected Hausdorff boundaryless topological `n`-manifolds induces a
    topological $h$-cobordism.
  - `[Nontrivial]` sharpness counterexample (under standard Lean axioms) showing that `S¹ × S²`
    and `S³` are neither topologically $h$-cobordant nor homeomorphic:
  `PaperLib.Topology.Manifold.not_areTopologicallyHCobordant_circle_prod_sphere_two_sphere_three`
  - `PaperLib.Topology.Manifold.isEmpty_homeomorph_euclideanSpace_three_sphere_three_sharpness`:
    `[Nontrivial]` standard Lean axioms compactness sharpness counterexample (`ℝ³` vs `S³`).
* **Canonical published `megatheorem` pillar**:
  - `PaperLib.Topology.Manifold.turaev_perelman_hcobordism_rigidity`:
    `ClosedOrientableHCobordismRigidity.{u} 3`.
* **`@[megatheorem_corollary]` consequences**:
  - `PaperLib.Topology.Manifold.nonempty_homeomorph_of_areTopologicallyHCobordant_three`
  - `PaperLib.Topology.Manifold.nonempty_diffeomorph_of_areTopologicallyHCobordant_three`
  - Smooth `× ℝ` cancellation:
  `PaperLib.Topology.Manifold.nonempty_diffeomorph_of_homeomorph_prod_real_closed_orientable_three`

## References

* T. A. Chapman, *Topological invariance of Whitehead torsion*, Amer. J. Math. 96 (1974),
  488--497. DOI: `10.2307/2373556`.
* V. G. Turaev, *Towards the topological classification of geometric 3-manifolds*, in
  *Topology and Geometry---Rohlin Seminar*, Lecture Notes in Math. 1346, Springer, Berlin, 1988,
  291--323, Theorem 1.4. DOI: `10.1007/BFb0082783`.
* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Geom. Topol. 12 (2008), 2587--2855.
  DOI: `10.2140/gt.2008.12.2587`.
* E. E. Moise, *Affine structures in 3-manifolds. V. The triangulation theorem and
  Hauptvermutung*, Ann. of Math. (2) 56 (1952), 96--114. DOI: `10.2307/1969769`.
* J. Munkres, *Obstructions to the smoothing of piecewise-differentiable homeomorphisms*,
  Ann. of Math. (2) 72 (1960), 521--554. DOI: `10.2307/1970228`.
-/

public section

open Manifold Metric Module Set TauCeti Topology
open scoped ContDiff ContinuousMap Manifold

universe u

namespace PaperLib.Topology.Manifold

/-! ### 1. Base Cases (under standard Lean axioms) & Hypothesis-Sharpness Counterexamples -/

section StandardLeanAxiomsBaseAndSharpness

/-- **Unified standard Lean axioms closed orientable $h$-cobordism rigidity (`n ≤ 1`).** -/
theorem closedOrientableHCobordismRigidity_le_one {n : ℕ} (hn : n ≤ 1) :
    ClosedOrientableHCobordismRigidity.{u} n := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact closedOrientableHCobordismRigidity_zero
  · exact closedOrientableHCobordismRigidity_one

/-- **Homeomorphic closed topological manifolds are topologically $h$-cobordant.**
Any homeomorphism `e : M ≃ₜ N` between compact connected Hausdorff boundaryless topological
`n`-manifolds induces `AreTopologicallyHCobordant n M N` via `e × id_ℝ : M × ℝ ≃ₜ N × ℝ`. -/
theorem areTopologicallyHCobordant_of_homeomorph_closed {n : ℕ} {M N : Type u}
    [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (e : M ≃ₜ N) :
    AreTopologicallyHCobordant n M N :=
  areTopologicallyHCobordant_of_prod_real_homeomorph (e.prodCongr (Homeomorph.refl ℝ))

/-- Every compact connected Hausdorff boundaryless topological `n`-manifold is topologically
$h$-cobordant to itself. -/
theorem areTopologicallyHCobordant_refl_closed {n : ℕ} (M : Type u)
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    AreTopologicallyHCobordant n M M :=
  areTopologicallyHCobordant_of_homeomorph_closed (Homeomorph.refl M)

private lemma nontrivial_sphere_euclidean_aux (m : ℕ) :
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  let v : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  refine ⟨⟨v, by simp [v]⟩, ⟨-v, by simp [v]⟩, fun h ↦ ?_⟩
  have h0 := congrFun (congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
    (x.1 : Fin (m + 1) → ℝ)) h) 0
  simp [v] at h0
  linarith

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) (dropping $h$-cobordance).**
The nontrivial compact connected manifolds `Circle × S²` and `S³` are neither topologically
$h$-cobordant in dimension `3` nor homeomorphic. -/
theorem not_areTopologicallyHCobordant_circle_prod_sphere_two_sphere_three :
    Nontrivial (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      ¬ AreTopologicallyHCobordant 3
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      IsEmpty ((Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have : Nontrivial Circle :=
    ⟨1, -1, fun h ↦ by have hval := congrArg (Subtype.val : Circle → ℂ) h; norm_num at hval⟩
  have := nontrivial_sphere_euclidean_aux 2
  refine ⟨inferInstance, nontrivial_sphere_euclidean_aux 3, fun hcob ↦ ?_,
    isEmpty_homeomorph_circle_prod_sphere_sphere 3 (by decide)⟩
  obtain ⟨e⟩ := hcob.nonempty_homotopyEquiv
  exact (isEmpty_homotopyEquiv_circle_prod_sphere_sphere 3 (by decide)).false e

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) (dropping compactness).**
The nontrivial connected orientable smooth `3`-manifolds `ℝ³` (noncompact) and `S³` (compact) are
not homeomorphic. -/
theorem isEmpty_homeomorph_euclideanSpace_three_sphere_three_sharpness :
    Nontrivial (EuclideanSpace ℝ (Fin 3)) ∧
      Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      IsEmpty (EuclideanSpace ℝ (Fin 3) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨inferInstance, nontrivial_sphere_euclidean_aux 3,
    isEmpty_homeomorph_euclideanSpace_sphere 3 (by decide)⟩

end StandardLeanAxiomsBaseAndSharpness

/-! ### 2. Canonical Turaev--Perelman $h$-Cobordism Rigidity Megatheorem & Corollaries -/

section TuraevPerelmanMegatheorem

/-- **Turaev--Perelman closed orientable `3`-manifold topological $h$-cobordism rigidity.**
Any two closed, connected, orientable, Hausdorff, second-countable smooth `3`-manifolds without
boundary that are topologically $h$-cobordant are homeomorphic.

References:
* T. A. Chapman, *Topological invariance of Whitehead torsion*, Amer. J. Math. 96 (1974),
  488--497 (`doi:10.2307/2373556`).
* V. G. Turaev, *Towards the topological classification of geometric 3-manifolds*, in
  *Topology and Geometry---Rohlin Seminar*, Lecture Notes in Math. 1346, Springer, 1988,
  291--323, Theorem 1.4 (`doi:10.1007/BFb0082783`).
* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Geom. Topol. 12 (2008), 2587--2855
  (`doi:10.2140/gt.2008.12.2587`).

Justification: Proving closed orientable `3`-manifold topological $h$-cobordism rigidity requires
>5,000 LOC of absent machinery: Chapman's topological invariance of Whitehead torsion on compact
Euclidean neighborhood retracts, Milnor duality and Novikov--Wall topological signature additivity
for compact topological `4`-manifolds, Turaev's Reidemeister--Franz torsion classification of
geometric `3`-manifolds, and Perelman's geometrization theorem. -/
megatheorem turaev_perelman_hcobordism_rigidity :
    ClosedOrientableHCobordismRigidity.{u} 3

/-- Any two topologically $h$-cobordant closed connected orientable Hausdorff smooth `3`-manifolds
are homeomorphic. -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_of_areTopologicallyHCobordant_three
    {M N : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Orientable (𝓡 3) M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [Orientable (𝓡 3) N]
    (hcob : AreTopologicallyHCobordant 3 M N) :
    Nonempty (M ≃ₜ N) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  exact (closedOrientableHCobordismRigidity_iff.{u} 3).mp
    turaev_perelman_hcobordism_rigidity.{u} M N hcob

/-- **Smooth diffeomorphism rigidity of topologically $h$-cobordant closed orientable
`3`-manifolds.** Combining Turaev--Perelman $h$-cobordism rigidity with Moise--Munkres smooth
structure uniqueness, any two topologically $h$-cobordant closed connected orientable Hausdorff
smooth `3`-manifolds are smoothly diffeomorphic. -/
@[megatheorem_corollary]
theorem nonempty_diffeomorph_of_areTopologicallyHCobordant_three
    {M N : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Orientable (𝓡 3) M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [Orientable (𝓡 3) N]
    (hcob : AreTopologicallyHCobordant 3 M N) :
    Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨e⟩ := nonempty_homeomorph_of_areTopologicallyHCobordant_three hcob
  exact PaperLib.Topology.ManifoldStabilization.nonempty_diffeomorph_three_of_homeomorph e

/-- Pulling back a smooth orientation along a smooth diffeomorphism preserves `Orientable`. -/
private theorem orientable_of_diffeomorph_aux {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N]
    (Φ : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) [hN : Orientable (𝓡 n) N] :
    Orientable (𝓡 n) M := by
  obtain ⟨⟨o⟩⟩ := hN
  exact ⟨⟨o.pullback (Φ.contMDiff.of_le (by simp))
    (fun _ ↦ Φ.isInvertible_mfderiv (by simp)) (Fintype.card_fin _)⟩⟩

/-- **Smooth `× ℝ` product cancellation for closed orientable `3`-manifolds.**
If `M` is a Hausdorff smooth `3`-manifold, `N` is a compact connected Hausdorff orientable smooth
`3`-manifold, and `(M × ℝ)` is homeomorphic to `(N × ℝ)`, then `M` is smoothly diffeomorphic to `N`
and `M × ℝ` is smoothly diffeomorphic to `N × ℝ`. -/
@[megatheorem_corollary]
theorem nonempty_diffeomorph_of_homeomorph_prod_real_closed_orientable_three
    {M N : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [Orientable (𝓡 3) N]
    (ψ : (M × ℝ) ≃ₜ (N × ℝ)) :
    Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) ∧
      Nonempty ((M × ℝ) ≃ₘ^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), (𝓡 3).prod 𝓘(ℝ, ℝ)⟯ (N × ℝ)) := by
  have : ConnectedSpace (N × ℝ) := inferInstance
  have : ConnectedSpace (M × ℝ) := ψ.symm.surjective.connectedSpace ψ.symm.continuous
  have : ConnectedSpace M := (Prod.fst_surjective (α := M) (β := ℝ)).connectedSpace continuous_fst
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : Small.{0} N :=
    PaperLib.Topology.ManifoldStabilization.small_zero_of_secondCountable_chartedSpace_euclidean
      (n := 3) N
  have : Small.{0} M :=
    small_of_injective (β := N × ℝ) (f := fun x : M ↦ ψ (x, 0)) fun x y hxy ↦
      congrArg Prod.fst (ψ.injective hxy)
  let M₀ : Type := Shrink.{0} M
  let N₀ : Type := Shrink.{0} N
  let eM_eq : M₀ ≃ M := (equivShrink M).symm
  let eN_eq : N₀ ≃ N := (equivShrink N).symm
  let _ : TopologicalSpace M₀ := TopologicalSpace.induced eM_eq inferInstance
  let _ : TopologicalSpace N₀ := TopologicalSpace.induced eN_eq inferInstance
  let eM : M₀ ≃ₜ M := eM_eq.toHomeomorphOfIsInducing (IsInducing.induced eM_eq)
  let eN : N₀ ≃ₜ N := eN_eq.toHomeomorphOfIsInducing (IsInducing.induced eN_eq)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀ := eM.pullbackChartedSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₀ := eN.pullbackChartedSpace
  have : IsManifold (𝓡 3) ∞ M₀ := eM.pullback_isManifold (𝓡 3) ∞
  have : IsManifold (𝓡 3) ∞ N₀ := eN.pullback_isManifold (𝓡 3) ∞
  have : IsManifold (𝓡 3) 1 M₀ := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 N₀ := IsManifold.of_le (n := ∞) (by simp)
  have : T2Space M₀ := eM.isEmbedding.t2Space
  have : T2Space N₀ := eN.isEmbedding.t2Space
  have : ConnectedSpace M₀ := eM.symm.surjective.connectedSpace eM.symm.continuous
  have : ConnectedSpace N₀ := eN.symm.surjective.connectedSpace eN.symm.continuous
  have : CompactSpace N₀ := eN.symm.compactSpace
  let ΦM : M₀ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := eM.pullbackDiffeomorph (𝓡 3) ∞
  let ΦN : N₀ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N := eN.pullbackDiffeomorph (𝓡 3) ∞
  have : Orientable (𝓡 3) N₀ := orientable_of_diffeomorph_aux ΦN
  let ψ₀ : (M₀ × ℝ) ≃ₜ (N₀ × ℝ) :=
    ((eM.prodCongr (Homeomorph.refl ℝ)).trans ψ).trans (eN.symm.prodCongr (Homeomorph.refl ℝ))
  have ⟨_, _⟩ : CompactSpace M₀ ∧ Orientable (𝓡 3) M₀ :=
    open PaperLib.AlgebraicTopology.Singular in
    ManifoldTopHomology.compactSpace_and_orientable_of_prod_real_homeomorph
      (M := M₀) (N := N₀) (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin 3))
      finrank_euclideanSpace_fin finrank_euclideanSpace_fin ψ₀
  have : CompactSpace M := eM.compactSpace
  have : Orientable (𝓡 3) M := orientable_of_diffeomorph_aux ΦM.symm
  have hcob : AreTopologicallyHCobordant 3 M N :=
    areTopologicallyHCobordant_of_prod_real_homeomorph ψ
  obtain ⟨φ⟩ := nonempty_diffeomorph_of_areTopologicallyHCobordant_three hcob
  exact ⟨⟨φ⟩, ⟨diffeomorphProdRealOfDiffeomorph φ⟩⟩

end TuraevPerelmanMegatheorem

end PaperLib.Topology.Manifold
