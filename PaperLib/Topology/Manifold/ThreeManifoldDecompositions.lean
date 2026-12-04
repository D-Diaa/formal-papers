/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.GeometricManifolds.PoincareHomologySphere
public import TauCeti.LowDimTopology.Geometrization
public import TauCeti.LowDimTopology.JSJDecomposition
public import TauCeti.LowDimTopology.PrimeDecomposition

import PaperLib.Topology.Manifold.GeometrizationDecomposition
import PaperLib.Topology.Manifold.PerelmanGeometrization
import PaperLib.Topology.ManifoldStabilization.MoiseMunkresUniqueness
import TauCeti.AlgebraicTopology.Disk
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.ConnectedSum.Oriented
import all TauCeti.Geometry.Manifold.ConnectedSum.Prime
import TauCeti.Geometry.Manifold.Instances.Torus
import TauCeti.Geometry.Manifold.LocallyFlat.Bicollar
import TauCeti.Geometry.Manifold.Orientation.Sphere
import all TauCeti.LowDimTopology.PrimeDecomposition

/-!
# Prime and Torus Decompositions of Three-Manifolds (Kneser and JSJ)

Derived `@[megatheorem_corollary]` theorems for the topological prime–JSJ decomposition of closed,
connected, orientable smooth `3`-manifolds—unifying Kneser's prime connected-sum decomposition
(`TauCeti.KneserPrimeDecompositionTheorem`) and the Jaco–Shalen–Johannson (JSJ) torus decomposition
(`TauCeti.JSJTheorem`) as corollaries of the unified prime–JSJ–Thurston-8-geometries megatheorem
`PaperLib.Topology.Manifold.perelman_prime_jsj_geometrization`—together with:

1. Unmarked (under standard Lean axioms) base-case witnesses, homeomorphism transport, connected-sum
   structure theorems, and sharpness counterexamples:
   - empty (`k = 0`) prime decomposition of `S³`, 1-factor prime decomposition of any nonempty
     prime smooth 3-manifold `M`, and the connected-sum unit laws `S³ ≃ S³ # S³` and
     `M ≃ P # S³ → M ≃ P` (`nonempty_diffeomorph_of_isConnectedSumOf_sphere`);
   - sharpness of primality (`S³` and nontrivial connected sums such as
     `TauCeti.PoincareHomologySphere # TauCeti.PoincareHomologySphere` are not prime) and of
     compactness / connectedness (`ℝ³`, `Bool × S³`);
   - empty (`n = 0`) JSJ decompositions for connected Seifert-fibered or atoroidal 3-manifolds
     (`S³`, smooth `ℝ³`-modelled `T³`, `S² × S¹`), homeomorphism invariance of
     `TauCeti.IsTorusDecomposition`, `TauCeti.IsJSJDecomposition`, and
     `PaperLib.Topology.Manifold.HasCanonicalJSJDecomposition`, peripheral-torus contrast examples
     (`T² × {0} ↪ T² × ℝ` vs compact `S³`, `T³`), and JSJ sharpness (`T³`, `ℝ³`);
   - Brouwer Invariance-of-Domain splitting of irreducible connected sums
     (`isSphereBoundsBall_connectedSum_homeomorph_sphere_or`): if an irreducible smooth `3`-manifold
     splits as `M ≃ N₁ # N₂`, then `N₁ ≃ₜ S³` or `N₂ ≃ₜ S³`.
2. Derived `@[megatheorem_corollary]` canonical prime–JSJ decomposition:
   `PaperLib.Topology.Manifold.canonical_three_manifold_decomposition` (deduced from
   `PaperLib.Topology.Manifold.perelman_prime_jsj_geometrization`).
3. Further tagged `@[megatheorem_corollary]` consequences:
   `PaperLib.Topology.Manifold.kneser_prime_decomposition`,
   `PaperLib.Topology.Manifold.jsj_torus_decomposition` (derived via
   `isSphereBoundsBall_connectedSum_homeomorph_sphere_or`, Moise–Munkres smooth-structure
   uniqueness on `S³`, and `nonempty_diffeomorph_of_isConnectedSumOf_sphere`), existence of prime
   connected-sum decompositions and positive factor count for non-`S³` manifolds, plus JSJ
   existence, ambient-isotopy uniqueness, torus-count and homeomorphism invariance, vanishing on
   Seifert-fibered / atoroidal / simply connected manifolds, and combined JSJ–Perelman consequences
   (`TauCeti.IsGeometricTorusDecomposition`).

## Main results

- **Definition**:
  `PaperLib.Topology.Manifold.HasCanonicalJSJDecomposition`.
- **Kneser prime-decomposition witnesses & sharpness (under standard Lean axioms)**:
  `PaperLib.Topology.Manifold.isIteratedConnectedSum_zero_sphere_three`,
  `PaperLib.Topology.Manifold.isIteratedConnectedSum_zero_of_diffeomorph_sphere_three`,
  `PaperLib.Topology.Manifold.exists_prime_decomposition_sphere_three`,
  `PaperLib.Topology.Manifold.isIteratedConnectedSum_one_of_isPrimeManifold`,
  `PaperLib.Topology.Manifold.isConnectedSumOf_sphere_three_self`,
  `PaperLib.Topology.Manifold.not_isPrimeManifold_sphere_three`,
  `PaperLib.Topology.Manifold.not_isPrimeManifold_of_isConnectedSumOf_nonSphere`,
  `PaperLib.Topology.Manifold.not_isPrimeManifold_connectedSum_poincareHomologySphere`,
  `PaperLib.Topology.Manifold.not_compactSpace_euclideanSpace_three_decomp`,
  `PaperLib.Topology.Manifold.not_isIteratedConnectedSum_zero_euclideanSpace_three`,
  `PaperLib.Topology.Manifold.not_isIteratedConnectedSum_zero_bool_prod_sphere_three`.
- **JSJ & connected-sum witnesses, transport & sharpness (under standard Lean axioms)**:
  `PaperLib.Topology.Manifold.isJSJDecomposition_empty_of_isSeifertFibered`,
  `PaperLib.Topology.Manifold.isJSJDecomposition_empty_of_isAtoroidal`,
  `PaperLib.Topology.Manifold.isJSJDecomposition_empty_sphere_three`,
  `PaperLib.Topology.Manifold.exists_smooth_structure_torus_three_isJSJDecomposition_empty`,
  (in `PaperLib.Topology.Manifold`:
  `exists_smooth_structure_sphereTwo_prod_circle_isJSJDecomposition_empty`),
  `PaperLib.Topology.Manifold.not_isAtoroidal_torus_three_jsj`,
  `PaperLib.Topology.Manifold.isAtoroidal_euclideanSpace_three_noncompact`,
  `PaperLib.Topology.Manifold.IsTorusDecomposition.homeomorph_comp`,
  `PaperLib.Topology.Manifold.IsJSJDecomposition.homeomorph_comp`,
  `PaperLib.Topology.Manifold.hasCanonicalJSJDecomposition_iff`,
  `PaperLib.Topology.Manifold.HasCanonicalJSJDecomposition.of_homeomorph`,
  `PaperLib.Topology.Manifold.hasCanonicalJSJDecomposition_of_isSeifertFibered_or_isAtoroidal`,
  `PaperLib.Topology.Manifold.exists_canonicalThreeManifoldDecomposition_sphere_three`,
  `PaperLib.Topology.Manifold.exists_canonicalThreeManifoldDecomposition_of_prime`,
  `PaperLib.Topology.Manifold.nonempty_diffeomorph_of_isConnectedSumOf_sphere`,
  `PaperLib.Topology.Manifold.isSphereBoundsBall_connectedSum_homeomorph_sphere_or`.
- **`@[megatheorem_corollary]` consequences**:
  `PaperLib.Topology.Manifold.canonical_three_manifold_decomposition`,
  `PaperLib.Topology.Manifold.kneser_prime_decomposition`,
  `PaperLib.Topology.Manifold.jsj_torus_decomposition`,
  `PaperLib.Topology.Manifold.kneser_exists_isIteratedConnectedSum`,
  `kneser_exists_positive_prime_decomposition_of_not_diffeomorph_sphere_three`
  (in `PaperLib.Topology.Manifold`),
  `PaperLib.Topology.Manifold.jsj_exists_isJSJDecomposition`,
  `PaperLib.Topology.Manifold.jsj_exists_ambientIsotopy_image_eq`,
  `PaperLib.Topology.Manifold.jsj_card_eq`,
  `PaperLib.Topology.Manifold.jsj_card_eq_of_homeomorph`,
  `PaperLib.Topology.Manifold.jsj_eq_zero_of_isSeifertFibered_or_isAtoroidal`,
  `PaperLib.Topology.Manifold.jsj_eq_zero_of_simplyConnected`,
  `PaperLib.Topology.Manifold.jsj_and_geometrization_exists`,
  `PaperLib.Topology.Manifold.jsj_atoroidal_seifert_or_hyperbolic_and_empty`.

## Implementation notes

- `HasCanonicalJSJDecomposition` corresponds to
  `\label{def:man-canonical-three-manifold-decomposition}`.
- `PaperLib.Topology.Manifold.canonical_three_manifold_decomposition` corresponds to
  `\label{thm:man-canonical-prime-jsj}`.
- Canonical JSJ transport, base cases, sphere unit law, and the Invariance-of-Domain irreducible
  connected-sum theorem (under standard Lean axioms) correspond to
  `\label{prop:man-irreducible-connected-sum}`.
- `PaperLib.Topology.Manifold.kneser_prime_decomposition` and
  `PaperLib.Topology.Manifold.jsj_torus_decomposition` correspond to
  `\label{thm:man-kneser-jsj}`.
- Base-case witnesses, homeomorphism transport, and sharpness counterexamples (under standard
  Lean axioms) correspond to `\label{prop:man-decompositions-witnesses}`.
- All remaining `@[megatheorem_corollary]` consequences correspond to
  `\label{cor:man-decompositions-consequences}`.

## References

- H. Kneser, *Geschlossene Flächen in dreidimensionalen Mannigfaltigkeiten*, Jahresber.
  Deutsch. Math.-Verein. 38 (1929), 248–260. zbMATH: 2570474.
- J. Milnor, *A unique decomposition theorem for 3-manifolds*, Amer. J. Math. 84 (1962), 1–7,
  Theorems 1–2. DOI: `10.2307/2372800`.
- W. H. Jaco and P. B. Shalen, *Seifert fibered spaces in 3-manifolds*, Mem. Amer. Math. Soc. 21
  (1979), no. 220. DOI: `10.1090/memo/0220`.
- K. Johannson, *Homotopy Equivalences of 3-Manifolds with Boundaries*, Lecture Notes in Math.
  761, Springer-Verlag, Berlin, 1979. DOI: `10.1007/BFb0085406`.
- J. Hempel, *3-Manifolds*, AMS Chelsea Publishing, Providence, RI, 2004, Chapter 3.
  DOI: `10.1090/chel/349`.
- J. Morgan and G. Tian, *The Geometrization Conjecture*, Clay Mathematics Monographs 5, Amer.
  Math. Soc., Providence, RI, 2014, Chapter 1, Sections 1.1–1.2, Theorems 1.1 and 1.4.
  ISBN: `978-0-8218-5201-9`.
- D. Rolfsen, *Knots and Links*, Publish or Perish, Berkeley, CA, 1976 (reprinted AMS Chelsea
  Publishing, 2003, DOI: `10.1090/chel/346`).
- G. Perelman, *The entropy formula for the Ricci flow and its geometric applications*,
  arXiv:math/0211159 (2002); *Ricci flow with surgery on three-manifolds*, arXiv:math/0303109
  (2003); *Finite extinction time for the solutions to the Ricci flow on certain
  three-manifolds*, arXiv:math/0307245 (2003).
- B. Kleiner and J. Lott, *Notes on Perelman's papers*, Geom. Topol. 12 (2008), 2587–2855.
  DOI: `10.2140/gt.2008.12.2587`.

## Tags

3-manifold, Kneser prime decomposition, JSJ decomposition, incompressible torus, Seifert fibered,
atoroidal, geometrization
-/

public section

open Function Metric Set Topology TopologicalSpace TauCeti EuclideanGeometry
open scoped ContDiff Manifold

universe u

namespace PaperLib.Topology.Manifold

/-! ### 1. Base-Case (under standard Lean axioms) Witnesses & Hypothesis-Sharpness Counterexamples
-/

section PrimeDecompositionWitnesses

/-- Base-case (under standard Lean axioms) witness for Kneser–Milnor: the round 3-sphere `S³ ⊆ ℝ⁴`
admits the empty
(`k = 0`) prime connected-sum decomposition for every empty family `P : Fin 0 → Type`. -/
theorem isIteratedConnectedSum_zero_sphere_three (P : Fin 0 → Type)
    [∀ i, TopologicalSpace (P i)] [∀ i, T1Space (P i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i)] :
    (∀ i, IsPrimeManifold 3 (P i)) ∧
      IsIteratedConnectedSum 3 P (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun i ↦ i.elim0,
    (isIteratedConnectedSum_zero_iff P).mpr
      ⟨Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞⟩⟩

/-- Under standard Lean axioms, universe-polymorphic empty decomposition witness: any smooth
3-manifold `M : Type u`
diffeomorphic to `S³` admits the empty (`k = 0`) prime connected-sum decomposition `Fin 0 → Type u`.
-/
theorem isIteratedConnectedSum_zero_of_diffeomorph_sphere_three
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (P : Fin 0 → Type u) [∀ i, TopologicalSpace (P i)] [∀ i, T1Space (P i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i)] :
    (∀ i, IsPrimeManifold 3 (P i)) ∧ IsIteratedConnectedSum 3 P M :=
  ⟨fun i ↦ i.elim0, (isIteratedConnectedSum_zero_iff P).mpr ⟨φ⟩⟩

/-- Under standard Lean axioms, concrete existential witness for Kneser's theorem on `S³`: `S³`
satisfies the
existential conclusion of `KneserPrimeDecompositionTheorem` with `k = 0` factors. -/
theorem exists_prime_decomposition_sphere_three :
    ∃ (k : ℕ) (P : Fin k → Type) (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
      (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i))
      (_ : ∀ i, IsManifold (𝓡 3) ∞ (P i)),
      (∀ i, IsPrimeManifold 3 (P i)) ∧
        IsIteratedConnectedSum 3 P (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨0, fun _ ↦ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    isIteratedConnectedSum_zero_sphere_three _⟩

/-- Base-case (under standard Lean axioms) witness for Kneser–Milnor: any nonempty `T₁` prime smooth
3-manifold
`M : Type` (in particular any closed connected prime smooth 3-manifold) admits the 1-factor prime
decomposition `fun _ : Fin 1 ↦ M`. -/
theorem isIteratedConnectedSum_one_of_isPrimeManifold
    {M : Type} [TopologicalSpace M] [T1Space M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : IsPrimeManifold 3 M) :
    (∀ i : Fin 1, IsPrimeManifold 3 ((fun _ : Fin 1 ↦ M) i)) ∧
      IsIteratedConnectedSum 3 (fun _ : Fin 1 ↦ M) M :=
  ⟨fun _ ↦ hM, isIteratedConnectedSum_one (fun _ : Fin 1 ↦ M) (Diffeomorph.refl (𝓡 3) M ∞)⟩

/-- Under standard Lean axioms, connected-sum unit-law witness: `S³` is a smooth connected sum of
`S³` with `S³`. -/
theorem isConnectedSumOf_sphere_three_self :
    IsConnectedSumOf (𝓡 3) ⊤
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact isConnectedSumOf_sphere

/-- **Empty-sum convention sharpness**: the round 3-sphere `S³ ⊆ ℝ⁴` is not prime, explaining why
`S³` is represented by the empty (`k = 0`) connected sum rather than a 1-factor prime sum. -/
theorem not_isPrimeManifold_sphere_three :
    ¬ IsPrimeManifold 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  not_isPrimeManifold_sphere 3

/-- **Primality sharpness**: a smooth 3-manifold `M` presented as a connected sum of two closed
smooth 3-manifolds `N₁` and `N₂`, neither diffeomorphic to `S³`, is not prime. -/
theorem not_isPrimeManifold_of_isConnectedSumOf_nonSphere
    {M N₁ N₂ : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace N₁] [T2Space N₁] [CompactSpace N₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁] [IsManifold (𝓡 3) ∞ N₁]
    [TopologicalSpace N₂] [T2Space N₂] [CompactSpace N₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂] [IsManifold (𝓡 3) ∞ N₂]
    (hM : IsConnectedSumOf (𝓡 3) ⊤ M N₁ N₂)
    (h₁ : IsEmpty (N₁ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h₂ : IsEmpty (N₂ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsPrimeManifold 3 M :=
  hM.not_isPrimeManifold h₁ h₂

/-- **Concrete composite sharpness witness**: any smooth 3-manifold `M` realizing the connected sum
`PoincareHomologySphere # PoincareHomologySphere` is not prime. -/
theorem not_isPrimeManifold_connectedSum_poincareHomologySphere
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hM : IsConnectedSumOf (𝓡 3) ⊤ M PoincareHomologySphere PoincareHomologySphere) :
    ¬ IsPrimeManifold 3 M :=
  not_isPrimeManifold_of_isConnectedSumOf_nonSphere hM
    isEmpty_diffeomorph_poincareHomologySphere_sphere_three
    isEmpty_diffeomorph_poincareHomologySphere_sphere_three

/-- **Compactness sharpness (`ℝ³`)**: Euclidean 3-space `ℝ³` is not compact, witnessing necessity
of compactness in the Kneser–Milnor and JSJ decomposition theorems. -/
theorem not_compactSpace_euclideanSpace_three_decomp :
    ¬ CompactSpace (EuclideanSpace ℝ (Fin 3)) :=
  not_compactSpace_iff.mpr inferInstance

/-- **Compactness sharpness (`ℝ³`, empty connected sum)**: although `ℝ³` is connected, simply
connected, and orientable, it is non-compact and does not admit the empty (`k = 0`) connected-sum
decomposition. -/
theorem not_isIteratedConnectedSum_zero_euclideanSpace_three (P : Fin 0 → Type)
    [∀ i, TopologicalSpace (P i)] [∀ i, T1Space (P i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i)] :
    ¬ IsIteratedConnectedSum 3 P (EuclideanSpace ℝ (Fin 3)) := by
  rw [isIteratedConnectedSum_zero_iff]
  rintro ⟨d⟩
  exact isEmpty_diffeomorph_euclideanSpace_three_sphere_three.false d

/-- **Connectedness sharpness (`Bool × S³`, empty connected sum)**: for every `ℝ³`-atlas on
`Bool × S³`, it does not admit the empty (`k = 0`) connected-sum decomposition. -/
theorem not_isIteratedConnectedSum_zero_bool_prod_sphere_three
    (c : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (Bool × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (P : Fin 0 → Type) [∀ i, TopologicalSpace (P i)] [∀ i, T1Space (P i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i)] :
    ¬ IsIteratedConnectedSum 3 P (Bool × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [isIteratedConnectedSum_zero_iff]
  rintro ⟨d⟩
  exact (isEmpty_diffeomorph_bool_prod_sphere_three c).false d

end PrimeDecompositionWitnesses

section JSJWitnesses

/-- Base-case (under standard Lean axioms) witness for JSJ: every connected Seifert-fibered
topological space (in
particular every connected Seifert-fibered smooth 3-manifold) admits the empty JSJ decomposition
(`Fin 0`). -/
theorem isJSJDecomposition_empty_of_isSeifertFibered
    {M : Type u} [TopologicalSpace M] [ConnectedSpace M] (h : IsSeifertFibered M) :
    IsJSJDecomposition (Fin.elim0 : Fin 0 → C(Circle × Circle, M)) :=
  isJSJDecomposition_of_isEmpty (Or.inl h) Fin.elim0

/-- Base-case (under standard Lean axioms) witness for JSJ: every connected atoroidal topological
space admits the
empty JSJ decomposition (`Fin 0`). -/
theorem isJSJDecomposition_empty_of_isAtoroidal
    {M : Type u} [TopologicalSpace M] [ConnectedSpace M] (h : IsAtoroidal M) :
    IsJSJDecomposition (Fin.elim0 : Fin 0 → C(Circle × Circle, M)) :=
  isJSJDecomposition_of_isEmpty (Or.inr h) Fin.elim0

/-- Base-case (under standard Lean axioms) witness for JSJ: the round 3-sphere `S³ ⊆ ℝ⁴` is
  atoroidal
and admits the
empty (`Fin 0`) JSJ decomposition. -/
theorem isJSJDecomposition_empty_sphere_three :
    IsAtoroidal (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      IsJSJDecomposition
        (Fin.elim0 : Fin 0 → C(Circle × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_three
  have hAtor : IsAtoroidal (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isAtoroidal_of_simplyConnectedSpace
  exact ⟨hAtor, isJSJDecomposition_empty_of_isAtoroidal hAtor⟩

/-- Under standard Lean axioms, concrete witness for JSJ: the 3-torus `(S¹ × S¹) × S¹` carries an
explicit smooth
`ℝ³`-modelled 3-manifold structure admitting the empty (`Fin 0`) JSJ decomposition. -/
theorem exists_smooth_structure_torus_three_isJSJDecomposition_empty :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((Circle × Circle) × Circle))
      (_ : IsManifold (𝓡 3) ∞ ((Circle × Circle) × Circle)),
      IsJSJDecomposition
        (Fin.elim0 : Fin 0 → C(Circle × Circle, (Circle × Circle) × Circle)) := by
  obtain ⟨c2, m2⟩ :=
    exists_smooth_structure_prod_euclidean (n := 1) (m := 1) (M := Circle) (N := Circle)
  obtain ⟨c3, m3⟩ :=
    exists_smooth_structure_prod_euclidean (n := 2) (m := 1) (M := Circle × Circle) (N := Circle)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) := torusChartedSpace
  exact ⟨c3, m3,
    isJSJDecomposition_empty_of_isSeifertFibered (isSeifertFibered_prod_circle (Circle × Circle))⟩

/-- Under standard Lean axioms, concrete witness for JSJ: `S² × S¹` carries an explicit smooth
`ℝ³`-modelled
3-manifold structure admitting the empty (`Fin 0`) JSJ decomposition. -/
theorem exists_smooth_structure_sphereTwo_prod_circle_isJSJDecomposition_empty :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))
      (_ : IsManifold (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)),
      IsJSJDecomposition
        (Fin.elim0 :
          Fin 0 → C(Circle × Circle, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) := by
  obtain ⟨c3, m3⟩ := exists_smooth_structure_prod_euclidean (n := 2) (m := 1)
    (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (N := Circle)
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  exact ⟨c3, m3,
    isJSJDecomposition_empty_of_isSeifertFibered
      (isSeifertFibered_prod_circle (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))⟩

-- Peripheral-torus witness under standard Lean axioms: the slice `T² × {0} ↪ T² × ℝ` is a
-- peripheral torus.
example :
    IsPeripheralTorus (ContinuousMap.prodMk (ContinuousMap.id (Circle × Circle))
      (ContinuousMap.const (Circle × Circle) (0 : ℝ))) :=
  isPeripheralTorus_prodMk_zero

-- Compact non-peripherality witness under standard Lean axioms: in the compact 3-manifolds `S³`
-- and `T³`, no continuous map from `T²` is a peripheral torus.
example :
    (∀ S : C(Circle × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ¬ IsPeripheralTorus S) ∧
    (∀ S : C(Circle × Circle, (Circle × Circle) × Circle),
      ¬ IsPeripheralTorus S) :=
  ⟨not_isPeripheralTorus_of_compactSpace, not_isPeripheralTorus_of_compactSpace⟩

/-- **JSJ dichotomy sharpness (`T³`)**: the closed 3-torus `(S¹ × S¹) × S¹` is Seifert-fibered yet
not atoroidal, witnessing that the two JSJ piece classes (`IsSeifertFibered` and `IsAtoroidal`)
are genuinely distinct. -/
theorem not_isAtoroidal_torus_three_jsj :
    IsSeifertFibered ((Circle × Circle) × Circle) ∧
      ¬ IsAtoroidal ((Circle × Circle) × Circle) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) := torusChartedSpace
  exact ⟨isSeifertFibered_prod_circle (Circle × Circle), not_isAtoroidal_torus_three⟩

/-- **Non-compact JSJ sharpness (`ℝ³`)**: Euclidean 3-space `ℝ³` is atoroidal (as it is simply
connected), yet fails the compactness hypothesis of `JSJTheorem`. -/
theorem isAtoroidal_euclideanSpace_three_noncompact :
    IsAtoroidal (EuclideanSpace ℝ (Fin 3)) ∧ ¬ CompactSpace (EuclideanSpace ℝ (Fin 3)) :=
  ⟨isAtoroidal_of_simplyConnectedSpace, not_compactSpace_euclideanSpace_three_decomp⟩

/-- Under standard Lean axioms, topological invariance of torus decompositions: a homeomorphism `e
: M ≃ₜ M'` carries
any torus decomposition `T` of `M` to a torus decomposition `e ∘ T` of `M'`. -/
theorem IsTorusDecomposition.homeomorph_comp
    {M M' ι : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {T : ι → C(Circle × Circle, M)} (hT : IsTorusDecomposition T) (e : M ≃ₜ M') :
    IsTorusDecomposition (fun i ↦ (e : C(M, M')).comp (T i)) where
  finite := hT.finite
  isLocallyFlat i := (hT.isLocallyFlat i).homeomorph_comp e
  isIncompressible i :=
    (isIncompressible_of_leftInverse (r := (e.symm : C(M', M))) (by ext; simp)).comp
      (hT.isIncompressible i)
  pairwise_disjoint i j hij := by
    change Disjoint (range (e ∘ T i)) (range (e ∘ T j))
    rw [range_comp, range_comp]
    exact Set.disjoint_image_of_injective e.injective (hT.pairwise_disjoint hij)
  isSeifertFibered_or_isAtoroidal y hy U hU := by
    have hUnion : (⋃ i, range ((e : C(M, M')).comp (T i))) = e '' (⋃ i, range (T i)) := by
      ext z
      simp only [mem_iUnion, mem_range, mem_image, ContinuousMap.comp_apply]
      constructor
      · rintro ⟨i, p, rfl⟩
        exact ⟨T i p, ⟨i, p, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨i, p, rfl⟩, rfl⟩
        exact ⟨i, p, rfl⟩
    have hx : e.symm y ∉ ⋃ i, range (T i) := by
      intro hmem
      exact hy (hUnion ▸ ⟨e.symm y, hmem, e.apply_symm_apply y⟩)
    let V : Opens M := ⟨e.symm '' (U : Set M'), e.symm.isOpenMap _ U.isOpen⟩
    have hCompl : e.symm '' (⋃ i, range ((e : C(M, M')).comp (T i)))ᶜ =
        (⋃ i, range (T i))ᶜ := by
      rw [hUnion, image_compl_eq e.symm.bijective, ← image_comp]
      simp
    have hV : (V : Set M) = connectedComponentIn (⋃ i, range (T i))ᶜ (e.symm y) := by
      change e.symm '' (U : Set M') = _
      rw [hU, e.symm.image_connectedComponentIn hy, hCompl]
    have heUV : (U : Type _) ≃ₜ (V : Type _) := e.symm.image (U : Set M')
    exact (hT.isSeifertFibered_or_isAtoroidal (e.symm y) hx V hV).imp
      heUV.isSeifertFibered_iff.mpr heUV.isAtoroidal_iff.mpr

/-- Under standard Lean axioms, topological invariance of JSJ decompositions: a homeomorphism `e :
M ≃ₜ M'` carries
any minimal JSJ decomposition `T` of `M` to a minimal JSJ decomposition `e ∘ T` of `M'`. -/
theorem IsJSJDecomposition.homeomorph_comp
    {M M' ι : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {T : ι → C(Circle × Circle, M)} (hT : IsJSJDecomposition T) (e : M ≃ₜ M') :
    IsJSJDecomposition (fun i ↦ (e : C(M, M')).comp (T i)) where
  isTorusDecomposition := IsTorusDecomposition.homeomorph_comp hT.isTorusDecomposition e
  eq_univ_of_isTorusDecomposition s hs := by
    have hs' := IsTorusDecomposition.homeomorph_comp hs e.symm
    have heq : (fun i : s ↦ (e.symm : C(M', M)).comp ((e : C(M, M')).comp (T i))) =
        (fun i : s ↦ T i) := by
      ext i p
      simp
    rw [heq] at hs'
    exact hT.eq_univ_of_isTorusDecomposition s hs'

end JSJWitnesses

/-! ### 2. Canonical JSJ Decomposition, Sphere Unit Law & Irreducible Connected-Sum Splitting -/

section CanonicalDecompositions

/-- A topological space `P` **admits a canonical JSJ decomposition** if it admits a finite minimal
JSJ torus decomposition `T : Fin n → C(Circle × Circle, P)` and any two finite minimal JSJ torus
decompositions of `P` have ambient-isotopic torus unions. -/
def HasCanonicalJSJDecomposition (P : Type u) [TopologicalSpace P] : Prop :=
  (∃ (n : ℕ) (T : Fin n → C(Circle × Circle, P)), IsJSJDecomposition T) ∧
    ∀ (n n' : ℕ) (T : Fin n → C(Circle × Circle, P)) (T' : Fin n' → C(Circle × Circle, P)),
      IsJSJDecomposition T → IsJSJDecomposition T' →
        ∃ Φ : AmbientIsotopy P, Φ.final '' ⋃ i, range (T i) = ⋃ j, range (T' j)

/-- Defining characterization of `HasCanonicalJSJDecomposition`. -/
theorem hasCanonicalJSJDecomposition_iff (P : Type u) [TopologicalSpace P] :
    HasCanonicalJSJDecomposition P ↔
      (∃ (n : ℕ) (T : Fin n → C(Circle × Circle, P)), IsJSJDecomposition T) ∧
        ∀ (n n' : ℕ) (T : Fin n → C(Circle × Circle, P)) (T' : Fin n' → C(Circle × Circle, P)),
          IsJSJDecomposition T → IsJSJDecomposition T' →
            ∃ Φ : AmbientIsotopy P, Φ.final '' ⋃ i, range (T i) = ⋃ j, range (T' j) :=
  Iff.rfl

private def ambientIsotopyConj {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    (Φ : AmbientIsotopy P) (e : P ≃ₜ Q) : AmbientIsotopy Q where
  toFun p := e (Φ.toContinuousMap (p.1, e.symm p.2))
  continuous_toFun := by fun_prop
  isHomeomorph_total' := by
    let h1 : (unitInterval × Q) ≃ₜ (unitInterval × P) := (Homeomorph.refl _).prodCongr e.symm
    let h2 : (unitInterval × P) ≃ₜ (unitInterval × Q) := (Homeomorph.refl _).prodCongr e
    have heq : (fun p : unitInterval × Q ↦ (p.1, e (Φ.toContinuousMap (p.1, e.symm p.2)))) =
        h2 ∘ Φ.totalMap ∘ h1 := by
      ext ⟨t, y⟩ <;> simp [h1, h2, AmbientIsotopy.totalMap_apply]
    rw [heq]
    exact h2.isHomeomorph.comp (Φ.isHomeomorph_total.comp h1.isHomeomorph)
  map_zero_left' y := by simp

/-- Under standard Lean axioms, admitting a canonical JSJ decomposition is invariant under
homeomorphism (via transport of JSJ decompositions and conjugation of ambient isotopies). -/
theorem HasCanonicalJSJDecomposition.of_homeomorph {P Q : Type u}
    [TopologicalSpace P] [TopologicalSpace Q] (h : HasCanonicalJSJDecomposition P) (e : P ≃ₜ Q) :
    HasCanonicalJSJDecomposition Q := by
  refine ⟨?_, ?_⟩
  · obtain ⟨n, T, hT⟩ := h.1
    exact ⟨n, fun i ↦ (e : C(P, Q)).comp (T i), IsJSJDecomposition.homeomorph_comp hT e⟩
  · intro n n' T T' hT hT'
    obtain ⟨Φ, hΦ⟩ := h.2 n n'
      (fun i ↦ (e.symm : C(Q, P)).comp (T i)) (fun j ↦ (e.symm : C(Q, P)).comp (T' j))
      (IsJSJDecomposition.homeomorph_comp hT e.symm)
      (IsJSJDecomposition.homeomorph_comp hT' e.symm)
    refine ⟨ambientIsotopyConj Φ e, ?_⟩
    have hUnion (k : ℕ) (S : Fin k → C(Circle × Circle, Q)) :
        (⋃ i, range ((e.symm : C(Q, P)).comp (S i))) = e.symm '' (⋃ i, range (S i)) := by
      ext x
      simp only [mem_iUnion, mem_range, mem_image, ContinuousMap.comp_apply]
      exact ⟨fun ⟨i, p, hp⟩ ↦ ⟨S i p, ⟨i, p, rfl⟩, hp⟩, fun ⟨_, ⟨i, p, rfl⟩, hy⟩ ↦ ⟨i, p, hy⟩⟩
    have hfin (z : Q) : (ambientIsotopyConj Φ e).final z = e (Φ.final (e.symm z)) := by
      rw [AmbientIsotopy.final_apply, AmbientIsotopy.final_apply]; rfl
    rw [hUnion n T, hUnion n' T'] at hΦ
    ext y
    simp only [mem_image, hfin]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hmem : Φ.final (e.symm z) ∈ e.symm '' ⋃ j, range (T' j) :=
        hΦ ▸ ⟨e.symm z, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨w, hw, hew⟩ := hmem
      rwa [← hew, e.apply_symm_apply]
    · intro hy
      have hmem : e.symm y ∈ Φ.final '' (e.symm '' ⋃ i, range (T i)) :=
        hΦ.symm ▸ ⟨y, hy, rfl⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, hx⟩ := hmem
      exact ⟨z, hz, by rw [hx, e.apply_symm_apply]⟩

/-- Under standard Lean axioms, every connected Seifert-fibered or atoroidal topological space
admits a canonical JSJ decomposition (with the unique empty torus family). -/
theorem hasCanonicalJSJDecomposition_of_isSeifertFibered_or_isAtoroidal {P : Type u}
    [TopologicalSpace P] [ConnectedSpace P] (h : IsSeifertFibered P ∨ IsAtoroidal P) :
    HasCanonicalJSJDecomposition P := by
  refine ⟨⟨0, Fin.elim0, isJSJDecomposition_of_isEmpty h Fin.elim0⟩, ?_⟩
  intro n n' T T' hT hT'
  have hempty : ∀ {k : ℕ} {S : Fin k → C(Circle × Circle, P)}, IsJSJDecomposition S →
      (⋃ i, range (S i)) = ∅ := by
    intro k S hS
    have huniv : (∅ : Set (Fin k)) = univ :=
      hS.eq_univ_of_isTorusDecomposition ∅ (isTorusDecomposition_of_isEmpty h _)
    have _ : IsEmpty (Fin k) := ⟨fun i ↦ by simpa [← huniv] using (mem_univ i)⟩
    exact iUnion_of_empty _
  refine ⟨AmbientIsotopy.refl P, ?_⟩
  rw [hempty hT, hempty hT', image_empty]

/-- Base-case (under standard Lean axioms) witness for the canonical prime–JSJ decomposition on
`S³`: `S³` satisfies the conclusion of `canonical_three_manifold_decomposition` with `k = 0`. -/
theorem exists_canonicalThreeManifoldDecomposition_sphere_three :
    ∃ (k : ℕ) (P : Fin k → Type) (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
      (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, ConnectedSpace (P i))
      (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i))
      (_ : ∀ i, IsManifold (𝓡 3) ∞ (P i)) (_ : ∀ i, Orientable (𝓡 3) (P i)),
      (∀ i, IsPrimeManifold 3 (P i)) ∧
        IsIteratedConnectedSum 3 P (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
        (∀ i, HasCanonicalJSJDecomposition (P i)) :=
  ⟨0, fun _ ↦ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ by
      have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
      exact orientable_sphere,
    fun i ↦ i.elim0, (isIteratedConnectedSum_zero_iff _).mpr ⟨Diffeomorph.refl (𝓡 3) _ ∞⟩,
    fun i ↦ i.elim0⟩

/-- Base-case (under standard Lean axioms) 1-factor witness for the canonical prime–JSJ
decomposition: any closed, connected, orientable, prime smooth `3`-manifold `M` that is
Seifert-fibered or atoroidal satisfies the conclusion with `k = 1` factor. -/
theorem exists_canonicalThreeManifoldDecomposition_of_prime
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Orientable (𝓡 3) M]
    (hPrime : IsPrimeManifold 3 M) (hGeom : IsSeifertFibered M ∨ IsAtoroidal M) :
    ∃ (k : ℕ) (P : Fin k → Type) (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
      (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, ConnectedSpace (P i))
      (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i))
      (_ : ∀ i, IsManifold (𝓡 3) ∞ (P i)) (_ : ∀ i, Orientable (𝓡 3) (P i)),
      (∀ i, IsPrimeManifold 3 (P i)) ∧
        IsIteratedConnectedSum 3 P M ∧ (∀ i, HasCanonicalJSJDecomposition (P i)) :=
  ⟨1, fun _ ↦ M, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ hPrime, isIteratedConnectedSum_one (fun _ : Fin 1 ↦ M) (Diffeomorph.refl (𝓡 3) M ∞),
    fun _ ↦ hasCanonicalJSJDecomposition_of_isSeifertFibered_or_isAtoroidal hGeom⟩

/-- Under standard Lean axioms, **sphere connected-sum unit law**: if `M` is a smooth `3`-manifold
presented as a connected sum `M ≃ P # S³` where `P` is a Hausdorff, connected, orientable smooth
`3`-manifold, then `M` is smoothly diffeomorphic to `P`. -/
theorem nonempty_diffeomorph_of_isConnectedSumOf_sphere
    {M P : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace P] [T2Space P] [ConnectedSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] [Orientable (𝓡 3) P]
    (h : IsConnectedSumOf (𝓡 3) ⊤ M P (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ P) :=
  GeometrizationDecomposition.nonempty_diffeomorph_of_isConnectedSumOf_sphere h

private theorem connectedSpace_left_of_connectedSum
    {N₁ N₂ : Type u} [TopologicalSpace N₁] [T1Space N₁] [TopologicalSpace N₂] [T1Space N₂]
    {e₁ : EuclideanSpace ℝ (Fin 3) → N₁} {e₂ : EuclideanSpace ℝ (Fin 3) → N₂}
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    [ConnectedSpace (ConnectedSum e₁ e₂)] : ConnectedSpace N₁ := by
  have hclopen_empty : ∀ s : Set N₁, IsClopen s → e₁ 0 ∉ s → s = ∅ := by
    intro s hs h0
    have hpre_empty : e₁ ⁻¹' s = ∅ :=
      (isClopen_iff.mp ⟨hs.1.preimage h₁.continuous, hs.2.preimage h₁.continuous⟩).resolve_right
        fun hu ↦ h0 (show (0 : EuclideanSpace ℝ (Fin 3)) ∈ e₁ ⁻¹' s from hu ▸ mem_univ _)
    have hdisj : Disjoint s (range e₁) := Set.disjoint_iff.mpr fun _ ⟨hxs, v, hv⟩ ↦
      (Set.ext_iff.mp hpre_empty v).mp (by change e₁ v ∈ s; rwa [hv])
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    let T : Set (ConnectedSum e₁ e₂) := ConnectedSum.inl e₁ e₂ '' (Subtype.val ⁻¹' s)
    have hT_open : IsOpen T :=
      (ConnectedSum.isOpenEmbedding_inl h₁ h₂).isOpenMap _
        (hs.isOpen.preimage continuous_subtype_val)
    have hT_compl : Tᶜ =
        (ConnectedSum.inl e₁ e₂ '' (Subtype.val ⁻¹' sᶜ)) ∪ range (ConnectedSum.inr e₁ e₂) := by
      ext p; constructor
      · intro hp
        rcases ConnectedSum.range_inl_union_range_inr e₁ e₂ ▸ mem_univ p with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact Or.inl ⟨x, fun hxs ↦ hp ⟨x, hxs, rfl⟩, rfl⟩
        · exact Or.inr ⟨y, rfl⟩
      · rintro (⟨x, hxs, rfl⟩ | ⟨y, rfl⟩) ⟨x', hx's, hEq⟩
        · exact hxs ((ConnectedSum.isOpenEmbedding_inl h₁ h₂).injective hEq ▸ hx's)
        · obtain ⟨v, _, hvx, _⟩ := (ConnectedSum.inl_eq_inr_iff h₁.injective h₂.injective).mp hEq
          exact Set.disjoint_left.mp hdisj hx's ⟨v, hvx⟩
    have hT_closed : IsClosed T := by
      rw [← isOpen_compl_iff, hT_compl]
      exact ((ConnectedSum.isOpenEmbedding_inl h₁ h₂).isOpenMap _
        (hs.isClosed.isOpen_compl.preimage continuous_subtype_val)).union
        (ConnectedSum.isOpenEmbedding_inr h₁ h₂).isOpen_range
    have hT_ne : T.Nonempty :=
      ⟨ConnectedSum.inl e₁ e₂ ⟨x₀, ConnectedSum.mem_puncture.2 fun hx0 ↦ h0 (hx0 ▸ hx₀)⟩,
        ⟨⟨x₀, _⟩, hx₀, rfl⟩⟩
    have hT_univ : T = univ := (isClopen_iff.mp ⟨hT_closed, hT_open⟩).resolve_left hT_ne.ne_empty
    have hv1 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := by
      intro h
      have h0' := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v : Fin 3 → ℝ)) h) 0
      simp at h0'
    let y₀ : ConnectedSum.puncture e₂ :=
      ⟨e₂ (EuclideanSpace.single 0 1), ConnectedSum.mem_puncture.2 (h₂.injective.ne hv1)⟩
    obtain ⟨x, hxs, hEq⟩ := hT_univ ▸ mem_univ (ConnectedSum.inr e₁ e₂ y₀)
    obtain ⟨v, _, hvx, _⟩ := (ConnectedSum.inl_eq_inr_iff h₁.injective h₂.injective).mp hEq
    exact Set.disjoint_left.mp hdisj hxs ⟨v, hvx⟩
  exact connectedSpace_iff_clopen.mpr ⟨⟨e₁ 0⟩, fun s hs ↦ by
    by_cases h0 : e₁ 0 ∈ s
    · exact Or.inr (compl_empty_iff.mp (hclopen_empty sᶜ hs.compl fun h ↦ h h0))
    · exact Or.inl (hclopen_empty s hs h0)⟩

private theorem isPreconnected_compl_closedBall
    {N : Type u} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
    {e : EuclideanSpace ℝ (Fin 3) → N} (he : IsOpenEmbedding e) :
    IsPreconnected (e '' closedBall 0 1)ᶜ := by
  have hpunc : IsPreconnected (ConnectedSum.puncture e : Set N) :=
    ConnectedSum.isPreconnected_puncture (by rw [← Module.finrank_eq_rank]; simp) he
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun v ↦ max (1 : ℝ) (1 / ‖v‖ + 1 / 2) • v
  have hg_cont : ContinuousOn g {0}ᶜ :=
    (ContinuousOn.sup continuousOn_const
      ((continuousOn_const.div continuous_norm.continuousOn fun _ hv ↦
        norm_ne_zero_iff.mpr hv).add continuousOn_const)).smul continuousOn_id
  have hg_norm {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) : 1 < ‖g v‖ := by
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_smul, Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    have h1 : 1 / ‖v‖ + 1 / 2 ≤ max (1 : ℝ) (1 / ‖v‖ + 1 / 2) := le_max_right _ _
    have h2 : (1 / ‖v‖ + 1 / 2) * ‖v‖ = 1 + ‖v‖ / 2 := by field_simp
    nlinarith
  have hg_eq_self {v : EuclideanSpace ℝ (Fin 3)} (hv : 2 ≤ ‖v‖) : g v = v := by
    have h1 : 1 / ‖v‖ + 1 / 2 ≤ 1 := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hv]
    simp only [g, max_eq_left h1, one_smul]
  classical
  let r : ConnectedSum.puncture e → N := fun x ↦
    if h : (x : N) ∈ range e then e (g (he.toIsEmbedding.toHomeomorph.symm ⟨x, h⟩)) else x
  have hsymm_ne0 {x : ConnectedSum.puncture e} (h : (x : N) ∈ range e) :
      he.toIsEmbedding.toHomeomorph.symm ⟨x, h⟩ ≠ 0 := fun h0 ↦ by
    have hv := congrArg Subtype.val (he.toIsEmbedding.toHomeomorph.apply_symm_apply ⟨x, h⟩)
    rw [h0] at hv; exact ConnectedSum.mem_puncture.1 x.2 hv.symm
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hmem : (x : N) ∈ range e
    · let φ : ↥(Subtype.val ⁻¹' range e : Set (ConnectedSum.puncture e)) →
          EuclideanSpace ℝ (Fin 3) :=
        fun y ↦ he.toIsEmbedding.toHomeomorph.symm ⟨y.1.1, y.2⟩
      have hφ_cont : Continuous φ :=
        he.toIsEmbedding.toHomeomorph.symm.continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
      have hco : ContinuousOn r (Subtype.val ⁻¹' range e) := fun y hy ↦ by
        have hcomp_y : ContinuousAt (fun z ↦ e (g (φ z))) ⟨y, hy⟩ :=
          ContinuousAt.comp (g := fun v ↦ e (g v))
            (he.continuous.continuousAt.comp
              (hg_cont.continuousAt (isOpen_compl_singleton.mem_nhds (hsymm_ne0 hy))))
            hφ_cont.continuousAt
        exact (continuousWithinAt_iff_continuousAt_domRestrict _ _).mpr
          (hcomp_y.congr (Filter.Eventually.of_forall fun z ↦ by
            dsimp only [Set.domRestrict, r]
            have hz : (z.1 : N) ∈ range e := z.2
            rw [dite_eq_left hz]))
      exact hco.continuousAt ((he.isOpen_range.preimage continuous_subtype_val).mem_nhds hmem)
    · have hU : IsOpen (Subtype.val ⁻¹' (e '' closedBall 0 2)ᶜ : Set (ConnectedSum.puncture e)) :=
        (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).image
          he.continuous).isClosed.isOpen_compl).preimage continuous_subtype_val
      refine continuous_subtype_val.continuousAt.congr
        (Filter.eventually_of_mem (hU.mem_nhds fun ⟨v, _, hv⟩ ↦ hmem ⟨v, hv⟩) fun y hy ↦ ?_)
      by_cases hr : (y : N) ∈ range e
      · dsimp only [r]; rw [dite_eq_left hr]
        set v := he.toIsEmbedding.toHomeomorph.symm ⟨y, hr⟩
        have hvx : e v = y :=
          congrArg Subtype.val (he.toIsEmbedding.toHomeomorph.apply_symm_apply ⟨y, hr⟩)
        have hv2 : 2 ≤ ‖v‖ := by
          by_contra hlt; push Not at hlt
          exact hy ⟨v, mem_closedBall_zero_iff.mpr hlt.le, hvx⟩
        rw [hg_eq_self hv2, hvx]
      · dsimp only [r]; rw [dite_eq_right hr]
  have hr_range : range r = (e '' closedBall 0 1)ᶜ := Set.ext fun y ↦ ⟨by
    rintro ⟨x, rfl⟩
    by_cases hx : (x : N) ∈ range e
    · dsimp only [r]; rw [dite_eq_left hx]; rintro ⟨w, hw, heq⟩
      have hwv := he.injective heq
      linarith [hg_norm (hsymm_ne0 hx), hwv ▸ mem_closedBall_zero_iff.mp hw]
    · dsimp only [r]; rw [dite_eq_right hx]; rintro ⟨w, _, hw⟩; exact hx ⟨w, hw⟩,
    fun hy ↦ by
      by_cases hmem : y ∈ range e
      · obtain ⟨w, rfl⟩ := hmem
        have hw1 : 1 < ‖w‖ := by
          by_contra hle; push Not at hle
          exact hy ⟨w, mem_closedBall_zero_iff.mpr hle, rfl⟩
        have hmk {v : EuclideanSpace ℝ (Fin 3)} (hv0 : v ≠ 0) (hgv : g v = w) :
            e w ∈ range r := by
          refine ⟨⟨e v, ConnectedSum.mem_puncture.2 (he.injective.ne hv0)⟩, ?_⟩
          dsimp only [r]; rw [dite_eq_left ⟨v, rfl⟩,
            he.injective (congrArg Subtype.val
              (he.toIsEmbedding.toHomeomorph.apply_symm_apply ⟨e v, ⟨v, rfl⟩⟩)), hgv]
        by_cases hw2 : 2 ≤ ‖w‖
        · exact hmk (norm_pos_iff.mp (by linarith)) (hg_eq_self hw2)
        · push Not at hw2
          let t : ℝ := 2 * (‖w‖ - 1)
          have ht_pos : 0 < t := by dsimp [t]; linarith
          have hv_norm : ‖(t / ‖w‖) • w‖ = t := by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht_pos.le (by linarith)),
              div_mul_cancel₀ _ (by linarith)]
          refine hmk (norm_pos_iff.mp (hv_norm ▸ ht_pos)) ?_
          have hge1 : 1 ≤ 1 / t + 1 / 2 := by
            linarith [one_div_le_one_div_of_le ht_pos (by dsimp [t]; linarith : t ≤ 2)]
          simp only [g, hv_norm, max_eq_right hge1, smul_smul]
          have hcoeff : (1 / t + 1 / 2) * (t / ‖w‖) = 1 := by
            have htn : t ≠ 0 := ht_pos.ne'
            have hwn : ‖w‖ ≠ 0 := by linarith
            field_simp; dsimp [t]; ring
          rw [hcoeff, one_smul]
      · exact ⟨⟨y, ConnectedSum.mem_puncture.2 fun h ↦ hmem ⟨0, h.symm⟩⟩, by
          dsimp only [r]; exact dite_eq_right hmem⟩⟩
  have _ : PreconnectedSpace (ConnectedSum.puncture e) := Subtype.preconnectedSpace hpunc
  exact hr_range ▸ isPreconnected_range hr_cont

private noncomputable def gluingSphereMap
    {N₁ N₂ : Type u} [TopologicalSpace N₁] [T1Space N₁] [TopologicalSpace N₂] [T1Space N₂]
    {e₁ : EuclideanSpace ℝ (Fin 3) → N₁} {e₂ : EuclideanSpace ℝ (Fin 3) → N₂}
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    C((TopCat.sphere 2 : TopCat.{u}), ConnectedSum e₁ e₂) :=
  ⟨fun x ↦ ConnectedSum.inl e₁ e₂ ⟨e₁ x.down.1, ConnectedSum.mem_puncture.2
    (h₁.injective.ne (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.down.2]; norm_num)))⟩,
    (ConnectedSum.isOpenEmbedding_inl h₁ h₂).continuous.comp
      (Continuous.subtype_mk (h₁.continuous.comp
        (continuous_subtype_val.comp continuous_uliftDown)) _)⟩

private theorem gluing_sphere_bicollar
    {N₁ N₂ : Type u} [TopologicalSpace N₁] [T2Space N₁] [TopologicalSpace N₂] [T2Space N₂]
    {e₁ : EuclideanSpace ℝ (Fin 3) → N₁} {e₂ : EuclideanSpace ℝ (Fin 3) → N₂}
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    IsClosedEmbedding (gluingSphereMap h₁ h₂) ∧
      ∃ b : (TopCat.sphere 2 : TopCat.{u}) × ℝ → ConnectedSum e₁ e₂,
        IsBicollar (gluingSphereMap h₁ h₂) b := by
  have _ : T2Space (ConnectedSum e₁ e₂) := ConnectedSum.t2Space h₁ h₂
  have hf_closed : IsClosedEmbedding (gluingSphereMap h₁ h₂) :=
    (gluingSphereMap h₁ h₂).continuous.isClosedEmbedding fun x y hxy ↦
      ULift.ext (Subtype.ext (h₁.injective (congrArg Subtype.val
        ((ConnectedSum.isOpenEmbedding_inl h₁ h₂).injective hxy))))
  let b_vec : (TopCat.sphere 2 : TopCat.{u}) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ Real.exp p.2 • p.1.down.1
  have hb_vec_ne0 (p : (TopCat.sphere 2 : TopCat.{u}) × ℝ) : b_vec p ≠ 0 :=
    smul_ne_zero (Real.exp_pos _).ne'
      (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp p.1.down.2]; norm_num))
  let b : (TopCat.sphere 2 : TopCat.{u}) × ℝ → ConnectedSum e₁ e₂ :=
    fun p ↦ ConnectedSum.inl e₁ e₂ ⟨e₁ (b_vec p),
      ConnectedSum.mem_puncture.2 (h₁.injective.ne (hb_vec_ne0 p))⟩
  have hunit (w : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :
      ‖w.1‖⁻¹ • w.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr w.2)]
  let eSph : ((TopCat.sphere 2 : TopCat.{u}) × ℝ) ≃ₜ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    { toFun := fun p ↦ ⟨b_vec p, hb_vec_ne0 p⟩
      invFun := fun w ↦ (ULift.up ⟨‖w.1‖⁻¹ • w.1, hunit w⟩, Real.log ‖w.1‖)
      left_inv := fun ⟨⟨⟨v, hv⟩⟩, t⟩ ↦ by
        have hn : ‖Real.exp t • v‖ = Real.exp t := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le,
            mem_sphere_zero_iff_norm.mp hv, mul_one]
        exact Prod.ext (ULift.ext (Subtype.ext (by
          simp only [b_vec, hn, smul_smul, inv_mul_cancel₀ (Real.exp_pos t).ne', one_smul])))
          (by simp only [b_vec, hn, Real.log_exp])
      right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
        have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        simp only [b_vec, Real.exp_log hpos, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul])
      continuous_toFun := Continuous.subtype_mk (f := b_vec)
        ((Real.continuous_exp.comp continuous_snd).smul
          (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst))) hb_vec_ne0
      continuous_invFun := Continuous.prodMk
        (continuous_uliftUp.comp (Continuous.subtype_mk
          (((continuous_norm.comp continuous_subtype_val).inv₀
            fun w ↦ norm_ne_zero_iff.mpr w.2).smul continuous_subtype_val) hunit))
        ((continuous_norm.comp continuous_subtype_val).log fun w ↦ norm_ne_zero_iff.mpr w.2) }
  have hb_open : IsOpenEmbedding b := by
    let incl : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) → ConnectedSum.puncture e₁ :=
      fun w ↦ ⟨e₁ w.1, ConnectedSum.mem_puncture.2 (h₁.injective.ne w.2)⟩
    have hincl : IsOpenEmbedding incl :=
      ((ConnectedSum.puncture e₁).isOpen.isOpenEmbedding_subtypeVal.of_comp_iff _).mp
        (h₁.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal)
    exact (ConnectedSum.isOpenEmbedding_inl h₁ h₂).comp (hincl.comp eSph.isOpenEmbedding)
  exact ⟨hf_closed, b, ⟨hb_open, fun x ↦ by simp [b, b_vec, gluingSphereMap]⟩⟩

private theorem homeomorph_sphere_three_of_ball_complement
    {N : Type u} [TopologicalSpace N] [T2Space N]
    {e : EuclideanSpace ℝ (Fin 3) → N} (he : IsOpenEmbedding e)
    {h_out : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N}
    (hh_cont : Continuous h_out) (hh_inj : Injective h_out)
    (hh_bdry : ∀ v, ∀ (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      h_out ⟨v, sphere_subset_closedBall hv⟩ = e v)
    (hh_int : ∀ v, ∀ (hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
      h_out ⟨v, ball_subset_closedBall hv⟩ ∉ e '' closedBall 0 1)
    (hh_surj : ∀ y : N, y ∉ e '' closedBall 0 1 →
      ∃ v, ∃ (hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
        h_out ⟨v, ball_subset_closedBall hv⟩ = y) :
    Nonempty (N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let proj3 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ x i.castSucc
  have hproj3_cont : Continuous proj3 :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (EuclideanSpace.proj i.castSucc).continuous)
  have hlast_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ x (Fin.last 3)) :=
    (EuclideanSpace.proj (Fin.last 3)).continuous
  have hnorm_sq (x : EuclideanSpace ℝ (Fin 4)) :
      ‖proj3 x‖ ^ 2 + (x (Fin.last 3)) ^ 2 = ‖x‖ ^ 2 := by
    symm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]; rfl
  have hmem_cb (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      proj3 x.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_closedBall_zero_iff]
    have h0 := hnorm_sq x.1; rw [mem_sphere_zero_iff_norm.mp x.2, one_pow] at h0
    nlinarith [sq_nonneg (x.1 (Fin.last 3)), norm_nonneg (proj3 x.1)]
  let Ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N := fun x ↦
    if 0 ≤ x.1 (Fin.last 3) then e (proj3 x.1) else h_out ⟨proj3 x.1, hmem_cb x⟩
  have hΨ_cont : Continuous Ψ := by
    have hU1 : IsClosed {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ x.1 (Fin.last 3)} :=
      isClosed_le continuous_const (hlast_cont.comp continuous_subtype_val)
    have hU2 : IsClosed {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 (Fin.last 3) ≤ 0} :=
      isClosed_le (hlast_cont.comp continuous_subtype_val) continuous_const
    have hcov : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ x.1 (Fin.last 3)} ∪
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 (Fin.last 3) ≤ 0} = univ :=
      Set.ext fun x ↦ by simp [le_total]
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hU1 hU2
    · exact (he.continuous.comp (hproj3_cont.comp continuous_subtype_val)).continuousOn.congr
        fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
    · refine (hh_cont.comp (Continuous.subtype_mk
        (hproj3_cont.comp continuous_subtype_val) hmem_cb)).continuousOn.congr fun x hx ↦ ?_
      dsimp only [Ψ]
      by_cases h0 : 0 ≤ x.1 (Fin.last 3)
      · rw [ite_eq_left h0]
        have hsq := hnorm_sq x.1
        rw [le_antisymm hx h0, mem_sphere_zero_iff_norm.mp x.2] at hsq
        exact (hh_bdry (proj3 x.1) (mem_sphere_zero_iff_norm.mpr (by
          nlinarith [norm_nonneg (proj3 x.1)]))).symm
      · exact ite_eq_right h0
  have hΨ_inj : Injective Ψ := fun x y hxy ↦ by
    have hproj_lt {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hz : z.1 (Fin.last 3) ≠ 0) :
        proj3 z.1 ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_ball_zero_iff]
      have hsq := hnorm_sq z.1; rw [mem_sphere_zero_iff_norm.mp z.2, one_pow] at hsq
      nlinarith [sq_pos_of_ne_zero hz, norm_nonneg (proj3 z.1)]
    have heq (hproj : proj3 x.1 = proj3 y.1)
        (hsign : (0 ≤ x.1 (Fin.last 3) ∧ 0 ≤ y.1 (Fin.last 3)) ∨
          (x.1 (Fin.last 3) < 0 ∧ y.1 (Fin.last 3) < 0)) : x = y := by
      apply Subtype.ext; ext i
      cases i using Fin.lastCases with
      | last =>
        have hsqx := hnorm_sq x.1; have hsqy := hnorm_sq y.1
        rw [mem_sphere_zero_iff_norm.mp x.2, one_pow] at hsqx
        rw [mem_sphere_zero_iff_norm.mp y.2, one_pow, ← hproj] at hsqy
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith :
            (x.1 (Fin.last 3)) ^ 2 = (y.1 (Fin.last 3)) ^ 2) with h | h
        · exact h
        · rcases hsign with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      | cast j =>
        exact congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v : Fin 3 → ℝ)) hproj) j
    by_cases hx : 0 ≤ x.1 (Fin.last 3) <;> by_cases hy : 0 ≤ y.1 (Fin.last 3)
    · simp only [Ψ, ite_eq_left hx, ite_eq_left hy] at hxy
      exact heq (he.injective hxy) (Or.inl ⟨hx, hy⟩)
    · simp only [Ψ, ite_eq_left hx, ite_eq_right hy] at hxy; push Not at hy
      exact absurd ⟨proj3 x.1, hmem_cb x, hxy⟩ (hh_int (proj3 y.1) (hproj_lt hy.ne))
    · simp only [Ψ, ite_eq_right hx, ite_eq_left hy] at hxy; push Not at hx
      exact absurd ⟨proj3 y.1, hmem_cb y, hxy.symm⟩ (hh_int (proj3 x.1) (hproj_lt hx.ne))
    · simp only [Ψ, ite_eq_right hx, ite_eq_right hy] at hxy; push Not at hx hy
      exact heq (congrArg Subtype.val (hh_inj hxy)) (Or.inr ⟨hx, hy⟩)
  have hΨ_surj : Surjective Ψ := fun y ↦ by
    let mkV (v : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ v i) s)
    have hmk_proj (v : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : proj3 (mkV v s) = v := by
      ext i; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) s (fun j ↦ v j) i
    have hmk_last (v : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : (mkV v s) (Fin.last 3) = s :=
      Fin.snoc_last (α := fun _ ↦ ℝ) s (fun j ↦ v j)
    let mkSph (v : EuclideanSpace ℝ (Fin 3)) (s : ℝ) (hs : ‖v‖ ^ 2 + s ^ 2 = 1) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨mkV v s, by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖mkV v s‖ ^ 2 = 1 := by rw [← hnorm_sq, hmk_proj, hmk_last, hs]
        nlinarith [norm_nonneg (mkV v s)]⟩
    by_cases hy_mem : y ∈ e '' closedBall 0 1
    · obtain ⟨v, hv, rfl⟩ := hy_mem
      have h1sub : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [mem_closedBall_zero_iff.mp hv, norm_nonneg v]
      exact ⟨mkSph v (Real.sqrt (1 - ‖v‖ ^ 2)) (by rw [Real.sq_sqrt h1sub]; ring), by
        dsimp only [Ψ]; rw [hmk_last, ite_eq_left (Real.sqrt_nonneg _), hmk_proj]⟩
    · obtain ⟨v, hv, rfl⟩ := hh_surj y hy_mem
      have h1sub : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hv, norm_nonneg v]
      let x := mkSph v (-Real.sqrt (1 - ‖v‖ ^ 2)) (by rw [neg_sq, Real.sq_sqrt h1sub.le]; ring)
      have hneg : ¬ 0 ≤ x.1 (Fin.last 3) := by rw [hmk_last]; linarith [Real.sqrt_pos.mpr h1sub]
      exact ⟨x, by
        dsimp only [Ψ]; rw [ite_eq_right hneg]; exact congrArg h_out (Subtype.ext (hmk_proj _ _))⟩
  exact ⟨(hΨ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩)).symm⟩

private theorem connectedSum_compl_sphere_partition
    {N₁ N₂ : Type u} [TopologicalSpace N₁] [T2Space N₁] [ConnectedSpace N₁]
    [TopologicalSpace N₂] [T2Space N₂] [ConnectedSpace N₂]
    {e₁ : EuclideanSpace ℝ (Fin 3) → N₁} {e₂ : EuclideanSpace ℝ (Fin 3) → N₂}
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    let f := gluingSphereMap h₁ h₂
    let A₁ : Set (ConnectedSum e₁ e₂) :=
      ConnectedSum.inl e₁ e₂ '' (Subtype.val ⁻¹' (e₁ '' closedBall 0 1)ᶜ)
    let A₂ : Set (ConnectedSum e₁ e₂) :=
      ConnectedSum.inr e₁ e₂ '' (Subtype.val ⁻¹' (e₂ '' closedBall 0 1)ᶜ)
    IsOpen A₁ ∧ IsOpen A₂ ∧ IsPreconnected A₁ ∧ IsPreconnected A₂ ∧
      Disjoint A₁ A₂ ∧ Disjoint A₁ (range f) ∧ Disjoint A₂ (range f) ∧
      (range f)ᶜ ⊆ A₁ ∪ A₂ := by
  intro f A₁ A₂
  have hopen_sub {N : Type u} [TopologicalSpace N] [T2Space N]
      {e : EuclideanSpace ℝ (Fin 3) → N} (he : IsOpenEmbedding e) :
      IsOpen (Subtype.val ⁻¹' (e '' closedBall 0 1)ᶜ : Set (ConnectedSum.puncture e)) :=
    (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image
      he.continuous).isClosed.isOpen_compl).preimage continuous_subtype_val
  have hpc_sub {N : Type u} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
      {e : EuclideanSpace ℝ (Fin 3) → N} (he : IsOpenEmbedding e) :
      IsPreconnected (Subtype.val ⁻¹' (e '' closedBall 0 1)ᶜ : Set (ConnectedSum.puncture e)) :=
    IsInducing.subtypeVal.isPreconnected_image.mp (by
      convert isPreconnected_compl_closedBall he
      exact Set.ext fun x ↦ ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hx ↦
        ⟨⟨x, ConnectedSum.mem_puncture.2 fun h0 ↦
          hx ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩⟩, hx, rfl⟩⟩)
  have hinv_norm (v : EuclideanSpace ℝ (Fin 3)) :
      ‖inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 v‖ = ‖v‖⁻¹ := by
    simpa only [dist_zero_right, one_pow, one_div] using
      dist_inversion_center (0 : EuclideanSpace ℝ (Fin 3)) v 1
  refine ⟨(ConnectedSum.isOpenEmbedding_inl h₁ h₂).isOpenMap _ (hopen_sub h₁),
    (ConnectedSum.isOpenEmbedding_inr h₁ h₂).isOpenMap _ (hopen_sub h₂),
    (hpc_sub h₁).image _ (ConnectedSum.isOpenEmbedding_inl h₁ h₂).continuous.continuousOn,
    (hpc_sub h₂).image _ (ConnectedSum.isOpenEmbedding_inr h₁ h₂).continuous.continuousOn,
    ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_iff]; rintro p ⟨⟨x, hx, rfl⟩, ⟨y, hy, hEq⟩⟩
    obtain ⟨v, _, hvx, hvy⟩ := (ConnectedSum.inl_eq_inr_iff h₁.injective h₂.injective).mp hEq.symm
    have hv1 : 1 < ‖v‖ := by
      by_contra hle; push Not at hle; exact hx ⟨v, mem_closedBall_zero_iff.mpr hle, hvx⟩
    exact hy ⟨inversion 0 1 v, mem_closedBall_zero_iff.mpr
      (by rw [hinv_norm]; exact inv_le_one_iff₀.mpr (Or.inr hv1.le)), hvy⟩
  · rw [Set.disjoint_iff]; rintro _ ⟨⟨x, hx, rfl⟩, ⟨⟨⟨v, hv⟩⟩, hfv⟩⟩
    exact hx ⟨v, sphere_subset_closedBall hv,
      congrArg Subtype.val ((ConnectedSum.isOpenEmbedding_inl h₁ h₂).injective hfv)⟩
  · rw [Set.disjoint_iff]; rintro _ ⟨⟨y, hy, rfl⟩, ⟨⟨⟨v, hv⟩⟩, hfv⟩⟩
    obtain ⟨u, _, huv, huy⟩ := (ConnectedSum.inl_eq_inr_iff h₁.injective h₂.injective).mp hfv
    rw [h₁.injective huv, inversion_of_mem_sphere hv] at huy
    exact hy ⟨v, sphere_subset_closedBall hv, huy⟩
  · intro p hp
    rcases ConnectedSum.range_inl_union_range_inr e₁ e₂ ▸ mem_univ p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · by_cases hx : (x : N₁) ∈ e₁ '' closedBall 0 1
      · obtain ⟨v, hv_cb, hvx⟩ := hx
        have hv0 : v ≠ 0 := fun h0 ↦ ConnectedSum.mem_puncture.1 x.2 (h0 ▸ hvx).symm
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hv_cb) with hlt | heq
        · refine Or.inr ⟨⟨e₂ (inversion 0 1 v),
            ConnectedSum.apply_inversion_mem_puncture h₂.injective hv0⟩, ?_, ?_⟩
          · rintro ⟨w, hw, heqw⟩
            have hgt : 1 < ‖inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 v‖ :=
              hinv_norm v ▸ (one_lt_inv₀ (norm_pos_iff.mpr hv0)).mpr hlt
            linarith [h₂.injective heqw ▸ mem_closedBall_zero_iff.mp hw]
          · rw [show x = ⟨e₁ v, ConnectedSum.mem_puncture.2 (h₁.injective.ne hv0)⟩ from
              Subtype.ext hvx.symm]
            exact (ConnectedSum.inl_eq_inr v _ _).symm
        · exact absurd ⟨ULift.up ⟨v, mem_sphere_zero_iff_norm.mpr heq⟩, by
            dsimp [f, gluingSphereMap]; congr 1; exact Subtype.ext hvx⟩ hp
      · exact Or.inl ⟨x, hx, rfl⟩
    · by_cases hy : (y : N₂) ∈ e₂ '' closedBall 0 1
      · obtain ⟨w, hw_cb, hwy⟩ := hy
        have hw0 : w ≠ 0 := fun h0 ↦ ConnectedSum.mem_puncture.1 y.2 (h0 ▸ hwy).symm
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw_cb) with hlt | heq
        · refine Or.inl ⟨⟨e₁ (inversion 0 1 w),
            ConnectedSum.apply_inversion_mem_puncture h₁.injective hw0⟩, ?_, ?_⟩
          · rintro ⟨v, hv, heqv⟩
            have hgt : 1 < ‖inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 w‖ :=
              hinv_norm w ▸ (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hlt
            linarith [h₁.injective heqv ▸ mem_closedBall_zero_iff.mp hv]
          · rw [show y = ⟨e₂ w, ConnectedSum.mem_puncture.2 (h₂.injective.ne hw0)⟩ from
              Subtype.ext hwy.symm]
            exact ConnectedSum.inl_inversion_eq_inr (e₁ := e₁) (e₂ := e₂) _ _
        · have hw_s : w ∈ sphere 0 1 := mem_sphere_zero_iff_norm.mpr heq
          refine absurd ⟨ULift.up ⟨w, hw_s⟩, ?_⟩ hp
          dsimp [f, gluingSphereMap]
          rw [show y = ⟨e₂ (inversion 0 1 w),
              ConnectedSum.apply_inversion_mem_puncture h₂.injective hw0⟩ from
            Subtype.ext (by dsimp; rw [inversion_of_mem_sphere hw_s, hwy])]
          exact ConnectedSum.inl_eq_inr w _ _
      · exact Or.inr ⟨y, hy, rfl⟩

private theorem ball_image_eq_left_or_right {X : Type*} [TopologicalSpace X]
    {B A₁ A₂ F R : Set X}
    (hB_open : IsOpen B) (hB_ne : B.Nonempty) (hB_pc : IsPreconnected B)
    (hR_closed : IsClosed R) (hR_eq : R = B ∪ F)
    (hA₁_open : IsOpen A₁) (hA₂_open : IsOpen A₂)
    (hA₁_pc : IsPreconnected A₁) (hA₂_pc : IsPreconnected A₂)
    (hdisj : Disjoint A₁ A₂) (hA₁F : Disjoint A₁ F) (hA₂F : Disjoint A₂ F)
    (hB_sub : B ⊆ A₁ ∪ A₂) : B = A₁ ∨ B = A₂ := by
  have hside (U V : Set X) (hU_o : IsOpen U) (hV_o : IsOpen V) (hU_pc : IsPreconnected U)
      (hUV : Disjoint U V) (hUF : Disjoint U F) (hB_s : B ⊆ U ∪ V)
      {p₀ : X} (hp₀B : p₀ ∈ B) (hp₀U : p₀ ∈ U) : B = U := by
    refine Subset.antisymm (fun p hp ↦ (hB_s hp).resolve_right fun h ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨q, _, hqU, hqV⟩ := hB_pc U V hU_o hV_o hB_s ⟨p₀, hp₀B, hp₀U⟩ ⟨p, hp, h⟩
      exact Set.disjoint_left.mp hUV hqU hqV
    · by_contra hpB
      have hcov : U ⊆ B ∪ Rᶜ := fun q hq ↦ by
        by_cases hqB : q ∈ B
        · exact Or.inl hqB
        · exact Or.inr fun hqR ↦ (hR_eq ▸ hqR).elim hqB (Set.disjoint_left.mp hUF hq)
      obtain ⟨q, _, hqB, hqR⟩ := hU_pc B Rᶜ hB_open hR_closed.isOpen_compl hcov
        ⟨p₀, hp₀U, hp₀B⟩ ⟨p, hp, fun hpR ↦ (hR_eq ▸ hpR).elim hpB (Set.disjoint_left.mp hUF hp)⟩
      exact hqR (hR_eq ▸ Or.inl hqB)
  obtain ⟨p₀, hp₀⟩ := hB_ne
  rcases hB_sub hp₀ with hp₁ | hp₂
  · exact Or.inl (hside A₁ A₂ hA₁_open hA₂_open hA₁_pc hdisj hA₁F hB_sub hp₀ hp₁)
  · exact Or.inr (hside A₂ A₁ hA₂_open hA₁_open hA₂_pc hdisj.symm hA₂F (union_comm A₁ A₂ ▸ hB_sub)
      hp₀ hp₂)

private theorem homeomorph_sphere_three_of_ball_eq_puncture
    {N X : Type u} [TopologicalSpace N] [T2Space N] [TopologicalSpace X]
    {e : EuclideanSpace ℝ (Fin 3) → N} (he : IsOpenEmbedding e)
    {j : ConnectedSum.puncture e → X} (hj : IsOpenEmbedding j)
    {G : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X}
    (hG_cont : Continuous G) (hG_inj : Injective G)
    (hG_bdry : ∀ v (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      G ⟨v, sphere_subset_closedBall hv⟩ = j ⟨e v, ConnectedSum.mem_puncture.2
        (he.injective.ne (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hv]; norm_num)))⟩)
    (hB : G '' (Subtype.val ⁻¹' ball 0 1) = j '' (Subtype.val ⁻¹' (e '' closedBall 0 1)ᶜ)) :
    Nonempty (N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hG_mem (v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : G v ∈ range j := by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp v.2) with hlt | heq
    · obtain ⟨x, _, hx⟩ : G v ∈ j '' (Subtype.val ⁻¹' (e '' closedBall 0 1)ᶜ) :=
        hB ▸ ⟨v, mem_ball_zero_iff.mpr hlt, rfl⟩
      exact ⟨x, hx⟩
    · exact ⟨_, (hG_bdry v.1 (mem_sphere_zero_iff_norm.mpr heq)).symm⟩
  let h_p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → ConnectedSum.puncture e :=
    fun v ↦ hj.toIsEmbedding.toHomeomorph.symm ⟨G v, hG_mem v⟩
  have hh_j (v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : j (h_p v) = G v :=
    congrArg Subtype.val (hj.toIsEmbedding.toHomeomorph.apply_symm_apply ⟨G v, hG_mem v⟩)
  refine homeomorph_sphere_three_of_ball_complement he (h_out := fun v ↦ (h_p v).1)
    (continuous_subtype_val.comp (hj.toIsEmbedding.toHomeomorph.symm.continuous.comp
      (Continuous.subtype_mk hG_cont hG_mem))) ?_ ?_ ?_ ?_
  · intro v w hvw
    exact hG_inj (by rw [← hh_j v, ← hh_j w]; exact congrArg j (Subtype.ext hvw))
  · intro v hv; exact congrArg Subtype.val (hj.injective ((hh_j _).trans (hG_bdry v hv)))
  · intro v hv
    obtain ⟨x, hx, hxeq⟩ :
        G ⟨v, ball_subset_closedBall hv⟩ ∈ j '' (Subtype.val ⁻¹' (e '' closedBall 0 1)ᶜ) :=
      hB ▸ ⟨⟨v, ball_subset_closedBall hv⟩, hv, rfl⟩
    rw [← hh_j] at hxeq; exact (congrArg Subtype.val (hj.injective hxeq)) ▸ hx
  · intro y hy
    have hy0 : y ≠ e 0 := fun h0 ↦ hy ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩
    obtain ⟨⟨v, hv_cb⟩, hv_b, hGv⟩ :
        j ⟨y, ConnectedSum.mem_puncture.2 hy0⟩ ∈ G '' (Subtype.val ⁻¹' ball 0 1) :=
      hB.symm ▸ ⟨⟨y, ConnectedSum.mem_puncture.2 hy0⟩, hy, rfl⟩
    rw [← hh_j] at hGv; exact ⟨v, hv_b, congrArg Subtype.val (hj.injective hGv)⟩

private theorem connectedSpace_right_of_connectedSum
    {N₁ N₂ : Type u} [TopologicalSpace N₁] [T1Space N₁] [TopologicalSpace N₂] [T1Space N₂]
    {e₁ : EuclideanSpace ℝ (Fin 3) → N₁} {e₂ : EuclideanSpace ℝ (Fin 3) → N₂}
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    [ConnectedSpace (ConnectedSum e₁ e₂)] : ConnectedSpace N₂ := by
  let swap : ConnectedSum e₁ e₂ → ConnectedSum e₂ e₁ :=
    ConnectedSum.lift (ConnectedSum.inr e₂ e₁) (ConnectedSum.inl e₂ e₁) fun v _ hx hy ↦
      (ConnectedSum.inl_inversion_eq_inr (e₁ := e₂) (e₂ := e₁) hy hx).symm
  have hswap_cont : Continuous swap := ConnectedSum.continuous_lift _ _ _
    (ConnectedSum.isOpenEmbedding_inr h₂ h₁).continuous
    (ConnectedSum.isOpenEmbedding_inl h₂ h₁).continuous
  have hswap_surj : Surjective swap := fun p ↦ by
    rcases ConnectedSum.range_inl_union_range_inr e₂ e₁ ▸ mem_univ p with ⟨y, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨ConnectedSum.inr e₁ e₂ y, ConnectedSum.lift_inr _ _ _ y⟩
    · exact ⟨ConnectedSum.inl e₁ e₂ x, ConnectedSum.lift_inl _ _ _ x⟩
  have _ : ConnectedSpace (ConnectedSum e₂ e₁) := hswap_surj.connectedSpace hswap_cont
  exact connectedSpace_left_of_connectedSum h₂ h₁

private theorem isOpen_disk_interior_image
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {g : C((TopCat.disk 3 : TopCat.{u}), M)} (hg : IsClosedEmbedding g) :
    IsOpen ((fun v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ g (ULift.up v)) ''
      (Subtype.val ⁻¹' ball 0 1)) := by
  let clamp : EuclideanSpace ℝ (Fin 3) → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun v ↦ ⟨(max (1 : ℝ) ‖v‖)⁻¹ • v, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
        Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _)),
        inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), mul_one]
      exact le_max_right _ _⟩
  have hclamp_cont : Continuous clamp := Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀ fun v ↦
      (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖v‖)).ne').smul continuous_id) _
  have hclamp_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ closedBall 0 1) : clamp v = ⟨v, hv⟩ :=
    Subtype.ext (by simp [clamp, max_eq_left (mem_closedBall_zero_iff.mp hv)])
  let g' : EuclideanSpace ℝ (Fin 3) → M := fun v ↦ g (ULift.up (clamp v))
  have hg'_inj : InjOn g' (ball 0 1) := fun v hv w hw hvw ↦ by
    have h2 : clamp v = clamp w := congrArg ULift.down (hg.injective hvw)
    rw [hclamp_eq (ball_subset_closedBall hv), hclamp_eq (ball_subset_closedBall hw)] at h2
    exact congrArg Subtype.val h2
  have hopen : IsOpen (g' '' ball 0 1) :=
    isOpen_ball.image_of_continuousOn_of_injOn (F := EuclideanSpace ℝ (Fin 3))
      (g.continuous.comp (continuous_uliftUp.comp hclamp_cont)).continuousOn hg'_inj rfl
  have heq : (fun v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ g (ULift.up v)) ''
      (Subtype.val ⁻¹' ball 0 1) = g' '' ball 0 1 := Set.ext fun p ↦ by
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨⟨v, hcb⟩, hb, h⟩ ↦ ⟨v, hb, by dsimp only [g']; rwa [hclamp_eq hcb]⟩,
      fun ⟨v, hb, h⟩ ↦ ⟨⟨v, ball_subset_closedBall hb⟩, hb, by
        dsimp only [g'] at h; rwa [hclamp_eq (ball_subset_closedBall hb)] at h⟩⟩
  exact heq ▸ hopen

private theorem isLocallyFlat_gluingSphereMap {N₁ N₂ : Type u}
    [TopologicalSpace N₁] [T2Space N₁] [TopologicalSpace N₂] [T2Space N₂]
    {e₁ : EuclideanSpace ℝ (Fin 3) → N₁} {e₂ : EuclideanSpace ℝ (Fin 3) → N₂}
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    IsClosedEmbedding (gluingSphereMap h₁ h₂) ∧
      IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ (gluingSphereMap h₁ h₂) := by
  obtain ⟨hf_closed, _, hb_bic⟩ := gluing_sphere_bicollar h₁ h₂
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (TopCat.sphere 2 : TopCat.{u}) :=
    (Homeomorph.ulift (X := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).pullbackChartedSpace
  exact ⟨hf_closed, hb_bic.isLocallyFlat⟩

private theorem isConnectedSumOf_exists_homeomorph
    {M N₁ N₂ : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace N₁] [T1Space N₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁]
    [TopologicalSpace N₂] [T1Space N₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂]
    (hSum : IsConnectedSumOf (𝓡 3) ⊤ M N₁ N₂) :
    ∃ (e₁ : EuclideanSpace ℝ (Fin 3) → N₁) (e₂ : EuclideanSpace ℝ (Fin 3) → N₂),
      IsOpenEmbedding e₁ ∧ IsOpenEmbedding e₂ ∧ Nonempty (ConnectedSum e₁ e₂ ≃ₜ M) := by
  obtain ⟨e₁, e₂, h₁, h₂, _, _, ⟨eM⟩⟩ := hSum
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (ConnectedSum e₁ e₂) :=
    ConnectedSum.chartedSpace h₁ h₂
  exact ⟨e₁, e₂, h₁, h₂, ⟨eM.toHomeomorph⟩⟩

/-- Under standard Lean axioms (via Brouwer's invariance of domain), **irreducible connected-sum
splitting**: if a connected, irreducible topological `3`-manifold `M` is presented as a smooth
connected sum `M ≃ N₁ # N₂` of Hausdorff topological `3`-manifolds, then `N₁ ≃ₜ S³` or
`N₂ ≃ₜ S³`. -/
theorem isSphereBoundsBall_connectedSum_homeomorph_sphere_or
    {M N₁ N₂ : Type u}
    [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace N₁] [T2Space N₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁]
    [TopologicalSpace N₂] [T2Space N₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂]
    (hM : IsSphereBoundsBall M) (hSum : IsConnectedSumOf (𝓡 3) ⊤ M N₁ N₂) :
    Nonempty (N₁ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      Nonempty (N₂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨e₁, e₂, h₁, h₂, ⟨ψ⟩⟩ := isConnectedSumOf_exists_homeomorph hSum
  have _ : ConnectedSpace (ConnectedSum e₁ e₂) := ψ.symm.surjective.connectedSpace ψ.symm.continuous
  have _ : T2Space (ConnectedSum e₁ e₂) := ConnectedSum.t2Space h₁ h₂
  have _ : ConnectedSpace N₁ := connectedSpace_left_of_connectedSum h₁ h₂
  have _ : ConnectedSpace N₂ := connectedSpace_right_of_connectedSum h₁ h₂
  obtain ⟨hf_closed, hf_flat⟩ := isLocallyFlat_gluingSphereMap h₁ h₂
  obtain ⟨g, hg_closed, hg_bdry⟩ := (isSphereBoundsBall_iff _).mp
    (ψ.symm.isSphereBoundsBall hM) (gluingSphereMap h₁ h₂) hf_closed hf_flat
  let G : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → ConnectedSum e₁ e₂ :=
    fun v ↦ g (ULift.up v)
  have hG_cont : Continuous G := g.continuous.comp continuous_uliftUp
  have hG_inj : Injective G := fun _ _ h ↦ congrArg ULift.down (hg_closed.injective h)
  have hG_bdry (v : EuclideanSpace ℝ (Fin 3)) (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      G ⟨v, sphere_subset_closedBall hv⟩ = gluingSphereMap h₁ h₂ (ULift.up ⟨v, hv⟩) := by
    change (g.comp (TopCat.diskBoundaryInclusion 3).hom) (ULift.up ⟨v, hv⟩) = _
    exact DFunLike.congr_fun hg_bdry (ULift.up ⟨v, hv⟩)
  let B : Set (ConnectedSum e₁ e₂) := G '' (Subtype.val ⁻¹' ball 0 1)
  have hB_open : IsOpen B := by
    have hB_eq : B = ψ.symm '' ((fun v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ψ (g (ULift.up v))) '' (Subtype.val ⁻¹' ball 0 1)) := by
      dsimp only [B]; rw [← image_comp]; congr 1; funext v; exact (ψ.symm_apply_apply _).symm
    exact hB_eq ▸ ψ.symm.isOpenMap _
      (isOpen_disk_interior_image (g := (ψ : C(ConnectedSum e₁ e₂, M)).comp g)
        (ψ.isClosedEmbedding.comp hg_closed))
  have hB_pc : IsPreconnected B :=
    (IsInducing.subtypeVal.isPreconnected_image.mp (by
      convert (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected
      exact Set.ext fun v ↦
        ⟨fun ⟨_, hv, h⟩ ↦ h ▸ hv, fun hv ↦ ⟨⟨v, ball_subset_closedBall hv⟩, hv, rfl⟩⟩)).image
      G hG_cont.continuousOn
  have hB_disj_f : Disjoint B (range (gluingSphereMap h₁ h₂)) := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨⟨v, _⟩, hv_b, rfl⟩, ⟨⟨⟨w, hw_s⟩⟩, hfw⟩⟩
    rw [← hG_bdry w hw_s] at hfw
    linarith [congrArg Subtype.val (hG_inj hfw.symm) ▸ mem_ball_zero_iff.mp hv_b,
      mem_sphere_zero_iff_norm.mp hw_s]
  have hrangeG : range G = B ∪ range (gluingSphereMap h₁ h₂) := Set.ext fun p ↦ ⟨by
    rintro ⟨⟨v, hv⟩, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hv) with hlt | heq
    · exact Or.inl ⟨⟨v, hv⟩, mem_ball_zero_iff.mpr hlt, rfl⟩
    · exact Or.inr ⟨ULift.up ⟨v, mem_sphere_zero_iff_norm.mpr heq⟩,
        (hG_bdry v (mem_sphere_zero_iff_norm.mpr heq)).symm⟩, by
    rintro (⟨v, _, rfl⟩ | ⟨⟨⟨v, hv⟩⟩, rfl⟩)
    · exact ⟨v, rfl⟩
    · exact ⟨⟨v, sphere_subset_closedBall hv⟩, hG_bdry v hv⟩⟩
  have hG_closed : IsClosed (range G) := by
    have : range G = range g := Set.ext fun y ↦
      ⟨fun ⟨v, h⟩ ↦ ⟨ULift.up v, h⟩, fun ⟨⟨v⟩, h⟩ ↦ ⟨v, h⟩⟩
    exact this ▸ hg_closed.isClosed_range
  obtain ⟨hA₁_o, hA₂_o, hA₁_pc, hA₂_pc, hdisj, hA₁F, hA₂F, hcompl⟩ :=
    connectedSum_compl_sphere_partition h₁ h₂
  have hB_ne : B.Nonempty :=
    let v0 : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    ⟨G v0, v0, mem_ball_self (x := (0 : EuclideanSpace ℝ (Fin 3))) zero_lt_one, rfl⟩
  have hB_sub : B ⊆ ConnectedSum.inl e₁ e₂ '' (Subtype.val ⁻¹' (e₁ '' closedBall 0 1)ᶜ) ∪
      ConnectedSum.inr e₁ e₂ '' (Subtype.val ⁻¹' (e₂ '' closedBall 0 1)ᶜ) :=
    fun _ hp ↦ hcompl (Set.disjoint_left.mp hB_disj_f hp)
  have hsplit := ball_image_eq_left_or_right hB_open hB_ne hB_pc hG_closed hrangeG
    hA₁_o hA₂_o hA₁_pc hA₂_pc hdisj hA₁F hA₂F hB_sub
  cases hsplit with
  | inl hBA₁ =>
    exact Or.inl (homeomorph_sphere_three_of_ball_eq_puncture h₁
      (ConnectedSum.isOpenEmbedding_inl h₁ h₂) hG_cont hG_inj
      (fun v hv ↦ by rw [hG_bdry v hv]; rfl) hBA₁)
  | inr hBA₂ =>
    have hG_bdry2 : ∀ v (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        G ⟨v, sphere_subset_closedBall hv⟩ = ConnectedSum.inr e₁ e₂ ⟨e₂ v,
          ConnectedSum.mem_puncture.2 (h₂.injective.ne (norm_pos_iff.mp
            (by rw [mem_sphere_zero_iff_norm.mp hv]; norm_num)))⟩ := fun v hv ↦ by
      rw [hG_bdry v hv]
      have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hv]; norm_num)
      have hEq := ConnectedSum.inl_eq_inr (e₁ := e₁) (e₂ := e₂) v
        (ConnectedSum.mem_puncture.2 (h₁.injective.ne hv0))
        (ConnectedSum.apply_inversion_mem_puncture h₂.injective hv0)
      simpa [gluingSphereMap, inversion_of_mem_sphere hv] using hEq
    exact Or.inr (homeomorph_sphere_three_of_ball_eq_puncture h₂
      (ConnectedSum.isOpenEmbedding_inr h₁ h₂) hG_cont hG_inj hG_bdry2 hBA₂)

end CanonicalDecompositions

/-! ### 3. Canonical Prime–JSJ Theorem (Corollary of Perelman–Thurston Geometrization) -/

section CanonicalPrimeJSJ

/-- **Canonical Prime–JSJ Decomposition Theorem for Closed Orientable 3-Manifolds**: every closed,
connected, orientable smooth `3`-manifold `M` admits a finite prime connected-sum presentation
`M ≃ P 0 # ⋯ # P (k - 1)` (with `k = 0` representing `S³`) where each factor `P i` is a closed,
connected, orientable, prime smooth `3`-manifold admitting a canonical JSJ torus decomposition
(existence of a minimal finite family of pairwise disjoint locally flat incompressible tori cutting
`P i` into Seifert-fibered and atoroidal pieces, and uniqueness of the torus union up to ambient
isotopy).

Derived as a `@[megatheorem_corollary]` from
`PaperLib.Topology.Manifold.perelman_prime_jsj_geometrization` by forgetting the geometric torus
decomposition and Thurston-geometry data on each prime factor's canonical geometric JSJ
decomposition.

References:
- H. Kneser, *Geschlossene Flächen in dreidimensionalen Mannigfaltigkeiten*, Jahresber. Deutsch.
  Math.-Verein. 38 (1929), 248–260 (zbMATH: `2570474`).
- J. Milnor, *A unique decomposition theorem for 3-manifolds*, Amer. J. Math. 84 (1962), 1–7,
  Theorems 1–2 (`doi:10.2307/2372800`).
- W. H. Jaco and P. B. Shalen, *Seifert fibered spaces in 3-manifolds*, Mem. Amer. Math. Soc. 21
  (1979), no. 220 (`doi:10.1090/memo/0220`).
- K. Johannson, *Homotopy Equivalences of 3-Manifolds with Boundaries*, Lecture Notes in Math. 761,
  Springer-Verlag, Berlin, 1979 (`doi:10.1007/BFb0085406`).
- J. Hempel, *3-Manifolds*, AMS Chelsea Publishing, Providence, RI, 2004, Chapter 3
  (`doi:10.1090/chel/349`).
- J. Morgan and G. Tian, *The Geometrization Conjecture*, Clay Mathematics Monographs 5, Amer.
  Math. Soc., Providence, RI, 2014, Chapter 1, Sections 1.1–1.2, Theorems 1.1 and 1.4
  (ISBN `978-0-8218-5201-9`). -/
@[megatheorem_corollary]
theorem canonical_three_manifold_decomposition
    (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Orientable (𝓡 3) M] :
    ∃ (k : ℕ) (P : Fin k → Type u) (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
      (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, ConnectedSpace (P i))
      (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i))
      (_ : ∀ i, IsManifold (𝓡 3) ∞ (P i)) (_ : ∀ i, Orientable (𝓡 3) (P i)),
      (∀ i, IsPrimeManifold 3 (P i)) ∧
        IsIteratedConnectedSum 3 P M ∧ (∀ i, HasCanonicalJSJDecomposition (P i)) := by
  obtain ⟨k, P, _, _, _, _, _, _, _, _, hPrime, hSum, hDecomp⟩ :=
    perelman_prime_jsj_geometrization.{u} M
  refine ⟨k, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hPrime, hSum, fun i ↦ ?_⟩
  obtain ⟨⟨n, T, hJSJ, -, -⟩, hUniq⟩ :=
    (hasCanonicalGeometricJSJDecomposition_iff (P i)).mp (hDecomp i)
  exact (hasCanonicalJSJDecomposition_iff (P i)).mpr ⟨⟨n, T, hJSJ⟩, hUniq⟩

end CanonicalPrimeJSJ

/-! ### 4. Kneser and JSJ Theorems as Corollaries -/

section KneserAndJSJCorollaries

/-- **Kneser's prime decomposition theorem** (Kneser 1929): every closed connected orientable
smooth `3`-manifold `M` is an iterated connected sum `P 0 # ⋯ # P (k - 1)` of finitely many closed
prime smooth `3`-manifolds, with the empty sum `k = 0` representing `S³`
(`TauCeti.KneserPrimeDecompositionTheorem`). -/
@[megatheorem_corollary]
theorem kneser_prime_decomposition : KneserPrimeDecompositionTheorem.{u} := by
  intro M _ _ _ _ _ _ _
  obtain ⟨k, P, _, _, _, _, _, _, _, hPrime, hSum, _⟩ :=
    canonical_three_manifold_decomposition.{u} M
  exact ⟨k, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hPrime, hSum⟩

/-- **Jaco–Shalen–Johannson (JSJ) torus decomposition theorem** (Jaco–Shalen 1979;
Johannson 1979): every closed orientable irreducible smooth `3`-manifold admits a minimal family of
disjoint locally flat incompressible tori cutting it into Seifert-fibered and atoroidal pieces,
unique up to ambient isotopy (`TauCeti.JSJTheorem`). -/
@[megatheorem_corollary]
theorem jsj_torus_decomposition : JSJTheorem.{u} := by
  rw [jsjTheorem_iff]
  intro M _ _ _ _ _ _ hM
  obtain ⟨k, P, _, _, _, _, _, _, _, hPrime, hSum, hJSJ⟩ :=
    canonical_three_manifold_decomposition.{u} M
  cases k with
  | zero =>
    obtain ⟨φ⟩ := (isIteratedConnectedSum_zero_iff P).mp hSum
    have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      simplyConnectedSpace_sphere_three
    have _ : SimplyConnectedSpace M := φ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
    exact hasCanonicalJSJDecomposition_of_isSeifertFibered_or_isAtoroidal
      (Or.inr isAtoroidal_of_simplyConnectedSpace)
  | succ m =>
    rw [isIteratedConnectedSum_succ_iff] at hSum
    obtain ⟨N, _, _, _, _, _, _, hMN⟩ := hSum
    rcases isSphereBoundsBall_connectedSum_homeomorph_sphere_or hM hMN with hP | hN
    · obtain ⟨eP⟩ := hP
      have _ : SecondCountableTopology (P 0) := eP.isEmbedding.secondCountableTopology
      obtain ⟨dP⟩ :=
        PaperLib.Topology.ManifoldStabilization.nonempty_diffeomorph_three_of_homeomorph eP
      exact ((hPrime 0).1.false dP).elim
    · obtain ⟨eN⟩ := hN
      have _ : SecondCountableTopology N := eN.isEmbedding.secondCountableTopology
      obtain ⟨dN⟩ :=
        PaperLib.Topology.ManifoldStabilization.nonempty_diffeomorph_three_of_homeomorph eN
      have hMS : IsConnectedSumOf (𝓡 3) ⊤ M (P 0) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        hMN.congr (Diffeomorph.refl (𝓡 3) M ∞) (Diffeomorph.refl (𝓡 3) (P 0) ∞) dN
      obtain ⟨dMP⟩ := nonempty_diffeomorph_of_isConnectedSumOf_sphere hMS
      exact (hJSJ 0).of_homeomorph dMP.toHomeomorph.symm

end KneserAndJSJCorollaries

/-! ### 5. Corollaries of Kneser, JSJ, and Perelman Megatheorems -/

section PrimeDecompositionCorollaries

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Orientable (𝓡 3) M]

variable (M) in
/-- Every closed connected orientable smooth `3`-manifold is an iterated connected sum of finitely
many closed prime smooth `3`-manifolds. -/
@[megatheorem_corollary]
theorem kneser_exists_isIteratedConnectedSum :
    ∃ (k : ℕ) (P : Fin k → Type u) (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
      (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i))
      (_ : ∀ i, IsManifold (𝓡 3) ∞ (P i)),
      (∀ i, IsPrimeManifold 3 (P i)) ∧ IsIteratedConnectedSum 3 P M :=
  kneser_prime_decomposition.{u}.exists_isIteratedConnectedSum M

/-- Every closed connected orientable smooth `3`-manifold not diffeomorphic to `S³` admits a prime
connected-sum decomposition with at least one prime factor (`0 < k`). -/
@[megatheorem_corollary]
theorem kneser_exists_positive_prime_decomposition_of_not_diffeomorph_sphere_three
    (hM : IsEmpty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (k : ℕ) (P : Fin k → Type u) (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
      (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i))
      (_ : ∀ i, IsManifold (𝓡 3) ∞ (P i)),
      0 < k ∧ (∀ i, IsPrimeManifold 3 (P i)) ∧ IsIteratedConnectedSum 3 P M := by
  obtain ⟨k, P, _, _, _, _, _, hP, hPM⟩ := kneser_exists_isIteratedConnectedSum M
  refine ⟨k, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ?_, hP, hPM⟩
  cases k with
  | zero =>
    obtain ⟨φ⟩ := (isIteratedConnectedSum_zero_iff P).mp hPM
    exact (hM.false φ).elim
  | succ k => exact Nat.succ_pos k

end PrimeDecompositionCorollaries

section JSJCorollaries

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [ConnectedSpace M] [Orientable (𝓡 3) M]

/-- Every closed orientable irreducible smooth `3`-manifold admits a minimal JSJ torus
decomposition. -/
@[megatheorem_corollary]
theorem jsj_exists_isJSJDecomposition (hM : IsSphereBoundsBall M) :
    ∃ (n : ℕ) (T : Fin n → C(Circle × Circle, M)), IsJSJDecomposition T :=
  jsj_torus_decomposition.{u}.exists_isJSJDecomposition M hM

/-- Any two minimal JSJ torus decompositions of a closed orientable irreducible smooth `3`-manifold
are carried onto each other by an ambient isotopy. -/
@[megatheorem_corollary]
theorem jsj_exists_ambientIsotopy_image_eq (hM : IsSphereBoundsBall M)
    {n n' : ℕ} {T : Fin n → C(Circle × Circle, M)} {T' : Fin n' → C(Circle × Circle, M)}
    (hT : IsJSJDecomposition T) (hT' : IsJSJDecomposition T') :
    ∃ Φ : AmbientIsotopy M, Φ.final '' ⋃ i, range (T i) = ⋃ j, range (T' j) :=
  jsj_torus_decomposition.{u}.exists_ambientIsotopy_image_eq M hM hT hT'

/-- **JSJ torus-count invariance**: any two minimal JSJ torus decompositions of a closed orientable
irreducible smooth `3`-manifold contain the same number of tori. -/
@[megatheorem_corollary]
theorem jsj_card_eq (hM : IsSphereBoundsBall M)
    {n n' : ℕ} {T : Fin n → C(Circle × Circle, M)} {T' : Fin n' → C(Circle × Circle, M)}
    (hT : IsJSJDecomposition T) (hT' : IsJSJDecomposition T') : n = n' :=
  jsj_torus_decomposition.{u}.card_eq M hM hT hT'

/-- **Homeomorphism invariance of the JSJ torus count**: if `M` is a closed orientable irreducible
smooth `3`-manifold homeomorphic to `M'`, then any JSJ decomposition of `M` and any JSJ
decomposition of `M'` have the same number of tori. -/
@[megatheorem_corollary]
theorem jsj_card_eq_of_homeomorph (hM : IsSphereBoundsBall M)
    {M' : Type*} [TopologicalSpace M'] (e : M ≃ₜ M')
    {n n' : ℕ} {T : Fin n → C(Circle × Circle, M)} {T' : Fin n' → C(Circle × Circle, M')}
    (hT : IsJSJDecomposition T) (hT' : IsJSJDecomposition T') : n = n' :=
  jsj_card_eq hM hT (IsJSJDecomposition.homeomorph_comp hT' e.symm)

/-- Any minimal JSJ decomposition of a Seifert-fibered or atoroidal closed orientable irreducible
smooth `3`-manifold has `n = 0` tori. -/
@[megatheorem_corollary]
theorem jsj_eq_zero_of_isSeifertFibered_or_isAtoroidal (hM : IsSphereBoundsBall M)
    (h : IsSeifertFibered M ∨ IsAtoroidal M)
    {n : ℕ} {T : Fin n → C(Circle × Circle, M)} (hT : IsJSJDecomposition T) : n = 0 :=
  jsj_card_eq hM hT (isJSJDecomposition_of_isEmpty h Fin.elim0)

/-- **Simultaneous JSJ and Perelman decompositions**: every closed orientable irreducible smooth
`3`-manifold admits both a minimal JSJ torus decomposition and a Perelman geometric torus
decomposition. -/
@[megatheorem_corollary]
theorem jsj_and_geometrization_exists (hM : IsSphereBoundsBall M) :
    (∃ (n : ℕ) (T : Fin n → C(Circle × Circle, M)), IsJSJDecomposition T) ∧
    (∃ (n : ℕ) (T : Fin n → C(Circle × Circle, M)), IsGeometricTorusDecomposition T) :=
  ⟨jsj_exists_isJSJDecomposition hM,
    perelman_geometrization_exists_isGeometricTorusDecomposition hM⟩

/-- **Combined JSJ + Perelman hyperbolization dichotomy**: every closed orientable irreducible
atoroidal smooth `3`-manifold is either Seifert-fibered or hyperbolic, and every minimal JSJ
decomposition of it has `n = 0` tori. -/
@[megatheorem_corollary]
theorem jsj_atoroidal_seifert_or_hyperbolic_and_empty (hM : IsSphereBoundsBall M)
    (hAtor : IsAtoroidal M) :
    (IsSeifertFibered M ∨ IsHyperbolic (I := 𝓡 3) (M := M)) ∧
      ∀ {n : ℕ} {T : Fin n → C(Circle × Circle, M)}, IsJSJDecomposition T → n = 0 :=
  ⟨perelman_geometrization_closed_orientable_atoroidal_or_seifert hM hAtor,
    fun hT ↦ jsj_eq_zero_of_isSeifertFibered_or_isAtoroidal hM (Or.inr hAtor) hT⟩

end JSJCorollaries

section SimplyConnectedJSJCorollaries

/-- Any minimal JSJ decomposition of a simply connected closed orientable irreducible smooth
`3`-manifold has `n = 0` tori. -/
@[megatheorem_corollary]
theorem jsj_eq_zero_of_simplyConnected
    {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [SimplyConnectedSpace M] [Orientable (𝓡 3) M]
    (hM : IsSphereBoundsBall M)
    {n : ℕ} {T : Fin n → C(Circle × Circle, M)} (hT : IsJSJDecomposition T) : n = 0 :=
  jsj_eq_zero_of_isSeifertFibered_or_isAtoroidal hM (Or.inr isAtoroidal_of_simplyConnectedSpace) hT

end SimplyConnectedJSJCorollaries

end PaperLib.Topology.Manifold
