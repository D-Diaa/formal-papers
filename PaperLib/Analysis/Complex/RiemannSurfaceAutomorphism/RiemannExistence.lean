module

public import PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.TopologicalEquivalence

import PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.HurwitzBound
import PaperLib.Meta.Megatheorem
import PaperLib.Topology.Surface.EulerGenus
import Mathlib.Tactic.Group

/-!
# Riemann Existence Theorem and Hurwitz--Mapping-Class Classification of Surface Actions

This module completes `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism` by combining
Riemann--Hurwitz necessity, cyclic sphere realizations, sharpness counterexamples, and
Lickorish--Humphries--Birman mapping-class monodromy equivalence (all under standard Lean axioms)
with the single canonical textbook megatheorem classifying finite group actions on compact connected
Riemann surfaces across arbitrary quotient genus `g₀ : ℕ`:

1. **Necessity, cyclic base case, and Riemann--Hurwitz sharpness (under standard Lean axioms)**:
   * `satisfiesRiemannHurwitz_of_hasGeometricSignature`: every effective holomorphic `G`-action of
     geometric signature `sig` on a compact connected Hausdorff `C¹` Riemann surface `S` satisfies
     the rational Riemann--Hurwitz equation `SatisfiesRiemannHurwitz (Nat.card G) (surfaceGenus S)
     sig`.
   * `not_exists_hasGeometricSignature_of_not_satisfiesRiemannHurwitz` and
     `not_exists_c2_spherical_two_two_of_one_le_genus`: sharpness obstructions (under standard Lean
     axioms) showing that when Riemann--Hurwitz fails (for instance, `Multiplicative (ZMod 2)` with
     valid spherical generating vector `sphereCyclicGenVec 2` for `(0; 2, 2)` at any genus `g ≥ 1`),
     no compact connected Riemann surface of genus `g` admits an action with that geometric
     signature.
   * `exists_riemannSurface_action_cyclic_baseCase`: infinite family of realizations (under standard
     Lean axioms) for `Multiplicative (ZMod n)` (`2 ≤ n`) on `OnePoint ℂ` at genus `0` with
     signature `(0; n, n)`.
2. **Spherical and general-orbifold realization interfaces (`SphericalActionFamily`,
   `OrbifoldMappingClassStep`, `OrbifoldAutEquiv`, `OrbifoldActionFamily`)**:
   * `SphericalActionFamily`: bundle parametrizing compact connected Hausdorff `C¹` Riemann surfaces
     `Carrier γ` of genus `g` and effective holomorphic `G`-actions `action γ` of spherical
     geometric signature `(0; c₁, ..., cᵣ)` across
     `{γ : Fin r → G // HasSphericalType G c γ}`, with exhaustiveness and `BraidAutEquiv` /
     `OrderedBraidAutEquiv c` orbit characterizations.
   * `OrbifoldMappingClassStep` and `OrbifoldAutEquiv`: elementary Lickorish--Humphries--Birman
     Dehn-twist and Hurwitz-braid generators of the oriented punctured-surface mapping class group
     acting on general-genus orbifold monodromy tuples `(Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)`,
     proved under standard Lean axioms to preserve the surface boundary relation
     `orbifoldCommutatorProd α β * (List.ofFn γ).prod` and to coincide at `g₀ = 0` with
     `BraidAutEquiv` (`orbifoldAutEquiv_zero_iff_braidAutEquiv`).
   * `OrbifoldActionFamily` and `OrbifoldActionFamily.toSphericalActionFamily`: general-genus
     realization family for any `sig : OrbifoldSignature r`, specializing at `g₀ = 0` under standard
     Lean axioms to `SphericalActionFamily`.
3. **Single canonical megatheorem and `@[megatheorem_corollary]` consequences**:
   * `nonempty_orbifoldActionFamily`: **Riemann Existence and Hurwitz--Mapping-Class Monodromy
     Classification Theorem** for arbitrary quotient genus `sig.quotientGenus : ℕ` (Hurwitz 1891;
     Birman 1974; Zieschang--Vogt--Coldewey 1980; Broughton 1991; Miranda 1995; Breuer 2000).
   * `@[megatheorem_corollary]` consequences:
     `exists_riemannSurface_action_of_isOrbifoldGeneratingVector`,
     `exists_riemannSurface_action_iff_satisfiesRiemannHurwitz`,
     `exists_orbifold_action_iff`,
     `nonempty_sphericalActionFamily`,
     `exists_spherical_action_of_hasSphericalType`,
     `exists_inequivalent_spherical_actions_of_not_braidAutEquiv`, and
     `exists_spherical_action_iff`.

## Main definitions

* Spherical and general-genus realization interfaces:
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence.SphericalActionFamily`
    (`braidAutSubtypeSetoid`, `orderedBraidAutSubtypeSetoid`, `topologicalSetoid`,
    `quotientEquivBraidAut`, `quotientEquivOrderedBraidAut`),
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence.OrbifoldActionFamily`
    (`orbifoldAutSubtypeSetoid`, `topologicalSetoid`, `quotientEquivOrbifoldAut`,
    `toSphericalActionFamily`).
* Mapping-class monodromy generators and equivalence relation:
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence.orbifoldMeridianTwist`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.orbifoldLongitudeTwist`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence.orbifoldChainTwist`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence.orbifoldPunctureTwist`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence.orbifoldBraidTwist`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.OrbifoldMappingClassStep`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence.OrbifoldAutEquiv`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence.orbifoldAutSetoid`.

## Main results

* Theorems under standard Lean axioms:
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.satisfiesRiemannHurwitz_of_hasGeometricSignature`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.not_exists_hasGeometricSignature_of_not_satisfiesRiemannHurwitz`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.not_exists_c2_spherical_two_two_of_one_le_genus`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.exists_riemannSurface_action_cyclic_baseCase`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.SphericalActionFamily.areTopologicallyEquivalent_iff_orderedBraidAutEquiv`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.orbifoldCommutatorProd_mul_prod_eq_of_step`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.orbifoldAutEquiv_zero_iff_braidAutEquiv`.
* Single canonical megatheorem and `@[megatheorem_corollary]` consequences:
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.nonempty_orbifoldActionFamily`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.exists_riemannSurface_action_of_isOrbifoldGeneratingVector`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.exists_riemannSurface_action_iff_satisfiesRiemannHurwitz`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.exists_orbifold_action_iff`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.nonempty_sphericalActionFamily`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.exists_spherical_action_of_hasSphericalType`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.exists_inequivalent_spherical_actions_of_not_braidAutEquiv`,
  * `PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence`
    `.exists_spherical_action_iff`.

## References

* A. Hurwitz (1891), *Ueber Riemann'sche Flächen mit gegebenen Verzweigungspunkten*, *Math. Ann.*
  **39**, 1--61, DOI `10.1007/bf01199469`.
* J. S. Birman (1974), *Braids, Links, and Mapping Class Groups*, Ann. of Math. Stud. **82**,
  Princeton Univ. Press, Theorems 4.3 and 4.5.
* H. Zieschang, E. Vogt, and H.-D. Coldewey (1980), *Surfaces and Planar Discontinuous Groups*,
  Lecture Notes in Math. **835**, Springer, Theorems 4.3.2 and 5.8.2,
  DOI `10.1007/bfb0089692`.
* S. A. Broughton (1991), *Classifying finite group actions on surfaces of low genus*, *J. Pure
  Appl. Algebra* **69**, no. 3, 233--270, Proposition 2.1,
  DOI `10.1016/0022-4049(91)90021-s`.
* R. Miranda (1995), *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Math. **5**,
  AMS, Ch. III §4, DOI `10.1090/gsm/005`.
* T. Breuer (2000), *Characters and Automorphism Groups of Compact Riemann Surfaces*, LMS Lecture
  Note Series **280**, Cambridge Univ. Press, Lemma 3.3.
-/

public section

noncomputable section

open scoped ContDiff Manifold PaperLib.Analysis.Complex.RiemannSurface

namespace PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence

open PaperLib.AlgebraicGeometry.Curves.SphericalCover
open PaperLib.Analysis.Complex.RiemannSurface
open PaperLib.GroupTheory.Braid.HurwitzAction
open TauCeti.RiemannSurface

universe u

/-! ### Section 1: Standard Lean Axioms Necessity, Cyclic Base Case, and Riemann--Hurwitz Sharpness
-/

section StandardLeanAxiomsNecessityAndWitnesses

/-- **Riemann--Hurwitz necessity for geometric signatures**: if a finite group `G` acts
holomorphically on a compact connected Hausdorff `C¹` Riemann surface `S` with geometric signature
`sig : OrbifoldSignature r`, then `(Nat.card G, TauCeti.surfaceGenus S, sig)` satisfies the rational
Riemann--Hurwitz equation. -/
theorem satisfiesRiemannHurwitz_of_hasGeometricSignature
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    {G : Type u} [Group G] [Finite G] {r : ℕ} {sig : OrbifoldSignature r}
    {ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)}
    (hsig : HasGeometricSignature ε sig.quotientGenus sig.branchOrders) :
    SatisfiesRiemannHurwitz (Nat.card G) (TauCeti.surfaceGenus S) sig := by
  obtain ⟨hinj, hg₀, hB⟩ := (hasGeometricSignature_iff _ _ _).mp hsig
  rw [satisfiesRiemannHurwitz_iff, sum_one_sub_one_div_eq_multiset_sum, ← hB, ← hg₀,
    ← natCard_actionSubgroup_of_injective hinj, actionQuotientGenus_def,
    actionBranchOrderMultiset_def]
  exact two_mul_surfaceGenus_sub_two_eq_quotient (actionSubgroup ε)

/-- **Riemann--Hurwitz obstruction (under standard Lean axioms)**: when `¬ SatisfiesRiemannHurwitz
  (Nat.card G) g sig`,
no compact connected Hausdorff `C¹` Riemann surface `S` of genus `g` admits a holomorphic `G`-action
with geometric signature `sig`. -/
theorem not_exists_hasGeometricSignature_of_not_satisfiesRiemannHurwitz
    {G : Type u} [Group G] [Finite G] {g r : ℕ} {sig : OrbifoldSignature r}
    (hnot : ¬ SatisfiesRiemannHurwitz (Nat.card G) g sig) :
    ¬ ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
        (_ : ConnectedSpace S) (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) 1 S)
        (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)),
        TauCeti.surfaceGenus S = g ∧
          HasGeometricSignature ε sig.quotientGenus sig.branchOrders := by
  rintro ⟨S, _, _, _, _, _, _, ε, rfl, hsig⟩
  exact hnot (satisfiesRiemannHurwitz_of_hasGeometricSignature hsig)

/-- **Sharpness (under standard Lean axioms) of Riemann--Hurwitz (`C₂` at `g ≥ 1`)**: although
  `Multiplicative (ZMod 2)`
admits the valid orbifold generating vector `sphereCyclicGenVec 2` for the spherical signature
`(0; 2, 2)`, for every `g ≥ 1` no compact connected Hausdorff `C¹` Riemann surface `S` of genus `g`
admits a holomorphic `Multiplicative (ZMod 2)`-action with geometric signature `(0; 2, 2)`. -/
theorem not_exists_c2_spherical_two_two_of_one_le_genus {g : ℕ} (hg : 1 ≤ g) :
    IsOrbifoldGeneratingVector (Multiplicative (ZMod 2))
        (sphereCyclicSignature (n := 2) (by decide)) Fin.elim0 Fin.elim0
        (sphereCyclicGenVec 2) ∧
      ¬ ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
          (_ : ConnectedSpace S) (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) 1 S)
          (ε : Multiplicative (ZMod 2) →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)),
          TauCeti.surfaceGenus S = g ∧
            HasGeometricSignature ε 0
              (sphereCyclicSignature (n := 2) (by decide)).branchOrders := by
  refine ⟨isOrbifoldGeneratingVector_sphereCyclicGenVec (by decide), ?_⟩
  refine not_exists_hasGeometricSignature_of_not_satisfiesRiemannHurwitz
    (sig := sphereCyclicSignature (n := 2) (by decide)) ?_
  rw [satisfiesRiemannHurwitz_iff, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    Fin.sum_univ_two]
  simp only [sphereCyclicSignature_quotientGenus, sphereCyclicSignature_branchOrders,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hgQ : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
  norm_num
  linarith [hgQ]

/-- **Cyclic base case (`n ≥ 2`) (under standard Lean axioms)**: for every `n ≥ 2`, `Multiplicative
  (ZMod n)` admits an
explicit compact connected Hausdorff `C¹` Riemann surface (`OnePoint ℂ`) of genus `0` and an
effective holomorphic action (`sphereCyclicAction n`) with geometric signature `(0; n, n)`. -/
theorem exists_riemannSurface_action_cyclic_baseCase {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ConnectedSpace S) (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) 1 S)
      (ε : Multiplicative (ZMod n) →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)),
      TauCeti.surfaceGenus S = 0 ∧
        HasGeometricSignature ε (sphereCyclicSignature hn).quotientGenus
          (sphereCyclicSignature hn).branchOrders :=
  ⟨OnePoint ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, sphereCyclicAction n, TauCeti.surfaceGenus_onePoint_complex,
    hasGeometricSignature_sphereCyclicAction hn⟩

end StandardLeanAxiomsNecessityAndWitnesses

/-! ### Section 2: Standard Lean Axioms Spherical Realization Interface -/

section SphericalActionFamilyInterface

/-- A **spherical action realization family** for a finite group `G`, target genus `g : ℕ`, and
ordered branch-order tuple `c : Fin r → ℕ`: assigns to every spherical generating vector
`γ : {γ : Fin r → G // HasSphericalType G c γ}` a compact connected Hausdorff `C¹` Riemann
surface `Carrier γ` of genus `g` and an effective holomorphic action `action γ` of geometric
signature `(0; c₁, ..., cᵣ)` such that every genus-`g` action of geometric signature `(0; c)` is
topologically equivalent to some `action γ`, and `action γ₁` is topologically equivalent to
`action γ₂` if and only if `BraidAutEquiv γ₁.1 γ₂.1`. -/
structure SphericalActionFamily (G : Type u) [Group G] [Finite G] (g : ℕ)
    {r : ℕ} (c : Fin r → ℕ) where
  /-- Underlying compact connected Riemann surface `S_γ` associated to `γ`. -/
  Carrier : {γ : Fin r → G // HasSphericalType G c γ} → Type
  /-- Topology on `Carrier γ`. -/
  [instTopologicalSpace : ∀ γ, TopologicalSpace (Carrier γ)]
  /-- Hausdorff separation on `Carrier γ`. -/
  [instT2Space : ∀ γ, T2Space (Carrier γ)]
  /-- Compactness of `Carrier γ`. -/
  [instCompactSpace : ∀ γ, CompactSpace (Carrier γ)]
  /-- Connectedness of `Carrier γ`. -/
  [instConnectedSpace : ∀ γ, ConnectedSpace (Carrier γ)]
  /-- Complex chart atlas on `Carrier γ`. -/
  [instChartedSpace : ∀ γ, ChartedSpace ℂ (Carrier γ)]
  /-- Holomorphic (`C¹` over `ℂ`) manifold structure on `Carrier γ`. -/
  [instIsManifold : ∀ γ, IsManifold 𝓘(ℂ) 1 (Carrier γ)]
  /-- Effective holomorphic `G`-action `ε_γ` on `Carrier γ`. -/
  action : ∀ γ, G →* (Carrier γ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Carrier γ)
  /-- Every `Carrier γ` has homological genus `g`. -/
  surfaceGenus_eq : ∀ γ, TauCeti.surfaceGenus (Carrier γ) = g
  /-- Every `action γ` has spherical geometric signature `(0; c)`. -/
  hasGeometricSignature : ∀ γ, HasGeometricSignature (action γ) 0 c
  /-- Every genus-`g` compact connected Hausdorff `C¹` Riemann surface action of geometric signature
  `(0; c)` is topologically equivalent to `action γ` for some spherical generating vector `γ`. -/
  exists_areTopologicallyEquivalent :
    ∀ (S' : Type) [TopologicalSpace S'] [T2Space S'] [CompactSpace S'] [ConnectedSpace S']
      [ChartedSpace ℂ S'] [IsManifold 𝓘(ℂ) 1 S'] (ε' : G →* (S' ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')),
      TauCeti.surfaceGenus S' = g → HasGeometricSignature ε' 0 c →
      ∃ γ : {γ : Fin r → G // HasSphericalType G c γ},
        AreTopologicallyEquivalent ε' (action γ)
  /-- Two realized actions `action γ₁` and `action γ₂` are topologically equivalent if and only if
  `γ₁.1` and `γ₂.1` lie in the same `(MulAut G × BraidGroup r)`-orbit. -/
  areTopologicallyEquivalent_iff :
    ∀ γ₁ γ₂ : {γ : Fin r → G // HasSphericalType G c γ},
      AreTopologicallyEquivalent (action γ₁) (action γ₂) ↔ BraidAutEquiv γ₁.1 γ₂.1

attribute [instance] SphericalActionFamily.instTopologicalSpace
  SphericalActionFamily.instT2Space SphericalActionFamily.instCompactSpace
  SphericalActionFamily.instConnectedSpace SphericalActionFamily.instChartedSpace
  SphericalActionFamily.instIsManifold

namespace SphericalActionFamily

section SubtypeSetoids

variable (G : Type u) [Group G] {r : ℕ} (c : Fin r → ℕ)

/-- `Setoid` on `{γ : Fin r → G // HasSphericalType G c γ}` induced by `BraidAutEquiv`. -/
def braidAutSubtypeSetoid :
    Setoid {γ : Fin r → G // HasSphericalType G c γ} where
  r γ₁ γ₂ := BraidAutEquiv γ₁.1 γ₂.1
  iseqv := ⟨fun _ ↦ BraidAutEquiv.refl _, fun h ↦ h.symm, fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

/-- Relation characterization for `braidAutSubtypeSetoid`. -/
@[simp, grind =]
theorem braidAutSubtypeSetoid_rel
    (γ₁ γ₂ : {γ : Fin r → G // HasSphericalType G c γ}) :
    braidAutSubtypeSetoid G c γ₁ γ₂ ↔ BraidAutEquiv γ₁.1 γ₂.1 := Iff.rfl

/-- `Setoid` on `{γ : Fin r → G // HasSphericalType G c γ}` induced by
`OrderedBraidAutEquiv c`. -/
def orderedBraidAutSubtypeSetoid :
    Setoid {γ : Fin r → G // HasSphericalType G c γ} where
  r γ₁ γ₂ := OrderedBraidAutEquiv c γ₁.1 γ₂.1
  iseqv := ⟨fun _ ↦ OrderedBraidAutEquiv.refl c _, fun h ↦ h.symm, fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

/-- Relation characterization for `orderedBraidAutSubtypeSetoid`. -/
@[simp, grind =]
theorem orderedBraidAutSubtypeSetoid_rel
    (γ₁ γ₂ : {γ : Fin r → G // HasSphericalType G c γ}) :
    orderedBraidAutSubtypeSetoid G c γ₁ γ₂ ↔ OrderedBraidAutEquiv c γ₁.1 γ₂.1 := Iff.rfl

end SubtypeSetoids

section FamilyLemmas

variable {G : Type u} [Group G] [Finite G] {g r : ℕ} {c : Fin r → ℕ}

/-- Every `action γ` in a `SphericalActionFamily` is injective (effective). -/
theorem action_injective (F : SphericalActionFamily G g c)
    (γ : {γ : Fin r → G // HasSphericalType G c γ}) :
    Function.Injective (F.action γ) :=
  ((hasGeometricSignature_iff _ _ _).mp (F.hasGeometricSignature γ)).1

/-- On a `SphericalActionFamily G g c`, topological equivalence between `F.action γ₁` and
`F.action γ₂` is equivalent to ordered braid-automorphism equivalence `OrderedBraidAutEquiv c`. -/
theorem areTopologicallyEquivalent_iff_orderedBraidAutEquiv
    (F : SphericalActionFamily G g c)
    (γ₁ γ₂ : {γ : Fin r → G // HasSphericalType G c γ}) :
    AreTopologicallyEquivalent (F.action γ₁) (F.action γ₂) ↔
      OrderedBraidAutEquiv c γ₁.1 γ₂.1 :=
  (F.areTopologicallyEquivalent_iff γ₁ γ₂).trans
    (orderedBraidAutEquiv_iff_braidAutEquiv
      ((hasSphericalType_iff G c γ₁.1).mp γ₁.2).2
      ((hasSphericalType_iff G c γ₂.1).mp γ₂.2).2).symm

/-- `Setoid` on `{γ : Fin r → G // HasSphericalType G c γ}` induced by topological equivalence
of `F.action`. -/
def topologicalSetoid (F : SphericalActionFamily G g c) :
    Setoid {γ : Fin r → G // HasSphericalType G c γ} where
  r γ₁ γ₂ := AreTopologicallyEquivalent (F.action γ₁) (F.action γ₂)
  iseqv := ⟨fun γ ↦ AreTopologicallyEquivalent.refl (F.action γ),
    fun h ↦ h.symm, fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

/-- Relation characterization for `SphericalActionFamily.topologicalSetoid`. -/
@[simp]
theorem topologicalSetoid_rel (F : SphericalActionFamily G g c)
    (γ₁ γ₂ : {γ : Fin r → G // HasSphericalType G c γ}) :
    F.topologicalSetoid γ₁ γ₂ ↔ AreTopologicallyEquivalent (F.action γ₁) (F.action γ₂) := Iff.rfl

/-- Canonical bijection between topological equivalence classes of `F.action` and
`(MulAut G × BraidGroup r)`-orbits on `{γ : Fin r → G // HasSphericalType G c γ}`. -/
def quotientEquivBraidAut (F : SphericalActionFamily G g c) :
    Quotient F.topologicalSetoid ≃ Quotient (braidAutSubtypeSetoid G c) where
  toFun := Quotient.map' id fun γ₁ γ₂ h ↦ (F.areTopologicallyEquivalent_iff γ₁ γ₂).mp h
  invFun := Quotient.map' id fun γ₁ γ₂ h ↦ (F.areTopologicallyEquivalent_iff γ₁ γ₂).mpr h
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl

/-- `quotientEquivBraidAut` maps the topological class of `γ` to its `BraidAutEquiv` class. -/
@[simp, grind =]
theorem quotientEquivBraidAut_mk (F : SphericalActionFamily G g c)
    (γ : {γ : Fin r → G // HasSphericalType G c γ}) :
    F.quotientEquivBraidAut (Quotient.mk'' γ : Quotient F.topologicalSetoid) =
      (Quotient.mk'' γ : Quotient (braidAutSubtypeSetoid G c)) := by rfl

/-- The inverse of `quotientEquivBraidAut` maps the `BraidAutEquiv` class of `γ` to its topological
class. -/
@[simp, grind =]
theorem quotientEquivBraidAut_symm_mk (F : SphericalActionFamily G g c)
    (γ : {γ : Fin r → G // HasSphericalType G c γ}) :
    F.quotientEquivBraidAut.symm (Quotient.mk'' γ : Quotient (braidAutSubtypeSetoid G c)) =
      (Quotient.mk'' γ : Quotient F.topologicalSetoid) := by rfl

/-- Canonical bijection between topological equivalence classes of `F.action` and
`(MulAut G × signatureStabilizerBraid c)`-orbits on
`{γ : Fin r → G // HasSphericalType G c γ}`. -/
def quotientEquivOrderedBraidAut (F : SphericalActionFamily G g c) :
    Quotient F.topologicalSetoid ≃ Quotient (orderedBraidAutSubtypeSetoid G c) where
  toFun := Quotient.map' id fun γ₁ γ₂ h ↦
    (F.areTopologicallyEquivalent_iff_orderedBraidAutEquiv γ₁ γ₂).mp h
  invFun := Quotient.map' id fun γ₁ γ₂ h ↦
    (F.areTopologicallyEquivalent_iff_orderedBraidAutEquiv γ₁ γ₂).mpr h
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl

/-- `quotientEquivOrderedBraidAut` maps the topological class of `γ` to its `OrderedBraidAutEquiv`
class. -/
@[simp, grind =]
theorem quotientEquivOrderedBraidAut_mk (F : SphericalActionFamily G g c)
    (γ : {γ : Fin r → G // HasSphericalType G c γ}) :
    F.quotientEquivOrderedBraidAut (Quotient.mk'' γ : Quotient F.topologicalSetoid) =
      (Quotient.mk'' γ : Quotient (orderedBraidAutSubtypeSetoid G c)) := by rfl

/-- The inverse of `quotientEquivOrderedBraidAut` maps the `OrderedBraidAutEquiv` class of `γ` to
its topological class. -/
@[simp, grind =]
theorem quotientEquivOrderedBraidAut_symm_mk (F : SphericalActionFamily G g c)
    (γ : {γ : Fin r → G // HasSphericalType G c γ}) :
    F.quotientEquivOrderedBraidAut.symm
        (Quotient.mk'' γ : Quotient (orderedBraidAutSubtypeSetoid G c)) =
      (Quotient.mk'' γ : Quotient F.topologicalSetoid) := by rfl

end FamilyLemmas

end SphericalActionFamily

end SphericalActionFamilyInterface

/-! ### Section 3: General-Genus Mapping-Class Monodromy Equivalence and Realization Family -/

section OrbifoldActionFamilyInterface

/-- Elementary positive meridian Dehn twist on handle `i : Fin g₀`, updating `β i ↦ β i * α i`
while fixing `α`, all other coordinates of `β`, and `γ`. -/
def orbifoldMeridianTwist {G : Type*} [Group G] {g₀ r : ℕ} (i : Fin g₀)
    (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
    (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G) :=
  (v.1, fun k ↦ if k = i then v.2.1 i * v.1 i else v.2.1 k, v.2.2)

/-- Definitional equation for `orbifoldMeridianTwist`. -/
theorem orbifoldMeridianTwist_def {G : Type*} [Group G] {g₀ r : ℕ} (i : Fin g₀)
    (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
    orbifoldMeridianTwist i v =
      (v.1, fun k ↦ if k = i then v.2.1 i * v.1 i else v.2.1 k, v.2.2) := by rfl

/-- Elementary positive longitude Dehn twist on handle `i : Fin g₀`, updating `α i ↦ α i * β i`
while fixing all other coordinates of `α`, `β`, and `γ`. -/
def orbifoldLongitudeTwist {G : Type*} [Group G] {g₀ r : ℕ} (i : Fin g₀)
    (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
    (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G) :=
  (fun k ↦ if k = i then v.1 i * v.2.1 i else v.1 k, v.2.1, v.2.2)

/-- Definitional equation for `orbifoldLongitudeTwist`. -/
theorem orbifoldLongitudeTwist_def {G : Type*} [Group G] {g₀ r : ℕ} (i : Fin g₀)
    (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
    orbifoldLongitudeTwist i v =
      (fun k ↦ if k = i then v.1 i * v.2.1 i else v.1 k, v.2.1, v.2.2) := by rfl

/-- Elementary Lickorish inter-handle chain Dehn twist linking handles `i` and `i + 1`
(`i : Fin (g₀ - 1)`) along `z = βᵢ αᵢ⁻¹ βᵢ⁻¹ αᵢ₊₁`. -/
def orbifoldChainTwist {G : Type*} [Group G] {g₀ r : ℕ} (i : Fin (g₀ - 1))
    (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
    (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G) :=
  let i₀ : Fin g₀ := ⟨i.1, by omega⟩
  let i₁ : Fin g₀ := ⟨i.1 + 1, by omega⟩
  let z : G := v.2.1 i₀ * (v.1 i₀)⁻¹ * (v.2.1 i₀)⁻¹ * v.1 i₁
  (fun k ↦ if k = i₁ then z * v.1 i₁ * z⁻¹ else v.1 k,
   fun k ↦ if k = i₀ then z * v.2.1 i₀ else if k = i₁ then v.2.1 i₁ * z⁻¹ else v.2.1 k,
   v.2.2)

/-- Definitional equation for `orbifoldChainTwist`. -/
theorem orbifoldChainTwist_def {G : Type*} [Group G] {g₀ r : ℕ} (i : Fin (g₀ - 1))
    (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
    orbifoldChainTwist i v =
      let i₀ : Fin g₀ := ⟨i.1, by omega⟩
      let i₁ : Fin g₀ := ⟨i.1 + 1, by omega⟩
      let z : G := v.2.1 i₀ * (v.1 i₀)⁻¹ * (v.2.1 i₀)⁻¹ * v.1 i₁
      (fun k ↦ if k = i₁ then z * v.1 i₁ * z⁻¹ else v.1 k,
       fun k ↦ if k = i₀ then z * v.2.1 i₀ else if k = i₁ then v.2.1 i₁ * z⁻¹ else v.2.1 k,
       v.2.2) := by rfl

/-- Elementary handle-puncture Dehn twist linking the last handle `g₀ - 1` and first puncture `0`
(`0 < g₀`, `0 < r`) along `d = (β_{g₀-1})⁻¹ * γ₀`. -/
def orbifoldPunctureTwist {G : Type*} [Group G] {g₀ r : ℕ} (hg₀ : 0 < g₀) (hr : 0 < r)
    (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
    (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G) :=
  let m : Fin g₀ := ⟨g₀ - 1, by omega⟩
  let p₀ : Fin r := ⟨0, hr⟩
  let d : G := (v.2.1 m)⁻¹ * v.2.2 p₀
  (fun k ↦ if k = m then v.1 m * d⁻¹ else v.1 k,
   fun k ↦ if k = m then d * v.2.1 m * d⁻¹ else v.2.1 k,
   fun j ↦ if j = p₀ then d * v.2.2 p₀ * d⁻¹ else v.2.2 j)

/-- Definitional equation for `orbifoldPunctureTwist`. -/
theorem orbifoldPunctureTwist_def {G : Type*} [Group G] {g₀ r : ℕ} (hg₀ : 0 < g₀) (hr : 0 < r)
    (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
    orbifoldPunctureTwist hg₀ hr v =
      let m : Fin g₀ := ⟨g₀ - 1, by omega⟩
      let p₀ : Fin r := ⟨0, hr⟩
      let d : G := (v.2.1 m)⁻¹ * v.2.2 p₀
      (fun k ↦ if k = m then v.1 m * d⁻¹ else v.1 k,
       fun k ↦ if k = m then d * v.2.1 m * d⁻¹ else v.2.1 k,
       fun j ↦ if j = p₀ then d * v.2.2 p₀ * d⁻¹ else v.2.2 j) := by rfl

/-- Elementary Hurwitz braid twist `σ_k` (`k : Fin (r - 1)`) acting on the puncture tuple `γ`
while fixing `α` and `β`. -/
def orbifoldBraidTwist {G : Type*} [Group G] {g₀ r : ℕ} (k : Fin (r - 1))
    (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
    (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G) :=
  (v.1, v.2.1, hurwitzGenFun k v.2.2)

/-- Definitional equation for `orbifoldBraidTwist`. -/
theorem orbifoldBraidTwist_def {G : Type*} [Group G] {g₀ r : ℕ} (k : Fin (r - 1))
    (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
    orbifoldBraidTwist k v = (v.1, v.2.1, hurwitzGenFun k v.2.2) := by rfl

/-- Single elementary Lickorish--Humphries--Birman--Hurwitz generator step of the oriented
punctured-surface mapping class group $\mathrm{Mod}^+(\Sigma_{g_0, r})$ acting on orbifold
monodromy tuples `(α, β, γ) : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)`. -/
inductive OrbifoldMappingClassStep {G : Type*} [Group G] {g₀ r : ℕ} :
    ((Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) →
    ((Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) → Prop
  /-- Positive meridian Dehn twist on handle `i : Fin g₀`. -/
  | meridian (i : Fin g₀) (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
      OrbifoldMappingClassStep v (orbifoldMeridianTwist i v)
  /-- Positive longitude Dehn twist on handle `i : Fin g₀`. -/
  | longitude (i : Fin g₀) (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
      OrbifoldMappingClassStep v (orbifoldLongitudeTwist i v)
  /-- Lickorish inter-handle chain Dehn twist linking handles `i` and `i + 1`. -/
  | chain (i : Fin (g₀ - 1)) (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
      OrbifoldMappingClassStep v (orbifoldChainTwist i v)
  /-- Handle-puncture Dehn twist linking handle `g₀ - 1` and puncture `0`. -/
  | puncture (hg₀ : 0 < g₀) (hr : 0 < r)
      (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
      OrbifoldMappingClassStep v (orbifoldPunctureTwist hg₀ hr v)
  /-- Elementary Hurwitz braid twist `σ_k` on adjacent punctures `k` and `k + 1`. -/
  | braid (k : Fin (r - 1)) (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
      OrbifoldMappingClassStep v (orbifoldBraidTwist k v)

private def mapOrbifoldTuple {G H : Type*} (φ : G → H) {g₀ r : ℕ}
    (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
    (Fin g₀ → H) × (Fin g₀ → H) × (Fin r → H) :=
  (φ ∘ v.1, φ ∘ v.2.1, φ ∘ v.2.2)

private lemma orbifoldMappingClassStep_map_hom {G H : Type*} [Group G] [Group H] (φ : G →* H)
    {g₀ r : ℕ} {u w : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)}
    (h : OrbifoldMappingClassStep u w) :
    OrbifoldMappingClassStep (mapOrbifoldTuple φ u) (mapOrbifoldTuple φ w) := by
  cases h with
  | meridian i =>
    have heq : mapOrbifoldTuple φ (orbifoldMeridianTwist i u) =
        orbifoldMeridianTwist i (mapOrbifoldTuple φ u) := by
      ext k <;> simp only [mapOrbifoldTuple, orbifoldMeridianTwist_def, Function.comp_apply]
      split_ifs <;> simp [map_mul]
    rw [heq]
    exact .meridian i _
  | longitude i =>
    have heq : mapOrbifoldTuple φ (orbifoldLongitudeTwist i u) =
        orbifoldLongitudeTwist i (mapOrbifoldTuple φ u) := by
      ext k <;> simp only [mapOrbifoldTuple, orbifoldLongitudeTwist_def, Function.comp_apply]
      split_ifs <;> simp [map_mul]
    rw [heq]
    exact .longitude i _
  | chain i =>
    have heq : mapOrbifoldTuple φ (orbifoldChainTwist i u) =
        orbifoldChainTwist i (mapOrbifoldTuple φ u) := by
      ext k <;> simp only [mapOrbifoldTuple, orbifoldChainTwist_def, Function.comp_apply]
      · split_ifs <;> simp [map_mul, map_inv]
      · split_ifs <;> simp [map_mul, map_inv]
    rw [heq]
    exact .chain i _
  | puncture hg₀ hr =>
    have heq : mapOrbifoldTuple φ (orbifoldPunctureTwist hg₀ hr u) =
        orbifoldPunctureTwist hg₀ hr (mapOrbifoldTuple φ u) := by
      ext k <;> simp only [mapOrbifoldTuple, orbifoldPunctureTwist_def, Function.comp_apply]
      · split_ifs <;> simp [map_mul, map_inv]
      · split_ifs <;> simp [map_mul, map_inv]
      · split_ifs <;> simp [map_mul, map_inv]
    rw [heq]
    exact .puncture hg₀ hr _
  | braid k =>
    have heq : mapOrbifoldTuple φ (orbifoldBraidTwist k u) =
        orbifoldBraidTwist k (mapOrbifoldTuple φ u) := by
      ext j <;> simp only [mapOrbifoldTuple, orbifoldBraidTwist_def, Function.comp_apply,
        hurwitzGenFun_def]
      split_ifs <;> simp [map_mul, map_inv]
    rw [heq]
    exact .braid k _

private lemma eqvGen_orbifoldMappingClassStep_map_hom {G H : Type*} [Group G] [Group H]
    (φ : G →* H) {g₀ r : ℕ} {u w : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)}
    (h : Relation.EqvGen OrbifoldMappingClassStep u w) :
    Relation.EqvGen OrbifoldMappingClassStep (mapOrbifoldTuple φ u) (mapOrbifoldTuple φ w) := by
  induction h with
  | rel x y hs => exact .rel _ _ (orbifoldMappingClassStep_map_hom φ hs)
  | refl x => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Two general-genus orbifold monodromy tuples `v₁, v₂ : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)`
are **mapping-class--automorphism equivalent** (`OrbifoldAutEquiv`) if some group automorphism
`σ : MulAut G` carries `v₁` into the `OrbifoldMappingClassStep` equivalence class of `v₂`. -/
def OrbifoldAutEquiv {G : Type*} [Group G] {g₀ r : ℕ}
    (v₁ v₂ : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) : Prop :=
  ∃ σ : MulAut G,
    Relation.EqvGen OrbifoldMappingClassStep (σ ∘ v₁.1, σ ∘ v₁.2.1, σ ∘ v₁.2.2) v₂

/-- Definitional equation for `OrbifoldAutEquiv`. -/
theorem orbifoldAutEquiv_def {G : Type*} [Group G] {g₀ r : ℕ}
    (v₁ v₂ : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
    OrbifoldAutEquiv v₁ v₂ =
      ∃ σ : MulAut G,
        Relation.EqvGen OrbifoldMappingClassStep (σ ∘ v₁.1, σ ∘ v₁.2.1, σ ∘ v₁.2.2) v₂ := by rfl

/-- Unfolded characterization of `OrbifoldAutEquiv`. -/
@[grind =]
theorem orbifoldAutEquiv_iff {G : Type*} [Group G] {g₀ r : ℕ}
    (v₁ v₂ : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :
    OrbifoldAutEquiv v₁ v₂ ↔
      ∃ σ : MulAut G,
        Relation.EqvGen OrbifoldMappingClassStep (σ ∘ v₁.1, σ ∘ v₁.2.1, σ ∘ v₁.2.2) v₂ := by rfl

/-- `OrbifoldAutEquiv` is reflexive. -/
@[refl]
theorem OrbifoldAutEquiv.refl {G : Type*} [Group G] {g₀ r : ℕ}
    (v : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) : OrbifoldAutEquiv v v :=
  ⟨1, .refl v⟩

/-- `OrbifoldAutEquiv` is symmetric. -/
@[symm]
theorem OrbifoldAutEquiv.symm {G : Type*} [Group G] {g₀ r : ℕ}
    {v₁ v₂ : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)} (h : OrbifoldAutEquiv v₁ v₂) :
    OrbifoldAutEquiv v₂ v₁ := by
  obtain ⟨σ, heqv⟩ := h
  refine ⟨σ⁻¹, ?_⟩
  have hmap := eqvGen_orbifoldMappingClassStep_map_hom (σ⁻¹ : MulAut G).toMonoidHom heqv
  have hcancel : mapOrbifoldTuple (σ⁻¹ : MulAut G).toMonoidHom (σ ∘ v₁.1, σ ∘ v₁.2.1, σ ∘ v₁.2.2) =
      v₁ := by
    ext k <;> simp [mapOrbifoldTuple]
  rw [hcancel] at hmap
  exact hmap.symm

/-- `OrbifoldAutEquiv` is transitive. -/
@[trans]
theorem OrbifoldAutEquiv.trans {G : Type*} [Group G] {g₀ r : ℕ}
    {v₁ v₂ v₃ : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)}
    (h₁₂ : OrbifoldAutEquiv v₁ v₂) (h₂₃ : OrbifoldAutEquiv v₂ v₃) :
    OrbifoldAutEquiv v₁ v₃ := by
  obtain ⟨σ₁, heqv₁⟩ := h₁₂
  obtain ⟨σ₂, heqv₂⟩ := h₂₃
  refine ⟨σ₂ * σ₁, ?_⟩
  have hmap := eqvGen_orbifoldMappingClassStep_map_hom σ₂.toMonoidHom heqv₁
  have hcomp : mapOrbifoldTuple σ₂.toMonoidHom (σ₁ ∘ v₁.1, σ₁ ∘ v₁.2.1, σ₁ ∘ v₁.2.2) =
      (⇑(σ₂ * σ₁) ∘ v₁.1, ⇑(σ₂ * σ₁) ∘ v₁.2.1, ⇑(σ₂ * σ₁) ∘ v₁.2.2) := by
    ext k <;> simp [mapOrbifoldTuple]
  have hcomp₂ : mapOrbifoldTuple σ₂.toMonoidHom v₂ =
      (⇑σ₂ ∘ v₂.1, ⇑σ₂ ∘ v₂.2.1, ⇑σ₂ ∘ v₂.2.2) := rfl
  rw [hcomp, hcomp₂] at hmap
  exact Relation.EqvGen.trans _ _ _ hmap heqv₂

/-- `OrbifoldAutEquiv` is an equivalence relation on `(Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)`. -/
theorem equivalence_orbifoldAutEquiv (G : Type*) [Group G] (g₀ r : ℕ) :
    Equivalence (OrbifoldAutEquiv (G := G) (g₀ := g₀) (r := r)) :=
  ⟨OrbifoldAutEquiv.refl, OrbifoldAutEquiv.symm, OrbifoldAutEquiv.trans⟩

/-- Canonical `Setoid` on `(Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)` induced by
`OrbifoldAutEquiv`. -/
def orbifoldAutSetoid (G : Type*) [Group G] (g₀ r : ℕ) :
    Setoid ((Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)) :=
  ⟨OrbifoldAutEquiv, equivalence_orbifoldAutEquiv G g₀ r⟩

private lemma list_ofFn_prod_pair_congr {G : Type*} [Monoid G] :
    ∀ {g₀ : ℕ} (f₁ f₂ : Fin g₀ → G) (m : ℕ) (hm : m + 1 < g₀),
      (∀ k : Fin g₀, k.1 ≠ m → k.1 ≠ m + 1 → f₁ k = f₂ k) →
      f₁ ⟨m, by omega⟩ * f₁ ⟨m + 1, hm⟩ = f₂ ⟨m, by omega⟩ * f₂ ⟨m + 1, hm⟩ →
      (List.ofFn f₁).prod = (List.ofFn f₂).prod
  | 0, _, _, _, hm, _, _ => absurd hm (by omega)
  | 1, _, _, _, hm, _, _ => absurd hm (by omega)
  | n + 2, f₁, f₂, 0, _, hne, hpair => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    have htail : (List.ofFn fun i : Fin n ↦ f₁ i.succ.succ) =
        List.ofFn fun i : Fin n ↦ f₂ i.succ.succ :=
      congrArg List.ofFn (funext fun i ↦ hne i.succ.succ (by simp) (by simp))
    rw [htail, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) hpair
  | n + 2, f₁, f₂, m + 1, hm, hne, hpair => by
    rw [List.ofFn_succ (n := n + 1), List.prod_cons,
      List.ofFn_succ (n := n + 1), List.prod_cons,
      hne 0 (by simp) (by simp)]
    refine congrArg (f₂ 0 * ·) (list_ofFn_prod_pair_congr (fun i ↦ f₁ i.succ)
      (fun i ↦ f₂ i.succ) m (by omega) (fun k hk₁ hk₂ ↦ ?_) hpair)
    exact hne k.succ (by simpa [Fin.val_succ] using hk₁) (by simpa [Fin.val_succ] using hk₂)

private lemma list_ofFn_prod_succ_last {G : Type*} [Monoid G] :
    ∀ (n : ℕ) (f : Fin (n + 1) → G),
      (List.ofFn f).prod = (List.ofFn fun i : Fin n ↦ f i.castSucc).prod * f (Fin.last n)
  | 0, f => by simp [List.ofFn_succ]
  | n + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, list_ofFn_prod_succ_last n (fun i ↦ f i.succ),
      List.ofFn_succ, List.prod_cons, mul_assoc]
    rfl

/-- **Boundary-relation invariance under `OrbifoldMappingClassStep`**: every Lickorish--Humphries--
Birman--Hurwitz elementary generator step preserves the total surface word
`orbifoldCommutatorProd α β * (List.ofFn γ).prod` identically in any group `G`. -/
theorem orbifoldCommutatorProd_mul_prod_eq_of_step {G : Type*} [Group G] {g₀ r : ℕ}
    {u w : (Fin g₀ → G) × (Fin g₀ → G) × (Fin r → G)}
    (h : OrbifoldMappingClassStep u w) :
    orbifoldCommutatorProd w.1 w.2.1 * (List.ofFn w.2.2).prod =
      orbifoldCommutatorProd u.1 u.2.1 * (List.ofFn u.2.2).prod := by
  cases h with
  | meridian i =>
    refine congrArg (· * (List.ofFn u.2.2).prod) ?_
    rw [orbifoldCommutatorProd_def, orbifoldCommutatorProd_def]
    refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
    simp only [orbifoldMeridianTwist_def]
    split_ifs with hk
    · subst hk; group
    · rfl
  | longitude i =>
    refine congrArg (· * (List.ofFn u.2.2).prod) ?_
    rw [orbifoldCommutatorProd_def, orbifoldCommutatorProd_def]
    refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
    simp only [orbifoldLongitudeTwist_def]
    split_ifs with hk
    · subst hk; group
    · rfl
  | chain i =>
    refine congrArg (· * (List.ofFn u.2.2).prod) ?_
    rw [orbifoldCommutatorProd_def, orbifoldCommutatorProd_def]
    refine list_ofFn_prod_pair_congr _ _ i.1 (by omega) (fun k hk₀ hk₁ ↦ ?_) ?_
    · have hne₀ : k ≠ ⟨i.1, by omega⟩ := fun h ↦ hk₀ (congrArg Fin.val h)
      have hne₁ : k ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ hk₁ (congrArg Fin.val h)
      simp [orbifoldChainTwist_def, hne₀, hne₁]
    · have h01 : (⟨i.1, by omega⟩ : Fin g₀) ≠ ⟨i.1 + 1, by omega⟩ :=
        ne_of_apply_ne Fin.val (by simp)
      have h10 : (⟨i.1 + 1, by omega⟩ : Fin g₀) ≠ ⟨i.1, by omega⟩ := h01.symm
      simp only [orbifoldChainTwist_def, ↓reduceIte, h01, h10]
      group
  | puncture hg₀ hr =>
    rcases g₀ with _ | n
    · exact absurd hg₀ (Nat.not_lt_zero 0)
    rcases r with _ | l
    · exact absurd hr (Nat.not_lt_zero 0)
    rw [orbifoldCommutatorProd_def, orbifoldCommutatorProd_def,
      list_ofFn_prod_succ_last n, list_ofFn_prod_succ_last n,
      List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    have hinit : (List.ofFn fun i : Fin n ↦
          (orbifoldPunctureTwist hg₀ hr u).1 i.castSucc *
            (orbifoldPunctureTwist hg₀ hr u).2.1 i.castSucc *
            ((orbifoldPunctureTwist hg₀ hr u).1 i.castSucc)⁻¹ *
            ((orbifoldPunctureTwist hg₀ hr u).2.1 i.castSucc)⁻¹) =
        List.ofFn fun i : Fin n ↦
          u.1 i.castSucc * u.2.1 i.castSucc * (u.1 i.castSucc)⁻¹ * (u.2.1 i.castSucc)⁻¹ := by
      refine congrArg List.ofFn (funext fun i ↦ ?_)
      have hne : i.castSucc ≠ (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) :=
        ne_of_apply_ne Fin.val (by simp; omega)
      rw [orbifoldPunctureTwist_def]
      simp only [hne, ↓reduceIte]
    have htail : (List.ofFn fun j : Fin l ↦ (orbifoldPunctureTwist hg₀ hr u).2.2 j.succ) =
        List.ofFn fun j : Fin l ↦ u.2.2 j.succ := by
      refine congrArg List.ofFn (funext fun j ↦ ?_)
      have hne : j.succ ≠ (⟨0, hr⟩ : Fin (l + 1)) :=
        ne_of_apply_ne Fin.val (by simp)
      rw [orbifoldPunctureTwist_def]
      simp only [hne, ↓reduceIte]
    let pre : G := (List.ofFn fun i : Fin n ↦
      u.1 i.castSucc * u.2.1 i.castSucc * (u.1 i.castSucc)⁻¹ * (u.2.1 i.castSucc)⁻¹).prod
    let suf : G := (List.ofFn fun j : Fin l ↦ u.2.2 j.succ).prod
    change ((List.ofFn _).prod * _) * (_ * (List.ofFn _).prod) =
      (pre * _) * (u.2.2 0 * suf)
    rw [hinit, htail]
    change (pre * _) * (_ * suf) = (pre * _) * (u.2.2 0 * suf)
    rw [mul_assoc pre _ (_ * suf), mul_assoc pre _ (u.2.2 0 * suf),
      ← mul_assoc _ _ suf, ← mul_assoc _ (u.2.2 0) suf]
    refine congrArg (fun x ↦ pre * (x * suf)) ?_
    have hlast : Fin.last n = (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) := Fin.ext (by simp)
    have hzero : (0 : Fin (l + 1)) = ⟨0, hr⟩ := rfl
    rw [orbifoldPunctureTwist_def]
    simp only [hlast, hzero, ↓reduceIte]
    group
  | braid k =>
    rw [orbifoldBraidTwist_def, ← monodromyProd_def, ← monodromyProd_def,
      ← hurwitzHom_sigma_apply, monodromyProd_hurwitzHom]

/-- **Spherical specialization of `OrbifoldAutEquiv` (`g₀ = 0`)**: at quotient genus `0`,
`OrbifoldAutEquiv` on `(Fin 0 → G) × (Fin 0 → G) × (Fin r → G)` coincides with `BraidAutEquiv` on
`Fin r → G`. -/
theorem orbifoldAutEquiv_zero_iff_braidAutEquiv {G : Type*} [Group G] {r : ℕ}
    (α₁ β₁ α₂ β₂ : Fin 0 → G) (γ₁ γ₂ : Fin r → G) :
    OrbifoldAutEquiv (α₁, β₁, γ₁) (α₂, β₂, γ₂) ↔ BraidAutEquiv γ₁ γ₂ := by
  rw [orbifoldAutEquiv_iff, braidAutEquiv_iff_exists_mulAut_hurwitzEquiv]
  refine exists_congr fun σ ↦ ?_
  rw [hurwitzEquiv_iff_eqvGen]
  constructor
  · intro heqv
    have key : ∀ u w : (Fin 0 → G) × (Fin 0 → G) × (Fin r → G),
        Relation.EqvGen OrbifoldMappingClassStep u w →
          Relation.EqvGen HurwitzGeneratorStep u.2.2 w.2.2 := by
      intro u w h
      induction h with
      | rel x y hs =>
        cases hs with
        | meridian i => exact i.elim0
        | longitude i => exact i.elim0
        | chain i => exact i.elim0
        | puncture hg₀ => exact absurd hg₀ (Nat.not_lt_zero 0)
        | braid k => exact .rel _ _ (.sigma k x.2.2)
      | refl x => exact .refl x.2.2
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    exact key _ _ heqv
  · intro hhur
    have hα : σ ∘ α₁ = α₂ := Subsingleton.elim _ _
    have hβ : σ ∘ β₁ = β₂ := Subsingleton.elim _ _
    rw [hα, hβ]
    have key : ∀ t₁ t₂ : Fin r → G,
        Relation.EqvGen HurwitzGeneratorStep t₁ t₂ →
          Relation.EqvGen OrbifoldMappingClassStep (α₂, β₂, t₁) (α₂, β₂, t₂) := by
      intro t₁ t₂ h
      induction h with
      | rel x _ hs =>
        cases hs with
        | sigma k => exact .rel _ _ (.braid k (α₂, β₂, x))
        | invSigma k =>
          have hstep : Relation.EqvGen OrbifoldMappingClassStep
              (α₂, β₂, hurwitzGenInvFun k x)
              (orbifoldBraidTwist k (α₂, β₂, hurwitzGenInvFun k x)) :=
            .rel _ _ (.braid k (α₂, β₂, hurwitzGenInvFun k x))
          rw [orbifoldBraidTwist_def, hurwitzGenFun_hurwitzGenInvFun] at hstep
          exact hstep.symm
      | refl x => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    exact key _ _ hhur

/-- An **orbifold action realization family** for a finite group `G`, target genus `g : ℕ`, and
orbifold signature `sig : OrbifoldSignature r` of arbitrary quotient genus `sig.quotientGenus : ℕ`:
assigns to every orbifold generating vector
`v : {v : (Fin sig.quotientGenus → G) × (Fin sig.quotientGenus → G) × (Fin r → G) //
  IsOrbifoldGeneratingVector G sig v.1 v.2.1 v.2.2}`
a compact connected Hausdorff `C¹` Riemann surface `Carrier v` of genus `g` and an effective
holomorphic action `action v` of geometric signature `(sig.quotientGenus; sig.branchOrders)` such
that every genus-`g` action of that geometric signature is topologically equivalent to some
`action v`, and `action v₁` is topologically equivalent to `action v₂` if and only if
`OrbifoldAutEquiv v₁.1 v₂.1`. -/
structure OrbifoldActionFamily (G : Type u) [Group G] [Finite G] (g : ℕ)
    {r : ℕ} (sig : OrbifoldSignature r) where
  /-- Underlying compact connected Riemann surface `S_v` associated to `v`. -/
  Carrier :
    {v : (Fin sig.quotientGenus → G) × (Fin sig.quotientGenus → G) × (Fin r → G) //
      IsOrbifoldGeneratingVector G sig v.1 v.2.1 v.2.2} → Type
  /-- Topology on `Carrier v`. -/
  [instTopologicalSpace : ∀ v, TopologicalSpace (Carrier v)]
  /-- Hausdorff separation on `Carrier v`. -/
  [instT2Space : ∀ v, T2Space (Carrier v)]
  /-- Compactness of `Carrier v`. -/
  [instCompactSpace : ∀ v, CompactSpace (Carrier v)]
  /-- Connectedness of `Carrier v`. -/
  [instConnectedSpace : ∀ v, ConnectedSpace (Carrier v)]
  /-- Complex chart atlas on `Carrier v`. -/
  [instChartedSpace : ∀ v, ChartedSpace ℂ (Carrier v)]
  /-- Holomorphic (`C¹` over `ℂ`) manifold structure on `Carrier v`. -/
  [instIsManifold : ∀ v, IsManifold 𝓘(ℂ) 1 (Carrier v)]
  /-- Effective holomorphic `G`-action `ε_v` on `Carrier v`. -/
  action : ∀ v, G →* (Carrier v ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Carrier v)
  /-- Every `Carrier v` has homological genus `g`. -/
  surfaceGenus_eq : ∀ v, TauCeti.surfaceGenus (Carrier v) = g
  /-- Every `action v` has geometric signature `(sig.quotientGenus; sig.branchOrders)`. -/
  hasGeometricSignature :
    ∀ v, HasGeometricSignature (action v) sig.quotientGenus sig.branchOrders
  /-- Every genus-`g` compact connected Hausdorff `C¹` Riemann surface action of geometric signature
  `(sig.quotientGenus; sig.branchOrders)` is topologically equivalent to `action v` for some
  orbifold generating vector `v`. -/
  exists_areTopologicallyEquivalent :
    ∀ (S' : Type) [TopologicalSpace S'] [T2Space S'] [CompactSpace S'] [ConnectedSpace S']
      [ChartedSpace ℂ S'] [IsManifold 𝓘(ℂ) 1 S'] (ε' : G →* (S' ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')),
      TauCeti.surfaceGenus S' = g →
      HasGeometricSignature ε' sig.quotientGenus sig.branchOrders →
      ∃ v : {v : (Fin sig.quotientGenus → G) × (Fin sig.quotientGenus → G) × (Fin r → G) //
          IsOrbifoldGeneratingVector G sig v.1 v.2.1 v.2.2},
        AreTopologicallyEquivalent ε' (action v)
  /-- Two realized actions `action v₁` and `action v₂` are topologically equivalent if and only if
  `v₁.1` and `v₂.1` are mapping-class--automorphism equivalent (`OrbifoldAutEquiv`). -/
  areTopologicallyEquivalent_iff :
    ∀ v₁ v₂ : {v : (Fin sig.quotientGenus → G) × (Fin sig.quotientGenus → G) × (Fin r → G) //
        IsOrbifoldGeneratingVector G sig v.1 v.2.1 v.2.2},
      AreTopologicallyEquivalent (action v₁) (action v₂) ↔ OrbifoldAutEquiv v₁.1 v₂.1

attribute [instance] OrbifoldActionFamily.instTopologicalSpace
  OrbifoldActionFamily.instT2Space OrbifoldActionFamily.instCompactSpace
  OrbifoldActionFamily.instConnectedSpace OrbifoldActionFamily.instChartedSpace
  OrbifoldActionFamily.instIsManifold

namespace OrbifoldActionFamily

section SubtypeSetoid

variable (G : Type u) [Group G] {r : ℕ} (sig : OrbifoldSignature r)

/-- `Setoid` on the subtype of orbifold generating vectors for `(G, sig)` induced by
`OrbifoldAutEquiv`. -/
def orbifoldAutSubtypeSetoid :
    Setoid {v : (Fin sig.quotientGenus → G) × (Fin sig.quotientGenus → G) × (Fin r → G) //
      IsOrbifoldGeneratingVector G sig v.1 v.2.1 v.2.2} where
  r v₁ v₂ := OrbifoldAutEquiv v₁.1 v₂.1
  iseqv := ⟨fun _ ↦ OrbifoldAutEquiv.refl _, fun h ↦ h.symm, fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

/-- Relation characterization for `orbifoldAutSubtypeSetoid`. -/
@[simp, grind =]
theorem orbifoldAutSubtypeSetoid_rel
    (v₁ v₂ : {v : (Fin sig.quotientGenus → G) × (Fin sig.quotientGenus → G) × (Fin r → G) //
      IsOrbifoldGeneratingVector G sig v.1 v.2.1 v.2.2}) :
    orbifoldAutSubtypeSetoid G sig v₁ v₂ ↔ OrbifoldAutEquiv v₁.1 v₂.1 := Iff.rfl

end SubtypeSetoid

section FamilyAPI

variable {G : Type u} [Group G] [Finite G] {g r : ℕ} {sig : OrbifoldSignature r}

/-- Every `action v` in an `OrbifoldActionFamily` is injective (effective). -/
theorem action_injective (F : OrbifoldActionFamily G g sig)
    (v : {v : (Fin sig.quotientGenus → G) × (Fin sig.quotientGenus → G) × (Fin r → G) //
      IsOrbifoldGeneratingVector G sig v.1 v.2.1 v.2.2}) :
    Function.Injective (F.action v) :=
  ((hasGeometricSignature_iff _ _ _).mp (F.hasGeometricSignature v)).1

/-- `Setoid` on orbifold generating vectors induced by topological equivalence of `F.action`. -/
def topologicalSetoid (F : OrbifoldActionFamily G g sig) :
    Setoid {v : (Fin sig.quotientGenus → G) × (Fin sig.quotientGenus → G) × (Fin r → G) //
      IsOrbifoldGeneratingVector G sig v.1 v.2.1 v.2.2} where
  r v₁ v₂ := AreTopologicallyEquivalent (F.action v₁) (F.action v₂)
  iseqv := ⟨fun v ↦ AreTopologicallyEquivalent.refl (F.action v),
    fun h ↦ h.symm, fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

/-- Relation characterization for `OrbifoldActionFamily.topologicalSetoid`. -/
@[simp]
theorem topologicalSetoid_rel (F : OrbifoldActionFamily G g sig)
    (v₁ v₂ : {v : (Fin sig.quotientGenus → G) × (Fin sig.quotientGenus → G) × (Fin r → G) //
      IsOrbifoldGeneratingVector G sig v.1 v.2.1 v.2.2}) :
    F.topologicalSetoid v₁ v₂ ↔ AreTopologicallyEquivalent (F.action v₁) (F.action v₂) := Iff.rfl

/-- Canonical bijection between topological equivalence classes of `F.action` and
`OrbifoldAutEquiv` classes on orbifold generating vectors. -/
def quotientEquivOrbifoldAut (F : OrbifoldActionFamily G g sig) :
    Quotient F.topologicalSetoid ≃ Quotient (orbifoldAutSubtypeSetoid G sig) where
  toFun := Quotient.map' id fun v₁ v₂ h ↦ (F.areTopologicallyEquivalent_iff v₁ v₂).mp h
  invFun := Quotient.map' id fun v₁ v₂ h ↦ (F.areTopologicallyEquivalent_iff v₁ v₂).mpr h
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl

/-- `quotientEquivOrbifoldAut` maps the topological class of `v` to its `OrbifoldAutEquiv` class. -/
@[simp, grind =]
theorem quotientEquivOrbifoldAut_mk (F : OrbifoldActionFamily G g sig)
    (v : {v : (Fin sig.quotientGenus → G) × (Fin sig.quotientGenus → G) × (Fin r → G) //
      IsOrbifoldGeneratingVector G sig v.1 v.2.1 v.2.2}) :
    F.quotientEquivOrbifoldAut (Quotient.mk'' v : Quotient F.topologicalSetoid) =
      (Quotient.mk'' v : Quotient (orbifoldAutSubtypeSetoid G sig)) := by rfl

/-- The inverse of `quotientEquivOrbifoldAut` maps the `OrbifoldAutEquiv` class of `v` to its
topological class. -/
@[simp, grind =]
theorem quotientEquivOrbifoldAut_symm_mk (F : OrbifoldActionFamily G g sig)
    (v : {v : (Fin sig.quotientGenus → G) × (Fin sig.quotientGenus → G) × (Fin r → G) //
      IsOrbifoldGeneratingVector G sig v.1 v.2.1 v.2.2}) :
    F.quotientEquivOrbifoldAut.symm
        (Quotient.mk'' v : Quotient (orbifoldAutSubtypeSetoid G sig)) =
      (Quotient.mk'' v : Quotient F.topologicalSetoid) := by rfl

/-- **Spherical specialization (`g₀ = 0`) under standard Lean axioms**: any
`OrbifoldActionFamily G g (OrbifoldSignature.spherical c hc)` restricts to a
`SphericalActionFamily G g c`. -/
def toSphericalActionFamily {c : Fin r → ℕ} {hc : ∀ i, 1 < c i}
    (F : OrbifoldActionFamily G g (OrbifoldSignature.spherical c hc)) :
    SphericalActionFamily G g c where
  Carrier γ := F.Carrier ⟨(Fin.elim0, Fin.elim0, γ.1),
    (isOrbifoldGeneratingVector_spherical_iff c hc Fin.elim0 Fin.elim0 γ.1).mpr γ.2⟩
  action γ := F.action ⟨(Fin.elim0, Fin.elim0, γ.1),
    (isOrbifoldGeneratingVector_spherical_iff c hc Fin.elim0 Fin.elim0 γ.1).mpr γ.2⟩
  surfaceGenus_eq γ := F.surfaceGenus_eq ⟨(Fin.elim0, Fin.elim0, γ.1),
    (isOrbifoldGeneratingVector_spherical_iff c hc Fin.elim0 Fin.elim0 γ.1).mpr γ.2⟩
  hasGeometricSignature γ := F.hasGeometricSignature ⟨(Fin.elim0, Fin.elim0, γ.1),
    (isOrbifoldGeneratingVector_spherical_iff c hc Fin.elim0 Fin.elim0 γ.1).mpr γ.2⟩
  exists_areTopologicallyEquivalent S' _ _ _ _ _ _ ε' hgS' hsig' := by
    obtain ⟨⟨⟨α, β, γ⟩, hgen⟩, heq⟩ := F.exists_areTopologicallyEquivalent S' ε' hgS' hsig'
    have hγ : HasSphericalType G c γ :=
      (isOrbifoldGeneratingVector_spherical_iff c hc α β γ).mp hgen
    refine ⟨⟨γ, hγ⟩, ?_⟩
    have hv : (⟨(α, β, γ), hgen⟩ :
          {v : (Fin (OrbifoldSignature.spherical c hc).quotientGenus → G) ×
              (Fin (OrbifoldSignature.spherical c hc).quotientGenus → G) × (Fin r → G) //
            IsOrbifoldGeneratingVector G (OrbifoldSignature.spherical c hc) v.1 v.2.1 v.2.2}) =
        ⟨(Fin.elim0, Fin.elim0, γ),
          (isOrbifoldGeneratingVector_spherical_iff c hc Fin.elim0 Fin.elim0 γ).mpr hγ⟩ :=
      Subtype.ext (Prod.ext (funext fun i ↦ Fin.elim0 i)
        (Prod.ext (funext fun i ↦ Fin.elim0 i) rfl))
    exact hv ▸ heq
  areTopologicallyEquivalent_iff γ₁ γ₂ :=
    (F.areTopologicallyEquivalent_iff _ _).trans
      (orbifoldAutEquiv_zero_iff_braidAutEquiv Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 γ₁.1 γ₂.1)

end FamilyAPI

end OrbifoldActionFamily

end OrbifoldActionFamilyInterface

/-! ### Section 4: Canonical Megatheorem and `@[megatheorem_corollary]` Consequences -/

/-- **Riemann Existence and Hurwitz--Mapping-Class Monodromy Classification Theorem**
(A. Hurwitz, *Ueber Riemann'sche Flächen mit gegebenen Verzweigungspunkten*, Math. Ann. **39**
(1891), 1--61; J. S. Birman, *Braids, Links, and Mapping Class Groups*, Ann. of Math. Stud. 82,
Princeton Univ. Press, 1974, Theorems 4.3 and 4.5; H. Zieschang, E. Vogt, and H.-D. Coldewey,
*Surfaces and Planar Discontinuous Groups*, Lecture Notes in Math. 835, Springer, 1980, Theorems
4.3.2 and 5.8.2; S. A. Broughton, *Classifying finite group actions on surfaces of low genus*, J.
Pure Appl. Algebra **69** (1991), no. 3, 233--270, Proposition 2.1; R. Miranda, *Algebraic Curves
and Riemann Surfaces*, Graduate Studies in Math. 5, AMS, 1995, Ch. III §4; T. Breuer, *Characters
and Automorphism Groups of Compact Riemann Surfaces*, LMS Lecture Note Series 280, Cambridge Univ.
Press, 2000, Lemma 3.3): for every finite group `G`, target genus `g : ℕ`, and orbifold signature
`sig : OrbifoldSignature r` of arbitrary quotient genus `sig.quotientGenus : ℕ` satisfying the
rational Riemann--Hurwitz equation `SatisfiesRiemannHurwitz (Nat.card G) g sig`, there exists an
`OrbifoldActionFamily G g sig` realizing all orbifold generating vectors for `(G, sig)` and
identifying orientation-preserving topological equivalence classes with `OrbifoldAutEquiv` classes.
-/
megatheorem nonempty_orbifoldActionFamily
    (G : Type u) [Group G] [Finite G] (g : ℕ) {r : ℕ} (sig : OrbifoldSignature r)
    (hrh : SatisfiesRiemannHurwitz (Nat.card G) g sig) :
    Nonempty (OrbifoldActionFamily G g sig)

/-- **Riemann's Existence Theorem (sufficiency)**: if a finite group `G` admits an orbifold
generating vector `(α, β, γ)` for `sig : OrbifoldSignature r` and `(Nat.card G, g, sig)` satisfies
the rational Riemann--Hurwitz equation, then there exists a compact connected Hausdorff `C¹` Riemann
surface `S` of homological genus `g` carrying a holomorphic `G`-action `ε` with geometric signature
`(sig.quotientGenus; sig.branchOrders)`. -/
@[megatheorem_corollary]
theorem exists_riemannSurface_action_of_isOrbifoldGeneratingVector
    (G : Type u) [Group G] [Finite G] (g : ℕ) {r : ℕ} (sig : OrbifoldSignature r)
    (α β : Fin sig.quotientGenus → G) (γ : Fin r → G)
    (hgen : IsOrbifoldGeneratingVector G sig α β γ)
    (hrh : SatisfiesRiemannHurwitz (Nat.card G) g sig) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ConnectedSpace S) (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) 1 S)
      (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)),
      TauCeti.surfaceGenus S = g ∧
        HasGeometricSignature ε sig.quotientGenus sig.branchOrders := by
  obtain ⟨F⟩ := nonempty_orbifoldActionFamily G g sig hrh
  let v : {v : (Fin sig.quotientGenus → G) × (Fin sig.quotientGenus → G) × (Fin r → G) //
      IsOrbifoldGeneratingVector G sig v.1 v.2.1 v.2.2} := ⟨(α, β, γ), hgen⟩
  exact ⟨F.Carrier v, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, F.action v, F.surfaceGenus_eq v, F.hasGeometricSignature v⟩

/-- **Riemann's Existence Theorem for finite group actions** (`↔` form): given a finite group `G`
and an orbifold generating vector `(α, β, γ)` for `sig : OrbifoldSignature r`, a compact connected
Hausdorff `C¹` Riemann surface `S` of genus `g` with a holomorphic `G`-action of geometric signature
`sig` exists if and only if `(Nat.card G, g, sig)` satisfies the Riemann--Hurwitz equation. -/
@[megatheorem_corollary]
theorem exists_riemannSurface_action_iff_satisfiesRiemannHurwitz
    (G : Type u) [Group G] [Finite G] (g : ℕ) {r : ℕ} (sig : OrbifoldSignature r)
    (α β : Fin sig.quotientGenus → G) (γ : Fin r → G)
    (hgen : IsOrbifoldGeneratingVector G sig α β γ) :
    (∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
        (_ : ConnectedSpace S) (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) 1 S)
        (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)),
        TauCeti.surfaceGenus S = g ∧
          HasGeometricSignature ε sig.quotientGenus sig.branchOrders) ↔
      SatisfiesRiemannHurwitz (Nat.card G) g sig :=
  ⟨fun ⟨_, _, _, _, _, _, _, _, hgS, hsig⟩ ↦
    hgS ▸ satisfiesRiemannHurwitz_of_hasGeometricSignature hsig,
    exists_riemannSurface_action_of_isOrbifoldGeneratingVector G g sig α β γ hgen⟩

/-- **General-Genus Riemann's Existence Theorem (unguarded biconditional)**: for any finite group
`G`, target genus `g : ℕ`, and orbifold signature `sig : OrbifoldSignature r`, a compact connected
Hausdorff `C¹` Riemann surface of genus `g` carrying an effective holomorphic `G`-action of
geometric signature `(sig.quotientGenus; sig.branchOrders)` exists if and only if `G` admits an
orbifold generating vector `(α, β, γ)` for `sig` and `(Nat.card G, g, sig)` satisfies the
Riemann--Hurwitz equation. -/
@[megatheorem_corollary]
theorem exists_orbifold_action_iff
    (G : Type u) [Group G] [Finite G] (g : ℕ) {r : ℕ} (sig : OrbifoldSignature r) :
    (∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
        (_ : ConnectedSpace S) (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) 1 S)
        (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)),
        TauCeti.surfaceGenus S = g ∧
          HasGeometricSignature ε sig.quotientGenus sig.branchOrders) ↔
      (∃ (α β : Fin sig.quotientGenus → G) (γ : Fin r → G),
          IsOrbifoldGeneratingVector G sig α β γ) ∧
        SatisfiesRiemannHurwitz (Nat.card G) g sig := by
  refine ⟨fun ⟨S, _, _, _, _, _, _, ε, hgS, hsig⟩ ↦ ?_,
    fun ⟨⟨α, β, γ, hgen⟩, hrh⟩ ↦
      exists_riemannSurface_action_of_isOrbifoldGeneratingVector G g sig α β γ hgen hrh⟩
  have hrh : SatisfiesRiemannHurwitz (Nat.card G) g sig :=
    hgS ▸ satisfiesRiemannHurwitz_of_hasGeometricSignature hsig
  obtain ⟨F⟩ := nonempty_orbifoldActionFamily G g sig hrh
  obtain ⟨⟨⟨α, β, γ⟩, hgen⟩, _⟩ := F.exists_areTopologicallyEquivalent S ε hgS hsig
  exact ⟨⟨α, β, γ, hgen⟩, hrh⟩

/-- **Hurwitz--Braid Classification of Spherical Actions**: for every finite group `G`, target genus
`g : ℕ`, and tuple `c : Fin r → ℕ` with `∀ i, 1 < c i` satisfying the spherical Riemann--Hurwitz
equation, there exists a `SphericalActionFamily G g c` realizing all spherical generating vectors
and identifying orientation-preserving topological equivalence classes with
`(MulAut G × BraidGroup r)`-orbits. -/
@[megatheorem_corollary]
theorem nonempty_sphericalActionFamily
    (G : Type u) [Group G] [Finite G] (g : ℕ) {r : ℕ} (c : Fin r → ℕ)
    (hc : ∀ i, 1 < c i)
    (hrh : SatisfiesRiemannHurwitz (Nat.card G) g (OrbifoldSignature.spherical c hc)) :
    Nonempty (SphericalActionFamily G g c) := by
  obtain ⟨F⟩ := nonempty_orbifoldActionFamily G g (OrbifoldSignature.spherical c hc) hrh
  exact ⟨F.toSphericalActionFamily⟩

/-- Every spherical generating vector `γ` with `HasSphericalType G c γ` (`∀ i, 1 < c i`)
satisfying Riemann--Hurwitz at genus `g` is geometrically realized by a compact connected Hausdorff
`C¹` Riemann surface of genus `g` with spherical geometric signature `(0; c)`. -/
@[megatheorem_corollary]
theorem exists_spherical_action_of_hasSphericalType
    (G : Type u) [Group G] [Finite G] (g : ℕ) {r : ℕ} (c : Fin r → ℕ)
    (hc : ∀ i, 1 < c i) {γ : Fin r → G} (hγ : HasSphericalType G c γ)
    (hrh : SatisfiesRiemannHurwitz (Nat.card G) g (OrbifoldSignature.spherical c hc)) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ConnectedSpace S) (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) 1 S)
      (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)),
      TauCeti.surfaceGenus S = g ∧ HasGeometricSignature ε 0 c := by
  obtain ⟨F⟩ := nonempty_sphericalActionFamily G g c hc hrh
  exact ⟨F.Carrier ⟨γ, hγ⟩, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, F.action ⟨γ, hγ⟩, F.surfaceGenus_eq ⟨γ, hγ⟩,
    F.hasGeometricSignature ⟨γ, hγ⟩⟩

/-- Two spherical generating vectors `γ₁, γ₂` of ordered type `c` (`∀ i, 1 < c i`) in distinct
`(MulAut G × BraidGroup r)`-orbits satisfying Riemann--Hurwitz at genus `g` yield two compact
connected Hausdorff `C¹` Riemann surfaces of genus `g` with effective holomorphic `G`-actions of the
same geometric signature `(0; c)` that are not topologically equivalent. -/
@[megatheorem_corollary]
theorem exists_inequivalent_spherical_actions_of_not_braidAutEquiv
    (G : Type u) [Group G] [Finite G] (g : ℕ) {r : ℕ} (c : Fin r → ℕ)
    (hc : ∀ i, 1 < c i) {γ₁ γ₂ : Fin r → G}
    (hγ₁ : HasSphericalType G c γ₁) (hγ₂ : HasSphericalType G c γ₂)
    (hrh : SatisfiesRiemannHurwitz (Nat.card G) g (OrbifoldSignature.spherical c hc))
    (hne : ¬ BraidAutEquiv γ₁ γ₂) :
    ∃ (S₁ : Type) (_ : TopologicalSpace S₁) (_ : T2Space S₁) (_ : CompactSpace S₁)
      (_ : ConnectedSpace S₁) (_ : ChartedSpace ℂ S₁) (_ : IsManifold 𝓘(ℂ) 1 S₁)
      (ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁))
      (S₂ : Type) (_ : TopologicalSpace S₂) (_ : T2Space S₂) (_ : CompactSpace S₂)
      (_ : ConnectedSpace S₂) (_ : ChartedSpace ℂ S₂) (_ : IsManifold 𝓘(ℂ) 1 S₂)
      (ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)),
      TauCeti.surfaceGenus S₁ = g ∧ TauCeti.surfaceGenus S₂ = g ∧
        HasGeometricSignature ε₁ 0 c ∧ HasGeometricSignature ε₂ 0 c ∧
        ¬ AreTopologicallyEquivalent ε₁ ε₂ := by
  obtain ⟨F⟩ := nonempty_sphericalActionFamily G g c hc hrh
  refine ⟨F.Carrier ⟨γ₁, hγ₁⟩, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, F.action ⟨γ₁, hγ₁⟩,
    F.Carrier ⟨γ₂, hγ₂⟩, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, F.action ⟨γ₂, hγ₂⟩,
    F.surfaceGenus_eq ⟨γ₁, hγ₁⟩, F.surfaceGenus_eq ⟨γ₂, hγ₂⟩,
    F.hasGeometricSignature ⟨γ₁, hγ₁⟩, F.hasGeometricSignature ⟨γ₂, hγ₂⟩, ?_⟩
  rwa [F.areTopologicallyEquivalent_iff]

/-- **Spherical Riemann's Existence Theorem (unguarded biconditional)**: for any finite group `G`,
target genus `g : ℕ`, and branch-order tuple `c : Fin r → ℕ` with `∀ i, 1 < c i`, a compact
connected Hausdorff `C¹` Riemann surface of genus `g` carrying an effective holomorphic `G`-action
of spherical geometric signature `(0; c)` exists if and only if `G` admits a spherical generating
vector `γ` of type `c` and `(Nat.card G, g, OrbifoldSignature.spherical c hc)` satisfies the
Riemann--Hurwitz equation. -/
@[megatheorem_corollary]
theorem exists_spherical_action_iff
    (G : Type u) [Group G] [Finite G] (g : ℕ) {r : ℕ} (c : Fin r → ℕ)
    (hc : ∀ i, 1 < c i) :
    (∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
        (_ : ConnectedSpace S) (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) 1 S)
        (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)),
        TauCeti.surfaceGenus S = g ∧ HasGeometricSignature ε 0 c) ↔
      (∃ γ : Fin r → G, HasSphericalType G c γ) ∧
        SatisfiesRiemannHurwitz (Nat.card G) g (OrbifoldSignature.spherical c hc) := by
  refine ⟨fun ⟨S, _, _, _, _, _, _, ε, hgS, hsig⟩ ↦ ?_,
    fun ⟨⟨γ, hγ⟩, hrh⟩ ↦ exists_spherical_action_of_hasSphericalType G g c hc hγ hrh⟩
  have hrh : SatisfiesRiemannHurwitz (Nat.card G) g (OrbifoldSignature.spherical c hc) :=
    hgS ▸ satisfiesRiemannHurwitz_of_hasGeometricSignature
      (sig := OrbifoldSignature.spherical c hc) hsig
  obtain ⟨F⟩ := nonempty_sphericalActionFamily G g c hc hrh
  obtain ⟨⟨γ, hγ⟩, _⟩ := F.exists_areTopologicallyEquivalent S ε hgS hsig
  exact ⟨⟨γ, hγ⟩, hrh⟩

end PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.RiemannExistence

end

end
