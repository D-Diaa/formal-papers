module

public import PaperLib.AlgebraicGeometry.Curves.SphericalCover
public import PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.Orientation
public import PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.Quotient
public import PaperLib.GroupTheory.Braid.HurwitzAction.Orbit
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus

import PaperLib.Topology.Surface.EulerGenus
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Topological Equivalence, Geometric Signatures, and Orbifold Generating Vectors

This module develops the topological and group-theoretic framework (under standard Lean axioms) for
holomorphic group actions on Riemann surfaces:

1. **Orientation-preserving homeomorphisms** (`IsOrientationPreserving`): defined on Hausdorff `C¹`
   Riemann surfaces via pullback of the canonical homological orientation
   `PaperLib.Analysis.Complex.RiemannSurface.homologicalOrientation` along open embeddings, together
   with reflexivity, symmetry, transitivity, automatic orientation preservation of `C^n`
   biholomorphisms (`n ≠ 0`), the homological mapping-degree dichotomy `deg(h) ∈ {1, -1}` and
   criterion `deg(h) = 1` on connected surfaces, and orientation reversal of extended complex
   conjugation on `OnePoint ℂ`.
2. **Geometric signatures and topological equivalence** (`actionSubgroup`, `actionQuotientGenus`,
   `actionBranchOrderMultiset`, `HasGeometricSignature`, `AreTopologicallyEquivalent`): invariants
   of a holomorphic group action `ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)` on the quotient Riemann surface
   `S / ε(G)` and topological equivalence via orientation-preserving homeomorphisms and group
   automorphisms `MulAut G`.
3. **Orbifold signatures, Riemann--Hurwitz equation, and generating vectors** (`OrbifoldSignature`,
   `SatisfiesRiemannHurwitz`, `orbifoldCommutatorProd`, `IsOrbifoldGeneratingVector`): general-genus
   orbifold signatures `(g₀; c₁, ..., cᵣ)`, rational and cleared-denominator Riemann--Hurwitz
   relations, general-genus orbifold generating vectors `(α, β, γ)`, and equivalence with
   `PaperLib.AlgebraicGeometry.Curves.SphericalCover.HasSphericalType` in quotient genus `g₀ = 0`.
4. **Automorphism-braid action and signature stabilizer** (`autBraidHom`,
   `signatureStabilizerBraid`, `BraidAutEquiv`, `OrderedBraidAutEquiv`,
   `orderedBraidAutEquiv_iff_braidAutEquiv`): the product action of `MulAut G × BraidGroup r` on
   `Fin r → G` combining `MulAut G` with the Hurwitz braid action `hurwitzHom`, and coincidence of
   full and signature-stabilizing braid orbits on tuples of fixed coordinate orders `c`.
5. **Topological invariance and cyclic base case**: topological invariance of surface genus,
   injectivity, the quotient topological surface (`AreTopologicallyEquivalent.quotientHomeomorph`),
   quotient genus, orbit stabilizer orders, branch-order multiset, and geometric signatures, plus
   the cyclic `Multiplicative (ZMod n)` (`n ≥ 2`) realization on `OnePoint ℂ` under standard Lean
   axioms.

## Main declarations

Under `namespace PaperLib.Analysis.Complex.RiemannSurface`:

* `IsOrientationPreserving`, `IsOrientationPreserving.refl`, `IsOrientationPreserving.symm`,
  `IsOrientationPreserving.trans`, `isOrientationPreserving_diffeomorph`,
  `degree_homeomorph_eq_one_or_neg_one`, `isOrientationPreserving_iff_degree_eq_one`,
  `not_isOrientationPreserving_onePointCongr_conjCLE`:
  orientation-preserving homeomorphisms of Riemann surfaces, mapping degree, and conjugation on
  `OnePoint ℂ`.
* `actionSubgroup`, `actionQuotientGenus`, `actionBranchOrderMultiset`,
  `multiset_ofList_ofFn_eq_map_univ`, `HasGeometricSignature`, `AreTopologicallyEquivalent`,
  `areTopologicallyEquivalent_iff_toHomeomorph`:
  action image subgroup, quotient genus, branch-order multiset, geometric signature, and
  topological equivalence of holomorphic group actions.
* `OrbifoldSignature`, `OrbifoldSignature.spherical`, `SatisfiesRiemannHurwitz`,
  `sum_one_sub_one_div_eq_multiset_sum`, `orbifoldCommutatorProd`,
  `IsOrbifoldGeneratingVector`, `isOrbifoldGeneratingVector_spherical_iff`:
  orbifold signatures, the rational Riemann--Hurwitz equation, and orbifold generating vectors.
* `autBraidHom`, `signatureStabilizerBraid`, `BraidAutEquiv`, `OrderedBraidAutEquiv`,
  `orderedBraidAutEquiv_iff_braidAutEquiv`:
  the `MulAut G × BraidGroup r` action on `r`-tuples and coincidence of ordered and unordered braid
  orbits on fixed-order tuples.
* `AreTopologicallyEquivalent.quotientHomeomorph`,
  `AreTopologicallyEquivalent.nonempty_quotient_homeomorph`,
  `AreTopologicallyEquivalent.actionQuotientGenus_eq`,
  `AreTopologicallyEquivalent.actionBranchOrderMultiset_eq`,
  `AreTopologicallyEquivalent.hasGeometricSignature_iff`,
  `AreTopologicallyEquivalent.exists_perm_branchOrders_eq`:
  descent of topological equivalences to orbit quotients and topological invariance of signatures.
* `sphereCyclicAction`, `actionSubgroup_sphereCyclicAction`, `sphereCyclicAction_injective`,
  `hasGeometricSignature_sphereCyclicAction`, `sphereCyclicSignature`, `sphereCyclicGenVec`,
  `isOrbifoldGeneratingVector_sphereCyclicGenVec`,
  `satisfiesRiemannHurwitz_sphereCyclicSignature`:
  explicit cyclic `Multiplicative (ZMod n)` realization on `OnePoint ℂ` for `n ≥ 2`.
-/

public section

noncomputable section

open Function MulAction Set Topology
open scoped ContDiff Manifold commutatorElement PaperLib.Analysis.Complex.RiemannSurface

namespace PaperLib.Analysis.Complex.RiemannSurface

open PaperLib.AlgebraicGeometry.Curves.SphericalCover
open PaperLib.GroupTheory.Braid.HurwitzAction
open TauCeti.RiemannSurface

/-! ### Section 1: Orientation-Preserving Homeomorphisms -/

section OrientationPreserving

variable {S₁ S₂ S₃ : Type}
  [TopologicalSpace S₁] [T2Space S₁] [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) 1 S₁]
  [TopologicalSpace S₂] [T2Space S₂] [ChartedSpace ℂ S₂] [IsManifold 𝓘(ℂ) 1 S₂]
  [TopologicalSpace S₃] [T2Space S₃] [ChartedSpace ℂ S₃] [IsManifold 𝓘(ℂ) 1 S₃]

/-- A homeomorphism `h : S₁ ≃ₜ S₂` between Hausdorff `C¹` Riemann surfaces is
**orientation-preserving** if pulling back `homologicalOrientation S₂` along `h` recovers
`homologicalOrientation S₁`. -/
def IsOrientationPreserving (h : S₁ ≃ₜ S₂) : Prop :=
  (homologicalOrientation S₂).comap h.isOpenEmbedding = homologicalOrientation S₁

/-- Definitional equation for `IsOrientationPreserving`. -/
theorem isOrientationPreserving_def (h : S₁ ≃ₜ S₂) :
    IsOrientationPreserving h =
      ((homologicalOrientation S₂).comap h.isOpenEmbedding = homologicalOrientation S₁) := by rfl

/-- Characterization of `IsOrientationPreserving` via `TauCeti.HomologicalOrientation.comap`. -/
@[grind =]
theorem isOrientationPreserving_iff (h : S₁ ≃ₜ S₂) :
    IsOrientationPreserving h ↔
      (homologicalOrientation S₂).comap h.isOpenEmbedding = homologicalOrientation S₁ := Iff.rfl

/-- The identity homeomorphism on any Hausdorff `C¹` Riemann surface is orientation-preserving. -/
@[simp]
theorem IsOrientationPreserving.refl (S : Type) [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] :
    IsOrientationPreserving (Homeomorph.refl S) := by
  rw [isOrientationPreserving_iff,
    (homologicalOrientation S).comap_congr (Homeomorph.refl S).isOpenEmbedding
      IsOpenEmbedding.id rfl,
    TauCeti.HomologicalOrientation.comap_id]

/-- The inverse of an orientation-preserving homeomorphism is orientation-preserving. -/
theorem IsOrientationPreserving.symm {h : S₁ ≃ₜ S₂} (hh : IsOrientationPreserving h) :
    IsOrientationPreserving h.symm := by
  rw [isOrientationPreserving_iff] at hh ⊢
  rw [← hh, TauCeti.HomologicalOrientation.comap_symm_comap]

/-- `h.symm` is orientation-preserving if and only if `h` is orientation-preserving. -/
@[simp, grind =]
theorem isOrientationPreserving_symm_iff {h : S₁ ≃ₜ S₂} :
    IsOrientationPreserving h.symm ↔ IsOrientationPreserving h :=
  ⟨fun hh ↦ hh.symm, fun hh ↦ hh.symm⟩

/-- The composition `h.trans k` of two orientation-preserving homeomorphisms is
orientation-preserving. -/
theorem IsOrientationPreserving.trans {h : S₁ ≃ₜ S₂} {k : S₂ ≃ₜ S₃}
    (hh : IsOrientationPreserving h) (hk : IsOrientationPreserving k) :
    IsOrientationPreserving (h.trans k) := by
  rw [isOrientationPreserving_iff] at hh hk ⊢
  rw [(homologicalOrientation S₃).comap_congr (h.trans k).isOpenEmbedding
    (k.isOpenEmbedding.comp h.isOpenEmbedding) rfl,
    ← (homologicalOrientation S₃).comap_comap k.isOpenEmbedding h.isOpenEmbedding, hk, hh]

/-- Every `C^n` biholomorphism `e : S₁ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂` (`n ≠ 0`) between Hausdorff `C¹`
Riemann surfaces is orientation-preserving as a homeomorphism. -/
@[simp]
theorem isOrientationPreserving_diffeomorph {n : ℕ∞ω} [NeZero n]
    (e : S₁ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂) :
    IsOrientationPreserving e.toHomeomorph := by
  have hmd : ∀ z : S₁, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z :=
    e.contMDiff.mdifferentiable (NeZero.ne n)
  exact HomologicalOrientation.comap_eq_of_forall_localIndex_eq_one
    (homologicalOrientation S₁) (homologicalOrientation S₂) Complex.finrank_real_complex
    e.toHomeomorph fun x ↦
    localIndex_eq_one_of_localMultiplicity_eq_one ⟨e, e.continuous⟩ (.of_forall hmd)
      ((localMultiplicity_eq_one_iff (.of_forall hmd)).2 ⟨univ, Filter.univ_mem, e.injective.injOn⟩)

/-- Any homeomorphism `h : S₁ ≃ₜ S₂` out of a connected Hausdorff `C¹` Riemann surface `S₁` has
homological mapping degree `1` or `-1`. -/
theorem degree_homeomorph_eq_one_or_neg_one [ConnectedSpace S₁] (h : S₁ ≃ₜ S₂) :
    (homologicalOrientation S₁).degree (homologicalOrientation S₂)
      Complex.finrank_real_complex ⟨h, h.continuous⟩ = 1 ∨
    (homologicalOrientation S₁).degree (homologicalOrientation S₂)
      Complex.finrank_real_complex ⟨h, h.continuous⟩ = -1 := by
  rcases (homologicalOrientation S₁).eq_or_eq_neg Complex.finrank_real_complex
      ((homologicalOrientation S₂).comap h.isOpenEmbedding) with hpos | hneg
  · exact Or.inl ((HomologicalOrientation.comap_eq_iff_degree_eq_one (homologicalOrientation S₁)
      (homologicalOrientation S₂) Complex.finrank_real_complex h).mp hpos)
  · exact Or.inr ((HomologicalOrientation.comap_eq_neg_iff_degree_eq_neg_one
      (homologicalOrientation S₁) (homologicalOrientation S₂) Complex.finrank_real_complex h).mp
      hneg)

/-- On a connected Hausdorff `C¹` Riemann surface `S₁`, a homeomorphism `h : S₁ ≃ₜ S₂` is
orientation-preserving if and only if its homological mapping degree equals `1`. -/
theorem isOrientationPreserving_iff_degree_eq_one [ConnectedSpace S₁] (h : S₁ ≃ₜ S₂) :
    IsOrientationPreserving h ↔
      (homologicalOrientation S₁).degree (homologicalOrientation S₂)
        Complex.finrank_real_complex ⟨h, h.continuous⟩ = 1 :=
  HomologicalOrientation.comap_eq_iff_degree_eq_one (homologicalOrientation S₁)
    (homologicalOrientation S₂) Complex.finrank_real_complex h

/-- On a connected Hausdorff `C¹` Riemann surface `S₁`, a homeomorphism `h : S₁ ≃ₜ S₂` fails to be
orientation-preserving if and only if its homological mapping degree equals `-1`. -/
theorem not_isOrientationPreserving_iff_degree_eq_neg_one [ConnectedSpace S₁] (h : S₁ ≃ₜ S₂) :
    ¬ IsOrientationPreserving h ↔
      (homologicalOrientation S₁).degree (homologicalOrientation S₂)
        Complex.finrank_real_complex ⟨h, h.continuous⟩ = -1 := by
  rw [isOrientationPreserving_iff_degree_eq_one]
  rcases degree_homeomorph_eq_one_or_neg_one h with h1 | hm1
  · simp [h1]
  · simp [hm1]

/-- Extended complex conjugation `z ↦ conj z`, `∞ ↦ ∞` on the Riemann sphere `OnePoint ℂ` is not
orientation-preserving. -/
theorem not_isOrientationPreserving_onePointCongr_conjCLE :
    ¬ IsOrientationPreserving
      (Complex.conjCLE.toHomeomorph.onePointCongr : OnePoint ℂ ≃ₜ OnePoint ℂ) := by
  rw [isOrientationPreserving_iff, homologicalOrientation_comap_onePointCongr_conjCLE]
  exact (homologicalOrientation (OnePoint ℂ)).neg_ne Complex.finrank_real_complex

end OrientationPreserving

/-! ### Section 2: Geometric Signatures and Topological Equivalence -/

section ActionBasic

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {G : Type*} [Group G]

/-- The subgroup `ε(G) ≤ S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S` cut out as the range of a holomorphic group action
homomorphism `ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)`. -/
def actionSubgroup (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) :=
  ε.range

/-- Definitional equation for `actionSubgroup`. -/
theorem actionSubgroup_def (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) : actionSubgroup ε = ε.range := by rfl

/-- An automorphism `φ` lies in `actionSubgroup ε` if and only if `φ = ε g` for some `g : G`. -/
@[grind =]
theorem mem_actionSubgroup_iff {ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)} {φ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S} :
    φ ∈ actionSubgroup ε ↔ ∃ g : G, ε g = φ := Iff.rfl

/-- For a finite group `G`, the image subgroup `actionSubgroup ε` is finite. -/
instance instFiniteActionSubgroup [Finite G] (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) :
    Finite (actionSubgroup ε) :=
  Finite.of_surjective ε.rangeRestrict ε.rangeRestrict_surjective

/-- When `ε` is injective, `actionSubgroup ε` has the same `Nat.card` as `G`. -/
theorem natCard_actionSubgroup_of_injective {ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)}
    (hinj : Function.Injective ε) : Nat.card (actionSubgroup ε) = Nat.card G :=
  (Nat.card_congr (Equiv.ofInjective ε hinj)).symm

/-- Homological surface genus `g(S / ε(G))` of the orbit quotient of `S` by `actionSubgroup ε`. -/
def actionQuotientGenus (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) : ℕ :=
  TauCeti.surfaceGenus (MulAction.orbitRel.Quotient (actionSubgroup ε) S)

/-- Definitional equation for `actionQuotientGenus`. -/
theorem actionQuotientGenus_def (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) :
    actionQuotientGenus ε =
      TauCeti.surfaceGenus (MulAction.orbitRel.Quotient (actionSubgroup ε) S) := by rfl

end ActionBasic

/-- The multiset of entries of `List.ofFn c` agrees with `Finset.univ.val.map c`. -/
theorem multiset_ofList_ofFn_eq_map_univ {α : Type*} {r : ℕ} (c : Fin r → α) :
    Multiset.ofList (List.ofFn c) = Finset.univ.val.map c := by
  rw [List.ofFn_eq_map, Fin.univ_def]
  rfl

section ActionSignature

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] {G : Type*} [Group G]

/-- Multiset of branch-point stabilizer orders of the quotient cover `S → S / ε(G)` for a
holomorphic `G`-action with finite image on a compact connected Hausdorff `C¹` Riemann surface. -/
def actionBranchOrderMultiset (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite (actionSubgroup ε)] :
    Multiset ℕ :=
  branchOrderMultiset (actionSubgroup ε)

/-- Definitional equation for `actionBranchOrderMultiset`. -/
theorem actionBranchOrderMultiset_def (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite (actionSubgroup ε)] :
    actionBranchOrderMultiset ε = branchOrderMultiset (actionSubgroup ε) := by rfl

/-- Every entry of `actionBranchOrderMultiset ε` is at least `2`. -/
theorem two_le_of_mem_actionBranchOrderMultiset {ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)}
    [Finite (actionSubgroup ε)] {m : ℕ} (hm : m ∈ actionBranchOrderMultiset ε) : 2 ≤ m :=
  two_le_of_mem_branchOrderMultiset (actionSubgroup ε) hm

/-- A holomorphic group action `ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)` with finite image has
**geometric signature** `(g₀; c₁, ..., cᵣ)` if `ε` is injective (effective), its quotient surface
has genus `g₀`, and its branch-order multiset equals `{c₁, ..., cᵣ}`. -/
def HasGeometricSignature (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite (actionSubgroup ε)]
    (g₀ : ℕ) {r : ℕ} (c : Fin r → ℕ) : Prop :=
  Function.Injective ε ∧ actionQuotientGenus ε = g₀ ∧
    actionBranchOrderMultiset ε = Multiset.ofList (List.ofFn c)

/-- Definitional equation for `HasGeometricSignature`. -/
theorem hasGeometricSignature_def (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite (actionSubgroup ε)]
    (g₀ : ℕ) {r : ℕ} (c : Fin r → ℕ) :
    HasGeometricSignature ε g₀ c = (Function.Injective ε ∧ actionQuotientGenus ε = g₀ ∧
      actionBranchOrderMultiset ε = Multiset.ofList (List.ofFn c)) := by rfl

/-- Unfolded characterization of `HasGeometricSignature`. -/
@[grind =]
theorem hasGeometricSignature_iff (ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite (actionSubgroup ε)]
    (g₀ : ℕ) {r : ℕ} (c : Fin r → ℕ) :
    HasGeometricSignature ε g₀ c ↔ Function.Injective ε ∧ actionQuotientGenus ε = g₀ ∧
      actionBranchOrderMultiset ε = Multiset.ofList (List.ofFn c) := Iff.rfl

/-- Every branch order `c i` in a geometric signature is at least `2`. -/
theorem HasGeometricSignature.two_le_branchOrders {ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)}
    [Finite (actionSubgroup ε)] {g₀ r : ℕ} {c : Fin r → ℕ}
    (hsig : HasGeometricSignature ε g₀ c) (i : Fin r) : 2 ≤ c i := by
  refine two_le_of_mem_actionBranchOrderMultiset (ε := ε) ?_
  rw [hsig.2.2]
  exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- Every branch order `c i` in a geometric signature strictly exceeds `1`. -/
theorem HasGeometricSignature.one_lt_branchOrders {ε : G →* (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)}
    [Finite (actionSubgroup ε)] {g₀ r : ℕ} {c : Fin r → ℕ}
    (hsig : HasGeometricSignature ε g₀ c) (i : Fin r) : 1 < c i :=
  hsig.two_le_branchOrders i

end ActionSignature

section ActionEquiv

variable {S₁ S₂ : Type}
  [TopologicalSpace S₁] [T2Space S₁] [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) 1 S₁]
  [TopologicalSpace S₂] [T2Space S₂] [ChartedSpace ℂ S₂] [IsManifold 𝓘(ℂ) 1 S₂]
  {G : Type*} [Group G]

/-- Two holomorphic `G`-actions `ε₁` on `S₁` and `ε₂` on `S₂` are **topologically equivalent** if
there exist an orientation-preserving homeomorphism `h : S₁ ≃ₜ S₂` and a group automorphism
`σ : MulAut G` such that `ε₂ g x = h (ε₁ (σ g) (h.symm x))` for all `g : G` and `x : S₂`. -/
def AreTopologicallyEquivalent
    (ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)) (ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)) : Prop :=
  ∃ (h : S₁ ≃ₜ S₂) (σ : MulAut G), IsOrientationPreserving h ∧
    ∀ (g : G) (x : S₂), ε₂ g x = h (ε₁ (σ g) (h.symm x))

/-- Definitional equation for `AreTopologicallyEquivalent`. -/
theorem areTopologicallyEquivalent_def
    (ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)) (ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)) :
    AreTopologicallyEquivalent ε₁ ε₂ =
      (∃ (h : S₁ ≃ₜ S₂) (σ : MulAut G), IsOrientationPreserving h ∧
        ∀ (g : G) (x : S₂), ε₂ g x = h (ε₁ (σ g) (h.symm x))) := by rfl

/-- Unfolded characterization of `AreTopologicallyEquivalent`. -/
@[grind =]
theorem areTopologicallyEquivalent_iff
    (ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)) (ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)) :
    AreTopologicallyEquivalent ε₁ ε₂ ↔
      ∃ (h : S₁ ≃ₜ S₂) (σ : MulAut G), IsOrientationPreserving h ∧
        ∀ (g : G) (x : S₂), ε₂ g x = h (ε₁ (σ g) (h.symm x)) := Iff.rfl

/-- Bundled `Homeomorph` conjugation formulation of `AreTopologicallyEquivalent`. -/
theorem areTopologicallyEquivalent_iff_toHomeomorph
    (ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)) (ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)) :
    AreTopologicallyEquivalent ε₁ ε₂ ↔
      ∃ (h : S₁ ≃ₜ S₂) (σ : MulAut G), IsOrientationPreserving h ∧
        ∀ g : G, (ε₂ g).toHomeomorph = (h.symm.trans (ε₁ (σ g)).toHomeomorph).trans h := by
  refine exists_congr fun h ↦ exists_congr fun σ ↦ and_congr_right fun _ ↦
    forall_congr' fun g ↦ ?_
  rw [Homeomorph.ext_iff]
  rfl

end ActionEquiv

/-! ### Section 3: Orbifold Signatures, Riemann--Hurwitz, and Generating Vectors -/

section OrbifoldGeneratingVectors

/-- An **orbifold signature** `(g₀; c₁, ..., cᵣ)` of branch length `r : ℕ`, consisting of quotient
genus `quotientGenus` and branch orders `branchOrders : Fin r → ℕ` with `1 < branchOrders i`. -/
@[ext]
structure OrbifoldSignature (r : ℕ) where
  /-- The genus `g₀` of the quotient orbifold surface. -/
  quotientGenus : ℕ
  /-- The ordered tuple `(c₁, ..., cᵣ)` of branch-point stabilizer orders. -/
  branchOrders : Fin r → ℕ
  /-- Every branch order strictly exceeds `1` (`cᵢ ≥ 2`). -/
  one_lt_branchOrders : ∀ i, 1 < branchOrders i

namespace OrbifoldSignature

/-- Spherical (`g₀ = 0`) orbifold signature `(0; c₁, ..., cᵣ)` built from `c : Fin r → ℕ` with
`∀ i, 1 < c i`. -/
@[expose]
def spherical {r : ℕ} (c : Fin r → ℕ) (hc : ∀ i, 1 < c i) : OrbifoldSignature r :=
  ⟨0, c, hc⟩

/-- The quotient genus of `OrbifoldSignature.spherical c hc` is `0`. -/
@[simp, grind =]
theorem spherical_quotientGenus {r : ℕ} (c : Fin r → ℕ) (hc : ∀ i, 1 < c i) :
    (spherical c hc).quotientGenus = 0 := by rfl

/-- The branch-order tuple of `OrbifoldSignature.spherical c hc` is `c`. -/
@[simp, grind =]
theorem spherical_branchOrders {r : ℕ} (c : Fin r → ℕ) (hc : ∀ i, 1 < c i) :
    (spherical c hc).branchOrders = c := by rfl

/-- Every branch order of an orbifold signature is at least `2`. -/
theorem two_le_branchOrders {r : ℕ} (sig : OrbifoldSignature r) (i : Fin r) :
    2 ≤ sig.branchOrders i :=
  sig.one_lt_branchOrders i

/-- Every branch order of an orbifold signature is positive. -/
theorem branchOrders_pos {r : ℕ} (sig : OrbifoldSignature r) (i : Fin r) :
    0 < sig.branchOrders i :=
  Nat.lt_trans Nat.zero_lt_one (sig.one_lt_branchOrders i)

end OrbifoldSignature

/-- The rational **Riemann--Hurwitz equation**
`2g - 2 = cardG * ((2g₀ - 2) + ∑ i, (1 - 1 / cᵢ))` in `ℚ` for `(cardG, g, sig)`. -/
def SatisfiesRiemannHurwitz (cardG g : ℕ) {r : ℕ} (sig : OrbifoldSignature r) : Prop :=
  (2 * (g : ℚ) - 2) = (cardG : ℚ) * ((2 * (sig.quotientGenus : ℚ) - 2) +
    ∑ i : Fin r, (1 - 1 / (sig.branchOrders i : ℚ)))

/-- Definitional equation for `SatisfiesRiemannHurwitz`. -/
theorem satisfiesRiemannHurwitz_def (cardG g : ℕ) {r : ℕ} (sig : OrbifoldSignature r) :
    SatisfiesRiemannHurwitz cardG g sig = ((2 * (g : ℚ) - 2) = (cardG : ℚ) *
      ((2 * (sig.quotientGenus : ℚ) - 2) +
        ∑ i : Fin r, (1 - 1 / (sig.branchOrders i : ℚ)))) := by rfl

/-- Unfolded characterization of `SatisfiesRiemannHurwitz`. -/
@[grind =]
theorem satisfiesRiemannHurwitz_iff (cardG g : ℕ) {r : ℕ} (sig : OrbifoldSignature r) :
    SatisfiesRiemannHurwitz cardG g sig ↔ (2 * (g : ℚ) - 2) = (cardG : ℚ) *
      ((2 * (sig.quotientGenus : ℚ) - 2) +
        ∑ i : Fin r, (1 - 1 / (sig.branchOrders i : ℚ))) := Iff.rfl

/-- Rewrites the indexed rational ramification sum `∑ i : Fin r, (1 - 1 / (c i : ℚ))` as the sum
over `Multiset.ofList (List.ofFn c)`. -/
theorem sum_one_sub_one_div_eq_multiset_sum {r : ℕ} (c : Fin r → ℕ) :
    (∑ i : Fin r, (1 - 1 / (c i : ℚ))) =
      ((Multiset.ofList (List.ofFn c)).map (fun m : ℕ ↦ 1 - 1 / (m : ℚ))).sum := by
  rw [multiset_ofList_ofFn_eq_map_univ, Multiset.map_map]
  rfl

/-- Cleared-denominator integer formulation of `SatisfiesRiemannHurwitz` for any positive common
multiple `M` of `sig.branchOrders`. -/
theorem satisfiesRiemannHurwitz_iff_cleared (cardG g M : ℕ) {r : ℕ} (sig : OrbifoldSignature r)
    (hM : 0 < M) (hdvd : ∀ i, sig.branchOrders i ∣ M) :
    SatisfiesRiemannHurwitz cardG g sig ↔ 2 * ((g : ℤ) - 1) * (M : ℤ) = (cardG : ℤ) *
      (2 * ((sig.quotientGenus : ℤ) - 1) * (M : ℤ) +
        ∑ i : Fin r, ((M : ℤ) - ((M / sig.branchOrders i : ℕ) : ℤ))) := by
  have hiff := hurwitz_cleared_iff_rat g sig.quotientGenus cardG M
    sig.branchOrders hM sig.branchOrders_pos hdvd
  rw [satisfiesRiemannHurwitz_iff]
  simp_rw [one_div]
  exact hiff.symm

/-- Ordered product of surface commutators `∏ᵢ (αᵢ * βᵢ * αᵢ⁻¹ * βᵢ⁻¹)` in a group `G`. -/
def orbifoldCommutatorProd {G : Type*} [Group G] {g₀ : ℕ} (α β : Fin g₀ → G) : G :=
  (List.ofFn fun i ↦ α i * β i * (α i)⁻¹ * (β i)⁻¹).prod

/-- Definitional equation for `orbifoldCommutatorProd`. -/
theorem orbifoldCommutatorProd_def {G : Type*} [Group G] {g₀ : ℕ} (α β : Fin g₀ → G) :
    orbifoldCommutatorProd α β =
      (List.ofFn fun i ↦ α i * β i * (α i)⁻¹ * (β i)⁻¹).prod := by rfl

/-- Rewrites each commutator factor of `orbifoldCommutatorProd` via `⁅α i, β i⁆`. -/
theorem orbifoldCommutatorProd_eq_commutatorElement {G : Type*} [Group G] {g₀ : ℕ}
    (α β : Fin g₀ → G) :
    orbifoldCommutatorProd α β = (List.ofFn fun i ↦ ⁅α i, β i⁆).prod := by rfl

/-- At quotient genus `0`, `orbifoldCommutatorProd` equals `1`. -/
@[simp, grind =]
theorem orbifoldCommutatorProd_zero {G : Type*} [Group G] (α β : Fin 0 → G) :
    orbifoldCommutatorProd α β = 1 := by
  simp [orbifoldCommutatorProd_def]

/-- At quotient genus `1`, `orbifoldCommutatorProd α β` is the single commutator
`α 0 * β 0 * (α 0)⁻¹ * (β 0)⁻¹`. -/
@[simp, grind =]
theorem orbifoldCommutatorProd_one {G : Type*} [Group G] (α β : Fin 1 → G) :
    orbifoldCommutatorProd α β = α 0 * β 0 * (α 0)⁻¹ * (β 0)⁻¹ := by
  simp [orbifoldCommutatorProd_def, List.ofFn_succ]

/-- In any commutative group, `orbifoldCommutatorProd α β = 1`. -/
theorem orbifoldCommutatorProd_eq_one_of_comm {G : Type*} [CommGroup G] {g₀ : ℕ}
    (α β : Fin g₀ → G) :
    orbifoldCommutatorProd α β = 1 := by
  rw [orbifoldCommutatorProd_def,
    show (fun i : Fin g₀ ↦ α i * β i * (α i)⁻¹ * (β i)⁻¹) = fun _ ↦ 1 from
      funext fun i ↦ by
        rw [mul_right_comm (α i) (β i) (α i)⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel],
    List.ofFn_const, List.prod_replicate, one_pow]

/-- A system of tuples `(α, β, γ)` in `G` is an **orbifold generating vector** for an orbifold
signature `sig` if its entries generate `G`, each elliptic generator `γ i` has exact order
`sig.branchOrders i`, and `(∏ᵢ [αᵢ, βᵢ]) * (∏ⱼ γⱼ) = 1`. -/
def IsOrbifoldGeneratingVector (G : Type*) [Group G] {r : ℕ} (sig : OrbifoldSignature r)
    (α β : Fin sig.quotientGenus → G) (γ : Fin r → G) : Prop :=
  Subgroup.closure (Set.range α ∪ Set.range β ∪ Set.range γ) = ⊤ ∧
    (∀ i, orderOf (γ i) = sig.branchOrders i) ∧
    orbifoldCommutatorProd α β * (List.ofFn γ).prod = 1

/-- Definitional equation for `IsOrbifoldGeneratingVector`. -/
theorem isOrbifoldGeneratingVector_def (G : Type*) [Group G] {r : ℕ} (sig : OrbifoldSignature r)
    (α β : Fin sig.quotientGenus → G) (γ : Fin r → G) :
    IsOrbifoldGeneratingVector G sig α β γ =
      (Subgroup.closure (Set.range α ∪ Set.range β ∪ Set.range γ) = ⊤ ∧
        (∀ i, orderOf (γ i) = sig.branchOrders i) ∧
        orbifoldCommutatorProd α β * (List.ofFn γ).prod = 1) := by rfl

/-- Unfolded characterization of `IsOrbifoldGeneratingVector`. -/
@[grind =]
theorem isOrbifoldGeneratingVector_iff (G : Type*) [Group G] {r : ℕ} (sig : OrbifoldSignature r)
    (α β : Fin sig.quotientGenus → G) (γ : Fin r → G) :
    IsOrbifoldGeneratingVector G sig α β γ ↔
      Subgroup.closure (Set.range α ∪ Set.range β ∪ Set.range γ) = ⊤ ∧
        (∀ i, orderOf (γ i) = sig.branchOrders i) ∧
        orbifoldCommutatorProd α β * (List.ofFn γ).prod = 1 := Iff.rfl

/-- For a spherical signature `OrbifoldSignature.spherical c hc`, `IsOrbifoldGeneratingVector`
coincides with `HasSphericalType G c γ`. -/
theorem isOrbifoldGeneratingVector_spherical_iff {G : Type*} [Group G] {r : ℕ}
    (c : Fin r → ℕ) (hc : ∀ i, 1 < c i)
    (α β : Fin (OrbifoldSignature.spherical c hc).quotientGenus → G) (γ : Fin r → G) :
    IsOrbifoldGeneratingVector G (OrbifoldSignature.spherical c hc) α β γ ↔
      HasSphericalType G c γ := by
  have hα : Set.range α = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ i.elim0
  have hβ : Set.range β = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ i.elim0
  have hcomm : orbifoldCommutatorProd α β = 1 := orbifoldCommutatorProd_zero α β
  rw [isOrbifoldGeneratingVector_iff, hasSphericalType_iff, isSphericalSystem_iff,
    hα, hβ, Set.empty_union, Set.empty_union, hcomm, one_mul,
    OrbifoldSignature.spherical_branchOrders]
  tauto

end OrbifoldGeneratingVectors

/-! ### Section 4: Automorphism-Braid Action and Signature-Stabilizing Braids -/

section AutBraidAction

/-- Product action homomorphism `MulAut G × TauCeti.BraidGroup r →* Equiv.Perm (Fin r → G)` sending
`(σ, b)` to `γ ↦ σ ∘ hurwitzHom r G b γ`. -/
def autBraidHom (r : ℕ) (G : Type*) [Group G] :
    MulAut G × TauCeti.BraidGroup r →* Equiv.Perm (Fin r → G) where
  toFun p :=
    { toFun := fun γ ↦ p.1 ∘ hurwitzHom r G p.2 γ
      invFun := fun γ ↦ p.1.symm ∘ hurwitzHom r G p.2⁻¹ γ
      left_inv := fun γ ↦ funext fun k ↦ by
        change p.1.symm (hurwitzHom r G p.2⁻¹
          (p.1.toMonoidHom ∘ hurwitzHom r G p.2 γ) k) = γ k
        rw [← map_hurwitzHom_apply p.1.toMonoidHom, ← Equiv.Perm.mul_apply,
          ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
        exact p.1.symm_apply_apply _
      right_inv := fun γ ↦ funext fun k ↦ by
        change p.1 (hurwitzHom r G p.2
          (p.1.symm.toMonoidHom ∘ hurwitzHom r G p.2⁻¹ γ) k) = γ k
        rw [← map_hurwitzHom_apply p.1.symm.toMonoidHom,
          ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
        exact p.1.apply_symm_apply _ }
  map_one' := by ext γ k; simp
  map_mul' p₁ p₂ := Equiv.Perm.ext fun γ ↦ funext fun k ↦ by
    change (p₁.1 * p₂.1) (hurwitzHom r G (p₁.2 * p₂.2) γ k) =
      p₁.1 (hurwitzHom r G p₁.2
        (p₂.1.toMonoidHom ∘ hurwitzHom r G p₂.2 γ) k)
    rw [map_mul, Equiv.Perm.mul_apply, MulAut.mul_apply,
      ← map_hurwitzHom_apply p₂.1.toMonoidHom]
    rfl

variable {r : ℕ} {G : Type*} [Group G]

/-- Evaluation of `autBraidHom r G (σ, b)` on a tuple `γ : Fin r → G`. -/
@[simp, grind =]
theorem autBraidHom_apply (σ : MulAut G) (b : TauCeti.BraidGroup r) (γ : Fin r → G) :
    autBraidHom r G (σ, b) γ = σ ∘ hurwitzHom r G b γ := by rfl

/-- Action of a pure group automorphism `(σ, 1)` under `autBraidHom`. -/
theorem autBraidHom_fst_apply (σ : MulAut G) (γ : Fin r → G) :
    autBraidHom r G (σ, 1) γ = σ ∘ γ := by simp

/-- Action of a pure braid factor `(1, b)` under `autBraidHom`. -/
theorem autBraidHom_snd_apply (b : TauCeti.BraidGroup r) (γ : Fin r → G) :
    autBraidHom r G (1, b) γ = hurwitzHom r G b γ := by
  ext k
  simp

/-- Action of an elementary Artin generator `(1, sigma i)` under `autBraidHom`. -/
theorem autBraidHom_snd_sigma_apply (i : Fin (r - 1)) (γ : Fin r → G) :
    autBraidHom r G (1, TauCeti.BraidGroup.sigma i) γ =
      hurwitzGenFun i γ := by
  rw [autBraidHom_snd_apply, hurwitzHom_sigma_apply]

/-- Coordinatewise element order under `autBraidHom` permutes indices along `(permHom r b)⁻¹`. -/
theorem orderOf_autBraidHom_apply (σ : MulAut G) (b : TauCeti.BraidGroup r)
    (γ : Fin r → G) (k : Fin r) :
    orderOf (autBraidHom r G (σ, b) γ k) =
      orderOf (γ ((TauCeti.BraidGroup.permHom r b)⁻¹ k)) := by
  rw [autBraidHom_apply, Function.comp_apply, MulEquiv.orderOf_eq]
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_hurwitzHom_apply b γ k)
  rw [← hc]
  exact ((MulAut.conj c).orderOf_eq _).symm

/-- `autBraidHom` preserves `IsSphericalSystem`. -/
theorem isSphericalSystem_autBraidHom_iff (σ : MulAut G) (b : TauCeti.BraidGroup r)
    (γ : Fin r → G) :
    IsSphericalSystem G (autBraidHom r G (σ, b) γ) ↔ IsSphericalSystem G γ := by
  have hbraid : ∀ t : Fin r → G,
      IsSphericalSystem G (hurwitzHom r G b t) ↔
        IsSphericalSystem G t := fun t ↦ by
    rw [isSphericalSystem_iff, isSphericalSystem_iff,
      closure_range_hurwitzHom, ← monodromyProd_def,
      ← monodromyProd_def, monodromyProd_hurwitzHom]
  refine ⟨fun h ↦ ?_, fun h ↦ ((hbraid γ).mpr h).map_mulEquiv σ⟩
  have h1 := h.map_mulEquiv σ.symm
  rw [show σ.symm ∘ autBraidHom r G (σ, b) γ = hurwitzHom r G b γ from
    funext fun k ↦ by simp] at h1
  exact (hbraid γ).mp h1

/-- `autBraidHom` preserves `HasSphericalTypePerm`. -/
theorem hasSphericalTypePerm_autBraidHom_iff (c : Fin r → ℕ) (σ : MulAut G)
    (b : TauCeti.BraidGroup r) (γ : Fin r → G) :
    HasSphericalTypePerm G c (autBraidHom r G (σ, b) γ) ↔
      HasSphericalTypePerm G c γ := by
  rw [hasSphericalTypePerm_iff, hasSphericalTypePerm_iff,
    isSphericalSystem_autBraidHom_iff]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨τ, hτ⟩ ↦ ⟨(TauCeti.BraidGroup.permHom r b).trans τ, fun i ↦ by
      have h := hτ (TauCeti.BraidGroup.permHom r b i)
      rw [orderOf_autBraidHom_apply] at h
      simpa using h⟩,
    fun ⟨τ, hτ⟩ ↦ ⟨(TauCeti.BraidGroup.permHom r b)⁻¹.trans τ, fun i ↦ by
      rw [orderOf_autBraidHom_apply]
      exact hτ ((TauCeti.BraidGroup.permHom r b)⁻¹ i)⟩⟩

/-- Subgroup of `TauCeti.BraidGroup r` consisting of braids whose strand permutation preserves the
ordered tuple `c : Fin r → ℕ`. -/
def signatureStabilizerBraid {r : ℕ} (c : Fin r → ℕ) : Subgroup (TauCeti.BraidGroup r) where
  carrier := {b | ∀ k, c ((TauCeti.BraidGroup.permHom r b)⁻¹ k) = c k}
  mul_mem' {a b} ha hb k := by rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply, hb, ha]
  one_mem' k := by simp
  inv_mem' {a} ha k := by simpa [map_inv] using (ha (TauCeti.BraidGroup.permHom r a k)).symm

/-- Membership criterion for `signatureStabilizerBraid c`. -/
@[grind =]
theorem mem_signatureStabilizerBraid_iff {c : Fin r → ℕ} {b : TauCeti.BraidGroup r} :
    b ∈ signatureStabilizerBraid c ↔
      ∀ k, c ((TauCeti.BraidGroup.permHom r b)⁻¹ k) = c k := Iff.rfl

/-- Composition criterion `c ∘ permHom r b = c` for `b ∈ signatureStabilizerBraid c`. -/
theorem mem_signatureStabilizerBraid_iff_comp {c : Fin r → ℕ} {b : TauCeti.BraidGroup r} :
    b ∈ signatureStabilizerBraid c ↔ c ∘ TauCeti.BraidGroup.permHom r b = c := by
  rw [mem_signatureStabilizerBraid_iff, funext_iff]
  exact ⟨fun h k ↦ by simpa using (h (TauCeti.BraidGroup.permHom r b k)).symm,
    fun h k ↦ by simpa using (h ((TauCeti.BraidGroup.permHom r b)⁻¹ k)).symm⟩

/-- Every pure braid lies in `signatureStabilizerBraid c` for every `c : Fin r → ℕ`. -/
theorem pureSubgroup_le_signatureStabilizerBraid (c : Fin r → ℕ) :
    TauCeti.BraidGroup.pureSubgroup r ≤ signatureStabilizerBraid c := fun b hb k ↦ by
  rw [TauCeti.BraidGroup.mem_pureSubgroup.mp hb, inv_one, Equiv.Perm.one_apply]

/-- A constant branch-order tuple is stabilized by the entire braid group. -/
theorem signatureStabilizerBraid_const (m : ℕ) :
    signatureStabilizerBraid (fun _ : Fin r ↦ m) = ⊤ := by
  ext b
  simp [mem_signatureStabilizerBraid_iff]

/-- Braids in `signatureStabilizerBraid c` preserve `HasSphericalType G c`. -/
theorem hasSphericalType_autBraidHom_iff {c : Fin r → ℕ} (σ : MulAut G)
    {b : TauCeti.BraidGroup r} (hb : b ∈ signatureStabilizerBraid c) (γ : Fin r → G) :
    HasSphericalType G c (autBraidHom r G (σ, b) γ) ↔ HasSphericalType G c γ := by
  rw [hasSphericalType_iff, hasSphericalType_iff, isSphericalSystem_autBraidHom_iff]
  refine and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hk := h (TauCeti.BraidGroup.permHom r b k)
    rw [orderOf_autBraidHom_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hk
    rw [hk]
    exact congrFun (mem_signatureStabilizerBraid_iff_comp.mp hb) k
  · rw [orderOf_autBraidHom_apply, h, mem_signatureStabilizerBraid_iff.mp hb k]

/-- Two tuples `γ₁, γ₂ : Fin r → G` are **braid-automorphism equivalent** (`BraidAutEquiv`) if they
lie in the same `MulAut G × TauCeti.BraidGroup r` orbit under `autBraidHom`. -/
def BraidAutEquiv (γ₁ γ₂ : Fin r → G) : Prop :=
  ∃ (σ : MulAut G) (b : TauCeti.BraidGroup r), autBraidHom r G (σ, b) γ₁ = γ₂

/-- Definitional equation for `BraidAutEquiv`. -/
theorem braidAutEquiv_def (γ₁ γ₂ : Fin r → G) :
    BraidAutEquiv γ₁ γ₂ =
      ∃ (σ : MulAut G) (b : TauCeti.BraidGroup r), autBraidHom r G (σ, b) γ₁ = γ₂ := by rfl

/-- Unfolded characterization of `BraidAutEquiv`. -/
@[grind =]
theorem braidAutEquiv_iff (γ₁ γ₂ : Fin r → G) :
    BraidAutEquiv γ₁ γ₂ ↔
      ∃ (σ : MulAut G) (b : TauCeti.BraidGroup r), autBraidHom r G (σ, b) γ₁ = γ₂ := Iff.rfl

/-- `BraidAutEquiv` is equivalent to `HurwitzEquiv` after applying a group automorphism
`σ : MulAut G`. -/
theorem braidAutEquiv_iff_exists_mulAut_hurwitzEquiv (γ₁ γ₂ : Fin r → G) :
    BraidAutEquiv γ₁ γ₂ ↔
      ∃ σ : MulAut G, HurwitzEquiv (σ ∘ γ₁) γ₂ := by
  simp_rw [braidAutEquiv_iff, hurwitzEquiv_iff, autBraidHom_apply]
  refine exists_congr fun σ ↦ exists_congr fun b ↦ ?_
  change (σ.toMonoidHom ∘ hurwitzHom r G b γ₁ = γ₂) ↔
    hurwitzHom r G b (σ.toMonoidHom ∘ γ₁) = γ₂
  rw [comp_hurwitzHom]

/-- `BraidAutEquiv` is reflexive. -/
@[refl]
theorem BraidAutEquiv.refl (γ : Fin r → G) : BraidAutEquiv γ γ :=
  ⟨1, 1, by simp⟩

/-- `BraidAutEquiv` is symmetric. -/
@[symm]
theorem BraidAutEquiv.symm {γ₁ γ₂ : Fin r → G} (h : BraidAutEquiv γ₁ γ₂) :
    BraidAutEquiv γ₂ γ₁ := by
  rcases h with ⟨σ, b, rfl⟩
  refine ⟨σ⁻¹, b⁻¹, ?_⟩
  change autBraidHom r G (σ, b)⁻¹ (autBraidHom r G (σ, b) γ₁) = γ₁
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]

/-- `BraidAutEquiv` is transitive. -/
@[trans]
theorem BraidAutEquiv.trans {γ₁ γ₂ γ₃ : Fin r → G} (h₁₂ : BraidAutEquiv γ₁ γ₂)
    (h₂₃ : BraidAutEquiv γ₂ γ₃) : BraidAutEquiv γ₁ γ₃ := by
  rcases h₁₂ with ⟨σ₁, b₁, rfl⟩
  rcases h₂₃ with ⟨σ₂, b₂, rfl⟩
  refine ⟨σ₂ * σ₁, b₂ * b₁, ?_⟩
  change autBraidHom r G ((σ₂, b₂) * (σ₁, b₁)) γ₁ = _
  rw [map_mul, Equiv.Perm.mul_apply]

variable (r G) in
/-- `BraidAutEquiv` is an equivalence relation on `Fin r → G`. -/
theorem equivalence_braidAutEquiv : Equivalence (BraidAutEquiv (r := r) (G := G)) :=
  ⟨BraidAutEquiv.refl, BraidAutEquiv.symm, BraidAutEquiv.trans⟩

variable (r G) in
/-- Canonical `Setoid` on `Fin r → G` induced by `BraidAutEquiv`. -/
def braidAutSetoid : Setoid (Fin r → G) :=
  ⟨BraidAutEquiv, equivalence_braidAutEquiv r G⟩

/-- Two tuples `γ₁, γ₂ : Fin r → G` are **ordered braid-automorphism equivalent** relative to
`c : Fin r → ℕ` if they lie in the same `MulAut G × signatureStabilizerBraid c` orbit. -/
def OrderedBraidAutEquiv (c : Fin r → ℕ) (γ₁ γ₂ : Fin r → G) : Prop :=
  ∃ (σ : MulAut G) (b : signatureStabilizerBraid c), autBraidHom r G (σ, b.1) γ₁ = γ₂

/-- Definitional equation for `OrderedBraidAutEquiv`. -/
theorem orderedBraidAutEquiv_def (c : Fin r → ℕ) (γ₁ γ₂ : Fin r → G) :
    OrderedBraidAutEquiv c γ₁ γ₂ =
      ∃ (σ : MulAut G) (b : signatureStabilizerBraid c), autBraidHom r G (σ, b.1) γ₁ = γ₂ := by rfl

/-- Unfolded characterization of `OrderedBraidAutEquiv`. -/
@[grind =]
theorem orderedBraidAutEquiv_iff (c : Fin r → ℕ) (γ₁ γ₂ : Fin r → G) :
    OrderedBraidAutEquiv c γ₁ γ₂ ↔
      ∃ (σ : MulAut G) (b : signatureStabilizerBraid c), autBraidHom r G (σ, b.1) γ₁ = γ₂ :=
  Iff.rfl

/-- `OrderedBraidAutEquiv c` is reflexive. -/
@[refl]
theorem OrderedBraidAutEquiv.refl (c : Fin r → ℕ) (γ : Fin r → G) :
    OrderedBraidAutEquiv c γ γ :=
  ⟨1, 1, by simp⟩

/-- `OrderedBraidAutEquiv c` is symmetric. -/
@[symm]
theorem OrderedBraidAutEquiv.symm {c : Fin r → ℕ} {γ₁ γ₂ : Fin r → G}
    (h : OrderedBraidAutEquiv c γ₁ γ₂) : OrderedBraidAutEquiv c γ₂ γ₁ := by
  rcases h with ⟨σ, b, rfl⟩
  refine ⟨σ⁻¹, b⁻¹, ?_⟩
  change autBraidHom r G (σ, b.1)⁻¹ (autBraidHom r G (σ, b.1) γ₁) = γ₁
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]

/-- `OrderedBraidAutEquiv c` is transitive. -/
@[trans]
theorem OrderedBraidAutEquiv.trans {c : Fin r → ℕ} {γ₁ γ₂ γ₃ : Fin r → G}
    (h₁₂ : OrderedBraidAutEquiv c γ₁ γ₂) (h₂₃ : OrderedBraidAutEquiv c γ₂ γ₃) :
    OrderedBraidAutEquiv c γ₁ γ₃ := by
  rcases h₁₂ with ⟨σ₁, b₁, rfl⟩
  rcases h₂₃ with ⟨σ₂, b₂, rfl⟩
  refine ⟨σ₂ * σ₁, b₂ * b₁, ?_⟩
  change autBraidHom r G ((σ₂, b₂.1) * (σ₁, b₁.1)) γ₁ = _
  rw [map_mul, Equiv.Perm.mul_apply]

variable (r G) in
/-- `OrderedBraidAutEquiv c` is an equivalence relation on `Fin r → G`. -/
theorem equivalence_orderedBraidAutEquiv (c : Fin r → ℕ) :
    Equivalence (OrderedBraidAutEquiv (r := r) (G := G) c) :=
  ⟨OrderedBraidAutEquiv.refl c, OrderedBraidAutEquiv.symm, OrderedBraidAutEquiv.trans⟩

variable (r G) in
/-- Canonical `Setoid` on `Fin r → G` induced by `OrderedBraidAutEquiv c`. -/
def orderedBraidAutSetoid (c : Fin r → ℕ) : Setoid (Fin r → G) :=
  ⟨OrderedBraidAutEquiv c, equivalence_orderedBraidAutEquiv r G c⟩

/-- **Coincidence of ordered and full braid-automorphism equivalence**: if `γ₁, γ₂ : Fin r → G`
both have coordinatewise element orders `c`, then they lie in the same
`MulAut G × signatureStabilizerBraid c` orbit if and only if they lie in the same
`MulAut G × TauCeti.BraidGroup r` orbit. -/
theorem orderedBraidAutEquiv_iff_braidAutEquiv {c : Fin r → ℕ} {γ₁ γ₂ : Fin r → G}
    (h₁ : ∀ i, orderOf (γ₁ i) = c i) (h₂ : ∀ i, orderOf (γ₂ i) = c i) :
    OrderedBraidAutEquiv c γ₁ γ₂ ↔ BraidAutEquiv γ₁ γ₂ := by
  refine ⟨fun ⟨σ, b, h⟩ ↦ ⟨σ, b.1, h⟩, fun ⟨σ, b, h⟩ ↦ ⟨σ, ⟨b, fun k ↦ ?_⟩, h⟩⟩
  have hk := congrArg orderOf (congrFun h k)
  rw [orderOf_autBraidHom_apply, h₁, h₂] at hk
  exact hk

end AutBraidAction

/-! ### Section 5: Topological Invariance of Geometric Signatures -/

section TopologicalInvariance

variable {S₁ S₂ S₃ : Type}
  [TopologicalSpace S₁] [T2Space S₁] [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) 1 S₁]
  [TopologicalSpace S₂] [T2Space S₂] [ChartedSpace ℂ S₂] [IsManifold 𝓘(ℂ) 1 S₂]
  [TopologicalSpace S₃] [T2Space S₃] [ChartedSpace ℂ S₃] [IsManifold 𝓘(ℂ) 1 S₃]
  {G : Type*} [Group G]

/-- `AreTopologicallyEquivalent` is reflexive. -/
@[refl]
theorem AreTopologicallyEquivalent.refl (ε : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)) :
    AreTopologicallyEquivalent ε ε :=
  ⟨Homeomorph.refl S₁, 1, IsOrientationPreserving.refl S₁, fun _ _ ↦ rfl⟩

/-- `AreTopologicallyEquivalent` is symmetric. -/
@[symm]
theorem AreTopologicallyEquivalent.symm
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    (h : AreTopologicallyEquivalent ε₁ ε₂) :
    AreTopologicallyEquivalent ε₂ ε₁ := by
  obtain ⟨f, σ, hf, heq⟩ := h
  refine ⟨f.symm, σ.symm, hf.symm, fun g x ↦ ?_⟩
  have hx := heq (σ.symm g) (f x)
  rw [σ.apply_symm_apply, f.symm_apply_apply] at hx
  rw [Homeomorph.symm_symm, hx, f.symm_apply_apply]

/-- `AreTopologicallyEquivalent` is transitive. -/
@[trans]
theorem AreTopologicallyEquivalent.trans
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    {ε₃ : G →* (S₃ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₃)}
    (h₁₂ : AreTopologicallyEquivalent ε₁ ε₂) (h₂₃ : AreTopologicallyEquivalent ε₂ ε₃) :
    AreTopologicallyEquivalent ε₁ ε₃ := by
  obtain ⟨f₁₂, σ₁₂, hf₁₂, heq₁₂⟩ := h₁₂
  obtain ⟨f₂₃, σ₂₃, hf₂₃, heq₂₃⟩ := h₂₃
  refine ⟨f₁₂.trans f₂₃, σ₁₂ * σ₂₃, hf₁₂.trans hf₂₃, fun g z ↦ ?_⟩
  rw [heq₂₃ g z, heq₁₂ (σ₂₃ g) (f₂₃.symm z)]
  rfl

/-- Topologically equivalent holomorphic `G`-actions live on Riemann surfaces of equal homological
genus. -/
theorem AreTopologicallyEquivalent.surfaceGenus_eq
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    (h : AreTopologicallyEquivalent ε₁ ε₂) :
    TauCeti.surfaceGenus S₁ = TauCeti.surfaceGenus S₂ := by
  obtain ⟨f, _, _, _⟩ := h
  exact f.surfaceGenus_eq

private lemma injective_of_areTopologicallyEquivalent
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    (h : AreTopologicallyEquivalent ε₁ ε₂) (hinj₁ : Function.Injective ε₁) :
    Function.Injective ε₂ := by
  obtain ⟨f, σ, _, heq⟩ := h
  intro g₁ g₂ hg
  have hε₁ : ε₁ (σ g₁) = ε₁ (σ g₂) := by
    ext x
    apply f.injective
    have h₁ := heq g₁ (f x)
    have h₂ := heq g₂ (f x)
    rw [f.symm_apply_apply] at h₁ h₂
    rw [← h₁, ← h₂, hg]
  exact σ.injective (hinj₁ hε₁)

/-- Topologically equivalent holomorphic `G`-actions are simultaneously injective (effective). -/
theorem AreTopologicallyEquivalent.injective_iff
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    (h : AreTopologicallyEquivalent ε₁ ε₂) :
    Function.Injective ε₁ ↔ Function.Injective ε₂ :=
  ⟨injective_of_areTopologicallyEquivalent h, injective_of_areTopologicallyEquivalent h.symm⟩

end TopologicalInvariance

/-- On a fixed Hausdorff `C¹` Riemann surface `S`, `AreTopologicallyEquivalent` is an equivalence
relation on holomorphic `G`-actions. -/
theorem equivalence_areTopologicallyEquivalent (S : Type) [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] (G : Type*) [Group G] :
    Equivalence (AreTopologicallyEquivalent (S₁ := S) (S₂ := S) (G := G)) :=
  ⟨AreTopologicallyEquivalent.refl, AreTopologicallyEquivalent.symm,
    AreTopologicallyEquivalent.trans⟩

section QuotientDescent

private def actionSubgroupMulEquivOfConj {S₁ S₂ : Type}
    [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [TopologicalSpace S₂] [ChartedSpace ℂ S₂]
    {G : Type*} [Group G]
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    (f : S₁ ≃ₜ S₂) (σ : MulAut G)
    (heq : ∀ (g : G) (x : S₂), ε₂ g x = f (ε₁ (σ g) (f.symm x))) :
    actionSubgroup ε₁ ≃* actionSubgroup ε₂ where
  toFun u := ⟨ε₂ (σ.symm u.2.choose), ⟨σ.symm u.2.choose, rfl⟩⟩
  invFun v := ⟨ε₁ (σ v.2.choose), ⟨σ v.2.choose, rfl⟩⟩
  left_inv u := by
    apply Subtype.ext
    ext x
    have hu : ε₁ u.2.choose = u.1 := u.2.choose_spec
    let v₀ : actionSubgroup ε₂ := ⟨ε₂ (σ.symm u.2.choose), ⟨σ.symm u.2.choose, rfl⟩⟩
    have hv₀ : ε₂ v₀.2.choose = ε₂ (σ.symm u.2.choose) := v₀.2.choose_spec
    apply f.injective
    have h₁ := heq v₀.2.choose (f x)
    have h₂ := heq (σ.symm u.2.choose) (f x)
    rw [f.symm_apply_apply] at h₁ h₂
    rw [← h₁, hv₀, h₂, σ.apply_symm_apply, hu]
  right_inv v := by
    apply Subtype.ext
    ext y
    have hv : ε₂ v.2.choose = v.1 := v.2.choose_spec
    let u₀ : actionSubgroup ε₁ := ⟨ε₁ (σ v.2.choose), ⟨σ v.2.choose, rfl⟩⟩
    have hu₀ : ε₁ u₀.2.choose = ε₁ (σ v.2.choose) := u₀.2.choose_spec
    have h₁ := heq (σ.symm u₀.2.choose) y
    have h₂ := heq v.2.choose y
    rw [σ.apply_symm_apply, hu₀, ← h₂, hv] at h₁
    exact h₁
  map_mul' u₁ u₂ := by
    apply Subtype.ext
    ext y
    have hu₁ : ε₁ u₁.2.choose = u₁.1 := u₁.2.choose_spec
    have hu₂ : ε₁ u₂.2.choose = u₂.1 := u₂.2.choose_spec
    have hu₁₂ : ε₁ (u₁ * u₂).2.choose = (u₁ * u₂).1 := (u₁ * u₂).2.choose_spec
    have h₁ := heq (σ.symm (u₁ * u₂).2.choose) y
    have h₂ := heq (σ.symm u₂.2.choose) y
    have h₃ := heq (σ.symm u₁.2.choose) (f (u₂.1 (f.symm y)))
    rw [σ.apply_symm_apply, hu₁₂] at h₁
    rw [σ.apply_symm_apply, hu₂] at h₂
    rw [σ.apply_symm_apply, f.symm_apply_apply, hu₁] at h₃
    change ε₂ (σ.symm (u₁ * u₂).2.choose) y =
      ε₂ (σ.symm u₁.2.choose) (ε₂ (σ.symm u₂.2.choose) y)
    rw [h₁, h₂, h₃]
    rfl

private lemma actionSubgroupMulEquivOfConj_smul {S₁ S₂ : Type}
    [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [TopologicalSpace S₂] [ChartedSpace ℂ S₂]
    {G : Type*} [Group G]
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    (f : S₁ ≃ₜ S₂) (σ : MulAut G)
    (heq : ∀ (g : G) (x : S₂), ε₂ g x = f (ε₁ (σ g) (f.symm x)))
    (u : actionSubgroup ε₁) (x : S₁) :
    f (u • x) = actionSubgroupMulEquivOfConj f σ heq u • f x := by
  have hu : ε₁ u.2.choose = u.1 := u.2.choose_spec
  have hx := heq (σ.symm u.2.choose) (f x)
  rw [σ.apply_symm_apply, f.symm_apply_apply, hu] at hx
  exact hx.symm

private def quotientHomeomorphOfConj {S₁ S₂ : Type}
    [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [TopologicalSpace S₂] [ChartedSpace ℂ S₂]
    {G : Type*} [Group G]
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    (f : S₁ ≃ₜ S₂) (σ : MulAut G)
    (heq : ∀ (g : G) (x : S₂), ε₂ g x = f (ε₁ (σ g) (f.symm x))) :
    MulAction.orbitRel.Quotient (actionSubgroup ε₁) S₁ ≃ₜ
      MulAction.orbitRel.Quotient (actionSubgroup ε₂) S₂ where
  toEquiv := TauCeti.MulAction.orbitRelQuotientCongr
    (actionSubgroupMulEquivOfConj f σ heq) f.toEquiv
    (actionSubgroupMulEquivOfConj_smul f σ heq)
  continuous_toFun := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    have hcomp :
        ⇑(TauCeti.MulAction.orbitRelQuotientCongr (actionSubgroupMulEquivOfConj f σ heq)
          f.toEquiv (actionSubgroupMulEquivOfConj_smul f σ heq)) ∘ Quotient.mk'' =
        Quotient.mk'' ∘ f :=
      funext (TauCeti.MulAction.orbitRelQuotientCongr_mk _ _ _)
    exact hcomp ▸ continuous_quotient_mk'.comp f.continuous
  continuous_invFun := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    have hcomp :
        ⇑(TauCeti.MulAction.orbitRelQuotientCongr (actionSubgroupMulEquivOfConj f σ heq)
          f.toEquiv (actionSubgroupMulEquivOfConj_smul f σ heq)).symm ∘ Quotient.mk'' =
        Quotient.mk'' ∘ f.symm :=
      funext (TauCeti.MulAction.orbitRelQuotientCongr_symm_mk _ _ _)
    exact hcomp ▸ continuous_quotient_mk'.comp f.symm.continuous

variable {S₁ S₂ : Type}
  [TopologicalSpace S₁] [T2Space S₁] [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) 1 S₁]
  [TopologicalSpace S₂] [T2Space S₂] [ChartedSpace ℂ S₂] [IsManifold 𝓘(ℂ) 1 S₂]
  {G : Type*} [Group G]

/-- Explicit homeomorphism `S₁ / ε₁(G) ≃ₜ S₂ / ε₂(G)` between orbit quotients induced by a
topological equivalence `h : AreTopologicallyEquivalent ε₁ ε₂`. -/
def AreTopologicallyEquivalent.quotientHomeomorph
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    (h : AreTopologicallyEquivalent ε₁ ε₂) :
    MulAction.orbitRel.Quotient (actionSubgroup ε₁) S₁ ≃ₜ
      MulAction.orbitRel.Quotient (actionSubgroup ε₂) S₂ :=
  quotientHomeomorphOfConj h.choose h.choose_spec.choose h.choose_spec.choose_spec.2

/-- Topologically equivalent holomorphic `G`-actions have homeomorphic orbit spaces. -/
theorem AreTopologicallyEquivalent.nonempty_quotient_homeomorph
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    (h : AreTopologicallyEquivalent ε₁ ε₂) :
    Nonempty (MulAction.orbitRel.Quotient (actionSubgroup ε₁) S₁ ≃ₜ
      MulAction.orbitRel.Quotient (actionSubgroup ε₂) S₂) :=
  ⟨h.quotientHomeomorph⟩

/-- Topologically equivalent holomorphic `G`-actions have equal quotient genus. -/
theorem AreTopologicallyEquivalent.actionQuotientGenus_eq
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    (h : AreTopologicallyEquivalent ε₁ ε₂) :
    actionQuotientGenus ε₁ = actionQuotientGenus ε₂ := by
  rw [actionQuotientGenus_def, actionQuotientGenus_def]
  exact h.quotientHomeomorph.surfaceGenus_eq

/-- `AreTopologicallyEquivalent.quotientHomeomorph` preserves `cardStabilizerOnOrbit` on every
orbit. -/
@[simp, grind =]
theorem AreTopologicallyEquivalent.cardStabilizerOnOrbit_quotientHomeomorph
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    (h : AreTopologicallyEquivalent ε₁ ε₂)
    (q : MulAction.orbitRel.Quotient (actionSubgroup ε₁) S₁) :
    cardStabilizerOnOrbit (actionSubgroup ε₂) (h.quotientHomeomorph q) =
      cardStabilizerOnOrbit (actionSubgroup ε₁) q := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  let f := h.choose
  let σ := h.choose_spec.choose
  have heq := h.choose_spec.choose_spec.2
  let φ := actionSubgroupMulEquivOfConj f σ heq
  have hsmul := actionSubgroupMulEquivOfConj_smul f σ heq
  have hmk : h.quotientHomeomorph (Quotient.mk _ x) = Quotient.mk _ (f x) :=
    TauCeti.MulAction.orbitRelQuotientCongr_mk φ f.toEquiv hsmul x
  rw [hmk, cardStabilizerOnOrbit_mk, cardStabilizerOnOrbit_mk]
  let eStab : MulAction.stabilizer (actionSubgroup ε₁) x ≃
      MulAction.stabilizer (actionSubgroup ε₂) (f x) :=
    φ.toEquiv.subtypeEquiv fun u ↦ by
      rw [mem_stabilizer_iff, mem_stabilizer_iff]
      change u • x = x ↔ actionSubgroupMulEquivOfConj f σ heq u • f x = f x
      rw [← hsmul u x, f.injective.eq_iff]
  exact (Nat.card_congr eStab).symm

/-- `AreTopologicallyEquivalent.quotientHomeomorph` maps branch values of
`quotientFiniteHolomorphicMap (actionSubgroup ε₁)` bijectively onto branch values of
`quotientFiniteHolomorphicMap (actionSubgroup ε₂)`. -/
@[grind =]
theorem AreTopologicallyEquivalent.mem_branchValues_quotientHomeomorph_iff
    [ConnectedSpace S₁] [ConnectedSpace S₂]
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    [Finite (actionSubgroup ε₁)] [Finite (actionSubgroup ε₂)]
    (h : AreTopologicallyEquivalent ε₁ ε₂)
    (q : MulAction.orbitRel.Quotient (actionSubgroup ε₁) S₁) :
    h.quotientHomeomorph q ∈
        (quotientFiniteHolomorphicMap (actionSubgroup ε₂)).branchValues ↔
      q ∈ (quotientFiniteHolomorphicMap (actionSubgroup ε₁)).branchValues := by
  rw [mem_branchValues_quotientFiniteHolomorphicMap_iff,
    mem_branchValues_quotientFiniteHolomorphicMap_iff,
    h.cardStabilizerOnOrbit_quotientHomeomorph]

/-- Topologically equivalent holomorphic `G`-actions on compact connected Hausdorff `C¹` Riemann
surfaces have equal branch-order multisets. -/
theorem AreTopologicallyEquivalent.actionBranchOrderMultiset_eq
    [CompactSpace S₁] [ConnectedSpace S₁] [CompactSpace S₂] [ConnectedSpace S₂]
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    [Finite (actionSubgroup ε₁)] [Finite (actionSubgroup ε₂)]
    (h : AreTopologicallyEquivalent ε₁ ε₂) :
    actionBranchOrderMultiset ε₁ = actionBranchOrderMultiset ε₂ := by
  let e := h.quotientHomeomorph.toEquiv
  let B₁ := (quotientFiniteHolomorphicMap (actionSubgroup ε₁)).finite_branchValues.toFinset
  let B₂ := (quotientFiniteHolomorphicMap (actionSubgroup ε₂)).finite_branchValues.toFinset
  have hB : B₂ = B₁.map e.toEmbedding := by
    ext q₂
    rw [Finset.mem_map_equiv, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    simpa [e] using h.mem_branchValues_quotientHomeomorph_iff (e.symm q₂)
  rw [actionBranchOrderMultiset_def, actionBranchOrderMultiset_def,
    branchOrderMultiset_def, branchOrderMultiset_def]
  change B₁.val.map (cardStabilizerOnOrbit (actionSubgroup ε₁)) =
    B₂.val.map (cardStabilizerOnOrbit (actionSubgroup ε₂))
  rw [hB, Finset.map_val, Multiset.map_map]
  exact congrArg (B₁.val.map ·)
    (funext fun q ↦ (h.cardStabilizerOnOrbit_quotientHomeomorph q).symm)

/-- Topological equivalence preserves `HasGeometricSignature`. -/
theorem AreTopologicallyEquivalent.hasGeometricSignature_iff
    [CompactSpace S₁] [ConnectedSpace S₁] [CompactSpace S₂] [ConnectedSpace S₂]
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    [Finite (actionSubgroup ε₁)] [Finite (actionSubgroup ε₂)]
    (h : AreTopologicallyEquivalent ε₁ ε₂) (g₀ : ℕ) {r : ℕ} (c : Fin r → ℕ) :
    HasGeometricSignature ε₁ g₀ c ↔ HasGeometricSignature ε₂ g₀ c := by
  rw [PaperLib.Analysis.Complex.RiemannSurface.hasGeometricSignature_iff,
    PaperLib.Analysis.Complex.RiemannSurface.hasGeometricSignature_iff,
    h.injective_iff, h.actionQuotientGenus_eq, h.actionBranchOrderMultiset_eq]

private lemma exists_perm_of_ofFn_perm {α : Type*} :
    ∀ {r : ℕ} {c₁ c₂ : Fin r → α},
      (List.ofFn c₁).Perm (List.ofFn c₂) → ∃ τ : Equiv.Perm (Fin r), ∀ i, c₂ i = c₁ (τ i)
  | 0, _, _, _ => ⟨Equiv.refl _, fun i ↦ i.elim0⟩
  | r + 1, c₁, c₂, hperm => by
    have hmem : c₂ 0 ∈ List.ofFn c₁ :=
      hperm.symm.subset (by rw [List.ofFn_succ]; exact List.mem_cons_self)
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hmem
    let σ₀ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 k
    have hperm' : (List.ofFn (c₁ ∘ σ₀)).Perm (List.ofFn c₂) :=
      (σ₀.ofFn_comp_perm c₁).trans hperm
    have h0 : (c₁ ∘ σ₀) 0 = c₂ 0 := by simp [σ₀, hk]
    rw [List.ofFn_succ, List.ofFn_succ, h0] at hperm'
    obtain ⟨τ', hτ'⟩ := exists_perm_of_ofFn_perm hperm'.cons_inv
    let liftPerm : Equiv.Perm (Fin (r + 1)) :=
      { toFun := Fin.cases 0 fun j ↦ (τ' j).succ
        invFun := Fin.cases 0 fun j ↦ (τ'.symm j).succ
        left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
        right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
    refine ⟨liftPerm.trans σ₀, fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
    · simp [liftPerm, σ₀, hk]
    · simpa [liftPerm, Fin.tail] using hτ' j

/-- If topologically equivalent holomorphic `G`-actions have geometric signatures `(g₀₁; c₁)` and
`(g₀₂; c₂)` of equal branch length `r`, then `g₀₁ = g₀₂` and `c₂` is a coordinate permutation of
`c₁`. -/
theorem AreTopologicallyEquivalent.exists_perm_branchOrders_eq
    [CompactSpace S₁] [ConnectedSpace S₁] [CompactSpace S₂] [ConnectedSpace S₂]
    {ε₁ : G →* (S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁)} {ε₂ : G →* (S₂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)}
    [Finite (actionSubgroup ε₁)] [Finite (actionSubgroup ε₂)]
    (h : AreTopologicallyEquivalent ε₁ ε₂) {g₀₁ g₀₂ r : ℕ} {c₁ c₂ : Fin r → ℕ}
    (hs₁ : HasGeometricSignature ε₁ g₀₁ c₁) (hs₂ : HasGeometricSignature ε₂ g₀₂ c₂) :
    g₀₁ = g₀₂ ∧ ∃ τ : Equiv.Perm (Fin r), ∀ i, c₂ i = c₁ (τ i) := by
  refine ⟨hs₁.2.1.symm.trans (h.actionQuotientGenus_eq.trans hs₂.2.1), ?_⟩
  have hmul : Multiset.ofList (List.ofFn c₁) = Multiset.ofList (List.ofFn c₂) :=
    hs₁.2.2.symm.trans (h.actionBranchOrderMultiset_eq.trans hs₂.2.2)
  exact exists_perm_of_ofFn_perm (Multiset.coe_eq_coe.mp hmul)

end QuotientDescent

/-! ### Section 6: Cyclic Base Case on the Riemann Sphere (under standard Lean axioms) -/

section SphereCyclicBaseCase

private lemma sphereRotation_pow_self (n : ℕ) : sphereRotation n ^ n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact pow_zero _
  · have hpow := pow_orderOf_eq_one (sphereRotation n)
    rwa [orderOf_sphereRotation hn] at hpow

private def sphereCyclicAddHom (n : ℕ) :
    ZMod n →+ Additive (OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :=
  ZMod.lift n ⟨(zpowersHom _ (sphereRotation n)).toAdditive, by
    change Additive.ofMul (sphereRotation n ^ (n : ℤ)) = 0
    rw [zpow_natCast, sphereRotation_pow_self]
    rfl⟩

/-- Explicit holomorphic group action
`Multiplicative (ZMod n) →* (OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)` sending the generator
`Multiplicative.ofAdd 1` to the rotation `sphereRotation n`. -/
def sphereCyclicAction (n : ℕ) :
    Multiplicative (ZMod n) →* (OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) where
  toFun u := Additive.toMul (sphereCyclicAddHom n (Multiplicative.toAdd u))
  map_one' := by simp
  map_mul' u₁ u₂ := by simp [toAdd_mul]

/-- Evaluation of `sphereCyclicAction n` on `Multiplicative.ofAdd (k : ZMod n)` (`k : ℤ`). -/
@[simp, grind =]
theorem sphereCyclicAction_ofAdd_intCast (n : ℕ) (k : ℤ) :
    sphereCyclicAction n (Multiplicative.ofAdd (k : ZMod n)) = sphereRotation n ^ k := by
  change Additive.toMul (sphereCyclicAddHom n (k : ZMod n)) = sphereRotation n ^ k
  rw [sphereCyclicAddHom, ZMod.lift_coe]
  rfl

/-- Evaluation of `sphereCyclicAction n` on `Multiplicative.ofAdd (m : ZMod n)` (`m : ℕ`). -/
@[simp, grind =]
theorem sphereCyclicAction_ofAdd_natCast (n m : ℕ) :
    sphereCyclicAction n (Multiplicative.ofAdd (m : ZMod n)) = sphereRotation n ^ m := by
  simpa [zpow_natCast] using sphereCyclicAction_ofAdd_intCast n (m : ℤ)

/-- `sphereCyclicAction n` maps `Multiplicative.ofAdd 1` to `sphereRotation n`. -/
@[simp, grind =]
theorem sphereCyclicAction_ofAdd_one (n : ℕ) :
    sphereCyclicAction n (Multiplicative.ofAdd 1) = sphereRotation n := by
  simpa using sphereCyclicAction_ofAdd_intCast n 1

/-- The image subgroup `actionSubgroup (sphereCyclicAction n)` coincides with
`sphereCyclicSubgroup n` for every `n : ℕ`. -/
theorem actionSubgroup_sphereCyclicAction (n : ℕ) :
    actionSubgroup (sphereCyclicAction n) = sphereCyclicSubgroup n := by
  ext φ
  rw [mem_actionSubgroup_iff, sphereCyclicSubgroup_def, Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨ZMod.cast u.toAdd, ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨Multiplicative.ofAdd (k : ZMod n), ?_⟩⟩
  · rw [← sphereCyclicAction_ofAdd_intCast, ZMod.intCast_zmod_cast, ofAdd_toAdd, hu]
  · rw [sphereCyclicAction_ofAdd_intCast, hk]

/-- `actionSubgroup (sphereCyclicAction n)` is finite for every `n : ℕ`. -/
instance instFiniteActionSubgroupSphereCyclicAction (n : ℕ) :
    Finite (actionSubgroup (sphereCyclicAction n)) := by
  rw [actionSubgroup_sphereCyclicAction]
  infer_instance

/-- For `n ≠ 0`, `sphereCyclicAction n` is injective (effective). -/
theorem sphereCyclicAction_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (sphereCyclicAction n) := by
  have : NeZero n := ⟨hn⟩
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro u hu
  rw [MonoidHom.mem_ker] at hu
  let m : ℕ := u.toAdd.val
  have hval : sphereRotation n ^ m = 1 := by
    dsimp [m]
    rw [← sphereCyclicAction_ofAdd_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd, hu]
  have hdvd : orderOf (sphereRotation n) ∣ m := orderOf_dvd_of_pow_eq_one hval
  rw [orderOf_sphereRotation hn] at hdvd
  have hzero : u.toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt u.toAdd)
  exact Multiplicative.toAdd.injective (ZMod.val_injective n (by simpa using hzero))

/-- For `n ≠ 0`, the quotient of `OnePoint ℂ` by `sphereCyclicAction n` has genus `0`. -/
theorem actionQuotientGenus_sphereCyclicAction {n : ℕ} (hn : n ≠ 0) :
    actionQuotientGenus (sphereCyclicAction n) = 0 := by
  rw [actionQuotientGenus_def, actionSubgroup_sphereCyclicAction,
    (sphereCyclicQuotientBiholomorph hn).toHomeomorph.surfaceGenus_eq,
    TauCeti.surfaceGenus_onePoint_complex]

private lemma branchOrderMultiset_congr {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    {𝒢₁ 𝒢₂ : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)} [Finite 𝒢₁] [Finite 𝒢₂] (h : 𝒢₁ = 𝒢₂) :
    branchOrderMultiset 𝒢₁ = branchOrderMultiset 𝒢₂ := by
  subst h
  rfl

/-- For `2 ≤ n`, `sphereCyclicAction n` on `OnePoint ℂ` has branch-order multiset `{n, n}`. -/
theorem actionBranchOrderMultiset_sphereCyclicAction {n : ℕ} (hn : 2 ≤ n) :
    actionBranchOrderMultiset (sphereCyclicAction n) = {n, n} := by
  rw [actionBranchOrderMultiset_def,
    branchOrderMultiset_congr (actionSubgroup_sphereCyclicAction n),
    branchOrderMultiset_sphereCyclicSubgroup hn]

/-- **Geometric realization for `C_n` (under standard Lean axioms)**: for `2 ≤ n`,
`sphereCyclicAction n` on `OnePoint ℂ` has geometric signature `(0; n, n)`. -/
theorem hasGeometricSignature_sphereCyclicAction {n : ℕ} (hn : 2 ≤ n) :
    HasGeometricSignature (sphereCyclicAction n) 0 ![n, n] := by
  refine ⟨sphereCyclicAction_injective (by omega),
    actionQuotientGenus_sphereCyclicAction (by omega), ?_⟩
  rw [actionBranchOrderMultiset_sphereCyclicAction hn, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_zero]
  rfl

/-- Spherical orbifold signature `(0; n, n)` for `2 ≤ n`. -/
@[expose]
def sphereCyclicSignature {n : ℕ} (hn : 2 ≤ n) : OrbifoldSignature 2 :=
  OrbifoldSignature.spherical ![n, n] fun i ↦ by
    fin_cases i <;> simp <;> omega

/-- Quotient genus of `sphereCyclicSignature hn` is `0`. -/
@[simp, grind =]
theorem sphereCyclicSignature_quotientGenus {n : ℕ} (hn : 2 ≤ n) :
    (sphereCyclicSignature hn).quotientGenus = 0 := by rfl

/-- Branch-order tuple of `sphereCyclicSignature hn` is `![n, n]`. -/
@[simp, grind =]
theorem sphereCyclicSignature_branchOrders {n : ℕ} (hn : 2 ≤ n) :
    (sphereCyclicSignature hn).branchOrders = ![n, n] := by rfl

/-- Explicit spherical generating vector `(t, t⁻¹)` in `Multiplicative (ZMod n)` with
`t = Multiplicative.ofAdd 1`. -/
def sphereCyclicGenVec (n : ℕ) : Fin 2 → Multiplicative (ZMod n) :=
  ![Multiplicative.ofAdd 1, (Multiplicative.ofAdd 1)⁻¹]

/-- Definitional equation for `sphereCyclicGenVec`. -/
theorem sphereCyclicGenVec_def (n : ℕ) :
    sphereCyclicGenVec n = ![Multiplicative.ofAdd 1, (Multiplicative.ofAdd 1)⁻¹] := by rfl

/-- First coordinate of `sphereCyclicGenVec n`. -/
@[simp, grind =]
theorem sphereCyclicGenVec_zero (n : ℕ) :
    sphereCyclicGenVec n 0 = Multiplicative.ofAdd 1 := by rfl

/-- Second coordinate of `sphereCyclicGenVec n`. -/
@[simp, grind =]
theorem sphereCyclicGenVec_one (n : ℕ) :
    sphereCyclicGenVec n 1 = (Multiplicative.ofAdd 1)⁻¹ := by rfl

/-- For `2 ≤ n`, `sphereCyclicGenVec n` has ordered spherical type `![n, n]` in
`Multiplicative (ZMod n)`. -/
theorem hasSphericalType_sphereCyclicGenVec {n : ℕ} (hn : 2 ≤ n) :
    HasSphericalType (Multiplicative (ZMod n)) ![n, n] (sphereCyclicGenVec n) := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  have hord1 : orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
    rw [← orderOf_injective (sphereCyclicAction n) (sphereCyclicAction_injective hn0),
      sphereCyclicAction_ofAdd_one, orderOf_sphereRotation hn0]
  rw [hasSphericalType_iff, isSphericalSystem_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [eq_top_iff]
    intro u _
    have hgen : Multiplicative.ofAdd (1 : ZMod n) ∈
        Subgroup.closure (Set.range (sphereCyclicGenVec n)) :=
      Subgroup.subset_closure ⟨0, rfl⟩
    have hpow : (Multiplicative.ofAdd (1 : ZMod n)) ^ u.toAdd.val = u := by
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    exact hpow ▸ Subgroup.pow_mem _ hgen u.toAdd.val
  · simp [sphereCyclicGenVec_def, List.ofFn_succ]
  · intro i
    fin_cases i
    · simp [hord1]
    · simp [orderOf_inv, hord1]

/-- For `2 ≤ n`, `sphereCyclicGenVec n` is an orbifold generating vector for
`sphereCyclicSignature hn` in `Multiplicative (ZMod n)`. -/
theorem isOrbifoldGeneratingVector_sphereCyclicGenVec {n : ℕ} (hn : 2 ≤ n) :
    IsOrbifoldGeneratingVector (Multiplicative (ZMod n)) (sphereCyclicSignature hn)
      Fin.elim0 Fin.elim0 (sphereCyclicGenVec n) :=
  (isOrbifoldGeneratingVector_spherical_iff ![n, n] _ Fin.elim0 Fin.elim0
    (sphereCyclicGenVec n)).mpr (hasSphericalType_sphereCyclicGenVec hn)

/-- For `2 ≤ n`, `(Nat.card (Multiplicative (ZMod n)), 0, sphereCyclicSignature hn)` satisfies the
Riemann--Hurwitz equation. -/
theorem satisfiesRiemannHurwitz_sphereCyclicSignature {n : ℕ} (hn : 2 ≤ n) :
    SatisfiesRiemannHurwitz (Nat.card (Multiplicative (ZMod n))) 0
      (sphereCyclicSignature hn) := by
  have : NeZero n := ⟨by omega⟩
  have hn_rat : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [satisfiesRiemannHurwitz_iff, hcard, Fin.sum_univ_two]
  simp only [sphereCyclicSignature_quotientGenus, sphereCyclicSignature_branchOrders,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Nat.cast_zero, mul_zero, zero_sub]
  field_simp
  ring

end SphereCyclicBaseCase

end PaperLib.Analysis.Complex.RiemannSurface

end

end
