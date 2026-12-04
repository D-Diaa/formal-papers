module

public import PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.Orientation
public import PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.Quotient
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization

import PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.Finiteness
import PaperLib.Topology.SurfaceMappingClass.DnbSurfaceClassification
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus
import TauCeti.Algebra.Order.Field.OrbifoldDeficit

/-!
# Euler--Genus Identity, Group-Action Riemann--Hurwitz, and Hurwitz's `84(g - 1)` Bound

This module establishes the closed Euler--genus identity, finite-puncture Euler characteristic,
holomorphic Riemann--Hurwitz genus formula, rational group-action Riemann--Hurwitz formula, and
Hurwitz's `84(g - 1)` automorphism theorem under standard Lean axioms for compact connected
Hausdorff `C¹` Riemann surfaces:

1. **Closed Euler--genus identity, punctures, and holomorphic Riemann--Hurwitz**: combining the
   topological classification of closed oriented `2`-manifolds with the canonical integral
   homological orientation `PaperLib.Analysis.Complex.RiemannSurface.homologicalOrientation`
   identifies every compact connected Hausdorff `C¹` Riemann surface `S` up to homeomorphism with
   `OnePoint ℂ`, `Circle × Circle`, or `TauCeti.UpperHalfPlane.HyperbolicSurface hg` (`2 ≤ g`).
   This proves that the first rational Betti number `finrank ℚ H₁(S; ℚ)` is even and equal to
   `2 * TauCeti.surfaceGenus S`, yields `@eulerChar S _ (finiteCWType S) = 2 - 2 * surfaceGenus S`
   and the finite-puncture identity
   `@eulerChar ↥Bᶜ _ (finiteCWType_compl_of_finite hB) = 2 - 2 * surfaceGenus Y - B.ncard`, and
   deduces the classical holomorphic Riemann--Hurwitz genus formula
   `2 * surfaceGenus X - 2 = degree f * (2 * surfaceGenus Y - 2) + ramificationDegree f` together
   with genus monotonicity `surfaceGenus Y ≤ surfaceGenus X`.
2. **Group-action Riemann--Hurwitz and Hurwitz's `84(g - 1)` theorem**: specializing holomorphic
   Riemann--Hurwitz to the branched orbit projection `quotientFiniteHolomorphicMap 𝒢` of a finite
   subgroup `𝒢 ≤ S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S` expresses `(2 * surfaceGenus S - 2 : ℚ)` as `|𝒢|` times the
   rational orbifold deficit of `S / 𝒢` and `branchOrderMultiset 𝒢` (with quotient genus
   monotonicity `surfaceGenus (S / 𝒢) ≤ surfaceGenus S`). When `2 ≤ surfaceGenus S`, combining the
   `1 / 42` lower bound on positive hyperbolic branch deficits with Schwarz--Klein automorphism
   finiteness yields `Nat.card 𝒢 ≤ 84 * (surfaceGenus S - 1)` and **Hurwitz's Automorphism Theorem
   (1893)** `1 ≤ Nat.card (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) ≤ 84 * (surfaceGenus S - 1)` (as well as
   `Nat.card (S ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) ≤ 84 * (surfaceGenus S - 1)` for every `n ≠ 0`).
3. **Intended-domain non-vacuity witnesses**: explicit evaluations (under standard Lean axioms) on
   the closed hyperbolic Riemann surfaces `TauCeti.UpperHalfPlane.HyperbolicSurface hg` (`2 ≤ g`)
   and on the cyclic rotation quotients `OnePoint ℂ / sphereCyclicSubgroup n` (`2 ≤ n`).

## Main declarations

Under `namespace PaperLib.Analysis.Complex.RiemannSurface`:

* `even_finrank_singularHomology_one`, `finrank_singularHomology_one_eq_two_mul_surfaceGenus`,
  `eulerChar_eq_two_sub_two_mul_surfaceGenus`: evenness of `finrank ℚ H₁(S; ℚ)`, exact formula
  `2 * surfaceGenus S`, and closed Euler--genus identity `χ(S) = 2 - 2 * surfaceGenus S`.
* `eulerChar_compl_eq_two_sub_two_mul_surfaceGenus_sub_ncard`, `two_mul_surfaceGenus_sub_two_eq`,
  `surfaceGenus_le_of_finiteHolomorphicMap`: Euler characteristic of a finitely punctured compact
  connected Riemann surface, the holomorphic Riemann--Hurwitz genus formula, and genus monotonicity
  along finite holomorphic maps.
* `two_mul_surfaceGenus_sub_two_eq_quotient`, `surfaceGenus_quotient_le`,
  `natCard_subgroup_le_eighty_four_mul_surfaceGenus_sub_one`,
  `one_le_natCard_diffeomorph_of_two_le_surfaceGenus`,
  `natCard_diffeomorph_le_eighty_four_mul_surfaceGenus_sub_one`,
  `natCard_diffeomorph_of_ne_zero_le_eighty_four_mul_surfaceGenus_sub_one`: rational group-action
  Riemann--Hurwitz formula, quotient genus monotonicity, and Hurwitz's `84(g - 1)` bound for
  finite subgroups and full automorphism groups.
* `finite_and_natCard_diffeomorph_hyperbolicSurface`,
  `exists_compact_riemannSurface_natCard_diffeomorph_le`,
  `surfaceGenus_quotient_sphereCyclicSubgroup`:
  concrete intended-domain non-vacuity witnesses in genera `g ≥ 2` and `0`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.Complex.RiemannSurface

open AlgebraicTopology CategoryTheory Module MulAction Set TauCeti TauCeti.RiemannSurface
  Topology
open scoped ContDiff Manifold PaperLib.Analysis.Complex.RiemannSurface

/-! ### Section 1: Closed Euler--Genus Identity, Punctures, and Holomorphic Riemann--Hurwitz -/

section EulerGenusAndRiemannHurwitz

/-- Every compact connected Hausdorff `C¹` Riemann surface is homeomorphic to `OnePoint ℂ`,
`Circle × Circle`, or `TauCeti.UpperHalfPlane.HyperbolicSurface hg` for some `g ≥ 2`. -/
private theorem exists_homeomorph_standardModel (S : Type)
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] :
    Nonempty (S ≃ₜ OnePoint ℂ) ∨
      Nonempty (S ≃ₜ Circle × Circle) ∨
      ∃ (g : ℕ) (hg : 2 ≤ g),
        Nonempty (S ≃ₜ TauCeti.UpperHalfPlane.HyperbolicSurface hg) := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨w, hw, ⟨ePoly⟩⟩ :=
    Homeomorph.MappingClassGroup.exists_surfaceWord_homeomorph_of_closed_surface
      (S := S) (E := ℂ) Complex.finrank_real_complex
  rcases Homeomorph.MappingClassGroup.polygonQuotient_orientable_of_homologicalOrientation
      Complex.finrank_real_complex ⟨homologicalOrientation S⟩ hw ePoly with
    hSph | ⟨g, _, ⟨eNorm⟩⟩
  · obtain ⟨eSph⟩ := hSph
    obtain ⟨eOne⟩ := Homeomorph.MappingClassGroup.polygonQuotient_sphereWord_homeomorph
    exact Or.inl ⟨eSph.trans eOne⟩
  · by_cases hg_eq : g = 1
    · subst hg_eq
      obtain ⟨eTorus⟩ :=
        Homeomorph.MappingClassGroup.polygonQuotient_orientableWord_one_homeomorph
      exact Or.inr (Or.inl ⟨eNorm.trans eTorus⟩)
    · have hg2 : 2 ≤ g := by omega
      have : NeZero g := ⟨by omega⟩
      exact Or.inr (Or.inr ⟨g, hg2,
        ⟨eNorm.trans (TauCeti.UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface
          hg2)⟩⟩)

/-- Every compact connected Hausdorff `C¹` Riemann surface `S` has an even first rational Betti
number `finrank ℚ H₁(S; ℚ)`. -/
theorem even_finrank_singularHomology_one (S : Type)
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] :
    Even (finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of S))) := by
  have : FiniteCWType S := finiteCWType S
  rw [← (homologicalOrientation S).eulerChar_eq_two_sub_two_mul_surfaceGenus_iff
    Complex.finrank_real_complex]
  rcases exists_homeomorph_standardModel S with hSph | hTorus | ⟨g, hg2, ⟨eHyp⟩⟩
  · obtain ⟨eSph⟩ := hSph
    rw [eSph.eulerChar_eq, eSph.surfaceGenus_eq, TauCeti.eulerChar_onePoint,
      Complex.finrank_real_complex, TauCeti.surfaceGenus_onePoint_complex]
    norm_num
  · obtain ⟨eTorus⟩ := hTorus
    rw [eTorus.eulerChar_eq, eTorus.surfaceGenus_eq, eulerChar_prod, eulerChar_circle,
      TauCeti.surfaceGenus_circle_prod_circle]
    norm_num
  · rw [eHyp.eulerChar_eq, eHyp.surfaceGenus_eq,
      TauCeti.UpperHalfPlane.eulerChar_hyperbolicSurface hg2,
      TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg2]

/-- For every compact connected Hausdorff `C¹` Riemann surface `S`, the first rational Betti number
equals twice the homological genus: `finrank ℚ H₁(S; ℚ) = 2 * TauCeti.surfaceGenus S`. -/
theorem finrank_singularHomology_one_eq_two_mul_surfaceGenus (S : Type)
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] :
    finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of S)) = 2 * TauCeti.surfaceGenus S := by
  obtain ⟨k, hk⟩ := even_finrank_singularHomology_one S
  rw [TauCeti.surfaceGenus_def, hk]
  omega

/-- **Closed Euler--genus identity**: every compact connected Hausdorff `C¹` Riemann surface `S`
satisfies `@eulerChar S _ (finiteCWType S) = 2 - 2 * TauCeti.surfaceGenus S`. -/
theorem eulerChar_eq_two_sub_two_mul_surfaceGenus (S : Type)
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] :
    @eulerChar S _ (finiteCWType S) = 2 - 2 * (TauCeti.surfaceGenus S : ℤ) := by
  rw [eulerChar_eq_two_sub_finrank_singularHomology_one S,
    finrank_singularHomology_one_eq_two_mul_surfaceGenus S]
  push_cast
  ring

/-- Puncturing a compact connected Hausdorff `C¹` Riemann surface `Y` at any finite subset
`B : Set Y` yields `@eulerChar ↥Bᶜ _ (finiteCWType_compl_of_finite hB) =
2 - 2 * TauCeti.surfaceGenus Y - B.ncard`. -/
theorem eulerChar_compl_eq_two_sub_two_mul_surfaceGenus_sub_ncard
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {B : Set Y} (hB : B.Finite) :
    @eulerChar ↥Bᶜ _ (finiteCWType_compl_of_finite hB) =
      2 - 2 * (TauCeti.surfaceGenus Y : ℤ) - (B.ncard : ℤ) := by
  have : FiniteCWType Y := finiteCWType Y
  have : FiniteCWType ↥Bᶜ := finiteCWType_compl_of_finite hB
  rw [TauCeti.eulerChar_compl_of_finite_of_finrank_eq_two Complex.finrank_real_complex hB,
    eulerChar_eq_two_sub_two_mul_surfaceGenus Y]

/-- **Holomorphic Riemann--Hurwitz genus formula**: for any finite holomorphic map
`f : FiniteHolomorphicMap X Y` from a compact connected Hausdorff `C¹` Riemann surface `X` to a
connected Hausdorff `C¹` Riemann surface `Y`,
`2 * surfaceGenus X - 2 = degree f * (2 * surfaceGenus Y - 2) + ramificationDegree f`. -/
theorem two_mul_surfaceGenus_sub_two_eq
    {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    (f : FiniteHolomorphicMap X Y) :
    2 * (TauCeti.surfaceGenus X : ℤ) - 2 =
      (degree f : ℤ) * (2 * (TauCeti.surfaceGenus Y : ℤ) - 2) + (ramificationDegree f : ℤ) := by
  have : CompactSpace Y := f.surjective.compactSpace f.holomorphic.continuous
  have hχ := eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree f
  rw [eulerChar_eq_two_sub_two_mul_surfaceGenus X,
    eulerChar_eq_two_sub_two_mul_surfaceGenus Y] at hχ
  linarith

/-- **Genus monotonicity for finite holomorphic maps**: if `f : FiniteHolomorphicMap X Y` maps a
compact connected Hausdorff `C¹` Riemann surface `X` to a connected Hausdorff `C¹` Riemann surface
`Y`, then `TauCeti.surfaceGenus Y ≤ TauCeti.surfaceGenus X`. -/
theorem surfaceGenus_le_of_finiteHolomorphicMap
    {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    (f : FiniteHolomorphicMap X Y) :
    TauCeti.surfaceGenus Y ≤ TauCeti.surfaceGenus X := by
  rcases Nat.eq_zero_or_pos (TauCeti.surfaceGenus Y) with hgY | hgY
  · omega
  · have hrh := two_mul_surfaceGenus_sub_two_eq f
    have hd : (1 : ℤ) ≤ (degree f : ℤ) := by exact_mod_cast degree_pos f
    have hgYZ : (0 : ℤ) ≤ 2 * (TauCeti.surfaceGenus Y : ℤ) - 2 := by omega
    have hram : (0 : ℤ) ≤ (ramificationDegree f : ℤ) := Nat.cast_nonneg _
    have hge : 2 * (TauCeti.surfaceGenus Y : ℤ) - 2 ≤ 2 * (TauCeti.surfaceGenus X : ℤ) - 2 := by
      rw [hrh]
      nlinarith [hgYZ, hram]
    omega

end EulerGenusAndRiemannHurwitz

/-! ### Section 2: Group-Action Riemann--Hurwitz Formula and Hurwitz's `84(g - 1)` Theorem -/

section HurwitzBound

/-- **Rational group-action Riemann--Hurwitz formula**: for a compact connected Hausdorff `C¹`
Riemann surface `S` and any finite subgroup `𝒢` of biholomorphisms `S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S`,
`2 * surfaceGenus S - 2 = |𝒢| * (2 * surfaceGenus (S / 𝒢) - 2 + ∑_{c ∈ branchOrderMultiset 𝒢}
(1 - 1 / c))` in `ℚ`. -/
theorem two_mul_surfaceGenus_sub_two_eq_quotient
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite 𝒢] :
    2 * (TauCeti.surfaceGenus S : ℚ) - 2 =
      (Nat.card 𝒢 : ℚ) *
        (2 * (TauCeti.surfaceGenus (MulAction.orbitRel.Quotient 𝒢 S) : ℚ) - 2 +
          ((branchOrderMultiset 𝒢).map (fun c : ℕ ↦ 1 - 1 / (c : ℚ))).sum) := by
  have hZ := two_mul_surfaceGenus_sub_two_eq (quotientFiniteHolomorphicMap 𝒢)
  have hQ : ((2 * (TauCeti.surfaceGenus S : ℤ) - 2 : ℤ) : ℚ) =
      (((degree (quotientFiniteHolomorphicMap 𝒢) : ℤ) *
        (2 * (TauCeti.surfaceGenus (MulAction.orbitRel.Quotient 𝒢 S) : ℤ) - 2) +
        (ramificationDegree (quotientFiniteHolomorphicMap 𝒢) : ℤ) : ℤ) : ℚ) :=
    congrArg (Int.cast (R := ℚ)) hZ
  push_cast at hQ
  rw [degree_quotientFiniteHolomorphicMap,
    ramificationDegree_quotientFiniteHolomorphicMap_rat] at hQ
  linarith

/-- Passing to the orbit quotient `S / 𝒢` by a finite biholomorphism subgroup `𝒢` on a compact
connected Hausdorff `C¹` Riemann surface `S` never increases homological genus:
`TauCeti.surfaceGenus (MulAction.orbitRel.Quotient 𝒢 S) ≤ TauCeti.surfaceGenus S`. -/
theorem surfaceGenus_quotient_le
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite 𝒢] :
    TauCeti.surfaceGenus (MulAction.orbitRel.Quotient 𝒢 S) ≤ TauCeti.surfaceGenus S :=
  surfaceGenus_le_of_finiteHolomorphicMap (quotientFiniteHolomorphicMap 𝒢)

/-- **Subgroup Hurwitz `84(g - 1)` bound**: on a compact connected Hausdorff `C¹` Riemann surface
`S` with `2 ≤ TauCeti.surfaceGenus S`, every finite subgroup `𝒢` of `S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S` satisfies
`Nat.card 𝒢 ≤ 84 * (TauCeti.surfaceGenus S - 1)`. -/
theorem natCard_subgroup_le_eighty_four_mul_surfaceGenus_sub_one
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    (hg : 2 ≤ TauCeti.surfaceGenus S)
    (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite 𝒢] :
    Nat.card 𝒢 ≤ 84 * (TauCeti.surfaceGenus S - 1) :=
  TauCeti.card_le_eighty_four_mul_sub_one hg
    (two_mul_surfaceGenus_sub_two_eq_quotient 𝒢).symm

/-- For every compact connected Hausdorff `C¹` Riemann surface `S` with
`2 ≤ TauCeti.surfaceGenus S`, the biholomorphism group `S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S` has positive
`Nat.card` (`1 ≤ Nat.card ...`), since it is finite and contains the identity automorphism. -/
theorem one_le_natCard_diffeomorph_of_two_le_surfaceGenus
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    (hg : 2 ≤ TauCeti.surfaceGenus S) :
    1 ≤ Nat.card (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) := by
  have : Finite (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) := finite_diffeomorph_of_two_le_surfaceGenus S hg
  exact Nat.card_pos

/-- **Hurwitz's Automorphism Theorem (1893)**: for every compact connected Hausdorff `C¹` Riemann
surface `S` with `2 ≤ TauCeti.surfaceGenus S`, the full biholomorphism group `S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S`
has cardinality at most `84 * (TauCeti.surfaceGenus S - 1)`. -/
theorem natCard_diffeomorph_le_eighty_four_mul_surfaceGenus_sub_one
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    (hg : 2 ≤ TauCeti.surfaceGenus S) :
    Nat.card (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) ≤ 84 * (TauCeti.surfaceGenus S - 1) := by
  have : Finite (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) := finite_diffeomorph_of_two_le_surfaceGenus S hg
  rw [← Subgroup.card_top (G := (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S))]
  exact natCard_subgroup_le_eighty_four_mul_surfaceGenus_sub_one hg ⊤

/-- Regularity-general form of **Hurwitz's Automorphism Theorem**: for every nonzero regularity
order `n : ℕ∞ω` (`n ≠ 0`) and every compact connected Hausdorff `C¹` Riemann surface `S` with
`2 ≤ TauCeti.surfaceGenus S`, the `C^n` complex automorphism group `S ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ S` has
cardinality at most `84 * (TauCeti.surfaceGenus S - 1)`. -/
theorem natCard_diffeomorph_of_ne_zero_le_eighty_four_mul_surfaceGenus_sub_one
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    {n : ℕ∞ω} (hn : n ≠ 0) (hg : 2 ≤ TauCeti.surfaceGenus S) :
    Nat.card (S ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) ≤ 84 * (TauCeti.surfaceGenus S - 1) :=
  (Nat.card_congr (diffeomorphOrderMulEquiv S hn (by simp : (∞ : ℕ∞ω) ≠ 0)).toEquiv).trans_le
    (natCard_diffeomorph_le_eighty_four_mul_surfaceGenus_sub_one hg)

end HurwitzBound

/-! ### Section 3: Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Hyperbolic genus-`g` non-vacuity witness (`g ≥ 2`)**: the closed hyperbolic Riemann surface
`TauCeti.UpperHalfPlane.HyperbolicSurface hg` satisfies all compact connected Hausdorff `C¹`
Riemann surface hypotheses with `surfaceGenus = g`, finite automorphism group, and
`Nat.card (HyperbolicSurface hg ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ HyperbolicSurface hg) ≤ 84 * (g - 1)`. -/
theorem finite_and_natCard_diffeomorph_hyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    Finite (TauCeti.UpperHalfPlane.HyperbolicSurface hg ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
        TauCeti.UpperHalfPlane.HyperbolicSurface hg) ∧
      Nat.card (TauCeti.UpperHalfPlane.HyperbolicSurface hg ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
        TauCeti.UpperHalfPlane.HyperbolicSurface hg) ≤ 84 * (g - 1) := by
  have hgS : TauCeti.surfaceGenus (TauCeti.UpperHalfPlane.HyperbolicSurface hg) = g :=
    TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg
  have hg2 : 2 ≤ TauCeti.surfaceGenus (TauCeti.UpperHalfPlane.HyperbolicSurface hg) :=
    hgS.symm ▸ hg
  refine ⟨finite_diffeomorph_of_two_le_surfaceGenus _ hg2, ?_⟩
  simpa only [hgS] using natCard_diffeomorph_le_eighty_four_mul_surfaceGenus_sub_one hg2

/-- Explicit existential witness across every genus `g ≥ 2`: `HyperbolicSurface hg` inhabits all
hypotheses of Hurwitz's automorphism theorem with positive finite automorphism group cardinality at
most `84 * (g - 1)`. -/
theorem exists_compact_riemannSurface_natCard_diffeomorph_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ConnectedSpace S) (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) 1 S),
      TauCeti.surfaceGenus S = g ∧
        Finite (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) ∧
        1 ≤ Nat.card (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) ∧
        Nat.card (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) ≤ 84 * (g - 1) := by
  obtain ⟨hfin, hle⟩ := finite_and_natCard_diffeomorph_hyperbolicSurface hg
  exact ⟨TauCeti.UpperHalfPlane.HyperbolicSurface hg, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg, hfin, Nat.card_pos, hle⟩

/-- **Spherical cyclic quotient genus witness (`n ≥ 2`)**: for the order-`n` cyclic rotation
subgroup `sphereCyclicSubgroup n` on the Riemann sphere `OnePoint ℂ` (with branch-order multiset
`{n, n}`), the quotient Riemann surface `OnePoint ℂ / sphereCyclicSubgroup n` has homological
genus `0`. -/
theorem surfaceGenus_quotient_sphereCyclicSubgroup {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.surfaceGenus
      (MulAction.orbitRel.Quotient (sphereCyclicSubgroup n) (OnePoint ℂ)) = 0 := by
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hrh := two_mul_surfaceGenus_sub_two_eq_quotient (sphereCyclicSubgroup n)
  rw [TauCeti.surfaceGenus_onePoint_complex, card_sphereCyclicSubgroup (by omega),
    branchOrderMultiset_sphereCyclicSubgroup hn] at hrh
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton, CharP.cast_eq_zero, mul_zero, zero_sub,
    one_div] at hrh
  set g₀ :=
    TauCeti.surfaceGenus (MulAction.orbitRel.Quotient (sphereCyclicSubgroup n) (OnePoint ℂ))
  have hmul : (n : ℚ) * (n : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hn0
  have hgQ : (g₀ : ℚ) = 0 := by
    have hlin : 2 * ((n : ℚ) * (g₀ : ℚ)) = 0 := by linear_combination -hrh + 2 * hmul
    rcases mul_eq_zero.1 hlin with h2 | hng
    · norm_num at h2
    · exact (mul_eq_zero.1 hng).resolve_left hn0
  exact Nat.cast_eq_zero.1 hgQ

end NonVacuityWitnesses

end PaperLib.Analysis.Complex.RiemannSurface
