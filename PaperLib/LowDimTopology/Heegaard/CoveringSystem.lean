/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere

import Mathlib.Analysis.MeanInequalities
import TauCeti.Data.ZMod.Units
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Covering Heegaard Diagrams, Generator Product Bounds, and Integral Kernel Bases

This module develops three general combinatorial and linear-algebraic tools for pointed Heegaard
diagrams and periodic-domain estimates, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Generator count product bounds (`TauCeti.HeegaardIntersectionSystem`)**:
   `card_generator_le_prod_alpha_card` and `card_generator_le_prod_beta_card` bound the generator
   count by the product of `α`- and `β`-fiber intersection counts, with `n = 2` equality and
   strict-inequality witnesses.
2. **Finite covering morphisms of region systems (`TauCeti.HeegaardRegionSystem`)**:
   `CoveringMap H' H` packages a region-weighted covering morphism with positive sheet degrees
   `regionDeg`, boundary-fiber matching, and basepoint lifting; `pullbackDomain` and
   `pushforwardDomain` preserve `periodicDomains`, yielding invariance of weak admissibility
   (`CoveringMap.weaklyAdmissible_iff`), alongside `coverGenus`, Riemann–Hurwitz identities,
   and a degree-`2` covering witness over `circleTimesSphere 0`.
3. **Maximal-minor integral kernel basis (`Matrix`)**:
   `exists_integral_kernel_basis_maxMinor` constructs a `ℚ`-independent integral kernel basis of
   size `b = n - r` with peak bound `R > 0`, `R • ker_ℤ ⊆ span_ℤ`, and Hadamard/AM-GM bound
   `R ≤ ((∑ i, ∑ j, |A i j|) / r) ^ r`, plus `Fin 2 × Fin 3` witnesses.

## Main definitions

- `TauCeti.HeegaardIntersectionSystem.twoCurveEqualIntersection`,
  `TauCeti.HeegaardIntersectionSystem.twoCurveStrictIntersection`:
  `n = 2` Heegaard intersection systems attaining equality and strict inequality in the
  generator product upper bound.
- `TauCeti.HeegaardRegionSystem.CoveringMap`,
  `TauCeti.HeegaardRegionSystem.CoveringMap.pullbackDomain`,
  `TauCeti.HeegaardRegionSystem.CoveringMap.pushforwardDomain`:
  region-weighted covering morphisms between pointed Heegaard region systems, together with
  pullback and degree-weighted pushforward homomorphisms on domains.
- `TauCeti.HeegaardRegionSystem.coverGenus`,
  `TauCeti.HeegaardRegionSystem.doubleCoverCircleTimesSphere`,
  `TauCeti.HeegaardRegionSystem.doubleCoverCircleTimesSphereCoveringMap`:
  cover genus formula and an explicit degree-`2` covering over `circleTimesSphere 0`.

## Main results

- `TauCeti.HeegaardIntersectionSystem.card_generator_le_prod_alpha_card`,
  `TauCeti.HeegaardIntersectionSystem.card_generator_le_prod_beta_card`,
  `TauCeti.HeegaardIntersectionSystem.card_generator_twoCurveEqualIntersection`,
  `TauCeti.HeegaardIntersectionSystem.card_generator_twoCurveStrictIntersection`:
  fiberwise product bounds on generator counts and concrete witnesses.
- `TauCeti.HeegaardRegionSystem.CoveringMap.alphaBoundary_pullbackDomain`,
  `TauCeti.HeegaardRegionSystem.CoveringMap.betaBoundary_pullbackDomain`,
  `TauCeti.HeegaardRegionSystem.CoveringMap.alphaBoundary_pushforwardDomain`,
  `TauCeti.HeegaardRegionSystem.CoveringMap.betaBoundary_pushforwardDomain`,
  `TauCeti.HeegaardRegionSystem.CoveringMap.pullbackDomain_mem_periodicDomains`,
  `TauCeti.HeegaardRegionSystem.CoveringMap.pushforwardDomain_mem_periodicDomains`,
  `TauCeti.HeegaardRegionSystem.CoveringMap.weaklyAdmissible_iff`:
  commutation of boundary maps with pullback and pushforward, periodic-domain preservation, and
  invariance of weak admissibility under finite coverings.
- `TauCeti.HeegaardRegionSystem.eulerChar_coverGenus`,
  `TauCeti.HeegaardRegionSystem.curveCount_coverGenus`,
  `TauCeti.HeegaardRegionSystem.weaklyAdmissible_doubleCoverCircleTimesSphere`:
  Riemann–Hurwitz identities and weak admissibility of the degree-`2` covering witness.
- `Matrix.exists_integral_kernel_basis_maxMinor`,
  `Matrix.integralKernelBasis_finTwoThree_witness`,
  `Matrix.integralKernelBasis_finTwoThree_sharp_witness`:
  Cramer/maximal-minor construction of an integral kernel basis with Hadamard/AM-GM peak bound
  and concrete `Fin 2 × Fin 3` witnesses.

## References

- P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. (2) **159** (2004), no. 3, 1027–1158,
  `doi:10.4007/annals.2004.159.1027`.
- E. Bombieri and J. D. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983), 11–32,
  `doi:10.1007/bf01393823`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, Cambridge, 2002,
  ISBN `0-521-79540-0`.

## Tags

Heegaard diagram, covering map, weak admissibility, periodic domain, integral kernel basis,
Hadamard bound
-/

public section

open Finset

namespace TauCeti.HeegaardIntersectionSystem

section ProductBound

variable {n : ℕ} {Point : Type*}

/-- The number of Heegaard generators is at most the product over the `α`-curves of the
intersection counts on each `α`-curve. -/
theorem card_generator_le_prod_alpha_card [Fintype Point]
    (D : HeegaardIntersectionSystem n Point) :
    Fintype.card D.Generator ≤ ∏ i : Fin n, Fintype.card {p : Point // D.alpha p = i} := by
  classical
  let f : D.Generator → ∀ i : Fin n, {p : Point // D.alpha p = i} :=
    fun g i ↦ ⟨D.point g i, by simp⟩
  have hf : Function.Injective f := by
    intro g₁ g₂ h
    exact D.point_injective (funext fun i ↦ congrArg Subtype.val (congrFun h i))
  calc
    Fintype.card D.Generator ≤ Fintype.card (∀ i : Fin n, {p : Point // D.alpha p = i}) :=
      Fintype.card_le_of_injective f hf
    _ = ∏ i : Fin n, Fintype.card {p : Point // D.alpha p = i} := Fintype.card_pi

/-- The number of Heegaard generators is at most the product over the `β`-curves of the
intersection counts on each `β`-curve. -/
theorem card_generator_le_prod_beta_card [Fintype Point]
    (D : HeegaardIntersectionSystem n Point) :
    Fintype.card D.Generator ≤ ∏ j : Fin n, Fintype.card {p : Point // D.beta p = j} := by
  classical
  let f : D.Generator → ∀ j : Fin n, {p : Point // D.beta p = j} :=
    fun g j ↦ ⟨D.point g (g.1.symm j), by simp⟩
  have hf : Function.Injective f := by
    intro g₁ g₂ h
    have hpt : ∀ j, D.point g₁ (g₁.1.symm j) = D.point g₂ (g₂.1.symm j) :=
      fun j ↦ congrArg Subtype.val (congrFun h j)
    have hperm : g₁.1 = g₂.1 := Equiv.symm_bijective.injective <| Equiv.ext fun j ↦ by
      have ha := congrArg D.alpha (hpt j)
      simpa using ha
    exact D.point_injective <| funext fun i ↦ by
      have h1 := hpt (g₁.1 i)
      simpa [hperm] using h1
  calc
    Fintype.card D.Generator ≤ Fintype.card (∀ j : Fin n, {p : Point // D.beta p = j}) :=
      Fintype.card_le_of_injective f hf
    _ = ∏ j : Fin n, Fintype.card {p : Point // D.beta p = j} := Fintype.card_pi

/-- A two-curve intersection system on `Fin 4` where every `α₀`-point meets `β₀` and every
`α₁`-point meets `β₁`, realizing equality in the generator product upper bound. -/
@[expose] def twoCurveEqualIntersection : HeegaardIntersectionSystem 2 (Fin 4) where
  pointFintype := inferInstance
  alpha := ![0, 0, 1, 1]
  beta := ![0, 0, 1, 1]

private theorem natCard_subtype_fin {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    Nat.card {p : Fin k // P p} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem permanent_fin_two (M : Matrix (Fin 2) (Fin 2) ℕ) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, h, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two]

/-- For `twoCurveEqualIntersection`, equality holds in both product upper bounds (`4 = 2 * 2`). -/
theorem card_generator_twoCurveEqualIntersection :
    Fintype.card twoCurveEqualIntersection.Generator = 4 ∧
      (∏ i : Fin 2, Fintype.card {p : Fin 4 // twoCurveEqualIntersection.alpha p = i}) = 4 ∧
      (∏ j : Fin 2, Fintype.card {p : Fin 4 // twoCurveEqualIntersection.beta p = j}) = 4 := by
  refine ⟨?_, by decide, by decide⟩
  rw [twoCurveEqualIntersection.generator_card, permanent_fin_two]
  simp only [Matrix.of_apply, twoCurveEqualIntersection, natCard_subtype_fin]
  decide

/-- A two-curve intersection system on `Fin 3` with nonempty `α`- and `β`-fibers where the
generator product bound is strict (`1 < 2`). -/
@[expose] def twoCurveStrictIntersection : HeegaardIntersectionSystem 2 (Fin 3) where
  pointFintype := inferInstance
  alpha := ![0, 1, 1]
  beta := ![0, 0, 1]

/-- For `twoCurveStrictIntersection`,
`card Generator = 1 < 2 = ∏ #α⁻¹(i) = ∏ #β⁻¹(j)`. -/
theorem card_generator_twoCurveStrictIntersection :
    Fintype.card twoCurveStrictIntersection.Generator = 1 ∧
      (∏ i : Fin 2, Fintype.card {p : Fin 3 // twoCurveStrictIntersection.alpha p = i}) = 2 ∧
      (∏ j : Fin 2, Fintype.card {p : Fin 3 // twoCurveStrictIntersection.beta p = j}) = 2 := by
  refine ⟨?_, by decide, by decide⟩
  rw [twoCurveStrictIntersection.generator_card, permanent_fin_two]
  simp only [Matrix.of_apply, twoCurveStrictIntersection, natCard_subtype_fin]
  decide

end ProductBound

end TauCeti.HeegaardIntersectionSystem

namespace TauCeti.HeegaardRegionSystem

section CoveringMap

universe u' v' w' u v w

/-- A finite region-weighted covering morphism `H' → H` between pointed Heegaard region
incidence systems. It tracks maps on intersection points, regions, basepoints, and curve indices,
positive integer sheet degrees `regionDeg r'` on upstairs regions, compatibility with curve labels,
successor permutations, left/right arc sides, and basepoints, surjectivity on regions and
basepoints, exact matching of point-fiber counts on each region side with `regionDeg r'`, and
basepoint lifting over every region lying above a downstairs basepoint. -/
@[ext]
structure CoveringMap {n' n : ℕ}
    {Point' : Type u'} {Region' : Type v'} {Basepoint' : Type w'}
    {Point : Type u} {Region : Type v} {Basepoint : Type w}
    (H' : HeegaardRegionSystem n' Point' Region' Basepoint')
    (H : HeegaardRegionSystem n Point Region Basepoint) where
  /-- Induced map on intersection points. -/
  mapPoint : Point' → Point
  /-- Induced map on complementary regions. -/
  mapRegion : Region' → Region
  /-- Induced map on basepoints. -/
  mapBasepoint : Basepoint' → Basepoint
  /-- Induced map on `α`-curve indices. -/
  mapAlpha : Fin n' → Fin n
  /-- Induced map on `β`-curve indices. -/
  mapBeta : Fin n' → Fin n
  /-- Covering sheet degree of each upstairs region over its image region. -/
  regionDeg : Region' → ℕ
  /-- Every upstairs region covers its downstairs image with positive sheet degree. -/
  regionDeg_pos : ∀ r', 0 < regionDeg r'
  /-- `mapPoint` preserves `α`-curve labels along `mapAlpha`. -/
  alpha_mapPoint : ∀ p', H.alpha (mapPoint p') = mapAlpha (H'.alpha p')
  /-- `mapPoint` preserves `β`-curve labels along `mapBeta`. -/
  beta_mapPoint : ∀ p', H.beta (mapPoint p') = mapBeta (H'.beta p')
  /-- `mapPoint` intertwines the `α`-curve successor permutations. -/
  mapPoint_alphaNext : ∀ p', mapPoint (H'.alphaNext p') = H.alphaNext (mapPoint p')
  /-- `mapPoint` intertwines the `β`-curve successor permutations. -/
  mapPoint_betaNext : ∀ p', mapPoint (H'.betaNext p') = H.betaNext (mapPoint p')
  /-- `mapRegion` respects left regions of `α`-arcs. -/
  mapRegion_alphaLeft : ∀ p', mapRegion (H'.alphaLeft p') = H.alphaLeft (mapPoint p')
  /-- `mapRegion` respects right regions of `α`-arcs. -/
  mapRegion_alphaRight : ∀ p', mapRegion (H'.alphaRight p') = H.alphaRight (mapPoint p')
  /-- `mapRegion` respects left regions of `β`-arcs. -/
  mapRegion_betaLeft : ∀ p', mapRegion (H'.betaLeft p') = H.betaLeft (mapPoint p')
  /-- `mapRegion` respects right regions of `β`-arcs. -/
  mapRegion_betaRight : ∀ p', mapRegion (H'.betaRight p') = H.betaRight (mapPoint p')
  /-- `mapRegion` respects basepoint incidence. -/
  mapRegion_basepoint : ∀ z', mapRegion (H'.basepoint z') = H.basepoint (mapBasepoint z')
  /-- Every downstairs region is covered. -/
  mapRegion_surjective : Function.Surjective mapRegion
  /-- Every downstairs basepoint is covered. -/
  mapBasepoint_surjective : Function.Surjective mapBasepoint
  /-- Number of lifts of `p` having `r'` on the left of their `α`-arc. -/
  card_fiber_alphaLeft : ∀ [DecidableEq Region] (p : Point) (r' : Region'),
    Nat.card {p' : Point' // mapPoint p' = p ∧ H'.alphaLeft p' = r'} =
      if mapRegion r' = H.alphaLeft p then regionDeg r' else 0
  /-- Number of lifts of `p` having `r'` on the right of their `α`-arc. -/
  card_fiber_alphaRight : ∀ [DecidableEq Region] (p : Point) (r' : Region'),
    Nat.card {p' : Point' // mapPoint p' = p ∧ H'.alphaRight p' = r'} =
      if mapRegion r' = H.alphaRight p then regionDeg r' else 0
  /-- Number of lifts of `p` having `r'` on the left of their `β`-arc. -/
  card_fiber_betaLeft : ∀ [DecidableEq Region] (p : Point) (r' : Region'),
    Nat.card {p' : Point' // mapPoint p' = p ∧ H'.betaLeft p' = r'} =
      if mapRegion r' = H.betaLeft p then regionDeg r' else 0
  /-- Number of lifts of `p` having `r'` on the right of their `β`-arc. -/
  card_fiber_betaRight : ∀ [DecidableEq Region] (p : Point) (r' : Region'),
    Nat.card {p' : Point' // mapPoint p' = p ∧ H'.betaRight p' = r'} =
      if mapRegion r' = H.betaRight p then regionDeg r' else 0
  /-- Every upstairs region lying over a downstairs basepoint region contains a basepoint. -/
  basepoint_fiber : ∀ (z : Basepoint) (r' : Region'),
    mapRegion r' = H.basepoint z → ∃ z', H'.basepoint z' = r'

namespace CoveringMap

variable {n' n : ℕ}
  {Point' : Type u'} {Region' : Type v'} {Basepoint' : Type w'}
  {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H' : HeegaardRegionSystem n' Point' Region' Basepoint'}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  (f : CoveringMap H' H)

attribute [simp] alpha_mapPoint beta_mapPoint mapPoint_alphaNext mapPoint_betaNext
  mapRegion_alphaLeft mapRegion_alphaRight mapRegion_betaLeft mapRegion_betaRight
  mapRegion_basepoint

/-- `mapPoint` intertwines the `α`-curve predecessor permutations. -/
@[simp]
theorem mapPoint_alphaNext_symm (p' : Point') :
    f.mapPoint (H'.alphaNext.symm p') = H.alphaNext.symm (f.mapPoint p') := by
  apply H.alphaNext.injective
  rw [H.alphaNext.apply_symm_apply, ← f.mapPoint_alphaNext, H'.alphaNext.apply_symm_apply]

/-- `mapPoint` intertwines the `β`-curve predecessor permutations. -/
@[simp]
theorem mapPoint_betaNext_symm (p' : Point') :
    f.mapPoint (H'.betaNext.symm p') = H.betaNext.symm (f.mapPoint p') := by
  apply H.betaNext.injective
  rw [H.betaNext.apply_symm_apply, ← f.mapPoint_betaNext, H'.betaNext.apply_symm_apply]

/-- Pullback of a downstairs domain along `f.mapRegion`. -/
@[expose] def pullbackDomain : (Region → ℤ) →+ (Region' → ℤ) where
  toFun D r' := D (f.mapRegion r')
  map_zero' := by ext; simp
  map_add' D₁ D₂ := by ext; simp

/-- Defining formula for `CoveringMap.pullbackDomain`. -/
theorem pullbackDomain_def (D : Region → ℤ) :
    f.pullbackDomain D = fun r' ↦ D (f.mapRegion r') := rfl

/-- Evaluation of `CoveringMap.pullbackDomain`. -/
@[simp, grind =]
theorem pullbackDomain_apply (D : Region → ℤ) (r' : Region') :
    f.pullbackDomain D r' = D (f.mapRegion r') := rfl

/-- Pulling back the whole surface domain `1` yields `1`. -/
@[simp]
theorem pullbackDomain_one : f.pullbackDomain 1 = 1 := rfl

/-- Pulling back preserves nonnegativity of domains. -/
theorem pullbackDomain_nonneg {D : Region → ℤ} (hD : 0 ≤ D) : 0 ≤ f.pullbackDomain D :=
  fun r' ↦ hD (f.mapRegion r')

/-- `pullbackDomain` is injective because `f.mapRegion` is surjective. -/
theorem pullbackDomain_injective : Function.Injective f.pullbackDomain := by
  intro D₁ D₂ h
  ext r
  obtain ⟨r', rfl⟩ := f.mapRegion_surjective r
  exact congrFun h r'

/-- Pulling back commutes with `alphaBoundary` along `f.mapPoint`. -/
theorem alphaBoundary_pullbackDomain (D : Region → ℤ) (p' : Point') :
    H'.alphaBoundary (f.pullbackDomain D) p' = H.alphaBoundary D (f.mapPoint p') := by
  simp [alphaBoundary_apply]

/-- Pulling back commutes with `betaBoundary` along `f.mapPoint`. -/
theorem betaBoundary_pullbackDomain (D : Region → ℤ) (p' : Point') :
    H'.betaBoundary (f.pullbackDomain D) p' = H.betaBoundary D (f.mapPoint p') := by
  simp [betaBoundary_apply]

/-- Pulling back commutes with `alphaArcBoundary ∘ alphaBoundary` along `f.mapPoint`. -/
theorem alphaArcBoundary_alphaBoundary_pullbackDomain (D : Region → ℤ) (q' : Point') :
    H'.alphaArcBoundary (H'.alphaBoundary (f.pullbackDomain D)) q' =
      H.alphaArcBoundary (H.alphaBoundary D) (f.mapPoint q') := by
  simp [alphaArcBoundary_apply]

/-- Pulling back commutes with `betaArcBoundary ∘ betaBoundary` along `f.mapPoint`. -/
theorem betaArcBoundary_betaBoundary_pullbackDomain (D : Region → ℤ) (q' : Point') :
    H'.betaArcBoundary (H'.betaBoundary (f.pullbackDomain D)) q' =
      H.betaArcBoundary (H.betaBoundary D) (f.mapPoint q') := by
  simp [betaArcBoundary_apply]

/-- Pulling back a periodic domain produces a periodic domain upstairs. -/
theorem pullbackDomain_mem_periodicDomains {D : Region → ℤ} (hD : D ∈ H.periodicDomains) :
    f.pullbackDomain D ∈ H'.periodicDomains := by
  rw [mem_periodicDomains_iff] at hD ⊢
  refine ⟨fun z' ↦ ?_, funext fun q' ↦ ?_, funext fun q' ↦ ?_⟩
  · simpa using hD.1 (f.mapBasepoint z')
  · rw [alphaArcBoundary_alphaBoundary_pullbackDomain, congrFun hD.2.1 (f.mapPoint q')]; rfl
  · rw [betaArcBoundary_betaBoundary_pullbackDomain, congrFun hD.2.2 (f.mapPoint q')]; rfl

/-- Degree-weighted pushforward of an upstairs domain `D'` along `f.mapRegion`. -/
@[expose] def pushforwardDomain [Fintype Region'] [DecidableEq Region] :
    (Region' → ℤ) →+ (Region → ℤ) where
  toFun D' r := ∑ r' ∈ Finset.univ.filter (fun r' ↦ f.mapRegion r' = r),
    (f.regionDeg r' : ℤ) * D' r'
  map_zero' := by ext; simp
  map_add' D₁' D₂' := by ext r; simp [mul_add, Finset.sum_add_distrib]

/-- Defining formula for `CoveringMap.pushforwardDomain`. -/
theorem pushforwardDomain_def [Fintype Region'] [DecidableEq Region] (D' : Region' → ℤ) :
    f.pushforwardDomain D' = fun r ↦
      ∑ r' ∈ Finset.univ.filter (fun r' ↦ f.mapRegion r' = r),
        (f.regionDeg r' : ℤ) * D' r' := rfl

/-- Evaluation of `CoveringMap.pushforwardDomain`. -/
@[simp, grind =]
theorem pushforwardDomain_apply [Fintype Region'] [DecidableEq Region]
    (D' : Region' → ℤ) (r : Region) :
    f.pushforwardDomain D' r =
      ∑ r' ∈ Finset.univ.filter (fun r' ↦ f.mapRegion r' = r),
        (f.regionDeg r' : ℤ) * D' r' := rfl

/-- Pushing forward preserves nonnegativity of domains. -/
theorem pushforwardDomain_nonneg [Fintype Region'] [DecidableEq Region]
    {D' : Region' → ℤ} (hD' : 0 ≤ D') : 0 ≤ f.pushforwardDomain D' := fun r ↦ by
  rw [pushforwardDomain_apply]
  exact Finset.sum_nonneg fun r' _ ↦ mul_nonneg (Int.natCast_nonneg _) (hD' r')

/-- A nonzero nonnegative upstairs domain pushes forward to a nonzero domain. -/
theorem pushforwardDomain_ne_zero [Fintype Region'] [DecidableEq Region]
    {D' : Region' → ℤ} (hD' : 0 ≤ D') (hne : D' ≠ 0) : f.pushforwardDomain D' ≠ 0 := by
  obtain ⟨r₀', hr₀'⟩ : ∃ r₀', D' r₀' ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hterm : 0 < (f.regionDeg r₀' : ℤ) * D' r₀' :=
    mul_pos (Int.natCast_pos.mpr (f.regionDeg_pos r₀')) (lt_of_le_of_ne (hD' r₀') hr₀'.symm)
  have hle :
      (f.regionDeg r₀' : ℤ) * D' r₀' ≤ f.pushforwardDomain D' (f.mapRegion r₀') := by
    rw [pushforwardDomain_apply]
    exact Finset.single_le_sum (fun r' _ ↦ mul_nonneg (Int.natCast_nonneg _) (hD' r'))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀', rfl⟩)
  intro hzero
  have : f.pushforwardDomain D' (f.mapRegion r₀') = 0 := congrFun hzero _
  omega

private theorem pushforwardDomain_side_eq [Fintype Region'] [DecidableEq Region]
    [Fintype Point'] [DecidableEq Point] (side' : Point' → Region') (side : Point → Region)
    (hfib : ∀ (p : Point) (r' : Region'),
      Nat.card {p' : Point' // f.mapPoint p' = p ∧ side' p' = r'} =
        if f.mapRegion r' = side p then f.regionDeg r' else 0)
    (D' : Region' → ℤ) (p : Point) :
    f.pushforwardDomain D' (side p) =
      ∑ p' ∈ Finset.univ.filter (fun p' ↦ f.mapPoint p' = p), D' (side' p') := by
  classical
  rw [pushforwardDomain_apply, Finset.sum_filter]
  calc
    ∑ r' : Region', (if f.mapRegion r' = side p then (f.regionDeg r' : ℤ) * D' r' else 0)
      = ∑ r' : Region',
          ((Finset.univ.filter (fun p' ↦ f.mapPoint p' = p ∧ side' p' = r')).card : ℤ) *
            D' r' := by
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        have hc := hfib p r'
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
        split_ifs with h <;> simp only [h, ↓reduceIte] at hc
        · rw [← hc]
        · rw [hc]; simp
    _ = ∑ r' : Region',
          ∑ p' ∈ (Finset.univ.filter (fun p' ↦ f.mapPoint p' = p)).filter
            (fun p' ↦ side' p' = r'), D' (side' p') := by
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        have hflt : (Finset.univ.filter (fun p' ↦ f.mapPoint p' = p)).filter
              (fun p' ↦ side' p' = r') =
            Finset.univ.filter (fun p' ↦ f.mapPoint p' = p ∧ side' p' = r') := by
          ext p'; simp [and_comm]
        rw [hflt]
        have hsum : ∑ p' ∈ Finset.univ.filter (fun p' ↦ f.mapPoint p' = p ∧ side' p' = r'),
              D' (side' p') =
            ∑ _p' ∈ Finset.univ.filter (fun p' ↦ f.mapPoint p' = p ∧ side' p' = r'),
              D' r' := Finset.sum_congr rfl fun p' hp' ↦ by rw [(Finset.mem_filter.mp hp').2.2]
        rw [hsum, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ p' ∈ Finset.univ.filter (fun p' ↦ f.mapPoint p' = p), D' (side' p') :=
        Finset.sum_fiberwise _ _ _

/-- Pushing forward commutes with `alphaBoundary`, summing over point fibers of `f.mapPoint`. -/
theorem alphaBoundary_pushforwardDomain [Fintype Region'] [DecidableEq Region]
    [Fintype Point'] [DecidableEq Point] (D' : Region' → ℤ) (p : Point) :
    H.alphaBoundary (f.pushforwardDomain D') p =
      ∑ p' ∈ Finset.univ.filter (fun p' ↦ f.mapPoint p' = p), H'.alphaBoundary D' p' := by
  classical
  simp only [alphaBoundary_apply,
    f.pushforwardDomain_side_eq H'.alphaLeft H.alphaLeft f.card_fiber_alphaLeft D' p,
    f.pushforwardDomain_side_eq H'.alphaRight H.alphaRight f.card_fiber_alphaRight D' p,
    ← Finset.sum_sub_distrib]

/-- Pushing forward commutes with `betaBoundary`, summing over point fibers of `f.mapPoint`. -/
theorem betaBoundary_pushforwardDomain [Fintype Region'] [DecidableEq Region]
    [Fintype Point'] [DecidableEq Point] (D' : Region' → ℤ) (p : Point) :
    H.betaBoundary (f.pushforwardDomain D') p =
      ∑ p' ∈ Finset.univ.filter (fun p' ↦ f.mapPoint p' = p), H'.betaBoundary D' p' := by
  classical
  simp only [betaBoundary_apply,
    f.pushforwardDomain_side_eq H'.betaLeft H.betaLeft f.card_fiber_betaLeft D' p,
    f.pushforwardDomain_side_eq H'.betaRight H.betaRight f.card_fiber_betaRight D' p,
    ← Finset.sum_sub_distrib]

private theorem arcBoundary_pushforward_sum {Point' Point : Type*}
    [Fintype Point'] [DecidableEq Point] (next' : Equiv.Perm Point') (next : Equiv.Perm Point)
    (mapPt : Point' → Point) (hnext : ∀ p', mapPt (next' p') = next (mapPt p'))
    (b' : Point' → ℤ) (q : Point) :
    (∑ p' ∈ Finset.univ.filter (fun p' ↦ mapPt p' = next.symm q), b' p') -
        (∑ p' ∈ Finset.univ.filter (fun p' ↦ mapPt p' = q), b' p') =
      ∑ p' ∈ Finset.univ.filter (fun p' ↦ mapPt p' = q), (b' (next'.symm p') - b' p') := by
  have hbij :
      ∑ p' ∈ Finset.univ.filter (fun p' ↦ mapPt p' = next.symm q), b' p' =
        ∑ p' ∈ Finset.univ.filter (fun p' ↦ mapPt p' = q), b' (next'.symm p') := by
    refine (Finset.sum_bij (fun p' _ ↦ next'.symm p') (fun p' hp' ↦ ?_)
      (fun _ _ _ _ h ↦ next'.symm.injective h) (fun p' hp' ↦ ?_) (fun _ _ ↦ rfl)).symm
    · rw [Finset.mem_filter] at hp' ⊢
      refine ⟨Finset.mem_univ _, next.injective ?_⟩
      rw [← hnext, next'.apply_symm_apply, hp'.2, next.apply_symm_apply]
    · refine ⟨next' p', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        next'.symm_apply_apply p'⟩
      rw [hnext, (Finset.mem_filter.mp hp').2, next.apply_symm_apply]
  rw [hbij, ← Finset.sum_sub_distrib]

/-- Pushing forward commutes with `alphaArcBoundary ∘ alphaBoundary` over point fibers. -/
theorem alphaArcBoundary_alphaBoundary_pushforwardDomain [Fintype Region'] [DecidableEq Region]
    [Fintype Point'] [DecidableEq Point] (D' : Region' → ℤ) (q : Point) :
    H.alphaArcBoundary (H.alphaBoundary (f.pushforwardDomain D')) q =
      ∑ p' ∈ Finset.univ.filter (fun p' ↦ f.mapPoint p' = q),
        H'.alphaArcBoundary (H'.alphaBoundary D') p' := by
  simp only [alphaArcBoundary_apply, f.alphaBoundary_pushforwardDomain]
  exact arcBoundary_pushforward_sum H'.alphaNext H.alphaNext f.mapPoint f.mapPoint_alphaNext
    (H'.alphaBoundary D') q

/-- Pushing forward commutes with `betaArcBoundary ∘ betaBoundary` over point fibers. -/
theorem betaArcBoundary_betaBoundary_pushforwardDomain [Fintype Region'] [DecidableEq Region]
    [Fintype Point'] [DecidableEq Point] (D' : Region' → ℤ) (q : Point) :
    H.betaArcBoundary (H.betaBoundary (f.pushforwardDomain D')) q =
      ∑ p' ∈ Finset.univ.filter (fun p' ↦ f.mapPoint p' = q),
        H'.betaArcBoundary (H'.betaBoundary D') p' := by
  simp only [betaArcBoundary_apply, f.betaBoundary_pushforwardDomain]
  exact arcBoundary_pushforward_sum H'.betaNext H.betaNext f.mapPoint f.mapPoint_betaNext
    (H'.betaBoundary D') q

/-- Pushing forward a periodic domain produces a periodic domain downstairs. -/
theorem pushforwardDomain_mem_periodicDomains [Fintype Region'] [DecidableEq Region]
    {D' : Region' → ℤ} (hD' : D' ∈ H'.periodicDomains) :
    f.pushforwardDomain D' ∈ H.periodicDomains := by
  classical
  have instPt' := H'.pointFintype
  rw [mem_periodicDomains_iff] at hD' ⊢
  refine ⟨fun z ↦ ?_, funext fun q ↦ ?_, funext fun q ↦ ?_⟩
  · rw [pushforwardDomain_apply]
    refine Finset.sum_eq_zero fun r' hr' ↦ ?_
    obtain ⟨z', hz'⟩ := f.basepoint_fiber z r' (Finset.mem_filter.mp hr').2
    rw [← hz', hD'.1 z', mul_zero]
  · rw [f.alphaArcBoundary_alphaBoundary_pushforwardDomain]
    exact Finset.sum_eq_zero fun p' _ ↦ congrFun hD'.2.1 p'
  · rw [f.betaArcBoundary_betaBoundary_pushforwardDomain]
    exact Finset.sum_eq_zero fun p' _ ↦ congrFun hD'.2.2 p'

end CoveringMap

/-- **Weak admissibility invariance under finite coverings:** under a finite covering map
`H' → H` of pointed Heegaard region systems, `H'` is weakly admissible if and only if `H` is
weakly admissible. -/
theorem CoveringMap.weaklyAdmissible_iff {n' n : ℕ}
    {Point' : Type u'} {Region' : Type v'} {Basepoint' : Type w'}
    {Point : Type u} {Region : Type v} {Basepoint : Type w}
    {H' : HeegaardRegionSystem n' Point' Region' Basepoint'}
    {H : HeegaardRegionSystem n Point Region Basepoint}
    [Finite Region'] (f : CoveringMap H' H) :
    H'.WeaklyAdmissible ↔ H.WeaklyAdmissible := by
  classical
  have instReg' := Fintype.ofFinite Region'
  rw [TauCeti.HeegaardRegionSystem.weaklyAdmissible_iff,
    TauCeti.HeegaardRegionSystem.weaklyAdmissible_iff]
  constructor
  · intro h' D hD hnonneg
    exact f.pullbackDomain_injective (h' (f.pullbackDomain D)
      (f.pullbackDomain_mem_periodicDomains hD) (f.pullbackDomain_nonneg hnonneg))
  · intro h D' hD' hnonneg
    by_contra hne
    exact f.pushforwardDomain_ne_zero hnonneg hne (h (f.pushforwardDomain D')
      (f.pushforwardDomain_mem_periodicDomains hD') (f.pushforwardDomain_nonneg hnonneg))

section CoverGenus

/-- Genus of a connected `d`-fold cover of a closed surface of genus `g`: `g * d - d + 1`. -/
@[expose] def coverGenus (g d : ℕ) : ℕ := g * d - d + 1

/-- Defining formula for `coverGenus`. -/
theorem coverGenus_def (g d : ℕ) : coverGenus g d = g * d - d + 1 := rfl

/-- Any `d`-fold cover of a genus-`1` surface has genus `1`. -/
@[simp]
theorem coverGenus_one_left (d : ℕ) : coverGenus 1 d = 1 := by simp [coverGenus]

/-- A `1`-fold cover preserves genus when `1 ≤ g`. -/
@[simp]
theorem coverGenus_one_right {g : ℕ} (hg : 1 ≤ g) : coverGenus g 1 = g := by
  rw [coverGenus_def]; omega

/-- Riemann–Hurwitz Euler characteristic identity for an unbranched `d`-fold cover of a closed
surface of genus `g ≥ 1`: `2 - 2 * coverGenus g d = d * (2 - 2 * g)`. -/
theorem eulerChar_coverGenus {g d : ℕ} (hg : 1 ≤ g) :
    (2 : ℤ) - 2 * (coverGenus g d : ℤ) = (d : ℤ) * (2 - 2 * (g : ℤ)) := by
  rw [coverGenus_def]; zify [Nat.le_mul_of_pos_left d hg]; ring

/-- Attaching-curve count identity for a `d`-fold cover of an `l`-pointed genus-`g` diagram:
`coverGenus g d + l * d - 1 = d * (g + l - 1)`. -/
theorem curveCount_coverGenus {g l d : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l) :
    coverGenus g d + l * d - 1 = d * (g + l - 1) := by
  rw [coverGenus_def]
  zify [Nat.le_mul_of_pos_left d hg, show 1 ≤ g + l by omega,
    show 1 ≤ g * d - d + 1 + l * d by omega]
  ring

end CoverGenus

section CoveringWitness

/-- A connected genus-`1`, `1`-pointed `5`-region Heegaard region system on `ZMod 4` points and
`Option (ZMod 4)` regions, forming a genuine degree-`2` covering of `circleTimesSphere 0`
(with `regionDeg = 2` on the annulus `none` and `regionDeg = 1` on each of the four bigons
`some k`). -/
@[expose] def doubleCoverCircleTimesSphere :
    HeegaardRegionSystem 1 (ZMod 4) (Option (ZMod 4)) Unit where
  pointFintype := inferInstance
  alpha _ := 0
  beta _ := 0
  alphaNext := Equiv.addRight 1
  alphaNext_isCycleOn i := by
    exact Set.eq_univ_of_forall (s := {_j : ZMod 4 | (0 : Fin 1) = i})
      (fun _ ↦ Subsingleton.elim _ _) ▸
      Equiv.isCycleOn_addRight_univ_iff.mpr (ZMod.zmultiples_coe_unit_eq_top 1)
  betaNext := Equiv.addRight 1
  betaNext_isCycleOn i := by
    exact Set.eq_univ_of_forall (s := {_j : ZMod 4 | (0 : Fin 1) = i})
      (fun _ ↦ Subsingleton.elim _ _) ▸
      Equiv.isCycleOn_addRight_univ_iff.mpr (ZMod.zmultiples_coe_unit_eq_top 1)
  alphaLeft p := if p.val % 2 = 0 then some p else none
  alphaRight p := if p.val % 2 = 0 then none else some p
  betaLeft p := if p.val % 2 = 0 then none else some p
  betaRight p := if p.val % 2 = 0 then some p else none
  regionNonempty := ⟨none⟩
  crossingCompatible p := by fin_cases p <;> [left; right; left; right] <;> decide
  regionCovered r := by
    rcases r with _ | k
    · exact Or.inl ⟨1, Or.inl rfl⟩
    · fin_cases k
      exacts [Or.inl ⟨0, Or.inl rfl⟩, Or.inl ⟨1, Or.inr (Or.inl rfl)⟩,
        Or.inl ⟨2, Or.inl rfl⟩, Or.inl ⟨3, Or.inr (Or.inl rfl)⟩]
  basepoint _ := none

private theorem doubleCover_fiber_card_aux
    (side' : ZMod 4 → Option (ZMod 4)) (side : Fin 2 → Fin 3)
    (hcard : ∀ (p : Fin 2) (r' : Option (ZMod 4)),
      (Finset.univ.filter (fun p' : ZMod 4 ↦
        (⟨p'.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = p ∧ side' p' = r')).card =
      if Option.elim' (0 : Fin 3) (fun k ↦ if k.val % 2 = 0 then 1 else 2) r' = side p then
        Option.elim' 2 (fun _ ↦ 1) r' else 0)
    [DecidableEq (Fin 3)] (p : Fin 2) (r' : Option (ZMod 4)) :
    Nat.card {p' : ZMod 4 //
      (⟨p'.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = p ∧ side' p' = r'} =
      if Option.elim' (0 : Fin 3) (fun k ↦ if k.val % 2 = 0 then 1 else 2) r' = side p then
        Option.elim' 2 (fun _ ↦ 1) r' else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert hcard p r'

/-- Explicit degree-`2` covering map `doubleCoverCircleTimesSphere → circleTimesSphere 0`. -/
@[expose] def doubleCoverCircleTimesSphereCoveringMap :
    CoveringMap doubleCoverCircleTimesSphere (circleTimesSphere 0) where
  mapPoint p := ⟨p.val % 2, Nat.mod_lt _ (by decide)⟩
  mapRegion := Option.elim' 0 (fun k ↦ if k.val % 2 = 0 then 1 else 2)
  mapBasepoint _ := ()
  mapAlpha := id
  mapBeta := id
  regionDeg := Option.elim' 2 (fun _ ↦ 1)
  regionDeg_pos r' := by cases r' <;> simp
  alpha_mapPoint _ := by simp [circleTimesSphere_alpha, doubleCoverCircleTimesSphere]
  beta_mapPoint _ := by simp [circleTimesSphere_beta, doubleCoverCircleTimesSphere]
  mapPoint_alphaNext p' := by
    simp only [circleTimesSphere_alphaNext, doubleCoverCircleTimesSphere]; fin_cases p' <;> decide
  mapPoint_betaNext p' := by
    simp only [circleTimesSphere_betaNext, doubleCoverCircleTimesSphere]; fin_cases p' <;> decide
  mapRegion_alphaLeft p' := by
    simp only [circleTimesSphere_alphaLeft, doubleCoverCircleTimesSphere]; fin_cases p' <;> decide
  mapRegion_alphaRight p' := by
    simp only [circleTimesSphere_alphaRight, doubleCoverCircleTimesSphere]; fin_cases p' <;> decide
  mapRegion_betaLeft p' := by
    simp only [circleTimesSphere_betaLeft, doubleCoverCircleTimesSphere]; fin_cases p' <;> decide
  mapRegion_betaRight p' := by
    simp only [circleTimesSphere_betaRight, doubleCoverCircleTimesSphere]; fin_cases p' <;> decide
  mapRegion_basepoint _ := by simp [circleTimesSphere_basepoint, doubleCoverCircleTimesSphere]
  mapRegion_surjective r := by
    fin_cases r; exacts [⟨none, rfl⟩, ⟨some 0, rfl⟩, ⟨some 1, rfl⟩]
  mapBasepoint_surjective _ := ⟨(), rfl⟩
  card_fiber_alphaLeft p r' := by
    simp only [circleTimesSphere_alphaLeft, doubleCoverCircleTimesSphere]
    refine doubleCover_fiber_card_aux (fun p' ↦ if p'.val % 2 = 0 then some p' else none)
      ![1, 0] (fun q s' ↦ by fin_cases q <;> rcases s' with _ | k <;>
        [decide; (fin_cases k <;> decide); decide; (fin_cases k <;> decide)]) p r'
  card_fiber_alphaRight p r' := by
    simp only [circleTimesSphere_alphaRight, doubleCoverCircleTimesSphere]
    refine doubleCover_fiber_card_aux (fun p' ↦ if p'.val % 2 = 0 then none else some p')
      ![0, 2] (fun q s' ↦ by fin_cases q <;> rcases s' with _ | k <;>
        [decide; (fin_cases k <;> decide); decide; (fin_cases k <;> decide)]) p r'
  card_fiber_betaLeft p r' := by
    simp only [circleTimesSphere_betaLeft, doubleCoverCircleTimesSphere]
    refine doubleCover_fiber_card_aux (fun p' ↦ if p'.val % 2 = 0 then none else some p')
      ![0, 2] (fun q s' ↦ by fin_cases q <;> rcases s' with _ | k <;>
        [decide; (fin_cases k <;> decide); decide; (fin_cases k <;> decide)]) p r'
  card_fiber_betaRight p r' := by
    simp only [circleTimesSphere_betaRight, doubleCoverCircleTimesSphere]
    refine doubleCover_fiber_card_aux (fun p' ↦ if p'.val % 2 = 0 then some p' else none)
      ![1, 0] (fun q s' ↦ by fin_cases q <;> rcases s' with _ | k <;>
        [decide; (fin_cases k <;> decide); decide; (fin_cases k <;> decide)]) p r'
  basepoint_fiber _ r' hr' := by
    simp only [circleTimesSphere_basepoint] at hr'
    rcases r' with _ | k
    · exact ⟨(), rfl⟩
    · rw [Option.elim'] at hr'; fin_cases k <;> cases hr'

/-- The `5`-region degree-`2` cover of `circleTimesSphere 0` is weakly admissible by
`CoveringMap.weaklyAdmissible_iff`. -/
theorem weaklyAdmissible_doubleCoverCircleTimesSphere :
    doubleCoverCircleTimesSphere.WeaklyAdmissible :=
  doubleCoverCircleTimesSphereCoveringMap.weaklyAdmissible_iff.mpr
    weaklyAdmissible_circleTimesSphere_zero

end CoveringWitness

end CoveringMap

end TauCeti.HeegaardRegionSystem

namespace Matrix

section IntegralKernelBasis

private theorem mulVec_eq_zero_of_submatrix_rows_rank_eq {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (rowEmb : Fin r ↪ Fin m)
    (hrow : LinearIndependent ℚ ((A.map ((↑) : ℤ → ℚ)).submatrix rowEmb id).row)
    (hr : (A.map ((↑) : ℤ → ℚ)).rank = r) {v : Fin n → ℤ}
    (hv : (A.submatrix rowEmb id) *ᵥ v = 0) : A *ᵥ v = 0 := by
  let Aℚ : Matrix (Fin m) (Fin n) ℚ := A.map ((↑) : ℤ → ℚ)
  let A'ℚ : Matrix (Fin r) (Fin n) ℚ := Aℚ.submatrix rowEmb id
  have hle : Submodule.span ℚ (Set.range A'ℚ.row) ≤ Submodule.span ℚ (Set.range Aℚ.row) :=
    Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨rowEmb a, rfl⟩)
  have hrank : A'ℚ.rank = r := by
    have := hrow.rank_matrix
    simpa [A'ℚ] using this
  have hfin : Module.finrank ℚ (Submodule.span ℚ (Set.range A'ℚ.row)) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range Aℚ.row)) := by
    rw [← Matrix.rank_eq_finrank_span_row A'ℚ,
      ← Matrix.rank_eq_finrank_span_row Aℚ, hrank, hr]
  have heq := Submodule.eq_of_le_of_finrank_eq hle hfin
  have hvℚ (a : Fin r) : A'ℚ.row a ⬝ᵥ (fun j ↦ (v j : ℚ)) = 0 := by
    have ha := congrFun hv a
    simpa [A'ℚ, Aℚ, Matrix.mulVec, dotProduct] using congrArg ((↑) : ℤ → ℚ) ha
  ext i
  have hi_mem : Aℚ.row i ∈ Submodule.span ℚ (Set.range A'ℚ.row) := by
    rw [heq]; exact Submodule.subset_span ⟨i, rfl⟩
  have hdot : Aℚ.row i ⬝ᵥ (fun j ↦ (v j : ℚ)) = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hi_mem
    · rintro _ ⟨a, rfl⟩; exact hvℚ a
    · simp
    · intro x y _ _ hx hy; rw [add_dotProduct, hx, hy, add_zero]
    · intro c x _ hx; rw [smul_dotProduct, hx, smul_zero]
  exact Int.cast_injective (by simpa [Aℚ, Matrix.mulVec, dotProduct] using hdot :
    ((A *ᵥ v) i : ℚ) = 0)

private theorem prod_le_pow_sum_div_card {r : ℕ} (hr : 0 < r) (z : Fin r → ℝ)
    (hz : ∀ i, 0 ≤ z i) :
    ∏ i : Fin r, z i ≤ ((∑ i : Fin r, z i) / (r : ℝ)) ^ r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin r ↦ (r : ℝ)⁻¹) z
    (fun _ _ ↦ by positivity) (by simp [hrpos.ne']) (fun i _ ↦ hz i)
  have hprod : ∏ i : Fin r, z i ^ (r : ℝ)⁻¹ = (∏ i : Fin r, z i) ^ (r : ℝ)⁻¹ :=
    Real.finsetProd_rpow Finset.univ z (fun i _ ↦ hz i) (r : ℝ)⁻¹
  have hsum : ∑ i : Fin r, (r : ℝ)⁻¹ * z i = (∑ i : Fin r, z i) / (r : ℝ) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rw [hprod, hsum] at ham
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hz i) _) ham r
  have hlhs : ((∏ i : Fin r, z i) ^ (r : ℝ)⁻¹) ^ r = ∏ i : Fin r, z i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ hz i),
      inv_mul_cancel₀ hrpos.ne', Real.rpow_one]
  rwa [hlhs] at hpow

private lemma exists_max_nonzero_minor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    let r := (A.map ((↑) : ℤ → ℚ)).rank
    ∃ (rowEmb : Fin r ↪ Fin m) (colEmb : Fin r ↪ Fin n),
      LinearIndependent ℚ (((A.map ((↑) : ℤ → ℚ)).submatrix rowEmb id).row) ∧
      (A.submatrix rowEmb colEmb).det ≠ 0 ∧
      ∀ c : Fin r ↪ Fin n, (A.submatrix rowEmb c).det ≠ 0 →
        (A.submatrix rowEmb c).det.natAbs ≤ (A.submatrix rowEmb colEmb).det.natAbs := by
  classical
  dsimp only
  set r := (A.map ((↑) : ℤ → ℚ)).rank
  let Aℚ : Matrix (Fin m) (Fin n) ℚ := A.map ((↑) : ℤ → ℚ)
  obtain ⟨rowEmb, col₀, hdet₀⟩ :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := Aℚ) (p := r)).mp le_rfl
  have hcol₀_ne : (A.submatrix rowEmb col₀).det ≠ 0 := fun hc ↦ hdet₀ <| by
    have hmap : ((Int.castRingHom ℚ).mapMatrix (A.submatrix rowEmb col₀)).det = 0 := by
      rw [← RingHom.map_det, hc, map_zero]
    simpa [Aℚ, Matrix.submatrix_map] using hmap
  let S : Finset (Fin r ↪ Fin n) :=
    Finset.univ.filter (fun c : Fin r ↪ Fin n ↦ (A.submatrix rowEmb c).det ≠ 0)
  obtain ⟨colEmb, hcol_mem, hcol_max⟩ :=
    Finset.exists_max_image S (fun c ↦ (A.submatrix rowEmb c).det.natAbs)
      ⟨col₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol₀_ne⟩⟩
  have hQ_det_ne : (A.submatrix rowEmb colEmb).det ≠ 0 := (Finset.mem_filter.mp hcol_mem).2
  have hrow_li : LinearIndependent ℚ ((Aℚ.submatrix rowEmb id).row) := by
    have hQℚ_det : ((Aℚ.submatrix rowEmb id).submatrix id colEmb).det ≠ 0 := by
      have hne : ((Int.castRingHom ℚ) (A.submatrix rowEmb colEmb).det) ≠ 0 :=
        Int.cast_ne_zero.mpr hQ_det_ne
      rw [RingHom.map_det] at hne
      simpa [Aℚ, Matrix.submatrix_map, Matrix.submatrix_submatrix] using hne
    exact LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ colEmb)
      (Matrix.linearIndependent_rows_of_det_ne_zero hQℚ_det)
  exact ⟨rowEmb, colEmb, hrow_li, hQ_det_ne, fun c hc ↦
    hcol_max c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)⟩

private lemma exists_complement_col_split {n r : ℕ} (colEmb : Fin r ↪ Fin n) (hrn : r ≤ n) :
    ∃ (freeCol : Fin (n - r) ↪ Fin n) (splitEquiv : Fin r ⊕ Fin (n - r) ≃ Fin n),
      (∀ i, splitEquiv (.inl i) = colEmb i) ∧
      (∀ t, splitEquiv (.inr t) = freeCol t) ∧
      (∀ i t, colEmb i ≠ freeCol t) := by
  classical
  let freeType := {j : Fin n // j ∉ Set.range colEmb}
  have hfree_card : Fintype.card freeType = n - r := by
    have hcomp := Fintype.card_subtype_compl (· ∈ Set.range colEmb)
    have hrange : Fintype.card {j : Fin n // j ∈ Set.range colEmb} = r := by
      rw [Fintype.card_of_subtype (Finset.univ.image colEmb) (by simp),
        Finset.card_image_of_injective _ colEmb.injective, Finset.card_univ, Fintype.card_fin]
    rw [Fintype.card_fin, hrange] at hcomp
    exact hcomp
  let eFree : Fin (n - r) ≃ freeType := (Fintype.equivFinOfCardEq hfree_card).symm
  let freeCol : Fin (n - r) ↪ Fin n :=
    ⟨fun t ↦ (eFree t).1, fun _ _ h ↦ eFree.injective (Subtype.ext h)⟩
  have hdisj (i : Fin r) (t : Fin (n - r)) : colEmb i ≠ freeCol t := fun h ↦ (eFree t).2 ⟨i, h⟩
  let splitEquiv : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    Equiv.ofBijective (Sum.elim colEmb freeCol) (by
      have hinj : Function.Injective (Sum.elim colEmb freeCol) := by
        rintro (i₁ | t₁) (i₂ | t₂) h
        · exact congrArg Sum.inl (colEmb.injective h)
        · exact absurd h (hdisj i₁ t₂)
        · exact absurd h.symm (hdisj i₂ t₁)
        · exact congrArg Sum.inr (freeCol.injective h)
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      omega)
  exact ⟨freeCol, splitEquiv, fun _ ↦ rfl, fun _ ↦ rfl, hdisj⟩

private noncomputable def maxMinorKernelVec {m n r b : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (rowEmb : Fin r ↪ Fin m) (colEmb : Fin r ↪ Fin n) (splitEquiv : Fin r ⊕ Fin b ≃ Fin n)
    (freeCol : Fin b ↪ Fin n) (t : Fin b) (j : Fin n) : ℤ :=
  let Q := A.submatrix rowEmb colEmb
  let sgn : ℤ := if 0 ≤ Q.det then 1 else -1
  let R : ℤ := (Q.det.natAbs : ℤ)
  let pivotVec : Fin r → ℤ := fun i ↦ -(sgn * (Q.adjugate *ᵥ fun a ↦ A (rowEmb a) (freeCol t)) i)
  Sum.elim pivotVec (fun s ↦ if s = t then R else 0) (splitEquiv.symm j)

private lemma sgn_mul_det_eq_natAbs (d : ℤ) :
    (if 0 ≤ d then (1 : ℤ) else -1) * d = (d.natAbs : ℤ) := by
  split_ifs with h
  · rw [one_mul, Int.natAbs_of_nonneg h]
  · push Not at h
    rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos h.le]

private lemma maxMinorKernelVec_submatrix_mulVec {m n r b : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (rowEmb : Fin r ↪ Fin m) (colEmb : Fin r ↪ Fin n) (freeCol : Fin b ↪ Fin n)
    (splitEquiv : Fin r ⊕ Fin b ≃ Fin n)
    (hsplit_inl : ∀ i, splitEquiv (.inl i) = colEmb i)
    (hsplit_inr : ∀ t, splitEquiv (.inr t) = freeCol t) (t : Fin b) :
    (A.submatrix rowEmb id) *ᵥ maxMinorKernelVec A rowEmb colEmb splitEquiv freeCol t = 0 := by
  let Q := A.submatrix rowEmb colEmb
  let sgn : ℤ := if 0 ≤ Q.det then 1 else -1
  let R : ℤ := (Q.det.natAbs : ℤ)
  let freeVec : Fin r → ℤ := fun a ↦ A (rowEmb a) (freeCol t)
  have hsgn : sgn * Q.det = R := sgn_mul_det_eq_natAbs Q.det
  have hcol (i : Fin r) : maxMinorKernelVec A rowEmb colEmb splitEquiv freeCol t (colEmb i) =
      -(sgn * (Q.adjugate *ᵥ freeVec) i) := by
    simp [maxMinorKernelVec, ← hsplit_inl, Q, sgn, freeVec]
  have hfree (s : Fin b) : maxMinorKernelVec A rowEmb colEmb splitEquiv freeCol t (freeCol s) =
      if s = t then R else 0 := by
    simp [maxMinorKernelVec, ← hsplit_inr, Q, R]
  ext a
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp splitEquiv, Fintype.sum_sum_type]
  have hsum1 : ∑ i : Fin r, (A.submatrix rowEmb id) a (splitEquiv (.inl i)) *
      maxMinorKernelVec A rowEmb colEmb splitEquiv freeCol t (splitEquiv (.inl i)) =
      -(sgn * ((Q * Q.adjugate) *ᵥ freeVec) a) := by
    simp only [hsplit_inl, hcol, Matrix.submatrix_apply, id_eq]
    have hQmul : ∑ i : Fin r, Q a i * (Q.adjugate *ᵥ freeVec) i =
        ((Q * Q.adjugate) *ᵥ freeVec) a := by rw [← Matrix.mulVec_mulVec]; rfl
    rw [← hQmul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change Q a i * -(sgn * (Q.adjugate *ᵥ freeVec) i) =
        -(sgn * (Q a i * (Q.adjugate *ᵥ freeVec) i))
      ring
  have hsum2 : ∑ s : Fin b, (A.submatrix rowEmb id) a (splitEquiv (.inr s)) *
      maxMinorKernelVec A rowEmb colEmb splitEquiv freeCol t (splitEquiv (.inr s)) =
      freeVec a * R := by
    simp only [hsplit_inr, hfree, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Matrix.submatrix_apply, id_eq, freeVec]
  rw [hsum1, hsum2, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, ← hsgn]
  simp only [Pi.zero_apply]
  ring

private lemma maxMinorKernelVec_abs_bound {m n r b : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (rowEmb : Fin r ↪ Fin m) (colEmb : Fin r ↪ Fin n) (freeCol : Fin b ↪ Fin n)
    (splitEquiv : Fin r ⊕ Fin b ≃ Fin n)
    (hsplit_inl : ∀ i, splitEquiv (.inl i) = colEmb i)
    (hsplit_inr : ∀ t, splitEquiv (.inr t) = freeCol t)
    (hdisj : ∀ i t, colEmb i ≠ freeCol t)
    (hcol_max : ∀ c : Fin r ↪ Fin n, (A.submatrix rowEmb c).det ≠ 0 →
      (A.submatrix rowEmb c).det.natAbs ≤ (A.submatrix rowEmb colEmb).det.natAbs) (t : Fin b) :
    let R := (A.submatrix rowEmb colEmb).det.natAbs
    (∀ j, |maxMinorKernelVec A rowEmb colEmb splitEquiv freeCol t j| ≤ (R : ℤ)) ∧
      ∃ j, |maxMinorKernelVec A rowEmb colEmb splitEquiv freeCol t j| = (R : ℤ) := by
  dsimp only
  let Q := A.submatrix rowEmb colEmb
  let R : ℕ := Q.det.natAbs
  let sgn : ℤ := if 0 ≤ Q.det then 1 else -1
  let freeVec : Fin r → ℤ := fun a ↦ A (rowEmb a) (freeCol t)
  have hfree (s : Fin b) : maxMinorKernelVec A rowEmb colEmb splitEquiv freeCol t (freeCol s) =
      if s = t then (R : ℤ) else 0 := by
    simp [maxMinorKernelVec, ← hsplit_inr, Q, R]
  refine ⟨fun j ↦ ?_, freeCol t, by simp [hfree, R, Q]⟩
  obtain ⟨i | s, rfl⟩ := splitEquiv.surjective j
  · rw [hsplit_inl]
    have hcol : maxMinorKernelVec A rowEmb colEmb splitEquiv freeCol t (colEmb i) =
        -(sgn * (Q.adjugate *ᵥ freeVec) i) := by
      simp [maxMinorKernelVec, ← hsplit_inl, Q, sgn, freeVec]
    rw [hcol, abs_neg, abs_mul]
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> decide
    rw [hsgn_abs, one_mul, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
    have hc'inj : Function.Injective (Function.update colEmb i (freeCol t)) := by
      intro a₁ a₂ ha
      by_cases h1 : a₁ = i <;> by_cases h2 : a₂ = i
      · subst h1 h2; rfl
      · subst h1; rw [Function.update_self, Function.update_of_ne h2] at ha
        exact absurd ha.symm (hdisj a₂ t)
      · subst h2; rw [Function.update_of_ne h1, Function.update_self] at ha
        exact absurd ha (hdisj a₁ t)
      · rw [Function.update_of_ne h1, Function.update_of_ne h2] at ha
        exact colEmb.injective ha
    let c' : Fin r ↪ Fin n := ⟨Function.update colEmb i (freeCol t), hc'inj⟩
    have hupd : Q.updateCol i freeVec = A.submatrix rowEmb c' := by
      ext a j'; by_cases hj' : j' = i
      · subst hj'; simp [Matrix.updateCol_self, freeVec, c']
      · simp [Matrix.updateCol_ne hj', Function.update_of_ne hj', Q, c']
    rw [hupd]
    by_cases hc'0 : (A.submatrix rowEmb c').det = 0
    · simp [hc'0]
    · have hle : ((A.submatrix rowEmb c').det.natAbs : ℤ) ≤ (R : ℤ) :=
        Int.ofNat_le.mpr (hcol_max c' hc'0)
      simpa [R, Q, Int.natCast_natAbs] using hle
  · rw [hsplit_inr, hfree]; split_ifs <;> simp [R, Q]

private lemma maxMinorKernelVec_span {m n r b : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (rowEmb : Fin r ↪ Fin m) (colEmb : Fin r ↪ Fin n) (freeCol : Fin b ↪ Fin n)
    (splitEquiv : Fin r ⊕ Fin b ≃ Fin n)
    (hsplit_inl : ∀ i, splitEquiv (.inl i) = colEmb i)
    (hsplit_inr : ∀ t, splitEquiv (.inr t) = freeCol t)
    {x : Fin n → ℤ} (hx : A *ᵥ x = 0) :
    let R := (A.submatrix rowEmb colEmb).det.natAbs
    ∃ c : Fin b → ℤ,
      R • x = ∑ t, c t • maxMinorKernelVec A rowEmb colEmb splitEquiv freeCol t := by
  dsimp only
  let Q := A.submatrix rowEmb colEmb
  let R : ℕ := Q.det.natAbs
  let sgn : ℤ := if 0 ≤ Q.det then 1 else -1
  have hsgn : sgn * Q.det = (R : ℤ) := sgn_mul_det_eq_natAbs Q.det
  refine ⟨fun t ↦ x (freeCol t), funext fun j ↦ ?_⟩
  simp only [Pi.smul_apply, Finset.sum_apply, nsmul_eq_mul, smul_eq_mul]
  obtain ⟨i | s, rfl⟩ := splitEquiv.surjective j
  · rw [hsplit_inl]
    let freeVec : Fin b → Fin r → ℤ := fun t a ↦ A (rowEmb a) (freeCol t)
    have hxrow : (A.submatrix rowEmb id) *ᵥ x = 0 := by
      ext a; simpa [Matrix.mulVec, dotProduct] using congrFun hx (rowEmb a)
    have hsplit_eq : Q *ᵥ (x ∘ colEmb) = - ∑ t : Fin b, x (freeCol t) • freeVec t := by
      ext a
      have ha := congrFun hxrow a
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp splitEquiv, Fintype.sum_sum_type] at ha
      have h1 : ∑ i : Fin r, (A.submatrix rowEmb id) a (splitEquiv (.inl i)) *
          x (splitEquiv (.inl i)) = (Q *ᵥ (x ∘ colEmb)) a := by
        simp [hsplit_inl, Q, Matrix.mulVec, dotProduct]
      have h2 : ∑ t : Fin b, (A.submatrix rowEmb id) a (splitEquiv (.inr t)) *
          x (splitEquiv (.inr t)) = ∑ t : Fin b, x (freeCol t) * freeVec t a :=
        Finset.sum_congr rfl fun t _ ↦ by
          simp only [hsplit_inr, Matrix.submatrix_apply, id_eq, freeVec, mul_comm]
      rw [h1, h2, Pi.zero_apply] at ha
      simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; omega
    have hadj := congrArg (fun u ↦ (Q.adjugate *ᵥ u) i) hsplit_eq
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, Function.comp_apply, Matrix.mulVec_neg,
      Matrix.mulVec_sum, Pi.neg_apply, Finset.sum_apply] at hadj
    have hmul := congrArg (sgn * ·) hadj
    rw [← mul_assoc, hsgn] at hmul
    change (R : ℤ) * x (colEmb i) = _
    rw [hmul]
    have hsum : sgn * -∑ t : Fin b, (Q.adjugate *ᵥ (x (freeCol t) • freeVec t)) i =
        ∑ t : Fin b, -(sgn * (x (freeCol t) * (Q.adjugate *ᵥ freeVec t) i)) := by
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcol : maxMinorKernelVec A rowEmb colEmb splitEquiv freeCol t (colEmb i) =
        -(sgn * (Q.adjugate *ᵥ freeVec t) i) := by
      simp [maxMinorKernelVec, ← hsplit_inl, Q, sgn, freeVec]
    rw [hcol]
    ring
  · rw [hsplit_inr]
    have hfree (t : Fin b) : maxMinorKernelVec A rowEmb colEmb splitEquiv freeCol t (freeCol s) =
        if s = t then (R : ℤ) else 0 := by
      simp [maxMinorKernelVec, ← hsplit_inr, Q, R]
    simp only [hfree, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [R, Q, mul_comm]

private lemma natAbs_det_submatrix_le_hadamard {m n r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin m) (Fin n) ℤ) (rowEmb : Fin r ↪ Fin m) (colEmb : Fin r ↪ Fin n) :
    ((A.submatrix rowEmb colEmb).det.natAbs : ℝ) ≤
      ((∑ i : Fin m, ∑ j : Fin n, |(A i j : ℝ)|) / (r : ℝ)) ^ r := by
  let Q := A.submatrix rowEmb colEmb
  let Qℝ : Matrix (Fin r) (Fin r) ℝ := Q.map ((↑) : ℤ → ℝ)
  have hR_det : (Q.det.natAbs : ℝ) = |Qℝ.det| := by
    have h1 : ((Q.det.natAbs : ℤ) : ℝ) = |(Q.det : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
    have h2 : (Q.det : ℝ) = Qℝ.det := by simpa [Qℝ] using (Int.castRingHom ℝ).map_det Q
    rw [h2] at h1
    simpa using h1
  have hhad := Matrix.abs_det_le_prod_sum_abs Qℝ
  have ham := prod_le_pow_sum_div_card hr (fun a : Fin r ↦ ∑ j' : Fin r, |Qℝ a j'|)
    (fun a ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg _)
  have hsum_le : (∑ a : Fin r, ∑ j' : Fin r, |Qℝ a j'|) ≤
      ∑ i : Fin m, ∑ j : Fin n, |(A i j : ℝ)| := by
    have hcol_le (i : Fin m) :
        ∑ j' : Fin r, |(A i (colEmb j') : ℝ)| ≤ ∑ j : Fin n, |(A i j : ℝ)| := by
      rw [← Finset.sum_image (f := fun j ↦ |(A i j : ℝ)|)
        (fun x _ y _ h ↦ colEmb.injective h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ abs_nonneg _)
    calc
      ∑ a : Fin r, ∑ j' : Fin r, |Qℝ a j'|
        = ∑ a : Fin r, ∑ j' : Fin r, |(A (rowEmb a) (colEmb j') : ℝ)| := rfl
      _ ≤ ∑ a : Fin r, ∑ j : Fin n, |(A (rowEmb a) j : ℝ)| :=
        Finset.sum_le_sum fun a _ ↦ hcol_le (rowEmb a)
      _ = ∑ i ∈ Finset.univ.image rowEmb, ∑ j : Fin n, |(A i j : ℝ)| :=
        (Finset.sum_image (f := fun i ↦ ∑ j : Fin n, |(A i j : ℝ)|)
          (fun x _ y _ h ↦ rowEmb.injective h)).symm
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, |(A i j : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hpow := pow_le_pow_left₀
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hrpos.le)
    (div_le_div_of_nonneg_right hsum_le hrpos.le) r
  exact hR_det ▸ hhad.trans (ham.trans hpow)

/-- **Maximal-Minor Integral Kernel Basis Theorem.** Let `A : Matrix (Fin m) (Fin n) ℤ` have
rational rank `r` with `0 < r` and `r < n`, and put `b = n - r`. Then there exist a positive
integer `R` and `b` kernel vectors `v : Fin b → Fin n → ℤ` such that:
1. `A *ᵥ v t = 0` for all `t`;
2. `{v t}` is `ℚ`-linearly independent;
3. `|v t j| ≤ R` for all `t, j`, with `|v t j| = R` attained at the `t`-th free coordinate;
4. for every `x : Fin n → ℤ` with `A *ᵥ x = 0`, `R • x` is an integral linear combination of
   `{v t}`;
5. `(R : ℝ) ≤ ((∑ i, ∑ j, |(A i j : ℝ)|) / r) ^ r` via Hadamard's `ℓ¹` bound and
   AM-GM. -/
theorem exists_integral_kernel_basis_maxMinor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hr0 : 0 < (A.map ((↑) : ℤ → ℚ)).rank) (hrn : (A.map ((↑) : ℤ → ℚ)).rank < n) :
    let r := (A.map ((↑) : ℤ → ℚ)).rank
    let b := n - r
    ∃ (R : ℕ) (v : Fin b → Fin n → ℤ),
      0 < R ∧
      (∀ t, A *ᵥ v t = 0) ∧
      LinearIndependent ℚ (fun t j ↦ (v t j : ℚ)) ∧
      (∀ t, (∀ j, |v t j| ≤ (R : ℤ)) ∧ ∃ j, |v t j| = (R : ℤ)) ∧
      (∀ x : Fin n → ℤ, A *ᵥ x = 0 →
        ∃ c : Fin b → ℤ, R • x = ∑ t, c t • v t) ∧
      (R : ℝ) ≤ ((∑ i, ∑ j, |(A i j : ℝ)|) / (r : ℝ)) ^ r := by
  classical
  dsimp only
  -- Step 1: Select an r × r minor maximizing R = |det Q| > 0 and split free columns.
  set r := (A.map ((↑) : ℤ → ℚ)).rank with hr_def
  set b := n - r
  obtain ⟨rowEmb, colEmb, hrow_li, hQ_det_ne, hcol_max⟩ := exists_max_nonzero_minor A
  obtain ⟨freeCol, splitEquiv, hsplit_inl, hsplit_inr, hdisj⟩ :=
    exists_complement_col_split colEmb hrn.le
  let R : ℕ := (A.submatrix rowEmb colEmb).det.natAbs
  have hR_pos : 0 < R := Int.natAbs_pos.mpr hQ_det_ne
  let v := maxMinorKernelVec A rowEmb colEmb splitEquiv freeCol
  -- Step 2: Verify kernel membership via row-rank saturation.
  have hv_ker (t : Fin b) : A *ᵥ v t = 0 :=
    mulVec_eq_zero_of_submatrix_rows_rank_eq A rowEmb hrow_li hr_def.symm
      (maxMinorKernelVec_submatrix_mulVec A rowEmb colEmb freeCol splitEquiv
        hsplit_inl hsplit_inr t)
  -- Step 3: Verify ℚ-linear independence by evaluating at the free coordinates.
  have hv_li : LinearIndependent ℚ (fun t j ↦ (v t j : ℚ)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc s ↦ ?_
    have hcs := congrFun hc (freeCol s)
    have hfree (t : Fin b) : v t (freeCol s) = if s = t then (R : ℤ) else 0 := by
      simp [v, maxMinorKernelVec, ← hsplit_inr, R]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hfree,
      apply_ite Int.cast, Int.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hcs
    exact (mul_eq_zero.mp hcs).resolve_right (Nat.cast_ne_zero.mpr hR_pos.ne')
  -- Step 4: Verify Cramer entry bounds |v t j| ≤ R, R-dilation spanning, and Hadamard/AM-GM.
  have hv_bound (t : Fin b) : (∀ j, |v t j| ≤ (R : ℤ)) ∧ ∃ j, |v t j| = (R : ℤ) :=
    maxMinorKernelVec_abs_bound A rowEmb colEmb freeCol splitEquiv hsplit_inl hsplit_inr
      hdisj hcol_max t
  have hv_span (x : Fin n → ℤ) (hx : A *ᵥ x = 0) :
      ∃ c : Fin b → ℤ, R • x = ∑ t, c t • v t :=
    maxMinorKernelVec_span A rowEmb colEmb freeCol splitEquiv hsplit_inl hsplit_inr hx
  have hR_bound : (R : ℝ) ≤ ((∑ i, ∑ j, |(A i j : ℝ)|) / (r : ℝ)) ^ r :=
    natAbs_det_submatrix_le_hadamard hr0 A rowEmb colEmb
  exact ⟨R, v, hR_pos, hv_ker, hv_li, hv_bound, hv_span, hR_bound⟩

/-- Explicit `Fin 2 × Fin 3` witness for `exists_integral_kernel_basis_maxMinor` with a nonzero
free column, peak coordinate `R = 4`, and kernel basis vector `![-2, -2, 4]`. -/
theorem integralKernelBasis_finTwoThree_witness :
    let A : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 2
      | 0, 2 => 1
      | 1, 1 => 2
      | 1, 2 => 1
      | _, _ => 0
    let v : Fin 1 → Fin 3 → ℤ := fun _ ↦ ![-2, -2, 4]
    A *ᵥ v 0 = 0 ∧
      LinearIndependent ℚ (fun t j ↦ (v t j : ℚ)) ∧
      (∀ j, |v 0 j| ≤ (4 : ℤ)) ∧ |v 0 2| = (4 : ℤ) ∧
      (∀ x : Fin 3 → ℤ, A *ᵥ x = 0 →
        ∃ c : Fin 1 → ℤ, (4 : ℕ) • x = ∑ t, c t • v t) ∧
      ((4 : ℕ) : ℝ) ≤ ((∑ i, ∑ j, |(A i j : ℝ)|) / (2 : ℝ)) ^ 2 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 2
    | 0, 2 => 1
    | 1, 1 => 2
    | 1, 2 => 1
    | _, _ => 0
  let v : Fin 1 → Fin 3 → ℤ := fun _ ↦ ![-2, -2, 4]
  refine ⟨by ext i; fin_cases i <;> decide, ?_, fun j ↦ by fin_cases j <;> decide,
    by decide, ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.mpr fun c hc s ↦ ?_
    have h2 := congrFun hc 2
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at h2
    have hv2 : ((v 0 2 : ℤ) : ℚ) = 4 := by decide
    rw [hv2] at h2
    have hs : s = 0 := Subsingleton.elim s 0
    subst hs
    linarith
  · intro x hx
    refine ⟨fun _ ↦ x 2, funext fun j ↦ ?_⟩
    have h0 : 2 * x 0 + x 2 = 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hx 0
    have h1 : 2 * x 1 + x 2 = 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hx 1
    fin_cases j <;> simp <;> omega
  · have hsum : ∑ i : Fin 2, ∑ j : Fin 3, |(A i j : ℝ)| = 6 := by
      simp [A, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num
    rw [hsum]
    norm_num

/-- Sharp `Fin 2 × Fin 3` witness attaining exact equality `R = ((∑ i, ∑ j, |A i j|) / 2) ^ 2`
at `R = 4`. -/
theorem integralKernelBasis_finTwoThree_sharp_witness :
    let A : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of fun i j ↦
      if i.1 = j.1 then 2 else 0
    (A.map ((↑) : ℤ → ℚ)).rank = 2 ∧
      ((4 : ℕ) : ℝ) = ((∑ i, ∑ j, |(A i j : ℝ)|) / (2 : ℝ)) ^ 2 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of fun i j ↦
    if i.1 = j.1 then 2 else 0
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · simpa using Matrix.rank_le_card_height (A.map ((↑) : ℤ → ℚ))
  · refine (Matrix.le_rank_iff_exists_det_submatrix_ne_zero).mpr
      ⟨Equiv.refl (Fin 2), Fin.castLEEmb (by decide), ?_⟩
    simp [Matrix.det_fin_two]
  · simp [Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num

end IntegralKernelBasis

end Matrix
