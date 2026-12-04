/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Heegaard.TriangleMap.Maslov

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Combinatorial Hat Triangle Map and Genus-One Torus Triple Witnesses

This module defines the combinatorial holomorphic triangle domains and bilinear hat triangle map
over `ZMod 2` on a pointed Heegaard triple region system
`T : TauCeti.HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint`, and
instantiates them on the genus-one torus Heegaard triple `torusTriple`:

1. **Combinatorial holomorphic triangle domains and bilinear hat triangle map**: counted triangle
   domains `hatTriangleDomains`, finiteness under `WeaklyAdmissible` when
   `triplyPeriodicDomains ≤ doublyPeriodicDomains`, subsingleton and unconditional finiteness when
   `triplyPeriodicDomains = ⊥`, `hatTriangleCoefficient`, and `hatTriangleMap`.
2. **Explicit genus-one torus Heegaard triple witnesses (`torusTriple`)**: the three-region torus
   triple `(T², α, β, γ, b)` representing `\overline{\mathbb{CP}^2} \setminus \bigsqcup_3 B^4` for
   `b : B → Fin 3`, `doublyPeriodicDomains = ⊥` and `WeaklyAdmissible` for `[Nonempty B]`, closed
   Maslov formula `2 * D 0 + (1 - (D 1 - D 2) ^ 2) / 4`, and explicit evaluations on doubly pointed
   `![0, 1]` and singly pointed `const Unit 0` and `const Unit 1`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.HeegaardTripleRegionSystem.HatMap.hatTriangleDomains`: nonnegative triangle domains
  with basepoint multiplicities zero and Sarkar Maslov index zero.
- `PaperLib.HeegaardTripleRegionSystem.HatMap.hatTriangleCoefficient`: modulo-two count of
  `hatTriangleDomains`.
- `PaperLib.HeegaardTripleRegionSystem.HatMap.hatTriangleMap`: `ZMod 2`-bilinear hat triangle map
  on free generator modules.
- `PaperLib.HeegaardTripleRegionSystem.HatMap.unitIntersectionSystem`,
  `PaperLib.HeegaardTripleRegionSystem.HatMap.unitGenerator`,
  `PaperLib.HeegaardTripleRegionSystem.HatMap.torusTriple`: single-crossing intersection system and
  genus-one torus Heegaard triple parameterized by `b : B → Fin 3`.

## Main results

- `PaperLib.HeegaardTripleRegionSystem.HatMap.WeaklyAdmissible` finiteness
  (`finite_hatTriangleDomains_of_triplyPeriodicDomains_le`),
  `subsingleton_hatTriangleDomains_of_triplyPeriodicDomains_eq_bot`,
  `finite_hatTriangleDomains_of_triplyPeriodicDomains_eq_bot`, and
  `hatTriangleCoefficient_eq_one_iff_of_triplyPeriodicDomains_eq_bot`: finiteness, uniqueness,
  and odd-count criterion for counted triangle domains.
- `PaperLib.HeegaardTripleRegionSystem.HatMap.hatTriangleMap_single_single_apply`,
  `PaperLib.HeegaardTripleRegionSystem.HatMap.hatTriangleMap_apply_apply`,
  `PaperLib.HeegaardTripleRegionSystem.HatMap.hatTriangleMap_eq_zero_iff`: matrix-coefficient
  characterizations of `hatTriangleMap`.
- `PaperLib.HeegaardTripleRegionSystem.HatMap.triangleMaslovIndex_torusTriple_one`,
  `PaperLib.HeegaardTripleRegionSystem.HatMap.hatTriangleDomains_torusTriple_zero_one`,
  `PaperLib.HeegaardTripleRegionSystem.HatMap.bijective_hatTriangleMap_torusTriple_zero_one`,
  `PaperLib.HeegaardTripleRegionSystem.HatMap.hatTriangleDomains_torusTriple_zero`,
  `PaperLib.HeegaardTripleRegionSystem.HatMap.hatTriangleMap_torusTriple_zero`,
  `PaperLib.HeegaardTripleRegionSystem.HatMap.triplyPeriodicDomains_torusTriple_one`,
  `triplyPeriodicDomains_torusTriple_one_ne_doublyPeriodicDomains`,
  `PaperLib.HeegaardTripleRegionSystem.HatMap.triangleMaslovIndex_torusTriple_one_family`,
  `PaperLib.HeegaardTripleRegionSystem.HatMap.hatTriangleDomains_torusTriple_one`: explicit
  combinatorial evaluations and blowup quadratic Maslov formula on `torusTriple`.

## References

- P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), §8.1.
- S. Sarkar, *Maslov index formulas for Whitney n-gons*, J. Topol. **4** (2011).
- P. Ozsváth, A. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, American Mathematical Society, Providence, RI, 2015,
  doi:10.1090/surv/208.
-/

public section

open Finset Function
open TauCeti.HeegaardTripleRegionSystem

namespace PaperLib.HeegaardTripleRegionSystem.HatMap

universe u₁ u₂ u₃ v w

section HatTriangleMap

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointAC : Type u₃} {Region : Type v}
  {Basepoint : Type w}
  (T : TauCeti.HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint)
  [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [DecidableEq Region] [Fintype Region]

/-- Combinatorial domains counted by the hat triangle map at `(x, y, w)`: nonnegative triangle
domains with multiplicity zero at every basepoint and Sarkar Maslov index zero. -/
def hatTriangleDomains (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) : Set (Region → ℤ) :=
  {D | T.IsTriangleDomain x y w D ∧ (∀ z, D (T.basepoint z) = 0) ∧ 0 ≤ D ∧
    HeegaardTripleRegionSystem.triangleMaslovIndex T χ x y w D = 0}

/-- Defining formula for `hatTriangleDomains`. -/
theorem hatTriangleDomains_def (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) :
    hatTriangleDomains T χ x y w = {D | T.IsTriangleDomain x y w D ∧
      (∀ z, D (T.basepoint z) = 0) ∧ 0 ≤ D ∧
      HeegaardTripleRegionSystem.triangleMaslovIndex T χ x y w D = 0} := by
  rfl

variable {T}

/-- Membership characterization for `hatTriangleDomains`. -/
@[grind =] theorem mem_hatTriangleDomains_iff {χ : Region → ℤ} {x : T.alphaBeta.Generator}
    {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator} {D : Region → ℤ} :
    D ∈ hatTriangleDomains T χ x y w ↔ T.IsTriangleDomain x y w D ∧
      (∀ z, D (T.basepoint z) = 0) ∧ 0 ≤ D ∧
      HeegaardTripleRegionSystem.triangleMaslovIndex T χ x y w D = 0 := by
  exact Iff.rfl

/-- Introduction rule for `hatTriangleDomains`. -/
theorem mem_hatTriangleDomains_of {χ : Region → ℤ} {x : T.alphaBeta.Generator}
    {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator} {D : Region → ℤ}
    (hD : T.IsTriangleDomain x y w D) (hz : ∀ z, D (T.basepoint z) = 0) (hnonneg : 0 ≤ D)
    (hμ : HeegaardTripleRegionSystem.triangleMaslovIndex T χ x y w D = 0) :
    D ∈ hatTriangleDomains T χ x y w := by
  exact ⟨hD, hz, hnonneg, hμ⟩

/-- A domain in `hatTriangleDomains` is a triangle domain at `(x, y, w)`. -/
theorem isTriangleDomain_of_mem_hatTriangleDomains {χ : Region → ℤ} {x : T.alphaBeta.Generator}
    {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator} {D : Region → ℤ}
    (h : D ∈ hatTriangleDomains T χ x y w) : T.IsTriangleDomain x y w D :=
  (mem_hatTriangleDomains_iff.mp h).1

/-- A domain in `hatTriangleDomains` vanishes at every basepoint. -/
theorem basepoint_eq_zero_of_mem_hatTriangleDomains {χ : Region → ℤ} {x : T.alphaBeta.Generator}
    {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator} {D : Region → ℤ}
    (h : D ∈ hatTriangleDomains T χ x y w) (z : Basepoint) : D (T.basepoint z) = 0 :=
  (mem_hatTriangleDomains_iff.mp h).2.1 z

/-- A domain in `hatTriangleDomains` has nonnegative multiplicities. -/
theorem nonneg_of_mem_hatTriangleDomains {χ : Region → ℤ} {x : T.alphaBeta.Generator}
    {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator} {D : Region → ℤ}
    (h : D ∈ hatTriangleDomains T χ x y w) : 0 ≤ D :=
  (mem_hatTriangleDomains_iff.mp h).2.2.1

/-- A domain in `hatTriangleDomains` has Sarkar Maslov index zero. -/
theorem triangleMaslovIndex_eq_zero_of_mem_hatTriangleDomains {χ : Region → ℤ}
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (h : D ∈ hatTriangleDomains T χ x y w) :
    HeegaardTripleRegionSystem.triangleMaslovIndex T χ x y w D = 0 :=
  (mem_hatTriangleDomains_iff.mp h).2.2.2

/-- **Finiteness of counted triangle domains**: when `T` is weakly admissible and
`T.triplyPeriodicDomains ≤ T.doublyPeriodicDomains`, `hatTriangleDomains T χ x y w` is finite. -/
theorem WeaklyAdmissible.finite_hatTriangleDomains_of_triplyPeriodicDomains_le
    (hW : T.WeaklyAdmissible) (hTD : T.triplyPeriodicDomains ≤ T.doublyPeriodicDomains)
    (χ : Region → ℤ) (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator)
    (w : T.alphaGamma.Generator) : (hatTriangleDomains T χ x y w).Finite := by
  by_cases hne : (hatTriangleDomains T χ x y w).Nonempty
  · obtain ⟨D₀, hD₀_mem⟩ := hne
    obtain ⟨hD₀, hz₀, -, -⟩ := mem_hatTriangleDomains_iff.mp hD₀_mem
    refine (hW.finite_setOf_nonneg_sub_mem D₀).subset fun D hD_mem ↦ ?_
    obtain ⟨hD, hz, hDnonneg, -⟩ := mem_hatTriangleDomains_iff.mp hD_mem
    exact ⟨hDnonneg, hTD (hD₀.sub_mem_triplyPeriodicDomains_iff.mpr
      ⟨hD, fun z ↦ (hz z).trans (hz₀ z).symm⟩)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- When `T.triplyPeriodicDomains = ⊥`, `hatTriangleDomains T χ x y w` is subsingleton. -/
theorem subsingleton_hatTriangleDomains_of_triplyPeriodicDomains_eq_bot
    (hP : T.triplyPeriodicDomains = ⊥) (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) :
    (hatTriangleDomains T χ x y w).Subsingleton := by
  intro D hD_mem D' hD'_mem
  obtain ⟨hD, hz, -, -⟩ := mem_hatTriangleDomains_iff.mp hD_mem
  obtain ⟨hD', hz', -, -⟩ := mem_hatTriangleDomains_iff.mp hD'_mem
  have h := hD.sub_mem_triplyPeriodicDomains_iff.mpr ⟨hD', fun z ↦ (hz' z).trans (hz z).symm⟩
  rw [hP, AddSubgroup.mem_bot, sub_eq_zero] at h; exact h.symm

/-- When `T.triplyPeriodicDomains = ⊥`, `hatTriangleDomains T χ x y w` is unconditionally
finite. -/
theorem finite_hatTriangleDomains_of_triplyPeriodicDomains_eq_bot
    (hP : T.triplyPeriodicDomains = ⊥) (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) :
    (hatTriangleDomains T χ x y w).Finite :=
  (subsingleton_hatTriangleDomains_of_triplyPeriodicDomains_eq_bot hP χ x y w).finite

variable (T) in
/-- Modulo-two count of `hatTriangleDomains T χ x y w`: the `(x, y, w)` matrix coefficient of the
combinatorial hat triangle map over `ZMod 2`. -/
noncomputable def hatTriangleCoefficient (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) : ZMod 2 :=
  (hatTriangleDomains T χ x y w).ncard

/-- Defining formula for `hatTriangleCoefficient`. -/
theorem hatTriangleCoefficient_def (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) :
    hatTriangleCoefficient T χ x y w = (hatTriangleDomains T χ x y w).ncard := by
  rfl

/-- `hatTriangleCoefficient` vanishes when `hatTriangleDomains` is empty. -/
theorem hatTriangleCoefficient_eq_zero_of_eq_empty {χ : Region → ℤ} {x : T.alphaBeta.Generator}
    {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    (h : hatTriangleDomains T χ x y w = ∅) : hatTriangleCoefficient T χ x y w = 0 := by
  simp [hatTriangleCoefficient_def, h]

/-- A nonzero `hatTriangleCoefficient` witnesses a counted domain in `hatTriangleDomains`. -/
theorem nonempty_hatTriangleDomains_of_hatTriangleCoefficient_ne_zero {χ : Region → ℤ}
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    (h : hatTriangleCoefficient T χ x y w ≠ 0) : (hatTriangleDomains T χ x y w).Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun he ↦ h (hatTriangleCoefficient_eq_zero_of_eq_empty he)

/-- When `T.triplyPeriodicDomains = ⊥`, `hatTriangleCoefficient` equals `1` iff a counted domain
exists. -/
theorem hatTriangleCoefficient_eq_one_iff_of_triplyPeriodicDomains_eq_bot
    (hP : T.triplyPeriodicDomains = ⊥) {χ : Region → ℤ} {x : T.alphaBeta.Generator}
    {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator} :
    hatTriangleCoefficient T χ x y w = 1 ↔ (hatTriangleDomains T χ x y w).Nonempty := by
  refine ⟨fun h ↦ nonempty_hatTriangleDomains_of_hatTriangleCoefficient_ne_zero
    (h ▸ one_ne_zero), fun ⟨D, hD⟩ ↦ ?_⟩
  rw [hatTriangleCoefficient_def,
    (subsingleton_hatTriangleDomains_of_triplyPeriodicDomains_eq_bot hP χ x y w).eq_singleton_of_mem
      hD, Set.ncard_singleton, Nat.cast_one]

variable (T) in
/-- **Combinatorial hat triangle map**: the `ZMod 2`-bilinear map on free generator modules with
matrix coefficients `hatTriangleCoefficient χ x y w`. -/
noncomputable def hatTriangleMap (χ : Region → ℤ) :
    (T.alphaBeta.Generator →₀ ZMod 2) →ₗ[ZMod 2]
      (T.betaGamma.Generator →₀ ZMod 2) →ₗ[ZMod 2] (T.alphaGamma.Generator →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x ↦ Finsupp.linearCombination (ZMod 2) fun y ↦
    Finsupp.equivFunOnFinite.symm (hatTriangleCoefficient T χ x y)

/-- Coordinate evaluation of `hatTriangleMap` on basis singletons at `w`. -/
@[simp] theorem hatTriangleMap_single_single_apply (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) (a b : ZMod 2) :
    hatTriangleMap T χ (Finsupp.single x a) (Finsupp.single y b) w =
      a * b * hatTriangleCoefficient T χ x y w := by simp [hatTriangleMap, mul_assoc]

/-- Action of `hatTriangleMap` on basis singletons `(Finsupp.single x a, Finsupp.single y b)`. -/
theorem hatTriangleMap_single_single (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (a b : ZMod 2) :
    hatTriangleMap T χ (Finsupp.single x a) (Finsupp.single y b) =
      (a * b) • Finsupp.equivFunOnFinite.symm (hatTriangleCoefficient T χ x y) := by
  ext w; simp [mul_assoc]

/-- Coordinate expansion of `hatTriangleMap χ c₁ c₂` at an output generator `w`. -/
theorem hatTriangleMap_apply_apply (χ : Region → ℤ) (c₁ : T.alphaBeta.Generator →₀ ZMod 2)
    (c₂ : T.betaGamma.Generator →₀ ZMod 2) (w : T.alphaGamma.Generator) :
    hatTriangleMap T χ c₁ c₂ w =
      c₁.sum fun x a ↦ c₂.sum fun y b ↦ a * b * hatTriangleCoefficient T χ x y w := by
  let evw : (T.alphaGamma.Generator →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 := Finsupp.lapply w
  have hc₁ : c₁ = c₁.sum fun x a ↦ Finsupp.single x a := (Finsupp.sum_single c₁).symm
  have hc₂ : c₂ = c₂.sum fun y b ↦ Finsupp.single y b := (Finsupp.sum_single c₂).symm
  change evw (hatTriangleMap T χ c₁ c₂) = _; conv_lhs => rw [hc₁, hc₂]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, evw, Finsupp.lapply_apply,
    hatTriangleMap_single_single_apply]
  exact Finset.sum_comm

/-- `hatTriangleMap χ` vanishes iff all of its matrix coefficients vanish. -/
theorem hatTriangleMap_eq_zero_iff (χ : Region → ℤ) :
    hatTriangleMap T χ = 0 ↔ ∀ x y w, hatTriangleCoefficient T χ x y w = 0 := by
  refine ⟨fun h x y w ↦ ?_, fun h ↦ ?_⟩
  · simpa using DFunLike.congr_fun
      (LinearMap.congr_fun (LinearMap.congr_fun h (Finsupp.single x 1)) (Finsupp.single y 1)) w
  · ext x y w; simp [h]

end HatTriangleMap

section TorusTriple

/-- The single-crossing intersection system on `Unit` at curve index `0 : Fin 1`. -/
@[expose] def unitIntersectionSystem : TauCeti.HeegaardIntersectionSystem 1 Unit where
  pointFintype := inferInstance
  alpha := const Unit 0
  beta := const Unit 0

/-- The unique `α`-curve label of `unitIntersectionSystem` is `0`. -/
@[simp] theorem unitIntersectionSystem_alpha (p : Unit) : unitIntersectionSystem.alpha p = 0 := by
  rfl

/-- The unique `β`-curve label of `unitIntersectionSystem` is `0`. -/
@[simp] theorem unitIntersectionSystem_beta (p : Unit) : unitIntersectionSystem.beta p = 0 := by
  rfl

/-- The unique generator of `unitIntersectionSystem`. -/
def unitGenerator : unitIntersectionSystem.Generator :=
  unitIntersectionSystem.generatorOf 1 (const (Fin 1) ())
    (fun i ↦ Subsingleton.elim 0 i) (fun i ↦ Subsingleton.elim 0 i)

/-- The chosen intersection point of `unitGenerator` is `()`. -/
theorem unitGenerator_point (i : Fin 1) : unitIntersectionSystem.point unitGenerator i = () := by
  rfl

/-- `unitIntersectionSystem.Generator` has `unitGenerator` as its unique element. -/
instance instUniqueUnitGenerator : Unique unitIntersectionSystem.Generator where
  default := unitGenerator
  uniq g := TauCeti.HeegaardIntersectionSystem.point_injective unitIntersectionSystem <|
    funext fun i ↦ Subsingleton.elim
      (unitIntersectionSystem.point g i) (unitIntersectionSystem.point unitGenerator i)

/-- The generator `0`-chain of `unitGenerator` is the constant function `1`. -/
@[simp] theorem generatorChain_unitGenerator :
    unitIntersectionSystem.generatorChain unitGenerator = 1 := by
  funext p
  rw [TauCeti.HeegaardIntersectionSystem.generatorChain_apply, Pi.one_apply,
    Subsingleton.elim p ()]
  simp

/-- **Genus-one torus Heegaard triple** `(T², α, β, γ, b)` representing the blowup cobordism
`\overline{\mathbb{CP}^2} \setminus \bigsqcup_3 B^4`, parameterized by `b : B → Fin 3`. Region `0`
is a hexagon (`6` corners) and regions `1`, `2` are triangles (`3` corners each). -/
@[expose] def torusTriple {B : Type w} (b : B → Fin 3) :
    TauCeti.HeegaardTripleRegionSystem 1 Unit Unit Unit (Fin 3) B where
  alphaBeta := unitIntersectionSystem
  betaGamma := unitIntersectionSystem
  alphaGamma := unitIntersectionSystem
  alphaNext := Equiv.swap (.inl ()) (.inr ())
  alphaNext_isCycleOn i := by
    have hset : {p : Unit ⊕ Unit |
        Sum.elim unitIntersectionSystem.alpha unitIntersectionSystem.alpha p = i} =
        {Sum.inl (), Sum.inr ()} := by ext (p | p) <;> simp [Subsingleton.elim i 0]
    rw [hset]; exact Equiv.Perm.isCycleOn_swap
  betaNext := Equiv.swap (.inl ()) (.inr ())
  betaNext_isCycleOn j := by
    have hset : {p : Unit ⊕ Unit |
        Sum.elim unitIntersectionSystem.beta unitIntersectionSystem.alpha p = j} =
        {Sum.inl (), Sum.inr ()} := by ext (p | p) <;> simp [Subsingleton.elim j 0]
    rw [hset]; exact Equiv.Perm.isCycleOn_swap
  gammaNext := Equiv.swap (.inl ()) (.inr ())
  gammaNext_isCycleOn k := by
    have hset : {p : Unit ⊕ Unit |
        Sum.elim unitIntersectionSystem.beta unitIntersectionSystem.beta p = k} =
        {Sum.inl (), Sum.inr ()} := by ext (p | p) <;> simp [Subsingleton.elim k 0]
    rw [hset]; exact Equiv.Perm.isCycleOn_swap
  alphaLeft := Sum.elim (const Unit 1) (const Unit 0)
  alphaRight := Sum.elim (const Unit 0) (const Unit 2)
  betaLeft := Sum.elim (const Unit 0) (const Unit 2)
  betaRight := Sum.elim (const Unit 1) (const Unit 0)
  gammaLeft := Sum.elim (const Unit 0) (const Unit 1)
  gammaRight := Sum.elim (const Unit 2) (const Unit 0)
  crossing_alphaBeta p := isCrossingCompatible_iff.mpr (Or.inl ⟨by cases p; rfl, rfl, rfl, rfl⟩)
  crossing_betaGamma p := isCrossingCompatible_iff.mpr (Or.inl ⟨by cases p; rfl, rfl, rfl, rfl⟩)
  crossing_alphaGamma p := isCrossingCompatible_iff.mpr (Or.inl ⟨by cases p; rfl, rfl, rfl, rfl⟩)
  basepoint := b

section GeneralBasepoints

variable {B : Type w} (b : B → Fin 3)

/-- The `(α, β)`-intersection system of `torusTriple b` is `unitIntersectionSystem`. -/
@[simp] theorem torusTriple_alphaBeta :
    (torusTriple b).alphaBeta = unitIntersectionSystem := by rfl

/-- The `(β, γ)`-intersection system of `torusTriple b` is `unitIntersectionSystem`. -/
@[simp] theorem torusTriple_betaGamma :
    (torusTriple b).betaGamma = unitIntersectionSystem := by rfl

/-- The `(α, γ)`-intersection system of `torusTriple b` is `unitIntersectionSystem`. -/
@[simp] theorem torusTriple_alphaGamma :
    (torusTriple b).alphaGamma = unitIntersectionSystem := by rfl

/-- The `α`-arc successor permutation of `torusTriple b` swaps the two crossings. -/
@[simp] theorem torusTriple_alphaNext :
    (torusTriple b).alphaNext = Equiv.swap (.inl ()) (.inr ()) := by rfl

/-- The `β`-arc successor permutation of `torusTriple b` swaps the two crossings. -/
@[simp] theorem torusTriple_betaNext :
    (torusTriple b).betaNext = Equiv.swap (.inl ()) (.inr ()) := by rfl

/-- The `γ`-arc successor permutation of `torusTriple b` swaps the two crossings. -/
@[simp] theorem torusTriple_gammaNext :
    (torusTriple b).gammaNext = Equiv.swap (.inl ()) (.inr ()) := by rfl

/-- The left `α`-side map of `torusTriple b`. -/
@[simp] theorem torusTriple_alphaLeft :
    (torusTriple b).alphaLeft = Sum.elim (const Unit 1) (const Unit 0) := by rfl

/-- The right `α`-side map of `torusTriple b`. -/
@[simp] theorem torusTriple_alphaRight :
    (torusTriple b).alphaRight = Sum.elim (const Unit 0) (const Unit 2) := by rfl

/-- The left `β`-side map of `torusTriple b`. -/
@[simp] theorem torusTriple_betaLeft :
    (torusTriple b).betaLeft = Sum.elim (const Unit 0) (const Unit 2) := by rfl

/-- The right `β`-side map of `torusTriple b`. -/
@[simp] theorem torusTriple_betaRight :
    (torusTriple b).betaRight = Sum.elim (const Unit 1) (const Unit 0) := by rfl

/-- The left `γ`-side map of `torusTriple b`. -/
@[simp] theorem torusTriple_gammaLeft :
    (torusTriple b).gammaLeft = Sum.elim (const Unit 0) (const Unit 1) := by rfl

/-- The right `γ`-side map of `torusTriple b`. -/
@[simp] theorem torusTriple_gammaRight :
    (torusTriple b).gammaRight = Sum.elim (const Unit 2) (const Unit 0) := by rfl

/-- The basepoint map of `torusTriple b` evaluates as `b`. -/
@[simp] theorem torusTriple_basepoint (z : B) : (torusTriple b).basepoint z = b z := by rfl

/-- The hexagonal region `0` of `torusTriple b` has `6` corners. -/
@[simp] theorem tripleCornerCount_torusTriple_zero :
    HeegaardTripleRegionSystem.tripleCornerCount (torusTriple b) 0 = 6 := by rfl

/-- The triangular region `1` of `torusTriple b` has `3` corners. -/
@[simp] theorem tripleCornerCount_torusTriple_one :
    HeegaardTripleRegionSystem.tripleCornerCount (torusTriple b) 1 = 3 := by rfl

/-- The triangular region `2` of `torusTriple b` has `3` corners. -/
@[simp] theorem tripleCornerCount_torusTriple_two :
    HeegaardTripleRegionSystem.tripleCornerCount (torusTriple b) 2 = 3 := by rfl

/-- Unique `(α, β)`-generator of `torusTriple b`. -/
instance instUniqueAlphaBetaGeneratorTorusTriple :
    Unique (torusTriple b).alphaBeta.Generator :=
  instUniqueUnitGenerator

/-- Unique `(β, γ)`-generator of `torusTriple b`. -/
instance instUniqueBetaGammaGeneratorTorusTriple :
    Unique (torusTriple b).betaGamma.Generator :=
  instUniqueUnitGenerator

/-- Unique `(α, γ)`-generator of `torusTriple b`. -/
instance instUniqueAlphaGammaGeneratorTorusTriple :
    Unique (torusTriple b).alphaGamma.Generator :=
  instUniqueUnitGenerator

private theorem arcBoundaries_torusTriple_iff {D : Fin 3 → ℤ} {c : ℤ} :
    ((torusTriple b).alphaArcBoundary ((torusTriple b).alphaBoundary D) =
        Sum.elim (const Unit (-c)) (const Unit c) ∧
      (torusTriple b).betaArcBoundary ((torusTriple b).betaBoundary D) =
        Sum.elim (const Unit c) (const Unit (-c)) ∧
      (torusTriple b).gammaArcBoundary ((torusTriple b).gammaBoundary D) =
        Sum.elim (const Unit c) (const Unit (-c))) ↔ D 1 + D 2 - 2 * D 0 = c := by
  constructor
  · rintro ⟨hα, -, -⟩
    have h := congrFun hα (.inr ())
    simp only [alphaArcBoundary_apply, alphaBoundary_apply, torusTriple_alphaNext,
      torusTriple_alphaLeft, torusTriple_alphaRight, Equiv.symm_swap, Equiv.swap_apply_right,
      Sum.elim_inl, Sum.elim_inr, const_apply] at h; omega
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> · ext (p | p) <;>
      simp only [alphaArcBoundary_apply, betaArcBoundary_apply, gammaArcBoundary_apply,
        alphaBoundary_apply, betaBoundary_apply, gammaBoundary_apply, torusTriple_alphaNext,
        torusTriple_betaNext, torusTriple_gammaNext, torusTriple_alphaLeft,
        torusTriple_alphaRight, torusTriple_betaLeft, torusTriple_betaRight,
        torusTriple_gammaLeft, torusTriple_gammaRight, Equiv.symm_swap, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Sum.elim_inl, Sum.elim_inr, const_apply] <;> omega

/-- On `torusTriple b`, `D` is a triangle domain iff `D 1 + D 2 - 2 * D 0 = 1`. -/
theorem isTriangleDomain_torusTriple_iff (x : (torusTriple b).alphaBeta.Generator)
    (y : (torusTriple b).betaGamma.Generator) (w : (torusTriple b).alphaGamma.Generator)
    {D : Fin 3 → ℤ} : (torusTriple b).IsTriangleDomain x y w D ↔ D 1 + D 2 - 2 * D 0 = 1 := by
  have h1 : (torusTriple b).alphaBeta.generatorChain x = const Unit 1 :=
    (congrArg unitIntersectionSystem.generatorChain
      (Subsingleton.elim (α := unitIntersectionSystem.Generator) x unitGenerator)).trans
      generatorChain_unitGenerator
  have h2 : (torusTriple b).betaGamma.generatorChain y = const Unit 1 :=
    (congrArg unitIntersectionSystem.generatorChain
      (Subsingleton.elim (α := unitIntersectionSystem.Generator) y unitGenerator)).trans
      generatorChain_unitGenerator
  have h3 : (torusTriple b).alphaGamma.generatorChain w = const Unit 1 :=
    (congrArg unitIntersectionSystem.generatorChain
      (Subsingleton.elim (α := unitIntersectionSystem.Generator) w unitGenerator)).trans
      generatorChain_unitGenerator
  have hn : -const Unit (1 : ℤ) = const Unit (-1) := rfl
  rw [isTriangleDomain_iff, h1, h2, h3, hn]
  exact arcBoundaries_torusTriple_iff b (D := D) (c := 1)

/-- `P ∈ (torusTriple b).triplyPeriodicDomains` iff `P` vanishes at `b` and
`P 1 + P 2 - 2 * P 0 = 0`. -/
theorem mem_triplyPeriodicDomains_torusTriple_iff {P : Fin 3 → ℤ} :
    P ∈ (torusTriple b).triplyPeriodicDomains ↔
      (∀ z, P (b z) = 0) ∧ P 1 + P 2 - 2 * P 0 = 0 := by
  rw [mem_triplyPeriodicDomains_iff]
  simp only [torusTriple_basepoint]
  refine and_congr_right fun _ ↦ ?_
  have hz0 : (0 : Unit ⊕ Unit → ℤ) = Sum.elim (const Unit 0) (const Unit 0) := by
    ext (p | p) <;> rfl
  simpa only [neg_zero, ← hz0] using arcBoundaries_torusTriple_iff b (D := P) (c := 0)

private theorem eq_zero_of_const_and_basepoint {P : Fin 3 → ℤ} (h10 : P 0 - P 2 = 0)
    (h20 : P 1 - P 0 = 0) {z₀ : B} (hz₀ : P (b z₀) = 0) : P = 0 := by
  have hr : b z₀ = 0 ∨ b z₀ = 1 ∨ b z₀ = 2 := by omega
  have hP0 : P 0 = 0 := by rcases hr with hr | hr | hr <;> rw [hr] at hz₀ <;> omega
  ext i; fin_cases i <;> simp <;> omega

/-- Whenever `B` is nonempty, `torusTriple b` has trivial `(α, β)`-periodic domains. -/
@[simp] theorem alphaBetaPeriodicDomains_torusTriple [Nonempty B] :
    (torusTriple b).alphaBetaPeriodicDomains = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
  obtain ⟨hz, -, -, hγ⟩ := mem_alphaBetaPeriodicDomains_iff.mp hP
  obtain ⟨z₀⟩ := ‹Nonempty B›
  exact eq_zero_of_const_and_basepoint b (by simpa using congrFun hγ (.inl ()))
    (by simpa using congrFun hγ (.inr ())) (hz z₀)

/-- Whenever `B` is nonempty, `torusTriple b` has trivial `(β, γ)`-periodic domains. -/
@[simp] theorem betaGammaPeriodicDomains_torusTriple [Nonempty B] :
    (torusTriple b).betaGammaPeriodicDomains = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
  obtain ⟨hz, hα, -, -⟩ := mem_betaGammaPeriodicDomains_iff.mp hP
  obtain ⟨z₀⟩ := ‹Nonempty B›
  exact eq_zero_of_const_and_basepoint b (by simpa using congrFun hα (.inr ()))
    (by simpa using congrFun hα (.inl ())) (hz z₀)

/-- Whenever `B` is nonempty, `torusTriple b` has trivial `(α, γ)`-periodic domains. -/
@[simp] theorem alphaGammaPeriodicDomains_torusTriple [Nonempty B] :
    (torusTriple b).alphaGammaPeriodicDomains = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
  obtain ⟨hz, -, hβ, -⟩ := mem_alphaGammaPeriodicDomains_iff.mp hP
  have h1 : P 0 - P 1 = 0 := by simpa using congrFun hβ (.inl ())
  have h2 : P 2 - P 0 = 0 := by simpa using congrFun hβ (.inr ())
  obtain ⟨z₀⟩ := ‹Nonempty B›
  exact eq_zero_of_const_and_basepoint b (by omega) (by omega) (hz z₀)

/-- Whenever `B` is nonempty, `(torusTriple b)` has trivial `doublyPeriodicDomains`. -/
@[simp] theorem doublyPeriodicDomains_torusTriple [Nonempty B] :
    (torusTriple b).doublyPeriodicDomains = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
  obtain ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, rfl⟩ := mem_doublyPeriodicDomains_iff.mp hP
  simp only [alphaBetaPeriodicDomains_torusTriple, betaGammaPeriodicDomains_torusTriple,
    alphaGammaPeriodicDomains_torusTriple, AddSubgroup.mem_bot] at hP₁ hP₂ hP₃
  simp [hP₁, hP₂, hP₃]

/-- Whenever `B` is nonempty, `(torusTriple b)` is weakly admissible. -/
theorem weaklyAdmissible_torusTriple [Nonempty B] : (torusTriple b).WeaklyAdmissible := by
  rw [weaklyAdmissible_iff, doublyPeriodicDomains_torusTriple]
  intro P hP hnonneg; ext r; exact le_antisymm (by simp [AddSubgroup.mem_bot.mp hP]) (hnonneg r)

/-- Closed formula for Sarkar's `triangleMaslovIndex` on `torusTriple b` with `χ = 1`:
`triangleMaslovIndex 1 x y w D = 2 * D 0 + (1 - (D 1 - D 2) ^ 2) / 4` on triangle domains. -/
theorem triangleMaslovIndex_torusTriple_one {x : (torusTriple b).alphaBeta.Generator}
    {y : (torusTriple b).betaGamma.Generator} {w : (torusTriple b).alphaGamma.Generator}
    {D : Fin 3 → ℤ} (hD : (torusTriple b).IsTriangleDomain x y w D) :
    HeegaardTripleRegionSystem.triangleMaslovIndex (torusTriple b) 1 x y w D =
      2 * (D 0 : ℚ) + (1 - ((D 1 : ℚ) - D 2) ^ 2) / 4 := by
  have hrel : (D 1 : ℚ) + D 2 - 2 * D 0 = 1 := by
    exact_mod_cast (isTriangleDomain_torusTriple_iff b x y w).mp hD
  rw [HeegaardTripleRegionSystem.IsTriangleDomain.triangleMaslovIndex_eq_ab hD,
    HeegaardTripleRegionSystem.tripleEulerMeasure_apply, Fin.sum_univ_three]
  have hBC : HeegaardTripleRegionSystem.generatorPointMeasureBC (torusTriple b) y D =
      (2 * (D 0 : ℚ) + D 1 + D 2) / 4 := by
    rw [HeegaardTripleRegionSystem.generatorPointMeasureBC_apply, Fin.sum_univ_one,
      Subsingleton.elim ((torusTriple b).betaGamma.point y 0) (),
      HeegaardTripleRegionSystem.pointMeasureBC_apply]
    simp only [torusTriple_betaNext, torusTriple_betaLeft, torusTriple_betaRight, Equiv.symm_swap,
      Equiv.swap_apply_right, Sum.elim_inl, Sum.elim_inr, const_apply]; ring
  have hAC : HeegaardTripleRegionSystem.generatorPointMeasureAC (torusTriple b) w D =
      (2 * (D 0 : ℚ) + D 1 + D 2) / 4 := by
    rw [HeegaardTripleRegionSystem.generatorPointMeasureAC_apply, Fin.sum_univ_one,
      Subsingleton.elim ((torusTriple b).alphaGamma.point w 0) (),
      HeegaardTripleRegionSystem.pointMeasureAC_apply]
    simp only [torusTriple_alphaNext, torusTriple_alphaLeft, torusTriple_alphaRight,
      Equiv.symm_swap, Equiv.swap_apply_right, Sum.elim_inl, Sum.elim_inr, const_apply]; ring
  have hI : HeegaardTripleRegionSystem.boundaryPairingAB (torusTriple b) D =
      ((D 1 : ℚ) - D 2) ^ 2 / 4 := by
    rw [HeegaardTripleRegionSystem.boundaryPairingAB_def, Fintype.sum_unique]
    simp only [alphaBoundary_apply, torusTriple_alphaNext, torusTriple_alphaLeft,
      torusTriple_alphaRight, Equiv.symm_swap, Equiv.swap_apply_left, Sum.elim_inl, Sum.elim_inr,
      const_apply, Int.cast_sub]; ring
  rw [hBC, hAC, hI]
  simp only [tripleCornerCount_torusTriple_zero, tripleCornerCount_torusTriple_one,
    tripleCornerCount_torusTriple_two, Pi.one_apply, Int.cast_one, Nat.cast_ofNat]
  linear_combination (3 / 4 : ℚ) * hrel

private theorem mem_hatTriangleDomains_torusTriple_one_of
    {x : (torusTriple b).alphaBeta.Generator} {y : (torusTriple b).betaGamma.Generator}
    {w : (torusTriple b).alphaGamma.Generator} {D : Fin 3 → ℤ}
    (hrel : D 1 + D 2 - 2 * D 0 = 1) (hz : ∀ z, D (b z) = 0) (hnonneg : ∀ i, 0 ≤ D i)
    (hμ : 2 * (D 0 : ℚ) + (1 - ((D 1 : ℚ) - D 2) ^ 2) / 4 = 0) :
    D ∈ hatTriangleDomains (torusTriple b) 1 x y w :=
  have htri : (torusTriple b).IsTriangleDomain x y w D :=
    (isTriangleDomain_torusTriple_iff b x y w).mpr hrel
  ⟨htri, fun z ↦ hz z, hnonneg, (triangleMaslovIndex_torusTriple_one b htri).trans hμ⟩

end GeneralBasepoints

section DoublyPointedWitness

/-- Doubly pointed `torusTriple ![0, 1]` has trivial `triplyPeriodicDomains`. -/
@[simp] theorem triplyPeriodicDomains_torusTriple_zero_one :
    (torusTriple ![0, 1]).triplyPeriodicDomains = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
  obtain ⟨hz, hrel⟩ := (mem_triplyPeriodicDomains_torusTriple_iff ![0, 1]).mp hP
  have h0 : P 0 = 0 := hz 0; have h1 : P 1 = 0 := hz 1
  ext i; fin_cases i <;> simp [h0, h1]; omega

/-- On `torusTriple ![0, 1]`, `hatTriangleDomains 1 x y w = {![0, 0, 1]}`. -/
@[simp] theorem hatTriangleDomains_torusTriple_zero_one
    (x : (torusTriple ![0, 1]).alphaBeta.Generator)
    (y : (torusTriple ![0, 1]).betaGamma.Generator)
    (w : (torusTriple ![0, 1]).alphaGamma.Generator) :
    hatTriangleDomains (torusTriple ![0, 1]) 1 x y w = {![0, 0, 1]} := by
  ext D; rw [mem_hatTriangleDomains_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hD, hz, -, -⟩
    have hrel := (isTriangleDomain_torusTriple_iff ![0, 1] x y w).mp hD
    have h0 : D 0 = 0 := hz 0; have h1 : D 1 = 0 := hz 1
    ext i; fin_cases i <;> simp [h0, h1]; omega
  · rintro rfl
    exact mem_hatTriangleDomains_torusTriple_one_of ![0, 1] (by decide)
      (fun z ↦ by fin_cases z <;> rfl) (fun i ↦ by fin_cases i <;> decide) (by norm_num)

/-- On doubly pointed `torusTriple ![0, 1]`, `hatTriangleCoefficient 1` equals `1`. -/
@[simp] theorem hatTriangleCoefficient_torusTriple_zero_one
    (x : (torusTriple ![0, 1]).alphaBeta.Generator)
    (y : (torusTriple ![0, 1]).betaGamma.Generator)
    (w : (torusTriple ![0, 1]).alphaGamma.Generator) :
    hatTriangleCoefficient (torusTriple ![0, 1]) 1 x y w = 1 := by
  rw [hatTriangleCoefficient_def, hatTriangleDomains_torusTriple_zero_one, Set.ncard_singleton,
    Nat.cast_one]

/-- On doubly pointed `torusTriple ![0, 1]`, `hatTriangleMap 1` is nonzero. -/
theorem hatTriangleMap_torusTriple_zero_one_ne_zero :
    hatTriangleMap (torusTriple ![0, 1]) 1 ≠ 0 := by
  rw [Ne, hatTriangleMap_eq_zero_iff]; push Not
  exact ⟨default, default, default,
    by rw [hatTriangleCoefficient_torusTriple_zero_one]; exact one_ne_zero⟩

/-- Evaluated at `Finsupp.single default 1`, `hatTriangleMap 1` on `torusTriple ![0, 1]` is
bijective. -/
theorem bijective_hatTriangleMap_torusTriple_zero_one :
    Bijective (hatTriangleMap (torusTriple ![0, 1]) 1 (Finsupp.single default 1)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun c ↦ Finsupp.single default (c default), fun c ↦ ?_, fun c ↦ ?_⟩
  · dsimp only
    have hc : c = Finsupp.single default (c default) := Finsupp.unique_single c
    have hval : hatTriangleMap (torusTriple ![0, 1]) 1 (Finsupp.single default 1) c default =
        c default := by
      conv_lhs => rw [hc]
      rw [hatTriangleMap_single_single_apply, hatTriangleCoefficient_torusTriple_zero_one,
        one_mul, mul_one]
    rw [hval, ← hc]
  · dsimp only; conv_rhs => rw [Finsupp.unique_single c]
    refine Finsupp.ext fun w ↦ ?_
    rw [Subsingleton.elim w default, hatTriangleMap_single_single_apply,
      hatTriangleCoefficient_torusTriple_zero_one, one_mul, mul_one, Finsupp.single_eq_same]

end DoublyPointedWitness

section SinglyPointedWitnesses

/-- On singly pointed `torusTriple (0 : Unit → Fin 3)` (basepoint in the hexagon `0`),
`triplyPeriodicDomains` is generated by `![0, 1, -1]` (while `doublyPeriodicDomains = ⊥`). -/
theorem triplyPeriodicDomains_torusTriple_zero :
    (torusTriple (0 : Unit → Fin 3)).triplyPeriodicDomains =
      AddSubgroup.zmultiples ![0, 1, -1] := by
  ext P; rw [mem_triplyPeriodicDomains_torusTriple_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨hz, hrel⟩
    have h0 : P 0 = 0 := hz ()
    refine ⟨P 1, ?_⟩; ext i; fin_cases i <;> simp [h0]; omega
  · rintro ⟨k, rfl⟩; exact ⟨fun z ↦ by cases z; simp, by simp⟩

/-- On singly pointed `torusTriple (0 : Unit → Fin 3)`, the counted triangle domains for `χ = 1` are
the two embedded triangles `![0, 1, 0]` and `![0, 0, 1]`. -/
theorem hatTriangleDomains_torusTriple_zero
    (x : (torusTriple (0 : Unit → Fin 3)).alphaBeta.Generator)
    (y : (torusTriple (0 : Unit → Fin 3)).betaGamma.Generator)
    (w : (torusTriple (0 : Unit → Fin 3)).alphaGamma.Generator) :
    hatTriangleDomains (torusTriple (0 : Unit → Fin 3)) 1 x y w = {![0, 1, 0], ![0, 0, 1]} := by
  ext D; rw [mem_hatTriangleDomains_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hD, hz, hnonneg, -⟩
    have hrel := (isTriangleDomain_torusTriple_iff (0 : Unit → Fin 3) x y w).mp hD
    have h0 : D 0 = 0 := hz (); have h1 : 0 ≤ D 1 := hnonneg 1; have h2 : 0 ≤ D 2 := hnonneg 2
    rcases (by omega : D 1 = 1 ∧ D 2 = 0 ∨ D 1 = 0 ∧ D 2 = 1) with ⟨hD1, hD2⟩ | ⟨hD1, hD2⟩
    · left; ext i; fin_cases i <;> simp [h0, hD1, hD2]
    · right; ext i; fin_cases i <;> simp [h0, hD1, hD2]
  · rintro (rfl | rfl)
    · exact mem_hatTriangleDomains_torusTriple_one_of (0 : Unit → Fin 3) (by decide)
        (fun z ↦ by cases z; rfl) (fun i ↦ by fin_cases i <;> decide) (by norm_num)
    · exact mem_hatTriangleDomains_torusTriple_one_of (0 : Unit → Fin 3) (by decide)
        (fun z ↦ by cases z; rfl) (fun i ↦ by fin_cases i <;> decide) (by norm_num)

/-- On singly pointed `torusTriple (0 : Unit → Fin 3)`, the two embedded triangles cancel
modulo `2`, giving `hatTriangleCoefficient = 0`. -/
@[simp] theorem hatTriangleCoefficient_torusTriple_zero
    (x : (torusTriple (0 : Unit → Fin 3)).alphaBeta.Generator)
    (y : (torusTriple (0 : Unit → Fin 3)).betaGamma.Generator)
    (w : (torusTriple (0 : Unit → Fin 3)).alphaGamma.Generator) :
    hatTriangleCoefficient (torusTriple (0 : Unit → Fin 3)) 1 x y w = 0 := by
  have hne : (![0, 1, 0] : Fin 3 → ℤ) ≠ ![0, 0, 1] := fun h ↦ by
    have := congrFun h 1; norm_num at this
  rw [hatTriangleCoefficient_def, hatTriangleDomains_torusTriple_zero, Set.ncard_pair hne]
  exact ZMod.natCast_self 2

/-- On singly pointed `torusTriple (0 : Unit → Fin 3)`, `hatTriangleMap 1` vanishes. -/
@[simp] theorem hatTriangleMap_torusTriple_zero :
    hatTriangleMap (torusTriple (0 : Unit → Fin 3)) 1 = 0 := by
  rw [hatTriangleMap_eq_zero_iff]; exact hatTriangleCoefficient_torusTriple_zero

/-- On singly pointed `torusTriple (const Unit 1)` (basepoint in triangle `1`),
`triplyPeriodicDomains` is generated by `![1, 0, 2]` (`R_hex + 2 T_2`). -/
theorem triplyPeriodicDomains_torusTriple_one :
    (torusTriple (const Unit 1)).triplyPeriodicDomains = AddSubgroup.zmultiples ![1, 0, 2] := by
  ext P; rw [mem_triplyPeriodicDomains_torusTriple_iff, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun ⟨hz, hrel⟩ ↦ ⟨P 0, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  · have h1 : P 1 = 0 := hz (); ext i; fin_cases i <;> simp [h1]; omega
  · subst hk; refine ⟨fun z ↦ by cases z; simp, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring

/-- On singly pointed `torusTriple (const Unit 1)`, `triplyPeriodicDomains` is strictly larger
than `doublyPeriodicDomains = ⊥`. -/
theorem triplyPeriodicDomains_torusTriple_one_ne_doublyPeriodicDomains :
    (torusTriple (const Unit 1)).triplyPeriodicDomains ≠
      (torusTriple (const Unit 1)).doublyPeriodicDomains := by
  rw [triplyPeriodicDomains_torusTriple_one, doublyPeriodicDomains_torusTriple]
  intro h; have hm : (![1, 0, 2] : Fin 3 → ℤ) ∈ (⊥ : AddSubgroup (Fin 3 → ℤ)) :=
    h ▸ AddSubgroup.mem_zmultiples ![1, 0, 2]
  exact absurd (congrFun (AddSubgroup.mem_bot.mp hm) 0) (by decide)

/-- **Blowup quadratic Maslov formula** on singly pointed `torusTriple (const Unit 1)` (basepoint
in triangle `1`, modelling `\overline{\mathbb{CP}^2} \setminus \bigsqcup_3 B^4`): the `k`-th
`\mathrm{Spin}^c` triangle domain `![k, 0, 2 * k + 1]` has Maslov index `k * (1 - k)`. -/
theorem triangleMaslovIndex_torusTriple_one_family
    (x : (torusTriple (const Unit 1)).alphaBeta.Generator)
    (y : (torusTriple (const Unit 1)).betaGamma.Generator)
    (w : (torusTriple (const Unit 1)).alphaGamma.Generator) (k : ℤ) :
    HeegaardTripleRegionSystem.triangleMaslovIndex (torusTriple (const Unit 1)) 1 x y w
      ![k, 0, 2 * k + 1] = (k : ℚ) * (1 - k) := by
  have htri : (torusTriple (const Unit 1)).IsTriangleDomain x y w ![k, 0, 2 * k + 1] :=
    (isTriangleDomain_torusTriple_iff _ x y w).mpr (by simp)
  refine (triangleMaslovIndex_torusTriple_one _ htri).trans ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring

/-- On singly pointed `torusTriple (const Unit 1)`, the quadratic blowup formula `k * (1 - k) = 0`
cuts `hatTriangleDomains 1` down to `{![0, 0, 1], ![1, 0, 3]}`, corresponding to the two minimal
characteristic covectors `±E` on `\overline{\mathbb{CP}^2}`. -/
theorem hatTriangleDomains_torusTriple_one
    (x : (torusTriple (const Unit 1)).alphaBeta.Generator)
    (y : (torusTriple (const Unit 1)).betaGamma.Generator)
    (w : (torusTriple (const Unit 1)).alphaGamma.Generator) :
    hatTriangleDomains (torusTriple (const Unit 1)) 1 x y w = {![0, 0, 1], ![1, 0, 3]} := by
  ext D; rw [mem_hatTriangleDomains_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hD, hz, -, hμ⟩
    have hrel := (isTriangleDomain_torusTriple_iff (const Unit 1) x y w).mp hD
    have h1 : D 1 = 0 := hz ()
    have hD_eq : D = ![D 0, 0, 2 * D 0 + 1] := by
      ext i; fin_cases i <;> simp [h1]; omega
    rw [hD_eq, triangleMaslovIndex_torusTriple_one_family, mul_eq_zero, sub_eq_zero] at hμ
    rcases hμ with hk0 | hk1
    · left; rw [hD_eq, show D 0 = 0 from by exact_mod_cast hk0]; norm_num
    · right; rw [hD_eq, show D 0 = 1 from by exact_mod_cast hk1.symm]; norm_num
  · rintro (rfl | rfl)
    · exact mem_hatTriangleDomains_torusTriple_one_of (const Unit 1) (by decide)
        (fun z ↦ by cases z; rfl) (fun i ↦ by fin_cases i <;> decide) (by norm_num)
    · exact mem_hatTriangleDomains_torusTriple_one_of (const Unit 1) (by decide)
        (fun z ↦ by cases z; rfl) (fun i ↦ by fin_cases i <;> decide) (by norm_num)

end SinglyPointedWitnesses

end TorusTriple

end PaperLib.HeegaardTripleRegionSystem.HatMap
end
