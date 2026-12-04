/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SymmetricConeVanish

import Mathlib.Tactic.Linarith

/-!
# Unconditional Garland Congruence Degree-Two Homology Torsion

Building on `SymmetricConeVanish`, `BochnerProductCohomology`, and `BarCocycleDuality` (under
standard Lean axioms `[propext, Classical.choice, Quot.sound]`), this module proves the
unconditional Garland–Borel–Voronoï degree-two integral bar homology torsion theorem
`garland_congruence_vanish` for the level-`3` elementary congruence subgroup of `SL_N(𝓞 F₀)` at
every rank `12 ≤ N` and every number field `F₀`.
-/

public noncomputable section

open NumberField
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerProductCohomology
open PaperLib.Algebra.KTheory.GarlandSiegel.SymmetricConeVanish

namespace PaperLib.Algebra.KTheory.GarlandSiegel.GarlandCongruenceVanish

/-- **Unconditional Garland–Borel–Voronoï Degree-Two Congruence Homology Torsion (`12 ≤ N`)**:
for every number field `F₀` and every `12 ≤ N`, every element of the degree-two integral bar
homology group of the level-`3` elementary congruence subgroup
`(pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))` belongs to its torsion subgroup
`addTorsionSubgroup` (`\label{thm:gs-gcv-main}`). -/
theorem garland_congruence_vanish
    (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 12 ≤ N)
    (c : BarHomGroup ↥((pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀)))) :
    c ∈ addTorsionSubgroup
      (BarHomGroup ↥((pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀)))) := by
  refine torsion_of_coboundary
    ↥((pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))) (fun α hα ↦ ?_) c
  have hnorm := normCocycle_cohom hα
  have _ : Fact (NormCocycle (congElem F₀ N) (normCocycle α)) := ⟨hnorm.1⟩
  obtain ⟨β, hβ⟩ := shapiro_rep_vanish F₀ hN
    (factor_vanish_real hN) (factor_vanish_complex hN) (normCocycle α)
  refine ⟨fun g ↦ β g + α (1, 1), ?_⟩
  funext ⟨g, h⟩
  have hgh := congrFun hβ (g, h)
  change α (g, h) - α (1, 1) = β h - β (g * h) + β g at hgh
  rw [cobdryPair_apply]
  linarith

/-- Concrete ground witness instantiating `garland_congruence_vanish` over `ℚ` at rank `N = 12`
(`\label{prop:gs-gcv-ground}`). -/
theorem ground_garland_congruence :
    ∀ c : BarHomGroup ↥((pureCongThree ℚ 12).subgroupOf (elemSubgroup 12 (𝓞 ℚ))),
      c ∈ addTorsionSubgroup
        (BarHomGroup ↥((pureCongThree ℚ 12).subgroupOf (elemSubgroup 12 (𝓞 ℚ)))) :=
  garland_congruence_vanish ℚ le_rfl

end PaperLib.Algebra.KTheory.GarlandSiegel.GarlandCongruenceVanish
