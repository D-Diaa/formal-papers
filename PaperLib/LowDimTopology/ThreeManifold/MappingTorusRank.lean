/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.Rank
public import TauCeti.Topology.MappingTorus.Basic

import PaperLib.GroupTheory.SemidirectProduct.Rank
import PaperLib.LowDimTopology.ThreeManifold.MappingTorus
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange

/-!
# Fundamental Group Finite Generation and Rank Bounds for Mapping Tori

This module combines the semidirect-product fundamental group isomorphism
`PaperLib.MappingTorus.fundamentalGroupMulEquiv` with the algebraic rank bounds of
`PaperLib.GroupTheory.SemidirectProduct.Rank` to establish finite generation and sharp
generator-rank bounds for `FundamentalGroup (TauCeti.MappingTorus φ) y` and for arbitrary
topological spaces presented via `TauCeti.MappingTorusPresentation`.

## Main declarations

- `PaperLib.MappingTorus.fg_fundamentalGroup`: for a path-connected fiber `F`, `φ : F ≃ₜ F`,
  and `x₀ : F`, `[Group.FG (FundamentalGroup F x₀)]` implies
  `Group.FG (FundamentalGroup (TauCeti.MappingTorus φ) (TauCeti.MappingTorus.incl φ x₀))`.
- `PaperLib.MappingTorus.fg_fundamentalGroup_of_basepoint`: basepoint-free finite generation at
  any `y : TauCeti.MappingTorus φ`.
- `PaperLib.MappingTorus.rank_fundamentalGroup_le`,
  `PaperLib.MappingTorus.one_le_rank_fundamentalGroup`: two-sided rank bounds
  `1 ≤ Group.rank (π₁(T_φ, incl φ x₀)) ≤ Group.rank (π₁(F, x₀)) + 1`.
- `PaperLib.MappingTorus.rank_fundamentalGroup_le_of_basepoint`,
  `PaperLib.MappingTorus.one_le_rank_fundamentalGroup_of_basepoint`:
  basepoint-independent versions at any `y : TauCeti.MappingTorus φ`.
- `PaperLib.MappingTorusPresentation.fg_fundamentalGroup`,
  `PaperLib.MappingTorusPresentation.rank_fundamentalGroup_le`,
  `PaperLib.MappingTorusPresentation.one_le_rank_fundamentalGroup`: transport of the
  rank bounds along a `TauCeti.MappingTorusPresentation M`.
- `PaperLib.FibersOverCircle.fg_and_rank_fundamentalGroup_bounds`: existential statement for any
  space `M` admitting a `TauCeti.MappingTorusPresentation M` with path-connected fiber and
  finitely generated fiber fundamental group of rank at most `r`.
- `PaperLib.MappingTorus.rank_fundamentalGroup_punit`: concrete sharpness witness that
  `FundamentalGroup (TauCeti.MappingTorus (Homeomorph.refl PUnit))` at
  `TauCeti.MappingTorus.incl _ PUnit.unit` has `Group.rank = 1`.

## References

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (ISBN 0-521-79540-0).
- John Hempel, *3-Manifolds*, AMS Chelsea Publishing, Providence, RI, 2004
  (DOI `10.1090/chel/349`).
- Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Springer-Verlag, Berlin,
  2001 (DOI `10.1007/978-3-642-61896-3`).
- Derek J. S. Robinson, *A Course in the Theory of Groups*, Graduate Texts in Mathematics,
  Springer-Verlag, New York, 1996 (DOI `10.1007/978-1-4419-8594-1`).
-/

public section

namespace PaperLib

open scoped PaperLib.MappingTorus

section MappingTorusRank

namespace MappingTorus

variable {F : Type*} [TopologicalSpace F]

/-- If `F` is path-connected and `π₁(F, x₀)` is finitely generated, then the fundamental group of
`TauCeti.MappingTorus φ` at `TauCeti.MappingTorus.incl φ x₀` is finitely generated. -/
theorem fg_fundamentalGroup [PathConnectedSpace F] (φ : F ≃ₜ F) (x₀ : F)
    [Group.FG (FundamentalGroup F x₀)] :
    Group.FG (FundamentalGroup (TauCeti.MappingTorus φ)
      (TauCeti.MappingTorus.incl φ x₀)) := by
  have η : Path (φ x₀) x₀ := PathConnectedSpace.somePath (φ x₀) x₀
  exact (isMulFG_congr (fundamentalGroupMulEquiv φ η)).mp inferInstance

private noncomputable def basepointMulEquiv [PathConnectedSpace F] (φ : F ≃ₜ F) (x₀ : F)
    (y : TauCeti.MappingTorus φ) :
    FundamentalGroup (TauCeti.MappingTorus φ) (TauCeti.MappingTorus.incl φ x₀) ≃*
      FundamentalGroup (TauCeti.MappingTorus φ) y :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (TauCeti.MappingTorus.incl φ x₀) y)

/-- Basepoint-independent finite generation of `π₁(TauCeti.MappingTorus φ, y)` for any
`y : TauCeti.MappingTorus φ` when `F` is path-connected and `π₁(F, x₀)` is finitely
generated. -/
theorem fg_fundamentalGroup_of_basepoint [PathConnectedSpace F] (φ : F ≃ₜ F) (x₀ : F)
    (y : TauCeti.MappingTorus φ) [Group.FG (FundamentalGroup F x₀)] :
    Group.FG (FundamentalGroup (TauCeti.MappingTorus φ) y) := by
  have _ := fg_fundamentalGroup φ x₀
  exact (isMulFG_congr (basepointMulEquiv φ x₀ y)).mp inferInstance

/-- Rank upper bound for the fundamental group of a mapping torus:
`Group.rank (π₁(T_φ, incl φ x₀)) ≤ Group.rank (π₁(F, x₀)) + 1`. -/
theorem rank_fundamentalGroup_le [PathConnectedSpace F] (φ : F ≃ₜ F) (x₀ : F)
    [Group.FG (FundamentalGroup F x₀)]
    [Group.FG (FundamentalGroup (TauCeti.MappingTorus φ)
      (TauCeti.MappingTorus.incl φ x₀))] :
    Group.rank (FundamentalGroup (TauCeti.MappingTorus φ)
      (TauCeti.MappingTorus.incl φ x₀)) ≤
      Group.rank (FundamentalGroup F x₀) + 1 := by
  have η : Path (φ x₀) x₀ := PathConnectedSpace.somePath (φ x₀) x₀
  rw [← Group.rank_congr (fundamentalGroupMulEquiv φ η)]
  exact FreeByCyclic.rank_le (monodromyAut φ η)

/-- Lower bound `1 ≤ Group.rank (π₁(T_φ, incl φ x₀))` reflecting the infinite cyclic quotient onto
`π₁(S¹)`. -/
theorem one_le_rank_fundamentalGroup [PathConnectedSpace F] (φ : F ≃ₜ F) (x₀ : F)
    [Group.FG (FundamentalGroup F x₀)]
    [Group.FG (FundamentalGroup (TauCeti.MappingTorus φ)
      (TauCeti.MappingTorus.incl φ x₀))] :
    1 ≤ Group.rank (FundamentalGroup (TauCeti.MappingTorus φ)
      (TauCeti.MappingTorus.incl φ x₀)) := by
  have η : Path (φ x₀) x₀ := PathConnectedSpace.somePath (φ x₀) x₀
  rw [← Group.rank_congr (fundamentalGroupMulEquiv φ η)]
  exact FreeByCyclic.one_le_rank (monodromyAut φ η)

/-- Basepoint-independent rank upper bound for `π₁(TauCeti.MappingTorus φ, y)` at an arbitrary
basepoint `y : TauCeti.MappingTorus φ`. -/
theorem rank_fundamentalGroup_le_of_basepoint [PathConnectedSpace F] (φ : F ≃ₜ F) (x₀ : F)
    (y : TauCeti.MappingTorus φ) [Group.FG (FundamentalGroup F x₀)]
    [Group.FG (FundamentalGroup (TauCeti.MappingTorus φ) y)] :
    Group.rank (FundamentalGroup (TauCeti.MappingTorus φ) y) ≤
      Group.rank (FundamentalGroup F x₀) + 1 := by
  have _ := fg_fundamentalGroup φ x₀
  rw [← Group.rank_congr (basepointMulEquiv φ x₀ y)]
  exact rank_fundamentalGroup_le φ x₀

/-- Basepoint-independent rank lower bound
`1 ≤ Group.rank (π₁(TauCeti.MappingTorus φ, y))`. -/
theorem one_le_rank_fundamentalGroup_of_basepoint [PathConnectedSpace F] (φ : F ≃ₜ F) (x₀ : F)
    (y : TauCeti.MappingTorus φ) [Group.FG (FundamentalGroup F x₀)]
    [Group.FG (FundamentalGroup (TauCeti.MappingTorus φ) y)] :
    1 ≤ Group.rank (FundamentalGroup (TauCeti.MappingTorus φ) y) := by
  have _ := fg_fundamentalGroup φ x₀
  rw [← Group.rank_congr (basepointMulEquiv φ x₀ y)]
  exact one_le_rank_fundamentalGroup φ x₀

end MappingTorus

end MappingTorusRank

section PresentationAndFibering

universe u

namespace MappingTorusPresentation

variable {M : Type u} [TopologicalSpace M]

/-- Finite generation of `π₁(M, y)` for any space `M` carrying a
`TauCeti.MappingTorusPresentation` with path-connected fiber and finitely generated fiber
fundamental group. -/
theorem fg_fundamentalGroup (p : TauCeti.MappingTorusPresentation M)
    (hpath : @PathConnectedSpace p.Fiber p.fiberTopology) (x₀ : p.Fiber)
    (hfg : @Group.FG (@FundamentalGroup p.Fiber p.fiberTopology x₀) inferInstance) (y : M) :
    Group.FG (FundamentalGroup M y) := by
  let _ : TopologicalSpace p.Fiber := p.fiberTopology
  let _ : PathConnectedSpace p.Fiber := hpath
  let _ : Group.FG (FundamentalGroup p.Fiber x₀) := hfg
  have _ : Group.FG (FundamentalGroup (TauCeti.MappingTorus p.monodromy) (p.equivalence y)) :=
    MappingTorus.fg_fundamentalGroup_of_basepoint p.monodromy x₀ (p.equivalence y)
  exact (isMulFG_congr (FundamentalGroup.homeomorphMulEquiv p.equivalence y)).mpr inferInstance

private theorem rank_fundamentalGroup_le_of_eq (p : TauCeti.MappingTorusPresentation M)
    (hpath : @PathConnectedSpace p.Fiber p.fiberTopology) (x₀ : p.Fiber)
    (hfg : @Group.FG (@FundamentalGroup p.Fiber p.fiberTopology x₀) inferInstance) (y : M)
    [Group.FG (FundamentalGroup M y)] :
    Group.rank (FundamentalGroup M y) ≤
        @Group.rank (@FundamentalGroup p.Fiber p.fiberTopology x₀) inferInstance hfg + 1 ∧
      1 ≤ Group.rank (FundamentalGroup M y) := by
  let _ : TopologicalSpace p.Fiber := p.fiberTopology
  let _ : PathConnectedSpace p.Fiber := hpath
  let _ : Group.FG (FundamentalGroup p.Fiber x₀) := hfg
  have _ : Group.FG (FundamentalGroup (TauCeti.MappingTorus p.monodromy) (p.equivalence y)) :=
    MappingTorus.fg_fundamentalGroup_of_basepoint p.monodromy x₀ (p.equivalence y)
  rw [Group.rank_congr (FundamentalGroup.homeomorphMulEquiv p.equivalence y)]
  exact ⟨MappingTorus.rank_fundamentalGroup_le_of_basepoint p.monodromy x₀ (p.equivalence y),
    MappingTorus.one_le_rank_fundamentalGroup_of_basepoint p.monodromy x₀ (p.equivalence y)⟩

/-- Rank upper bound for `π₁(M, y)` transported along a `TauCeti.MappingTorusPresentation M`. -/
theorem rank_fundamentalGroup_le (p : TauCeti.MappingTorusPresentation M)
    (hpath : @PathConnectedSpace p.Fiber p.fiberTopology) (x₀ : p.Fiber)
    (hfg : @Group.FG (@FundamentalGroup p.Fiber p.fiberTopology x₀) inferInstance) (y : M)
    [Group.FG (FundamentalGroup M y)] :
    Group.rank (FundamentalGroup M y) ≤
      @Group.rank (@FundamentalGroup p.Fiber p.fiberTopology x₀) inferInstance hfg + 1 :=
  (rank_fundamentalGroup_le_of_eq p hpath x₀ hfg y).1

/-- Rank lower bound `1 ≤ Group.rank (π₁(M, y))` for any space `M` carrying a
`TauCeti.MappingTorusPresentation` with path-connected fiber and finitely generated fiber
fundamental group. -/
theorem one_le_rank_fundamentalGroup (p : TauCeti.MappingTorusPresentation M)
    (hpath : @PathConnectedSpace p.Fiber p.fiberTopology) (x₀ : p.Fiber)
    (hfg : @Group.FG (@FundamentalGroup p.Fiber p.fiberTopology x₀) inferInstance) (y : M)
    [Group.FG (FundamentalGroup M y)] :
    1 ≤ Group.rank (FundamentalGroup M y) :=
  (rank_fundamentalGroup_le_of_eq p hpath x₀ hfg y).2

end MappingTorusPresentation

namespace FibersOverCircle

/-- If `M` admits a mapping-torus presentation whose fiber is path-connected with finitely
generated fundamental group of rank at most `r`, then `π₁(M, y)` is finitely generated with
`1 ≤ Group.rank (π₁(M, y)) ≤ r + 1`. -/
theorem fg_and_rank_fundamentalGroup_bounds {M : Type u} [TopologicalSpace M] {r : ℕ}
    (hbound : ∃ (p : TauCeti.MappingTorusPresentation M)
      (_ : @PathConnectedSpace p.Fiber p.fiberTopology) (x₀ : p.Fiber)
      (hfg : @Group.FG (@FundamentalGroup p.Fiber p.fiberTopology x₀) inferInstance),
      @Group.rank (@FundamentalGroup p.Fiber p.fiberTopology x₀) inferInstance hfg ≤ r)
    (y : M) :
    ∃ hM : Group.FG (FundamentalGroup M y),
      1 ≤ @Group.rank (FundamentalGroup M y) _ hM ∧
        @Group.rank (FundamentalGroup M y) _ hM ≤ r + 1 := by
  obtain ⟨p, hpath, x₀, hfg, hr⟩ := hbound
  have hM : Group.FG (FundamentalGroup M y) :=
    MappingTorusPresentation.fg_fundamentalGroup p hpath x₀ hfg y
  refine ⟨hM, MappingTorusPresentation.one_le_rank_fundamentalGroup p hpath x₀ hfg y, ?_⟩
  exact (MappingTorusPresentation.rank_fundamentalGroup_le p hpath x₀ hfg y).trans
    (Nat.add_le_add_right hr 1)

end FibersOverCircle

end PresentationAndFibering

section Witness

namespace MappingTorus

private theorem subsingleton_fundamentalGroup_punit :
    Subsingleton (FundamentalGroup PUnit PUnit.unit) := by
  refine ⟨fun a b ↦ ?_⟩
  apply CategoryTheory.End.ext
  obtain ⟨p, hp⟩ := Quotient.exists_rep a.asHom
  obtain ⟨q, hq⟩ := Quotient.exists_rep b.asHom
  rw [← hp, ← hq]
  have hpq : p = q := Path.ext (funext fun _ ↦ Subsingleton.elim _ _)
  rw [hpq]

/-- Sharpness witness for `PaperLib.MappingTorus.rank_fundamentalGroup_le` and
`PaperLib.MappingTorus.one_le_rank_fundamentalGroup`: the mapping torus of the identity on
`PUnit` (homeomorphic to `S¹`) has fundamental group of rank `1`. -/
theorem rank_fundamentalGroup_punit :
    ∃ hfg : Group.FG (FundamentalGroup (TauCeti.MappingTorus (Homeomorph.refl PUnit))
        (TauCeti.MappingTorus.incl (Homeomorph.refl PUnit) PUnit.unit)),
      @Group.rank (FundamentalGroup (TauCeti.MappingTorus (Homeomorph.refl PUnit))
        (TauCeti.MappingTorus.incl (Homeomorph.refl PUnit) PUnit.unit)) _ hfg = 1 := by
  have : Subsingleton (FundamentalGroup PUnit PUnit.unit) := subsingleton_fundamentalGroup_punit
  have hfgF : Group.FG (FundamentalGroup PUnit PUnit.unit) := inferInstance
  have hfgM : Group.FG (FundamentalGroup (TauCeti.MappingTorus (Homeomorph.refl PUnit))
      (TauCeti.MappingTorus.incl (Homeomorph.refl PUnit) PUnit.unit)) :=
    fg_fundamentalGroup (Homeomorph.refl PUnit) PUnit.unit
  refine ⟨hfgM, ?_⟩
  have hle := rank_fundamentalGroup_le (Homeomorph.refl PUnit) PUnit.unit
  have hge := one_le_rank_fundamentalGroup (Homeomorph.refl PUnit) PUnit.unit
  have h0 : Group.rank (FundamentalGroup PUnit PUnit.unit) = 0 := Group.rank_eq_zero _
  omega

example :
    ∃ hM : Group.FG (FundamentalGroup (TauCeti.MappingTorus (Homeomorph.refl PUnit))
        (TauCeti.MappingTorus.incl (Homeomorph.refl PUnit) PUnit.unit)),
      1 ≤ @Group.rank (FundamentalGroup (TauCeti.MappingTorus (Homeomorph.refl PUnit))
          (TauCeti.MappingTorus.incl (Homeomorph.refl PUnit) PUnit.unit)) _ hM ∧
        @Group.rank (FundamentalGroup (TauCeti.MappingTorus (Homeomorph.refl PUnit))
          (TauCeti.MappingTorus.incl (Homeomorph.refl PUnit) PUnit.unit)) _ hM ≤ 0 + 1 := by
  have : Subsingleton (FundamentalGroup PUnit PUnit.unit) := subsingleton_fundamentalGroup_punit
  have hfgF : Group.FG (FundamentalGroup PUnit PUnit.unit) := inferInstance
  let p : TauCeti.MappingTorusPresentation (TauCeti.MappingTorus (Homeomorph.refl PUnit)) :=
    { Fiber := PUnit
      nonemptyFiber := ⟨PUnit.unit⟩
      fiberTopology := inferInstance
      monodromy := Homeomorph.refl PUnit
      equivalence := Homeomorph.refl _ }
  refine FibersOverCircle.fg_and_rank_fundamentalGroup_bounds
    ⟨p, inferInstance, PUnit.unit, hfgF, (Group.rank_eq_zero _).le⟩ _

end MappingTorus

end Witness

end PaperLib
