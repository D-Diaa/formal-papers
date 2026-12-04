/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import Mathlib.GroupTheory.Solvable
public import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup

/-!
# Core Definitions for Prosolvable, Pro-$\pi$, and Profinite Hall Subgroups

This module defines the three foundational predicates for the Sylow–Hall theory of profinite
groups under standard Lean axioms, kept free of heavy inverse-limit dependencies:

- `ProfiniteGrp.IsProSolvable`: every open-normal quotient $G / U$ is solvable.
- `ProfiniteGrp.IsProPi`: every open-normal quotient $G / U$ is a $\pi$-group.
- `ProfiniteGrp.IsProfiniteHallPiSubgroup`: closed, pro-$\pi$, and projecting to a Hall
  $\pi$-subgroup in every open-normal quotient $G / U$.

## References

* E. D. Bolker, *Inverse limits of solvable groups*, Proc. Amer. Math. Soc. 14 (1963), 147–152.
* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Springer (2010), Section 2.3.
-/

public section

namespace ProfiniteGrp

/-! ### 1. Prosolvable topological groups -/

/-- A topological group `G` is **prosolvable** if every quotient of `G` by an open normal
subgroup is solvable. -/
def IsProSolvable (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : OpenNormalSubgroup G, Group.IsSolvable (G ⧸ U.toSubgroup)

/-- Propositional unfolding of `ProfiniteGrp.IsProSolvable`. -/
theorem isProSolvable_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsProSolvable G = ∀ U : OpenNormalSubgroup G, Group.IsSolvable (G ⧸ U.toSubgroup) := by
  rfl

/-- `G` is prosolvable if and only if `G ⧸ U` is solvable for every open normal subgroup `U`. -/
@[simp, grind =]
theorem isProSolvable_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsProSolvable G ↔ ∀ U : OpenNormalSubgroup G, Group.IsSolvable (G ⧸ U.toSubgroup) := by
  rfl

/-! ### 2. Pro-$\pi$ topological groups -/

/-- A topological group `G` is **pro-$\pi$** if every quotient of `G` by an open normal subgroup
is a $\pi$-group. -/
def IsProPi (π : Set ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : OpenNormalSubgroup G, IsPiGroup π (G ⧸ U.toSubgroup)

/-- Propositional unfolding of `ProfiniteGrp.IsProPi`. -/
theorem isProPi_def (π : Set ℕ) (G : Type*) [Group G] [TopologicalSpace G] :
    IsProPi π G = ∀ U : OpenNormalSubgroup G, IsPiGroup π (G ⧸ U.toSubgroup) := by
  rfl

/-- `G` is pro-$\pi$ if and only if `G ⧸ U` is a $\pi$-group for every open normal subgroup `U`. -/
@[simp, grind =]
theorem isProPi_iff (π : Set ℕ) (G : Type*) [Group G] [TopologicalSpace G] :
    IsProPi π G ↔ ∀ U : OpenNormalSubgroup G, IsPiGroup π (G ⧸ U.toSubgroup) := by
  rfl

/-! ### 3. Profinite Hall $\pi$-subgroups -/

/-- A subgroup `H` of a topological group `G` is a **profinite Hall $\pi$-subgroup** if `H` is
closed, pro-$\pi$ in the subspace topology, and its image in every quotient by an open normal
subgroup is a Hall $\pi$-subgroup. -/
def IsProfiniteHallPiSubgroup (π : Set ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) : Prop :=
  IsClosed (H : Set G) ∧ IsProPi π H ∧
    ∀ U : OpenNormalSubgroup G, (H.map (QuotientGroup.mk' U.toSubgroup)).IsHallPiSubgroup π

/-- Propositional unfolding of `ProfiniteGrp.IsProfiniteHallPiSubgroup`. -/
theorem isProfiniteHallPiSubgroup_def (π : Set ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) :
    IsProfiniteHallPiSubgroup π H =
      (IsClosed (H : Set G) ∧ IsProPi π H ∧
        ∀ U : OpenNormalSubgroup G,
          (H.map (QuotientGroup.mk' U.toSubgroup)).IsHallPiSubgroup π) := by
  rfl

/-- Characterization of `ProfiniteGrp.IsProfiniteHallPiSubgroup`. -/
@[simp, grind =]
theorem isProfiniteHallPiSubgroup_iff {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} :
    IsProfiniteHallPiSubgroup π H ↔
      IsClosed (H : Set G) ∧ IsProPi π H ∧
        ∀ U : OpenNormalSubgroup G,
          (H.map (QuotientGroup.mk' U.toSubgroup)).IsHallPiSubgroup π := by
  rfl

namespace IsProfiniteHallPiSubgroup

/-- A profinite Hall $\pi$-subgroup is closed. -/
theorem isClosed {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G}
    (hH : IsProfiniteHallPiSubgroup π H) : IsClosed (H : Set G) :=
  hH.1

/-- A profinite Hall $\pi$-subgroup is pro-$\pi$ in the subspace topology. -/
theorem isProPi {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G}
    (hH : IsProfiniteHallPiSubgroup π H) : IsProPi π H :=
  hH.2.1

/-- The image of a profinite Hall $\pi$-subgroup in every open-normal quotient is a Hall
$\pi$-subgroup. -/
theorem to_isHallPiSubgroup {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} (hH : IsProfiniteHallPiSubgroup π H) (U : OpenNormalSubgroup G) :
    (H.map (QuotientGroup.mk' U.toSubgroup)).IsHallPiSubgroup π :=
  hH.2.2 U

end IsProfiniteHallPiSubgroup

end ProfiniteGrp
