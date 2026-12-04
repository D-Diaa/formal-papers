/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Profinite.Prosolvable
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Basic

import PaperLib.GroupTheory.Profinite.ProsolvableHall
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Conjugacy
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The Profinite Frattini Argument

This module proves the Frattini argument for closed normal subgroups of profinite groups,
both for Sylow pro-$p$ subgroups and for profinite Hall $\pi$-subgroups of prosolvable closed
normal subgroups, reusing `Subgroup.isClosed_normalizer` (`TauCeti.Topology.Algebra.Group.Subgroup`)
for normalizer closedness in topological groups. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ProfiniteGrp.sup_normalizer_eq_top_of_isProPSylow`,
  `PaperLib.ProfiniteGrp.exists_mul_mem_normalizer_of_isProPSylow`,
  `PaperLib.ProfiniteGrp.sup_normalizer_eq_top_of_isProPSylow'`: profinite Sylow Frattini
  arguments (both for Sylow pro-$p$ subgroups of $N$ and for ambient Sylow pro-$p$ subgroups of $G$
  contained in $N$).
* `PaperLib.ProfiniteGrp.sup_normalizer_eq_top_of_isProfiniteHallPiSubgroup`: profinite Hall
  Frattini argument for prosolvable closed normal subgroups.

## References

* J. S. Wilson, *Profinite Groups* (1998), London Mathematical Society Monographs, New Series 19,
  Chapter 2, ISBN 0-19-850082-3.
* L. Ribes and P. Zalesskii, *Profinite Groups* (2010), Ergebnisse der Mathematik und ihrer
  Grenzgebiete. 3. Folge 40, Section 2.3, doi:10.1007/978-3-642-01642-4, ISBN 978-3-642-01641-7.

## Tags

profinite group, Frattini argument, Sylow pro-p subgroup, Hall pi-subgroup, prosolvable group
-/

public section

open ProfiniteGrp (IsProSolvable IsProfiniteHallPiSubgroup)

namespace PaperLib.ProfiniteGrp

universe u

private theorem sup_normalizer_eq_top_of_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} [N.Normal] {P : Subgroup N}
    (hconj : ∀ g : G, ∃ n : N,
      (P.map (TauCeti.ContinuousAut.conjNormal (N := N) g : N →* N)).map
        (MulAut.conj n).toMonoidHom = P) :
    N ⊔ Subgroup.normalizer ((P.map N.subtype : Subgroup G) : Set G) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨n, hn⟩ := hconj g
  have hnorm : (n : G) * g ∈ Subgroup.normalizer ((P.map N.subtype : Subgroup G) : Set G) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_map]
    have hcomp : ((MulAut.conj ((n : G) * g) : MulAut G) : G →* G).comp N.subtype =
        N.subtype.comp ((MulAut.conj n).toMonoidHom.comp
          (TauCeti.ContinuousAut.conjNormal (N := N) g : N →* N)) := by
      ext y
      simp [TauCeti.ContinuousAut.conjNormal_apply, mul_assoc]
    rw [hcomp, ← Subgroup.map_map, ← Subgroup.map_map, hn]
  rw [show g = (n : G)⁻¹ * ((n : G) * g) by group]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (N.inv_mem n.2)) (Subgroup.mem_sup_right hnorm)

/-- **Profinite Frattini argument**: if `N` is a closed normal subgroup of a profinite group `G`
and `P` is a Sylow pro-`p` subgroup of `N`, then `N` and the normalizer `N_G(P)` generate `G`. -/
theorem sup_normalizer_eq_top_of_isProPSylow {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {p : ℕ} [Fact p.Prime] {N : Subgroup G} [N.Normal] (hNclosed : IsClosed (N : Set G))
    {P : Subgroup N} (hP : TauCeti.IsProPSylow p P) :
    N ⊔ Subgroup.normalizer ((P.map N.subtype : Subgroup G) : Set G) = ⊤ := by
  have _ : IsClosed (N : Set G) := hNclosed
  exact sup_normalizer_eq_top_of_conj fun g ↦
    (hP.map_continuousMulEquiv (TauCeti.ContinuousAut.conjNormal g)).exists_map_conj_eq hP

/-- Elementwise factorization form of the profinite Frattini argument. -/
theorem exists_mul_mem_normalizer_of_isProPSylow {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {p : ℕ} [Fact p.Prime] {N : Subgroup G} [N.Normal] (hNclosed : IsClosed (N : Set G))
    {P : Subgroup N} (hP : TauCeti.IsProPSylow p P) (g : G) :
    ∃ n ∈ N, ∃ m ∈ Subgroup.normalizer ((P.map N.subtype : Subgroup G) : Set G), n * m = g := by
  have hmem : g ∈ ((N ⊔ Subgroup.normalizer ((P.map N.subtype : Subgroup G) : Set G) :
      Subgroup G) : Set G) := by
    rw [sup_normalizer_eq_top_of_isProPSylow hNclosed hP]
    exact Subgroup.mem_top g
  rw [Subgroup.normal_mul] at hmem
  exact hmem

/-- **Profinite Frattini argument (ambient subgroup form)**: if `N` is closed normal in `G` and
`P ≤ N` is a Sylow pro-`p` subgroup of `G`, then `N ⊔ N_G(P) = ⊤`. -/
theorem sup_normalizer_eq_top_of_isProPSylow' {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {p : ℕ} [Fact p.Prime] {N P : Subgroup G} [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hP : TauCeti.IsProPSylow p P) (hPN : P ≤ N) :
    N ⊔ Subgroup.normalizer (P : Set G) = ⊤ := by
  have _ : IsClosed (N : Set G) := hNclosed
  let PN := P.subgroupOf N
  have hPN_pro : TauCeti.IsProP p PN := (Subgroup.isProP_subgroupOf_iff hPN).mpr hP.isProP
  have hPN_sylow : TauCeti.IsProPSylow p PN :=
    TauCeti.isProPSylow_of_maximal hPN_pro fun R hR hle ↦ by
      have hR_sub : (R.map N.subtype).subgroupOf N = R :=
        Subgroup.comap_map_eq_self_of_injective N.subtype_injective R
      have hR_pro : TauCeti.IsProP p (R.map N.subtype) :=
        (Subgroup.isProP_subgroupOf_iff (Subgroup.map_subtype_le R)).mp (hR_sub.symm ▸ hR)
      have heq : P = R.map N.subtype := hP.eq_of_le hR_pro <| by
        rw [← Subgroup.map_subgroupOf_eq_of_le hPN]
        exact Subgroup.map_mono hle
      exact Subgroup.map_subtype_le_map_subtype.mp <|
        heq ▸ (Subgroup.map_subgroupOf_eq_of_le hPN).ge
  rw [← Subgroup.map_subgroupOf_eq_of_le hPN]
  exact sup_normalizer_eq_top_of_isProPSylow hNclosed hPN_sylow

/-- **Profinite Hall Frattini argument**: if `N` is a closed normal prosolvable subgroup of a
profinite group `G` and `H` is a profinite Hall `π`-subgroup of `N`, then
`N ⊔ N_G(H) = ⊤`. -/
theorem sup_normalizer_eq_top_of_isProfiniteHallPiSubgroup {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {π : Set ℕ} {N : Subgroup G} [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hNsolv : IsProSolvable N) {H : Subgroup N} (hH : IsProfiniteHallPiSubgroup π H) :
    N ⊔ Subgroup.normalizer ((H.map N.subtype : Subgroup G) : Set G) = ⊤ := by
  have _ : IsClosed (N : Set G) := hNclosed
  exact sup_normalizer_eq_top_of_conj fun g ↦
    hNsolv.exists_conj_eq_of_isProfiniteHallPiSubgroup
      (hH.map_continuousMulEquiv (TauCeti.ContinuousAut.conjNormal g)) hH

end PaperLib.ProfiniteGrp
