/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Order.ScottTopology

/-!
# Finite Preorder Scott Topology and Alexandrov Upper Sets

This module develops the relationship between the Scott topology `Topology.scott X Set.univ` and
the Alexandrov upper-set topology `Topology.upperSet X` on finite preorders `X`: every finite
directed subset admits a greatest element inside itself, so every upper set is automatically
Scott-open, the principal upper sets `Set.Ici x` form a topological basis, and Scott-continuous
maps coincide with monotone maps.

## Main results

* `Topology.scott_eq_upperSet_of_finite`: on any finite preorder `X`,
  `Topology.scott X Set.univ = Topology.upperSet X`.
* `Topology.isTopologicalBasis_Ici_scott_of_finite`: the principal upper sets `Set.Ici x` form a
  topological basis of `Topology.scott X Set.univ`.
* `Topology.continuous_scott_iff_monotone_of_finite`: continuity between finite preorders with
  their Scott topologies is equivalent to monotonicity.

## References

* G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980,
  `doi:10.1007/978-3-642-67678-9`, `ISBN 3-540-10111-X`, `MR614752`.
* S. Abramsky, *Domain theory in logical form*, Ann. Pure Appl. Logic **51** (1991), 1–77,
  `doi:10.1016/0168-0072(91)90065-t`.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`,
  `MR1902334`.

## Tags

Scott topology, upper set, Alexandrov topology, finite preorder, monotone map
-/

public section

namespace Topology

/-- Every nonempty finite directed set in a preorder has a greatest element inside itself. -/
private lemma exists_mem_ge_of_finite_directedOn {X : Type*} [Preorder X] {d : Set X}
    (hfin : d.Finite) (hd_ne : d.Nonempty) (hd_dir : DirectedOn (· ≤ ·) d) :
    ∃ m ∈ d, ∀ x ∈ d, x ≤ m := by
  obtain ⟨m, hm⟩ := hfin.exists_maximal hd_ne
  refine ⟨m, hm.prop, fun x hx ↦ ?_⟩
  obtain ⟨y, hyd, hxy, hmy⟩ := hd_dir x hx m hm.prop
  exact hxy.trans (hm.le_of_ge hyd hmy)

/-- On any finite preorder $X$, the Scott topology `Topology.scott X Set.univ` coincides with the
Alexandrov upper-set topology `Topology.upperSet X`. -/
theorem scott_eq_upperSet_of_finite (X : Type*) [Preorder X] [Finite X] :
    Topology.scott X Set.univ = Topology.upperSet X := by
  ext s
  refine ⟨And.left, fun hs ↦ ⟨hs, fun d _ hd_ne hd_dir a ha_lub ha_s ↦ ?_⟩⟩
  obtain ⟨m, hmd, hm_top⟩ := exists_mem_ge_of_finite_directedOn (Set.toFinite d) hd_ne hd_dir
  have hms : m ∈ s := hs (ha_lub.2 hm_top) ha_s
  exact ⟨m, hmd, fun z hz ↦ hs hz.1 hms⟩

/-- On any finite preorder $X$, the principal upper sets `Set.Ici x` ($x \in X$) form a
topological basis of the Scott topology `Topology.scott X Set.univ`. -/
theorem isTopologicalBasis_Ici_scott_of_finite (X : Type*) [Preorder X] [Finite X] :
    @TopologicalSpace.IsTopologicalBasis X (Topology.scott X Set.univ)
      {U : Set X | ∃ x : X, U = Set.Ici x} := by
  rw [scott_eq_upperSet_of_finite X]
  let _ : TopologicalSpace X := Topology.upperSet X
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact IsUpperSet.Ici x
  · intro a u hau hu
    exact ⟨Set.Ici a, ⟨a, rfl⟩, le_rfl, hu.Ici_subset hau⟩

/-- Between finite preorders $X$ and $Y$, a map $f : X \to Y$ is continuous with respect to the
Scott topologies `Topology.scott X Set.univ` and `Topology.scott Y Set.univ` if and only if $f$ is
monotone. -/
theorem continuous_scott_iff_monotone_of_finite {X Y : Type*} [Preorder X] [Finite X]
    [Preorder Y] [Finite Y] {f : X → Y} :
    @Continuous X Y (Topology.scott X Set.univ) (Topology.scott Y Set.univ) f ↔ Monotone f := by
  rw [scott_eq_upperSet_of_finite X, scott_eq_upperSet_of_finite Y]
  let _ : TopologicalSpace X := Topology.upperSet X
  let _ : TopologicalSpace Y := Topology.upperSet Y
  exact Topology.IsUpperSet.monotone_iff_continuous.symm

end Topology
