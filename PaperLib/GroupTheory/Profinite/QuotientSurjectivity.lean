/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.OpenSubgroup

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected

/-!
# Compact Quotients and Profinite Surjectivity Criteria

This module establishes the first topological isomorphism theorem for continuous surjective
homomorphisms from compact groups to Hausdorff groups, together with the open-normal-subgroup and
finite-discrete-quotient surjectivity criteria for continuous homomorphisms into profinite groups.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.ContinuousMonoidHom.quotientKerContinuousMulEquiv`: topological group isomorphism
  `H ⧸ (f : H →* G).ker ≃ₜ* G` induced by a continuous surjective homomorphism `f : H →ₜ* G` from a
  compact group `H` to a Hausdorff group `G`.

## Main results

* `PaperLib.ContinuousMonoidHom.quotientKerContinuousMulEquiv_mk`: evaluation of
  `quotientKerContinuousMulEquiv` on a coset `(h : H ⧸ (f : H →* G).ker)`.
* `PaperLib.ContinuousMonoidHom.surjective_iff_forall_openNormalSubgroup`: a continuous
  homomorphism `f : H →ₜ* G` from a compact group `H` to a profinite topological group `G` is
  surjective iff `(QuotientGroup.mk' U.toSubgroup).comp f.toMonoidHom` is surjective for every
  open normal subgroup `U : OpenNormalSubgroup G`.
* `PaperLib.ContinuousMonoidHom.surjective_iff_forall_finite_discrete_quotient`: a continuous
  homomorphism `f : H →ₜ* G` from a compact group `H` to a profinite topological group `G : Type u`
  is surjective iff `q.comp f` is surjective for every continuous surjection `q : G →ₜ* Q` onto a
  finite discrete group `Q : Type u`.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups* (2010), 2nd ed., Ergebnisse der Mathematik und
  ihrer Grenzgebiete. 3. Folge 40, Springer-Verlag, Berlin, Chapters 1–2,
  doi:10.1007/978-3-642-01642-4, ISBN 978-3-642-01641-7.
* J. S. Wilson, *Profinite Groups* (1998), London Mathematical Society Monographs, New Series 19,
  Clarendon Press, Oxford, Chapter 1, doi:10.1093/oso/9780198500827.001.0001,
  ISBN 0-19-850082-3.

## Tags

profinite group, continuous homomorphism, quotient isomorphism, finite quotient, surjectivity
-/

public section

namespace PaperLib.ContinuousMonoidHom

universe u

section CompactQuotientAndProfinite

variable {H : Type*} [Group H] [TopologicalSpace H] [CompactSpace H]

/-- First topological isomorphism theorem for a continuous surjective homomorphism `f : H →ₜ* G`
from a compact group `H` to a Hausdorff group `G`: `H ⧸ (f : H →* G).ker ≃ₜ* G`. -/
noncomputable def quotientKerContinuousMulEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] (f : H →ₜ* G) (hf : Function.Surjective f) :
    H ⧸ (f : H →* G).ker ≃ₜ* G :=
  let e := QuotientGroup.quotientKerEquivOfSurjective (f : H →* G) hf
  let hc : Continuous e := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr f.continuous
  { toMulEquiv := e
    continuous_toFun := hc
    continuous_invFun := (hc.homeoOfEquivCompactToT2 (f := e.toEquiv)).continuous_invFun }

/-- Evaluation of `PaperLib.ContinuousMonoidHom.quotientKerContinuousMulEquiv` on a coset `h`. -/
@[simp, grind =]
theorem quotientKerContinuousMulEquiv_mk {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] (f : H →ₜ* G) (hf : Function.Surjective f) (h : H) :
    quotientKerContinuousMulEquiv f hf (h : H ⧸ (f : H →* G).ker) = f h := by
  rfl

/-- Profinite finite-quotient surjectivity criterion (open-normal-subgroup form): a continuous
homomorphism `f : H →ₜ* G` from a compact group `H` to a profinite topological group `G` is
surjective iff `(QuotientGroup.mk' U.toSubgroup).comp f.toMonoidHom` is surjective for every
`U : OpenNormalSubgroup G`. -/
theorem surjective_iff_forall_openNormalSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (f : H →ₜ* G) :
    Function.Surjective f ↔
      ∀ U : OpenNormalSubgroup G,
        Function.Surjective ((QuotientGroup.mk' U.toSubgroup).comp f.toMonoidHom) := by
  refine ⟨fun hf U ↦ (QuotientGroup.mk'_surjective U.toSubgroup).comp hf, fun hU g ↦ ?_⟩
  by_contra hg
  have hopen : IsOpen ((fun x : G ↦ g * x) ⁻¹' (Set.range f)ᶜ) :=
    (isCompact_range f.continuous).isClosed.isOpen_compl.preimage
      (continuous_const.mul continuous_id)
  have hone : (1 : G) ∈ (fun x : G ↦ g * x) ⁻¹' (Set.range f)ᶜ := by
    simpa [Set.mem_preimage, mul_one] using hg
  obtain ⟨U, hUsub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen hone
  obtain ⟨h, hh⟩ := hU U (QuotientGroup.mk' U.toSubgroup g)
  have hinv : g⁻¹ * f h ∈ (U : Set G) := by
    have hmem : ((f h)⁻¹ * g)⁻¹ ∈ U := inv_mem (QuotientGroup.eq.mp hh)
    simpa [mul_inv_rev] using hmem
  exact hUsub hinv ⟨h, by simp [mul_inv_cancel_left]⟩

/-- Profinite finite-quotient surjectivity criterion (finite-discrete-quotient form): a continuous
homomorphism `f : H →ₜ* G` from a compact group `H` to a profinite topological group `G : Type u`
is surjective iff `q.comp f` is surjective for every continuous surjection `q : G →ₜ* Q` onto a
finite discrete group `Q : Type u`. -/
theorem surjective_iff_forall_finite_discrete_quotient {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (f : H →ₜ* G) :
    Function.Surjective f ↔
      ∀ (Q : Type u) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
        (q : G →ₜ* Q), Function.Surjective q → Function.Surjective (q.comp f) := by
  refine ⟨fun hf Q _ _ _ _ q hq ↦ hq.comp hf, fun hQ ↦ ?_⟩
  rw [surjective_iff_forall_openNormalSubgroup]
  intro U
  have : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  exact hQ (G ⧸ U.toSubgroup) ⟨QuotientGroup.mk' U.toSubgroup, QuotientGroup.continuous_mk⟩
    QuotientGroup.mk_surjective

end CompactQuotientAndProfinite

section DiscreteZModTwoChecks

private theorem zmodTwo_fst_surjective_and_quotient :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    let fst : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →ₜ* Multiplicative (ZMod 2) :=
      ⟨MonoidHom.fst _ _, continuous_fst⟩
    have hsurj : Function.Surjective fst := fun g ↦ ⟨(g, 1), rfl⟩
    quotientKerContinuousMulEquiv fst hsurj
        (((1, Multiplicative.ofAdd (1 : ZMod 2)) :
          Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
          (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ⧸ fst.toMonoidHom.ker) = 1 ∧
      quotientKerContinuousMulEquiv fst hsurj
        (((Multiplicative.ofAdd (1 : ZMod 2), 1) :
          Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
          (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ⧸ fst.toMonoidHom.ker) =
        Multiplicative.ofAdd (1 : ZMod 2) ∧
      (∀ U : OpenNormalSubgroup (Multiplicative (ZMod 2)),
        Function.Surjective ((QuotientGroup.mk' U.toSubgroup).comp fst.toMonoidHom)) ∧
      (∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
        (q : Multiplicative (ZMod 2) →ₜ* Q),
        Function.Surjective q → Function.Surjective (q.comp fst)) := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let fst : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →ₜ* Multiplicative (ZMod 2) :=
    ⟨MonoidHom.fst _ _, continuous_fst⟩
  have hsurj : Function.Surjective fst := fun g ↦ ⟨(g, 1), rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact quotientKerContinuousMulEquiv_mk fst hsurj (1, Multiplicative.ofAdd (1 : ZMod 2))
  · exact quotientKerContinuousMulEquiv_mk fst hsurj (Multiplicative.ofAdd (1 : ZMod 2), 1)
  · exact (surjective_iff_forall_openNormalSubgroup fst).mp hsurj
  · exact (surjective_iff_forall_finite_discrete_quotient fst).mp hsurj

example :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    let triv : Multiplicative (ZMod 2) →ₜ* Multiplicative (ZMod 2) :=
      ⟨(1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)), continuous_const⟩
    ¬ Function.Surjective triv ∧
      (∃ U : OpenNormalSubgroup (Multiplicative (ZMod 2)),
        ¬ Function.Surjective ((QuotientGroup.mk' U.toSubgroup).comp triv.toMonoidHom)) ∧
      (∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : TopologicalSpace Q) (_ : DiscreteTopology Q)
        (q : Multiplicative (ZMod 2) →ₜ* Q),
        Function.Surjective q ∧ ¬ Function.Surjective (q.comp triv)) := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let triv : Multiplicative (ZMod 2) →ₜ* Multiplicative (ZMod 2) :=
    ⟨(1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)), continuous_const⟩
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by
    intro h
    have h0 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
    exact one_ne_zero h0
  have hns : ¬ Function.Surjective triv := by
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj (Multiplicative.ofAdd (1 : ZMod 2))
    exact hne hx.symm
  refine ⟨hns, ?_, ?_⟩
  · have hbot : ¬ ∀ U : OpenNormalSubgroup (Multiplicative (ZMod 2)),
        Function.Surjective ((QuotientGroup.mk' U.toSubgroup).comp triv.toMonoidHom) :=
      fun hU ↦ hns ((surjective_iff_forall_openNormalSubgroup triv).mpr hU)
    push Not at hbot
    exact hbot
  · refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, ⊥, ⟨rfl⟩,
      ContinuousMonoidHom.id _, Function.surjective_id, hns⟩

end DiscreteZModTwoChecks

end PaperLib.ContinuousMonoidHom
