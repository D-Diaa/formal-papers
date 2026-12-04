/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupExtension.SchurMultiplier
public import PaperLib.LinearAlgebra.GeneralLinearGroup.DeterminantExact
public import PaperLib.LinearAlgebra.GeneralLinearGroup.ScalarCenter

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.DerivedCentralQuotient
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# Projective General Linear Groups and Quasisimple Projective Commutator Covers

Let $V$ be a module over a semiring or commutative ring $R$. Building on the coordinate-free scalar
homothety homomorphism `LinearMap.GeneralLinearGroup.scalar` ($R^\times \to \mathrm{GL}_R(V)$),
center classification `LinearMap.GeneralLinearGroup.center_eq_range_scalar`, and projective general
linear group `LinearMap.ProjGenLinGroup` ($\mathrm{GL}_R(V) / Z(\mathrm{GL}_R(V))$)
from `PaperLib.LinearAlgebra.GeneralLinearGroup.ScalarCenter`, together with the unit-valued
determinant `LinearMap.GeneralLinearGroup.det` from
`PaperLib.LinearAlgebra.GeneralLinearGroup.DeterminantExact`, this module develops the full
projective commutator cover and its quasisimple structure under standard Lean axioms:

- over a commutative semiring $R$, the normal subgroup
  $Z_{\mathrm{sc}}(V) = \{\lambda\,\mathrm{id}_V \mid \lambda \in R^\times\}$
  (`PaperLib.LinearMap.GeneralLinearGroup.scalarSubgroup`), which coincides with
  $Z(\mathrm{GL}_R(V))$ on every free $R$-module
  (`PaperLib.LinearMap.GeneralLinearGroup.center_eq_scalarSubgroup`);
- over any semiring $R$, the central-extension property of
  $\pi \colon \mathrm{GL}_R(V) \to \mathrm{PGL}_R(V)$
  (`PaperLib.LinearMap.ProjGenLinGroup.isCentralExtension_mk`)
  and, for any subgroup $S \le \mathrm{PGL}_R(V)$, the **full projective commutator cover**
  $\widehat{S} = [\pi^{-1}(S), \pi^{-1}(S)] \le \mathrm{GL}_R(V)$
  (`PaperLib.LinearMap.ProjGenLinGroup.commutatorCover`) with restricted projection
  $\pi|_{\widehat{S}} \colon \widehat{S} \to S$
  (`PaperLib.LinearMap.ProjGenLinGroup.commutatorCoverProj`);
- over a commutative ring $R$, inclusion of $\widehat{S}$ into $\mathrm{SL}_R(V)$
  (`PaperLib.LinearMap.ProjGenLinGroup.commutatorCoverToSL`), perfection, surjectivity,
  stem-extension structure, and uniqueness of $\widehat{S}$ among perfect lifts when $S$ is perfect,
  and canonical inflation $U \to \mathrm{SL}_R(V)$ of any universal central extension
  $u \colon U \to S$ (`PaperLib.LinearMap.ProjGenLinGroup.schurCoverLinearLift`);
- when $V$ is finite-dimensional over a field $K$ and $S \le \mathrm{PGL}_K(V)$ is (finite)
  nonabelian simple, the dimension lower bound $\dim_K V \ge 2$, (finite) quasisimplicity of
  $\widehat{S}$, the three-way center identification
  $Z(\widehat{S}) = \ker(\pi|_{\widehat{S}}) =
  \widehat{S} \cap \{\lambda\,\mathrm{id}_V \mid \lambda \in K^\times,\; \lambda^n = 1\}$,
  the central quotient isomorphism $\widehat{S} / Z(\widehat{S}) \simeq S$, and divisibility of
  $|Z(\widehat{S})|$ by both $|M(S)|$ and $|\mu_n(K)| \le n$, witnessed concretely by
  $A_5 \hookrightarrow \mathrm{PGL}_5(\mathbb{Q})$.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.LinearMap.GeneralLinearGroup.scalarSubgroup`,
  `PaperLib.LinearMap.GeneralLinearGroup.instNormalScalarSubgroup`,
  `PaperLib.LinearMap.GeneralLinearGroup.scalarRootsSubgroup`: the normal scalar subgroup
  $Z_{\mathrm{sc}}(V)$ and the subgroup of scalar automorphisms by $n$-th roots of unity
  ($n = \mathrm{finrank}_R V$).
* `PaperLib.LinearMap.ProjGenLinGroup.commutatorCover`,
  `PaperLib.LinearMap.ProjGenLinGroup.commutatorCoverProj`,
  `PaperLib.LinearMap.ProjGenLinGroup.commutatorCoverToSL`,
  `PaperLib.LinearMap.ProjGenLinGroup.quotientCenterCommutatorCoverEquiv`,
  `PaperLib.LinearMap.ProjGenLinGroup.schurCoverLinearLift`: the full projective commutator cover
  $\widehat{S} = [\pi^{-1}(S), \pi^{-1}(S)]$, its restricted projection onto $S$, its faithful
  inclusion into $\mathrm{SL}_R(V)$, the central quotient isomorphism $\widehat{S}/Z(\widehat{S})
  \simeq^* S$, and canonical inflation $U \to \mathrm{SL}_R(V)$ from universal Schur covers.

## Main results

* `PaperLib.LinearMap.GeneralLinearGroup.center_eq_scalarSubgroup`,
  `PaperLib.LinearMap.GeneralLinearGroup.isMulCommutative_of_finrank_le_one`,
  `PaperLib.LinearMap.GeneralLinearGroup.det_scalar`,
  `PaperLib.LinearMap.GeneralLinearGroup.scalarSubgroup_inf_ker_det_eq_scalarRootsSubgroup`:
  equality $Z(\mathrm{GL}_R(V)) = Z_{\mathrm{sc}}(V)$ on free modules, commutativity in rank at most
  one, determinant of scalar automorphisms, and root-of-unity scalar intersection with $\ker(\det)$.
* `PaperLib.LinearMap.ProjGenLinGroup.isCentralExtension_mk`,
  `PaperLib.LinearMap.ProjGenLinGroup.subsingleton_of_finrank_le_one`,
  `PaperLib.LinearMap.ProjGenLinGroup.isPerfect_commutatorCover`,
  `PaperLib.LinearMap.ProjGenLinGroup.commutator_commutatorCover_eq_self`,
  `PaperLib.LinearMap.ProjGenLinGroup.map_mk_commutatorCover`,
  `PaperLib.LinearMap.ProjGenLinGroup.isStemExtension_commutatorCoverProj`,
  `PaperLib.LinearMap.ProjGenLinGroup.eq_commutatorCover_of_isPerfect_of_map_eq`: central-extension
  property of $\pi$, perfection and stem-extension projection of $\widehat{S}$ onto perfect $S$, and
  uniqueness among perfect lifts of $S$ in $\mathrm{GL}_R(V)$.
* `PaperLib.LinearMap.ProjGenLinGroup.two_le_finrank_of_nontrivial`,
  `PaperLib.LinearMap.ProjGenLinGroup.two_le_finrank_of_not_isMulCommutative`,
  `PaperLib.LinearMap.ProjGenLinGroup.finite_commutatorCover`,
  `PaperLib.LinearMap.ProjGenLinGroup.isQuasisimple_commutatorCover`,
  `PaperLib.LinearMap.ProjGenLinGroup.ker_commutatorCoverProj_eq_center`,
  `PaperLib.LinearMap.ProjGenLinGroup.map_center_commutatorCover_eq`,
  `PaperLib.LinearMap.ProjGenLinGroup.card_center_commutatorCover_dvd_schurMultiplier`,
  `PaperLib.LinearMap.ProjGenLinGroup.card_center_commutatorCover_dvd_rootsOfUnity`,
  `PaperLib.LinearMap.ProjGenLinGroup.card_rootsOfUnity_finrank_le`,
  `PaperLib.LinearMap.ProjGenLinGroup.card_center_commutatorCover_le_finrank`: dimension lower
  bound, finiteness, quasisimplicity, three-way center identification, and Schur-multiplier and
  root-of-unity divisibility bounds for nonabelian simple $S \le \mathrm{PGL}_K(V)$.
* `PaperLib.LinearMap.ProjGenLinGroup.range_toGeneralLinearGroup_comp_schurCoverLinearLift`,
  `PaperLib.LinearMap.ProjGenLinGroup.mk_toGeneralLinearGroup_schurCoverLinearLift`,
  `PaperLib.LinearMap.ProjGenLinGroup.exists_simple_noncommutative_quasisimple_commutatorCover`:
  image and projectivization of universal Schur cover lifts and concrete non-vacuity realization via
  $A_5 \hookrightarrow \mathrm{PGL}_5(\mathbb{Q})$.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [D. Gorenstein, *Finite Groups*][Gorenstein1968] (2007), American Mathematical Society 301, ISBN
  978-0-8218-4342-0.
-/

public section

open scoped commutatorElement

universe u v w

namespace PaperLib

/-! ## 1. Scalar Subgroup, Determinant of Scalar Homotheties, and Root-of-Unity Scalars -/

namespace LinearMap.GeneralLinearGroup

open _root_.LinearMap (GeneralLinearGroup)
open _root_.LinearMap.GeneralLinearGroup

section Semiring
variable {R : Type u} {V : Type v} [CommSemiring R] [AddCommMonoid V] [Module R V]

variable (R V) in
/-- The subgroup $Z_{\mathrm{sc}}(V) = \{\lambda\,\mathrm{id}_V \mid \lambda \in R^\times\}$ of
invertible scalar automorphisms in $\mathrm{GL}_R(V)$, defined as the range of
`LinearMap.GeneralLinearGroup.scalar R V`. -/
def scalarSubgroup : Subgroup (GeneralLinearGroup R V) :=
  (scalar R V).range

variable (R V) in
/-- Defining expression for `PaperLib.LinearMap.GeneralLinearGroup.scalarSubgroup`. -/
theorem scalarSubgroup_def :
    scalarSubgroup R V = (scalar R V).range := by rfl

/-- An automorphism $g \in \mathrm{GL}_R(V)$ lies in `scalarSubgroup R V` if and only if
$g = \lambda\,\mathrm{id}_V$ for some $\lambda \in R^\times$. -/
theorem mem_scalarSubgroup_iff {g : GeneralLinearGroup R V} :
    g ∈ scalarSubgroup R V ↔ ∃ r : Rˣ, scalar R V r = g :=
  Iff.rfl

/-- Every invertible scalar homothety lies in `scalarSubgroup R V`. -/
@[simp]
theorem scalar_mem_scalarSubgroup (r : Rˣ) :
    scalar R V r ∈ scalarSubgroup R V :=
  ⟨r, rfl⟩

/-- The scalar subgroup $Z_{\mathrm{sc}}(V)$ is normal in $\mathrm{GL}_R(V)$. -/
instance instNormalScalarSubgroup : (scalarSubgroup R V).Normal :=
  Subgroup.normal_of_le_center range_scalar_le_center

end Semiring

section CommRing
variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- **Center of $\mathrm{GL}_R(V)$**: for any free module $V$ over a commutative ring $R$ (of
arbitrary rank, including any vector space over a field), the center of $\mathrm{GL}_R(V)$ equals
the scalar subgroup $Z_{\mathrm{sc}}(V) = \{\lambda\,\mathrm{id}_V \mid \lambda \in R^\times\}$. -/
theorem center_eq_scalarSubgroup [Module.Free R V] :
    Subgroup.center (GeneralLinearGroup R V) = scalarSubgroup R V :=
  center_eq_range_scalar

/-- When $V$ is finite and free over $R$ of rank at most $1$, $\mathrm{GL}_R(V)$ is commutative. -/
theorem isMulCommutative_of_finrank_le_one [Module.Free R V] [Module.Finite R V]
    (h : Module.finrank R V ≤ 1) : IsMulCommutative (GeneralLinearGroup R V) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton V := Module.subsingleton R V
    exact IsMulCommutative.of_comm fun _ _ ↦ Units.ext <| _root_.LinearMap.ext fun _ ↦
      Subsingleton.elim _ _
  · classical
    let b := Module.Free.chooseBasis R V
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex R V) ≤ 1 := by
      rwa [← Module.finrank_eq_card_basis b]
    have : Subsingleton (Module.Free.ChooseBasisIndex R V) :=
      Fintype.card_le_one_iff_subsingleton.mp hcard
    let e := (generalLinearEquiv R V).trans b.toGL
    refine IsMulCommutative.of_comm fun x y ↦ e.injective ?_
    rw [map_mul, map_mul]
    ext i j
    cases Subsingleton.elim i j
    simp only [Units.val_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      cases Subsingleton.elim k i
      exact mul_comm _ _

/-- On a free $R$-module $V$, the determinant of `scalar R V r` is `r ^ Module.finrank R V`. -/
@[simp, grind =]
theorem det_scalar [Module.Free R V] (r : Rˣ) :
    det (scalar R V r) = r ^ Module.finrank R V := by
  ext
  have hlin : ((scalar R V r : GeneralLinearGroup R V) : Module.End R V) =
      (r : R) • _root_.LinearMap.id := by
    ext v; simp
  simp [hlin]

variable (R V) in
/-- The subgroup $\{\lambda\,\mathrm{id}_V \mid \lambda \in R^\times,\; \lambda^n = 1\}$ of scalar
automorphisms of $V$ by $n$-th roots of unity, where $n = \mathrm{finrank}_R V$. -/
noncomputable def scalarRootsSubgroup : Subgroup (GeneralLinearGroup R V) :=
  ((scalar R V).comp (rootsOfUnity (Module.finrank R V) R).subtype).range

variable (R V) in
/-- Defining expression for `PaperLib.LinearMap.GeneralLinearGroup.scalarRootsSubgroup`. -/
theorem scalarRootsSubgroup_def :
    scalarRootsSubgroup R V =
      ((scalar R V).comp (rootsOfUnity (Module.finrank R V) R).subtype).range := by rfl

/-- An automorphism $g \in \mathrm{GL}_R(V)$ lies in `scalarRootsSubgroup R V` if and only if
$g = \lambda\,\mathrm{id}_V$ for some $\lambda \in R^\times$ satisfying
$\lambda^{\mathrm{finrank}_R V} = 1$. -/
theorem mem_scalarRootsSubgroup_iff {g : GeneralLinearGroup R V} :
    g ∈ scalarRootsSubgroup R V ↔
      ∃ r : Rˣ, r ^ Module.finrank R V = 1 ∧ scalar R V r = g := by
  simp only [scalarRootsSubgroup_def, MonoidHom.mem_range, MonoidHom.comp_apply,
    Subgroup.coe_subtype]
  exact ⟨fun ⟨⟨r, hr⟩, h⟩ ↦ ⟨r, (mem_rootsOfUnity _ _).mp hr, h⟩,
    fun ⟨r, hr, h⟩ ↦ ⟨⟨r, (mem_rootsOfUnity _ _).mpr hr⟩, h⟩⟩

/-- A scalar homothety `scalar R V r` lies in `scalarRootsSubgroup R V` whenever
`r ^ Module.finrank R V = 1`. -/
theorem scalar_mem_scalarRootsSubgroup {r : Rˣ} (hr : r ^ Module.finrank R V = 1) :
    scalar R V r ∈ scalarRootsSubgroup R V :=
  mem_scalarRootsSubgroup_iff.mpr ⟨r, hr, rfl⟩

/-- On a faithful $R$-module $V$, `scalar R V r ∈ scalarRootsSubgroup R V` if and only if
`r ^ Module.finrank R V = 1`. -/
@[simp]
theorem scalar_mem_scalarRootsSubgroup_iff [FaithfulSMul R V] {r : Rˣ} :
    scalar R V r ∈ scalarRootsSubgroup R V ↔ r ^ Module.finrank R V = 1 :=
  ⟨fun h ↦ by
    obtain ⟨r', hr', hrr'⟩ := mem_scalarRootsSubgroup_iff.mp h
    rwa [← scalar_injective hrr'],
  scalar_mem_scalarRootsSubgroup⟩

/-- Every root-of-unity scalar automorphism lies in `scalarSubgroup R V`. -/
theorem scalarRootsSubgroup_le_scalarSubgroup :
    scalarRootsSubgroup R V ≤ scalarSubgroup R V := by
  intro _ hg
  obtain ⟨r, _, rfl⟩ := mem_scalarRootsSubgroup_iff.mp hg
  exact scalar_mem_scalarSubgroup r

/-- On a free $R$-module $V$, intersecting the scalar subgroup $Z_{\mathrm{sc}}(V)$ with
$\ker(\det)$ cuts out `scalarRootsSubgroup R V`. -/
theorem scalarSubgroup_inf_ker_det_eq_scalarRootsSubgroup [Module.Free R V] :
    scalarSubgroup R V ⊓ (det (R := R) (M := V)).ker = scalarRootsSubgroup R V := by
  ext g
  simp only [Subgroup.mem_inf, mem_scalarSubgroup_iff, MonoidHom.mem_ker,
    mem_scalarRootsSubgroup_iff]
  constructor
  · rintro ⟨⟨r, rfl⟩, hg⟩
    exact ⟨r, by simpa using hg, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, rfl⟩, by simp [hr]⟩

end CommRing
end LinearMap.GeneralLinearGroup

/-! ## 2. Central Extension Structure and Full Projective Commutator Cover -/

namespace LinearMap.ProjGenLinGroup

open _root_.LinearMap (GeneralLinearGroup ProjGenLinGroup)
open _root_.LinearMap.GeneralLinearGroup (det scalar scalar_injective)
open _root_.LinearMap.ProjGenLinGroup

section CentralAndCoverSemiring
variable {R : Type u} {V : Type v} [Semiring R] [AddCommMonoid V] [Module R V]

/-- The canonical projective quotient $\pi \colon \mathrm{GL}_R(V) \to \mathrm{PGL}_R(V)$ is a
central extension. -/
theorem isCentralExtension_mk : (mk R V).IsCentralExtension :=
  ⟨mk_surjective, by rw [ker_mk]⟩

section CoverDefs
variable (S : Subgroup (ProjGenLinGroup R V))

/-- The **full projective commutator cover** $\widehat{S} = [\pi^{-1}(S), \pi^{-1}(S)]$ of a
subgroup $S \le \mathrm{PGL}_R(V)$ inside $\mathrm{GL}_R(V)$. -/
def commutatorCover : Subgroup (GeneralLinearGroup R V) :=
  ⁅S.comap (mk R V), S.comap (mk R V)⁆

/-- Defining expression for `PaperLib.LinearMap.ProjGenLinGroup.commutatorCover`. -/
theorem commutatorCover_def :
    commutatorCover S = ⁅S.comap (mk R V), S.comap (mk R V)⁆ := by rfl

/-- The commutator `⁅g, h⁆` of two elements lifting elements of `S` lies in `commutatorCover S`. -/
theorem commutatorElement_mem_commutatorCover {g h : GeneralLinearGroup R V}
    (hg : mk R V g ∈ S) (hh : mk R V h ∈ S) :
    ⁅g, h⁆ ∈ commutatorCover S :=
  Subgroup.commutator_mem_commutator hg hh

/-- The projective commutator cover $\widehat{S}$ lies in the preimage $\pi^{-1}(S)$. -/
theorem commutatorCover_le_comap : commutatorCover S ≤ S.comap (mk R V) :=
  (S.comap (mk R V)).commutator_le_self

/-- The restricted projective projection $\pi|_{\widehat{S}} \colon \widehat{S} \to S$. -/
def commutatorCoverProj : ↥(commutatorCover S) →* ↥S :=
  ((mk R V).comp (commutatorCover S).subtype).codRestrict S fun x ↦ commutatorCover_le_comap S x.2

/-- Defining expression for `PaperLib.LinearMap.ProjGenLinGroup.commutatorCoverProj`. -/
theorem commutatorCoverProj_def :
    commutatorCoverProj S =
      ((mk R V).comp (commutatorCover S).subtype).codRestrict S fun x ↦
        commutatorCover_le_comap S x.2 := by rfl

@[simp, grind =]
theorem coe_commutatorCoverProj_apply (x : ↥(commutatorCover S)) :
    (commutatorCoverProj S x : ProjGenLinGroup R V) = mk R V x.1 := by rfl

private def preimageProj : ↥(S.comap (mk R V)) →* ↥S :=
  ((mk R V).comp (S.comap (mk R V)).subtype).codRestrict S fun x ↦ x.2

private theorem isCentralExtension_preimageProj : (preimageProj S).IsCentralExtension := by
  refine ⟨fun y ↦ ?_, fun x hx ↦ Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext ?_⟩
  · obtain ⟨g, hg⟩ := mk_surjective y.1
    exact ⟨⟨g, by rw [Subgroup.mem_comap, hg]; exact y.2⟩, Subtype.ext hg⟩
  · have hx_ker : x.1 ∈ (mk R V).ker := by
      rw [MonoidHom.mem_ker]
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact Subgroup.mem_center_iff.mp (isCentralExtension_mk.ker_le_center hx_ker) y.1

private noncomputable def commutatorPreimageEquiv :
    ↥(commutator ↥(S.comap (mk R V))) ≃* ↥(commutatorCover S) :=
  (Subgroup.equivMapOfInjective (commutator ↥(S.comap (mk R V))) (S.comap (mk R V)).subtype
    (S.comap (mk R V)).subtype_injective).trans
    (MulEquiv.subgroupCongr
      ((S.comap (mk R V)).map_subtype_commutator.trans (commutatorCover_def S).symm))

/-- For any perfect subgroup $S \le \mathrm{PGL}_R(V)$, the full projective commutator cover
$\widehat{S} = [\pi^{-1}(S), \pi^{-1}(S)]$ is perfect. -/
theorem isPerfect_commutatorCover [Group.IsPerfect ↥S] :
    Group.IsPerfect ↥(commutatorCover S) := by
  have := (isCentralExtension_preimageProj S).isPerfect_commutator
  exact Group.IsPerfect.ofSurjective (f := (commutatorPreimageEquiv S).toMonoidHom)
    (commutatorPreimageEquiv S).surjective

/-- Subgroup equality $[\widehat{S}, \widehat{S}] = \widehat{S}$ inside $\mathrm{GL}_R(V)$ for any
perfect subgroup $S \le \mathrm{PGL}_R(V)$. -/
theorem commutator_commutatorCover_eq_self [Group.IsPerfect ↥S] :
    ⁅commutatorCover S, commutatorCover S⁆ = commutatorCover S := by
  have := isPerfect_commutatorCover S
  exact Subgroup.commutator_eq_self

/-- For any perfect subgroup $S \le \mathrm{PGL}_R(V)$, the restricted projection
$\pi|_{\widehat{S}} \colon \widehat{S} \to S$ is a stem central extension. -/
theorem isStemExtension_commutatorCoverProj [Group.IsPerfect ↥S] :
    (commutatorCoverProj S).IsStemExtension := by
  refine ((isCentralExtension_preimageProj S).isStemExtension_comp_commutator_subtype).congr
    (commutatorPreimageEquiv S) (MulEquiv.refl ↥S) ?_
  ext _; rfl

/-- For any perfect subgroup $S \le \mathrm{PGL}_R(V)$, $\pi(\widehat{S}) = S$. -/
theorem map_mk_commutatorCover [Group.IsPerfect ↥S] :
    (commutatorCover S).map (mk R V) = S := by
  have hsurj := (isStemExtension_commutatorCoverProj S).surjective
  ext y
  simp only [Subgroup.mem_map]
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact commutatorCover_le_comap S hx, fun hy ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

variable {S} in
/-- **Uniqueness of the projective commutator cover**: any perfect subgroup
$L \le \mathrm{GL}_R(V)$ satisfying $\pi(L) = S$ equals $\widehat{S} = [\pi^{-1}(S), \pi^{-1}(S)]$.
-/
theorem eq_commutatorCover_of_isPerfect_of_map_eq {L : Subgroup (GeneralLinearGroup R V)}
    [Group.IsPerfect ↥L] (hL : L.map (mk R V) = S) : L = commutatorCover S := by
  have hle : L ≤ S.comap (mk R V) := Subgroup.map_le_iff_le_comap.mp hL.le
  let L' : Subgroup ↥(S.comap (mk R V)) := L.subgroupOf (S.comap (mk R V))
  have hL'_eq : L'.map (S.comap (mk R V)).subtype = L := Subgroup.map_subgroupOf_eq_of_le hle
  have : Group.IsPerfect ↥L' :=
    Group.IsPerfect.ofSurjective (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hle).symm.surjective
  have hmap_top : L'.map (preimageProj S) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    obtain ⟨g, hgL, rfl⟩ : y ∈ L.map (mk R V) := hL ▸ hy
    exact ⟨⟨g, hle hgL⟩, hgL, rfl⟩
  have hL'_comm : L' = commutator ↥(S.comap (mk R V)) :=
    (isCentralExtension_preimageProj S).eq_commutator_of_isPerfect_of_map_eq_top hmap_top
  rw [← hL'_eq, hL'_comm, (S.comap (mk R V)).map_subtype_commutator, commutatorCover_def]

end CoverDefs
end CentralAndCoverSemiring

section CoverCommRing
variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- When $\mathrm{finrank}_R V \le 1$ on a finite free $R$-module $V$, $\mathrm{PGL}_R(V)$ is
trivial. -/
theorem subsingleton_of_finrank_le_one [Module.Free R V] [Module.Finite R V]
    (h : Module.finrank R V ≤ 1) : Subsingleton (ProjGenLinGroup R V) := by
  have : IsMulCommutative (GeneralLinearGroup R V) :=
    LinearMap.GeneralLinearGroup.isMulCommutative_of_finrank_le_one h
  exact QuotientGroup.subsingleton_iff.mpr <| Subgroup.center_eq_top_iff.mpr inferInstance

section CoverSL
variable (S : Subgroup (ProjGenLinGroup R V))

/-- Every element of $\widehat{S} = [\pi^{-1}(S), \pi^{-1}(S)]$ has determinant $1$. -/
theorem commutatorCover_le_ker_det :
    commutatorCover S ≤ (det (R := R) (M := V)).ker := by
  rw [commutatorCover_def, Subgroup.commutator_le]
  intro x _ y _
  exact (det (R := R) (M := V)).commutatorElement_mem_ker_iff.mpr (Commute.all _ _)

/-- The projective commutator cover $\widehat{S}$ lies in the image of
$\mathrm{SL}_R(V) \hookrightarrow \mathrm{GL}_R(V)$. -/
theorem commutatorCover_le_range_specialLinearGroup :
    commutatorCover S ≤ (SpecialLinearGroup.toGeneralLinearGroup (R := R) (V := V)).range := by
  rw [_root_.LinearMap.GeneralLinearGroup.range_toGeneralLinearGroup]
  exact commutatorCover_le_ker_det S

/-- The canonical faithful homomorphism $\widehat{S} \hookrightarrow \mathrm{SL}_R(V)$ landing in
the special linear group of $V$. -/
noncomputable def commutatorCoverToSL : ↥(commutatorCover S) →* SpecialLinearGroup R V where
  toFun x := ⟨x.1.toLinearEquiv, by
    rw [_root_.LinearMap.GeneralLinearGroup.det_toLinearEquiv]
    exact commutatorCover_le_ker_det S x.2⟩
  map_one' := by ext _; rfl
  map_mul' _ _ := by ext _; rfl

/-- Underlying linear equivalence of `PaperLib.LinearMap.ProjGenLinGroup.commutatorCoverToSL`. -/
theorem commutatorCoverToSL_def (x : ↥(commutatorCover S)) :
    (commutatorCoverToSL S x : V ≃ₗ[R] V) = x.1.toLinearEquiv := by rfl

@[simp, grind =]
theorem toGeneralLinearGroup_commutatorCoverToSL (x : ↥(commutatorCover S)) :
    (commutatorCoverToSL S x).toGeneralLinearGroup = x.1 := by
  ext _; rfl

@[simp, grind =]
theorem commutatorCoverToSL_apply_apply (x : ↥(commutatorCover S)) (v : V) :
    commutatorCoverToSL S x v = (x.1 : V →ₗ[R] V) v := by rfl

/-- The canonical inclusion $\widehat{S} \to \mathrm{SL}_R(V)$ is injective. -/
theorem commutatorCoverToSL_injective :
    Function.Injective (commutatorCoverToSL S) := fun x y h ↦
  Subtype.ext (by
    rw [← toGeneralLinearGroup_commutatorCoverToSL S x,
      ← toGeneralLinearGroup_commutatorCoverToSL S y, h])

/-- On a free $R$-module $V$, the image in $\mathrm{GL}_R(V)$ of $\ker(\pi|_{\widehat{S}})$ equals
$\widehat{S} \cap \{\lambda\,\mathrm{id}_V \mid \lambda \in R^\times,\; \lambda^n = 1\}$. -/
theorem map_ker_commutatorCoverProj [Module.Free R V] :
    (commutatorCoverProj S).ker.map (commutatorCover S).subtype =
      commutatorCover S ⊓ LinearMap.GeneralLinearGroup.scalarRootsSubgroup R V := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one,
    coe_commutatorCoverProj_apply, mk_eq_one_iff, Subgroup.coe_subtype, Subgroup.mem_inf]
  rw [LinearMap.GeneralLinearGroup.center_eq_scalarSubgroup,
    ← LinearMap.GeneralLinearGroup.scalarSubgroup_inf_ker_det_eq_scalarRootsSubgroup,
    Subgroup.mem_inf, MonoidHom.mem_ker]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, hx, commutatorCover_le_ker_det S x.2⟩
  · rintro ⟨hg, hsc, _⟩
    exact ⟨⟨g, hg⟩, hsc, rfl⟩

/-! ### Inflation to Universal Schur Covers -/

/-- Given a perfect subgroup $S \le \mathrm{PGL}_R(V)$ and any universal central extension
$u \colon U \to S$, the unique stem-extension lift $U \to \widehat{S}$ composed with
$\widehat{S} \hookrightarrow \mathrm{SL}_R(V)$ defines a canonical linear representation
$U \to \mathrm{SL}_R(V)$ lifting $S \hookrightarrow \mathrm{PGL}_R(V)$.
-/
noncomputable def schurCoverLinearLift [Group.IsPerfect ↥S] {U : Type w} [Group U]
    {u : U →* ↥S} (hu : u.IsUniversalCentralExtension.{v}) :
    U →* SpecialLinearGroup R V :=
  (commutatorCoverToSL S).comp
    (hu.lift (isStemExtension_commutatorCoverProj S).isCentralExtension)

/-- Defining expression for `PaperLib.LinearMap.ProjGenLinGroup.schurCoverLinearLift`. -/
theorem schurCoverLinearLift_def [Group.IsPerfect ↥S] {U : Type w} [Group U]
    {u : U →* ↥S} (hu : u.IsUniversalCentralExtension.{v}) :
    schurCoverLinearLift S hu =
      (commutatorCoverToSL S).comp
        (hu.lift (isStemExtension_commutatorCoverProj S).isCentralExtension) := by rfl

/-- The universal Schur cover $U$ maps onto the projective commutator cover $\widehat{S}$ inside
$\mathrm{SL}_R(V)$. -/
theorem range_toGeneralLinearGroup_comp_schurCoverLinearLift [Group.IsPerfect ↥S] {U : Type w}
    [Group U] {u : U →* ↥S} (hu : u.IsUniversalCentralExtension.{v}) :
    ((SpecialLinearGroup.toGeneralLinearGroup (R := R) (V := V)).comp
      (schurCoverLinearLift S hu)).range = commutatorCover S := by
  have hsurj := hu.lift_surjective_of_isStemExtension (isStemExtension_commutatorCoverProj S)
  ext g
  simp only [MonoidHom.mem_range, MonoidHom.comp_apply, schurCoverLinearLift_def,
    toGeneralLinearGroup_commutatorCoverToSL]
  have hmem (x : U) : (hu.lift (isStemExtension_commutatorCoverProj S).isCentralExtension x).1 ∈
      commutatorCover S := (hu.lift (isStemExtension_commutatorCoverProj S).isCentralExtension x).2
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hmem x,
    fun hg ↦ let ⟨x, hx⟩ := hsurj ⟨g, hg⟩; ⟨x, congrArg Subtype.val hx⟩⟩

/-- Projectivizing `schurCoverLinearLift S hu` in $\mathrm{PGL}_R(V)$ recovers the composite
$U \xrightarrow{u} S \hookrightarrow \mathrm{PGL}_R(V)$. -/
@[simp, grind =]
theorem mk_toGeneralLinearGroup_schurCoverLinearLift [Group.IsPerfect ↥S] {U : Type w}
    [Group U] {u : U →* ↥S} (hu : u.IsUniversalCentralExtension.{v}) (x : U) :
    mk R V (schurCoverLinearLift S hu x).toGeneralLinearGroup =
      (u x : ProjGenLinGroup R V) := by
  rw [schurCoverLinearLift_def, MonoidHom.comp_apply, toGeneralLinearGroup_commutatorCoverToSL,
    ← coe_commutatorCoverProj_apply,
    hu.apply_lift (isStemExtension_commutatorCoverProj S).isCentralExtension]

end CoverSL
end CoverCommRing

/-! ## 3. Quasisimplicity, Center, and Divisibility Bounds for Finite Nonabelian Simple $S$ -/

section RootsOfUnityBound
variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field $K$, when $\mathrm{finrank}_K V > 0$, the subgroup of $n$-th roots of unity in
$K^\times$ ($n = \mathrm{finrank}_K V$) has cardinality at most $n$. -/
theorem card_rootsOfUnity_finrank_le (hpos : 0 < Module.finrank K V) :
    Nat.card ↥(rootsOfUnity (Module.finrank K V) K) ≤ Module.finrank K V := by
  have : NeZero (Module.finrank K V) := ⟨hpos.ne'⟩
  exact card_rootsOfUnity K (Module.finrank K V)

end RootsOfUnityBound

section QuasisimpleCoverSemiring
variable {R : Type u} {V : Type v} [Semiring R] [AddCommMonoid V] [Module R V]
  (S : Subgroup (ProjGenLinGroup R V))

/-- For any finite nonabelian simple subgroup $S \le \mathrm{PGL}_R(V)$, the full projective
commutator cover $\widehat{S}$ is finite. -/
theorem finite_commutatorCover [Finite ↥S] [IsSimpleGroup ↥S] (hS : ¬ IsMulCommutative ↥S) :
    Finite ↥(commutatorCover S) := by
  have : Group.IsPerfect ↥S := TauCeti.IsSimpleGroup.isPerfect_of_not_isMulCommutative hS
  exact (isStemExtension_commutatorCoverProj S).finite

/-- **Quasisimplicity of the full projective commutator cover**: for any nonabelian simple subgroup
$S \le \mathrm{PGL}_R(V)$, $\widehat{S} = [\pi^{-1}(S), \pi^{-1}(S)]$ is quasisimple. -/
theorem isQuasisimple_commutatorCover [IsSimpleGroup ↥S] (hS : ¬ IsMulCommutative ↥S) :
    Group.IsQuasisimple ↥(commutatorCover S) := by
  have : Group.IsPerfect ↥S := TauCeti.IsSimpleGroup.isPerfect_of_not_isMulCommutative hS
  exact (isStemExtension_commutatorCoverProj S).isQuasisimple_of_isSimpleGroup hS

/-- For a nonabelian simple subgroup $S \le \mathrm{PGL}_R(V)$, the kernel of
$\pi|_{\widehat{S}} \colon \widehat{S} \to S$ coincides with the center $Z(\widehat{S})$. -/
theorem ker_commutatorCoverProj_eq_center [IsSimpleGroup ↥S] (hS : ¬ IsMulCommutative ↥S) :
    (commutatorCoverProj S).ker = Subgroup.center ↥(commutatorCover S) := by
  have : Group.IsPerfect ↥S := TauCeti.IsSimpleGroup.isPerfect_of_not_isMulCommutative hS
  exact (isStemExtension_commutatorCoverProj S).isCentralExtension.ker_eq_center_of_center_eq_bot
    (TauCeti.IsSimpleGroup.center_eq_bot_of_not_isMulCommutative hS)

/-- For a nonabelian simple subgroup $S \le \mathrm{PGL}_R(V)$, the restricted projection
$\pi|_{\widehat{S}} \colon \widehat{S} \to S$ is surjective. -/
theorem commutatorCoverProj_surjective_of_simple_noncommutative [IsSimpleGroup ↥S]
    (hS : ¬ IsMulCommutative ↥S) : Function.Surjective (commutatorCoverProj S) := by
  have : Group.IsPerfect ↥S := TauCeti.IsSimpleGroup.isPerfect_of_not_isMulCommutative hS
  exact (isStemExtension_commutatorCoverProj S).surjective

/-- Canonical isomorphism $\widehat{S} / Z(\widehat{S}) \simeq^* S$ for a nonabelian simple
subgroup $S \le \mathrm{PGL}_R(V)$. -/
noncomputable def quotientCenterCommutatorCoverEquiv [IsSimpleGroup ↥S]
    (hS : ¬ IsMulCommutative ↥S) :
    (↥(commutatorCover S) ⧸ Subgroup.center ↥(commutatorCover S)) ≃* ↥S :=
  (QuotientGroup.quotientMulEquivOfEq (ker_commutatorCoverProj_eq_center S hS).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (commutatorCoverProj S)
      (commutatorCoverProj_surjective_of_simple_noncommutative S hS))

/-- Defining expression for
`PaperLib.LinearMap.ProjGenLinGroup.quotientCenterCommutatorCoverEquiv`. -/
theorem quotientCenterCommutatorCoverEquiv_def [IsSimpleGroup ↥S]
    (hS : ¬ IsMulCommutative ↥S) :
    quotientCenterCommutatorCoverEquiv S hS =
      (QuotientGroup.quotientMulEquivOfEq (ker_commutatorCoverProj_eq_center S hS).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective (commutatorCoverProj S)
          (commutatorCoverProj_surjective_of_simple_noncommutative S hS)) := by rfl

@[simp, grind =]
theorem quotientCenterCommutatorCoverEquiv_mk [IsSimpleGroup ↥S] (hS : ¬ IsMulCommutative ↥S)
    (x : ↥(commutatorCover S)) :
    quotientCenterCommutatorCoverEquiv S hS x = commutatorCoverProj S x := by rfl

/-- The order of $Z(\widehat{S})$ divides the order of the Schur multiplier $M(S)$. -/
theorem card_center_commutatorCover_dvd_schurMultiplier [IsSimpleGroup ↥S]
    (hS : ¬ IsMulCommutative ↥S) :
    Nat.card ↥(Subgroup.center ↥(commutatorCover S)) ∣ Nat.card (Group.SchurMultiplier ↥S) := by
  have : Group.IsPerfect ↥S := TauCeti.IsSimpleGroup.isPerfect_of_not_isMulCommutative hS
  rw [← ker_commutatorCoverProj_eq_center S hS]
  exact (isStemExtension_commutatorCoverProj S).card_ker_dvd_card_schurMultiplier

end QuasisimpleCoverSemiring

section QuasisimpleCoverFree
variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
  (S : Subgroup (ProjGenLinGroup R V))

/-- **Center of the projective commutator cover**: for a nonabelian simple subgroup
$S \le \mathrm{PGL}_R(V)$ on a free $R$-module $V$, the image of $Z(\widehat{S})$ in
$\mathrm{GL}_R(V)$ equals
$\widehat{S} \cap \{\lambda\,\mathrm{id}_V \mid \lambda \in R^\times,\; \lambda^n = 1\}$. -/
theorem map_center_commutatorCover_eq [IsSimpleGroup ↥S] (hS : ¬ IsMulCommutative ↥S) :
    (Subgroup.center ↥(commutatorCover S)).map (commutatorCover S).subtype =
      commutatorCover S ⊓ LinearMap.GeneralLinearGroup.scalarRootsSubgroup R V := by
  rw [← ker_commutatorCoverProj_eq_center S hS, map_ker_commutatorCoverProj]

end QuasisimpleCoverFree

section QuasisimpleCover
variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (S : Subgroup (ProjGenLinGroup K V))

/-- Any nontrivial subgroup $S \le \mathrm{PGL}_K(V)$ of a finite-dimensional $K$-vector space $V$
forces $\dim_K V \ge 2$. -/
theorem two_le_finrank_of_nontrivial [Nontrivial ↥S] : 2 ≤ Module.finrank K V := by
  by_contra! hlt
  have : Subsingleton (ProjGenLinGroup K V) :=
    subsingleton_of_finrank_le_one (Nat.lt_succ_iff.mp hlt)
  exact false_of_nontrivial_of_subsingleton ↥S

/-- Any simple subgroup $S \le \mathrm{PGL}_K(V)$ of a finite-dimensional $K$-vector space $V$
forces $\dim_K V \ge 2$. -/
theorem two_le_finrank_of_isSimpleGroup [IsSimpleGroup ↥S] : 2 ≤ Module.finrank K V :=
  two_le_finrank_of_nontrivial S

/-- Any nonabelian subgroup $S \le \mathrm{PGL}_K(V)$ of a finite-dimensional $K$-vector space $V$
(in particular any nonabelian simple subgroup) forces $\dim_K V \ge 2$. -/
theorem two_le_finrank_of_not_isMulCommutative (hS : ¬ IsMulCommutative ↥S) :
    2 ≤ Module.finrank K V := by
  by_contra! hlt
  have : Subsingleton (ProjGenLinGroup K V) :=
    subsingleton_of_finrank_le_one (Nat.lt_succ_iff.mp hlt)
  exact hS inferInstance

/-- The order of $Z(\widehat{S})$ divides the number of $n$-th roots of unity in $K^\times$, where
$n = \mathrm{finrank}_K V$. -/
theorem card_center_commutatorCover_dvd_rootsOfUnity [IsSimpleGroup ↥S]
    (hS : ¬ IsMulCommutative ↥S) :
    Nat.card ↥(Subgroup.center ↥(commutatorCover S)) ∣
      Nat.card ↥(rootsOfUnity (Module.finrank K V) K) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos
    (lt_of_lt_of_le (by decide) (two_le_finrank_of_not_isMulCommutative S hS))
  let Z := Subgroup.center ↥(commutatorCover S)
  have hle : Z.map (commutatorCover S).subtype ≤
      LinearMap.GeneralLinearGroup.scalarRootsSubgroup K V :=
    (map_center_commutatorCover_eq S hS).le.trans inf_le_right
  have hinj : Function.Injective ((scalar K V).comp
      (rootsOfUnity (Module.finrank K V) K).subtype) :=
    scalar_injective.comp (Subgroup.subtype_injective _)
  have heq₁ : Nat.card ↥Z = Nat.card ↥(Z.map (commutatorCover S).subtype) :=
    Nat.card_congr (Subgroup.equivMapOfInjective Z (commutatorCover S).subtype
      (commutatorCover S).subtype_injective).toEquiv
  have heq₂ : Nat.card ↥(LinearMap.GeneralLinearGroup.scalarRootsSubgroup K V) =
      Nat.card ↥(rootsOfUnity (Module.finrank K V) K) :=
    (Nat.card_congr (Equiv.ofInjective _ hinj)).symm
  rw [heq₁, ← heq₂]
  exact Subgroup.card_dvd_of_le hle

/-- Under `IsSimpleGroup ↥S` and `¬ IsMulCommutative ↥S`, $|Z(\widehat{S})| \le \dim_K V$. -/
theorem card_center_commutatorCover_le_finrank [IsSimpleGroup ↥S]
    (hS : ¬ IsMulCommutative ↥S) :
    Nat.card ↥(Subgroup.center ↥(commutatorCover S)) ≤ Module.finrank K V := by
  have hpos : 0 < Module.finrank K V :=
    lt_of_lt_of_le (by decide) (two_le_finrank_of_not_isMulCommutative S hS)
  have : NeZero (Module.finrank K V) := ⟨hpos.ne'⟩
  have hroot_le := card_rootsOfUnity_finrank_le (K := K) (V := V) hpos
  have hroot_pos : 0 < Nat.card ↥(rootsOfUnity (Module.finrank K V) K) := Nat.card_pos
  exact (Nat.le_of_dvd hroot_pos (card_center_commutatorCover_dvd_rootsOfUnity S hS)).trans hroot_le

end QuasisimpleCover

/-! ## 4. Non-Vacuity Witness: $A_5 \hookrightarrow \mathrm{PGL}_5(\mathbb{Q})$ -/

section Witnesses

private def permToGL (R : Type*) [Semiring R] (n : Type*) :
    Equiv.Perm n →* GeneralLinearGroup R (n → R) where
  toFun σ := _root_.LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.funCongrLeft R R σ⁻¹)
  map_one' := by ext _ _; simp
  map_mul' _ _ := by ext _ _; simp [mul_inv_rev, LinearEquiv.funCongrLeft_apply]

private theorem mk_comp_permToGL_fin_five_injective :
    Function.Injective
      ((mk ℚ (Fin 5 → ℚ)).comp (permToGL ℚ (Fin 5))) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro σ hσ
  have hmem : permToGL ℚ (Fin 5) σ ∈
      LinearMap.GeneralLinearGroup.scalarSubgroup ℚ (Fin 5 → ℚ) := by
    rwa [MonoidHom.mem_ker, MonoidHom.comp_apply, mk_eq_one_iff,
      LinearMap.GeneralLinearGroup.center_eq_scalarSubgroup] at hσ
  obtain ⟨r, hr⟩ := hmem
  have happ (v : Fin 5 → ℚ) (i : Fin 5) : v (σ⁻¹ i) = (r : ℚ) * v i := by
    have h := _root_.LinearMap.congr_fun (congrArg Units.val hr.symm) v
    simpa [permToGL, _root_.LinearMap.GeneralLinearGroup.val_ofLinearEquiv, smul_eq_mul] using
      congrFun h i
  by_contra hne
  have hne' : σ⁻¹ ≠ 1 := inv_ne_one.mpr hne
  obtain ⟨i, hi⟩ : ∃ i : Fin 5, σ⁻¹ i ≠ i := by
    by_contra! hall
    exact hne' (Equiv.ext hall)
  let v : Fin 5 → ℚ := fun j ↦ if j = i then 1 else 0
  have hv_i := happ v i
  simp only [v, hi, ↓reduceIte, mul_one] at hv_i
  exact r.ne_zero hv_i.symm

/-- **Non-vacuity witness**: embedding $A_5$ into $\mathrm{GL}_5(\mathbb{Q})$ via coordinate
permutations yields a finite nonabelian simple subgroup
$S \le \mathrm{PGL}_5(\mathbb{Q})$ whose full projective commutator cover
$\widehat{S} \le \mathrm{GL}_5(\mathbb{Q})$ is finite and quasisimple. -/
theorem exists_simple_noncommutative_quasisimple_commutatorCover :
    ∃ (S : Subgroup (ProjGenLinGroup ℚ (Fin 5 → ℚ))) (_ : Finite ↥S)
      (_ : IsSimpleGroup ↥S),
      ¬ IsMulCommutative ↥S ∧
        Finite ↥(commutatorCover S) ∧ Group.IsQuasisimple ↥(commutatorCover S) := by
  let φ := (mk ℚ (Fin 5 → ℚ)).comp (permToGL ℚ (Fin 5))
  let A := alternatingGroup (Fin 5)
  let S : Subgroup (ProjGenLinGroup ℚ (Fin 5 → ℚ)) := A.map φ
  let e : ↥A ≃* ↥S := Subgroup.equivMapOfInjective A φ mk_comp_permToGL_fin_five_injective
  have : Finite ↥S := Finite.of_equiv ↥A e.toEquiv
  have : IsSimpleGroup ↥A := alternatingGroup.isSimpleGroup (by simp)
  have : IsSimpleGroup ↥S := e.symm.isSimpleGroup
  have : Group.IsPerfect ↥A := ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  have : Group.IsPerfect ↥S := Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective
  have hS : ¬ IsMulCommutative ↥S := Group.IsPerfect.not_isMulCommutative ↥S
  exact ⟨S, inferInstance, inferInstance, hS,
    finite_commutatorCover S hS, isQuasisimple_commutatorCover S hS⟩

end Witnesses

end LinearMap.ProjGenLinGroup

end PaperLib
