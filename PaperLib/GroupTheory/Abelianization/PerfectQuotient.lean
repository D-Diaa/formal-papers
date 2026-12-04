/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.GroupTheory.GroupExtension.UniversalCentralExtension

import PaperLib.Algebra.Module.AbelianSerreClass
import PaperLib.GroupTheory.Abelianization.Basic
import PaperLib.GroupTheory.GroupExtension.StemExtension

/-!
# Low-Degree Integral Group Homology, Perfect Quotients, and Hopf's Schur Multiplier

This module develops low-degree integral group homology $H_1(G; \mathbb{Z}) \simeq^+
G^{\mathrm{ab}}$, invariance of abelianization and $H_1(-; \mathbb{Z})$ under quotients by normal
subgroups inside $[G, G]$ and by normal perfect subgroups, Hopf's Schur multiplier of a universal
central extension together with its Serre finiteness criterion, and the sharpness counterexample
$2\mathbb{Z} \trianglelefteq \mathbb{Z}$. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.GroupTheory.Abelianization.PerfectQuotient.H1TrivialIntAddEquiv`: canonical additive
  equivalence `groupHomology.H1 (Rep.trivial ℤ G ℤ) ≃+ Additive (Group.Abelianization G)`.
* `PaperLib.GroupTheory.Abelianization.PerfectQuotient.plusQuotientH1AddEquiv`: quotient invariance
  `groupHomology.H1 (Rep.trivial ℤ (G ⧸ N) ℤ) ≃+ groupHomology.H1 (Rep.trivial ℤ G ℤ)` for a
  normal perfect subgroup `N ◁ G`.
* `PaperLib.GroupTheory.Abelianization.PerfectQuotient.HopfSchurMultiplier`: abelianization of the
  kernel of the canonical central cover projection over `E`.
* `PaperLib.GroupTheory.Abelianization.PerfectQuotient.centralCoverKerMulEquivHopf`,
  `PaperLib.GroupTheory.Abelianization.PerfectQuotient.universalCentralExtKerMulEquiv`,
  `PaperLib.GroupTheory.Abelianization.PerfectQuotient.kerUniversalCentralExtEquivHopf`,
  `PaperLib.GroupTheory.Abelianization.PerfectQuotient.centralExtKerMulEquiv`: kernel
  identifications for universal central extensions and exact central sequences.
* `PaperLib.GroupTheory.Abelianization.PerfectQuotient.evenMulSubgroup`: the subgroup of even
  elements in `Multiplicative ℤ` (`2ℤ ◁ ℤ`).

## Main results

* `H1TrivialIntAddEquiv_symm_of`, `isPerfect_iff_subsingleton_H1`,
  `bijective_abelianization_map_mk_iff`, `plusQuotientH1AddEquiv`.
* `isUniversalCentralExtension_canonicalCover`, `subsingleton_H1_of_isUniversalCentralExtension`,
  `coe_centralExtKerMulEquiv`, `finite_of_centralExt_exact`.
* `mem_evenMulSubgroup_iff`, `normal_and_not_isPerfect_evenMulSubgroup`,
  `finite_quotient_and_infinite_base_evenMulSubgroup`,
  `isEmpty_evenMulSubgroup_quotient_abelianization_mulEquiv`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer-Verlag, 1976,
  `doi:10.1007/978-1-4684-9327-6`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, `doi:10.1017/cbo9781139644136`.
-/

public section

noncomputable section

open Subgroup
open scoped TensorProduct commutatorElement

namespace PaperLib.GroupTheory.Abelianization.PerfectQuotient

universe u w

/-! ## 1. Poincaré–Hurewicz in Degree 1 and Perfect-Quotient Invariance -/

section DegreeOneAndPerfectQuotients

/-- Canonical degree-`1` integral homology identification
`groupHomology.H1 (Rep.trivial ℤ G ℤ) ≃+ Additive (Group.Abelianization G)`. -/
def H1TrivialIntAddEquiv (G : Type) [Group G] :
    groupHomology.H1 (Rep.trivial ℤ G ℤ) ≃+ Additive (Group.Abelianization G) :=
  (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).trans
    (TensorProduct.rid ℤ (Additive (Group.Abelianization G))).toAddEquiv

/-- Evaluating `(H1TrivialIntAddEquiv G).symm` on an abelianization generator `of g`. -/
@[scoped simp]
theorem H1TrivialIntAddEquiv_symm_of (G : Type) [Group G] (g : G) :
    (H1TrivialIntAddEquiv G).symm (Additive.ofMul (Group.Abelianization.of g)) =
      (groupHomology.H1π (Rep.trivial ℤ G ℤ)).hom
        ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial ℤ G ℤ)).inv.hom
          (Finsupp.single g (1 : ℤ))) := by
  change (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).symm
      (Additive.ofMul (Group.Abelianization.of g) ⊗ₜ[ℤ] (1 : ℤ)) = _
  exact groupHomology.H1AddEquivOfIsTrivial_symm_tmul (Rep.trivial ℤ G ℤ) g (1 : ℤ)

/-- A group `P : Type` is perfect if and only if its first integral homology `H₁(P; ℤ)` is a
subsingleton. -/
theorem isPerfect_iff_subsingleton_H1 (P : Type) [Group P] :
    Group.IsPerfect P ↔ Subsingleton (groupHomology.H1 (Rep.trivial ℤ P ℤ)) := by
  rw [← Abelianization.subsingleton_iff_isPerfect]
  constructor
  · intro _
    exact (H1TrivialIntAddEquiv P).toEquiv.subsingleton
  · intro _
    have hadd : Subsingleton (Additive (Group.Abelianization P)) :=
      (H1TrivialIntAddEquiv P).symm.toEquiv.subsingleton
    exact Additive.ofMul.injective.subsingleton

/-- For a normal subgroup `N ◁ G`, the induced abelianization homomorphism
`Group.Abelianization.map (QuotientGroup.mk' N)` is bijective if and only if `N ≤ commutator G`. -/
theorem bijective_abelianization_map_mk_iff (G : Type u) [Group G] (N : Subgroup G) [N.Normal] :
    Function.Bijective (Group.Abelianization.map (QuotientGroup.mk' N)) ↔
      N ≤ _root_.commutator G := by
  have hsurj : Function.Surjective (Group.Abelianization.map (QuotientGroup.mk' N)) :=
    Abelianization.map_surjective (QuotientGroup.mk'_surjective N)
  constructor
  · intro hbij n hn
    have hinj := (Abelianization.map_injective_iff).mp hbij.1
    apply hinj
    rw [Subgroup.mem_comap, QuotientGroup.coe_mk', (QuotientGroup.eq_one_iff n).mpr hn]
    exact Subgroup.one_mem _
  · intro hle
    refine ⟨(Abelianization.map_injective_iff).mpr ?_, hsurj⟩
    have hcomm : _root_.commutator (G ⧸ N) ≤ (_root_.commutator G).map (QuotientGroup.mk' N) := by
      change ⁅(⊤ : Subgroup (G ⧸ N)), ⊤⁆ ≤ (_root_.commutator G).map (QuotientGroup.mk' N)
      rw [Subgroup.commutator_le]
      rintro q₁ - q₂ -
      obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      refine ⟨⁅x₁, x₂⁆, Subgroup.commutator_mem_commutator (mem_top x₁) (mem_top x₂), ?_⟩
      rfl
    intro g hg
    rw [Subgroup.mem_comap, QuotientGroup.coe_mk'] at hg
    rcases hcomm hg with ⟨c, hc, hcg⟩
    have hinv : c⁻¹ * g ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      change ((QuotientGroup.mk' N) c)⁻¹ * (g : G ⧸ N) = 1
      rw [hcg, inv_mul_cancel]
    have hmul : c * (c⁻¹ * g) = g := by group
    rw [← hmul]
    exact (_root_.commutator G).mul_mem hc (hle hinv)

/-- Quotienting a group `G` by a normal perfect subgroup `N ◁ G` induces an additive isomorphism
`H₁(G ⧸ N; ℤ) ≃+ H₁(G; ℤ)`. -/
def plusQuotientH1AddEquiv (G : Type) [Group G] (N : Subgroup G) [N.Normal] [Group.IsPerfect N] :
    groupHomology.H1 (Rep.trivial ℤ (G ⧸ N) ℤ) ≃+ groupHomology.H1 (Rep.trivial ℤ G ℤ) :=
  have hN : N ≤ _root_.commutator G := by
    intro n hn
    have hn_top : (⟨n, hn⟩ : N) ∈ (⊤ : Subgroup N) := Subgroup.mem_top _
    rw [← Group.IsPerfect.commutator_eq_top (G := N)] at hn_top
    exact Abelianization.commutator_le_comap_commutator N.subtype hn_top
  have hbij : Function.Bijective (Group.Abelianization.map (QuotientGroup.mk' N)) :=
    (bijective_abelianization_map_mk_iff G N).mpr hN
  have eAb : Group.Abelianization (G ⧸ N) ≃* Group.Abelianization G :=
    (MulEquiv.ofBijective (Group.Abelianization.map (QuotientGroup.mk' N)) hbij).symm
  (H1TrivialIntAddEquiv (G ⧸ N)).trans <|
    eAb.toAdditive.trans (H1TrivialIntAddEquiv G).symm

end DegreeOneAndPerfectQuotients

/-! ## 2. Universal Central Extensions and Hopf's Schur Multiplier -/

section UniversalCentralAndHopf

/-- Hopf's Schur multiplier of a group `E`, defined as the abelianization of the kernel of the
canonical central cover projection over `E`. -/
abbrev HopfSchurMultiplier (E : Type u) [Group E] : Type u :=
  Group.Abelianization
    (MonoidHom.CentralCover.projection (FreeGroup.lift (fun x : E ↦ x))).ker

/-- The kernel of the canonical central cover projection over `E` is canonically isomorphic to
`HopfSchurMultiplier E`. -/
def centralCoverKerMulEquivHopf (E : Type u) [Group E] :
    (MonoidHom.CentralCover.projection (FreeGroup.lift (fun x : E ↦ x))).ker ≃*
      HopfSchurMultiplier E :=
  let π := FreeGroup.lift (fun x : E ↦ x)
  have hle : (MonoidHom.CentralCover.projection π).ker ≤ center π.CentralCover :=
    MonoidHom.CentralCover.ker_projection_le_center π
  have : IsMulCommutative (MonoidHom.CentralCover.projection π).ker :=
    ⟨⟨fun a b ↦ Subtype.ext ((mem_center_iff.mp (hle b.2)) a.1)⟩⟩
  MulEquiv.ofBijective Group.Abelianization.of (Abelianization.of_bijective_iff.mpr inferInstance)

/-- When `E` is perfect, the canonical central cover projection over `E` is a universal central
extension. -/
theorem isUniversalCentralExtension_canonicalCover (E : Type u) [Group E] [Group.IsPerfect E] :
    (MonoidHom.CentralCover.projection
      (FreeGroup.lift (fun x : E ↦ x))).IsUniversalCentralExtension.{w} := by
  have hsurj : Function.Surjective (FreeGroup.lift (fun x : E ↦ x)) :=
    fun x ↦ ⟨FreeGroup.of x, congrFun (FreeGroup.lift.left_inv _) x⟩
  exact MonoidHom.CentralCover.isUniversalCentralExtension_projection _ hsurj

/-- Any two universal central extensions of a group `E` in a common universe `u` have canonically
isomorphic kernels. -/
def universalCentralExtKerMulEquiv {St U E : Type u} [Group St] [Group U] [Group E]
    {p : St →* E} {q : U →* E}
    (hp : p.IsUniversalCentralExtension.{u}) (hq : q.IsUniversalCentralExtension.{u}) :
    p.ker ≃* q.ker :=
  let e : St ≃* U := hp.mulEquiv hq
  { toFun x := ⟨e x.1, by
      rw [MonoidHom.mem_ker]
      have hcomp : q (e x.1) = p x.1 := DFunLike.congr_fun (hp.comp_mulEquiv hq) x.1
      rw [hcomp, MonoidHom.mem_ker.mp x.2]⟩
    invFun y := ⟨e.symm y.1, by
      rw [MonoidHom.mem_ker, hp.mulEquiv_symm hq]
      have hcomp : p (hq.mulEquiv hp y.1) = q y.1 := DFunLike.congr_fun (hq.comp_mulEquiv hp) y.1
      rw [hcomp, MonoidHom.mem_ker.mp y.2]⟩
    left_inv x := Subtype.ext (e.left_inv x.1)
    right_inv y := Subtype.ext (e.right_inv y.1)
    map_mul' x₁ x₂ := Subtype.ext (e.map_mul x₁.1 x₂.1) }

/-- For a perfect group `E` and any universal central extension `p : St →* E` in universe `u`,
`p.ker` is isomorphic to `HopfSchurMultiplier E`. -/
def kerUniversalCentralExtEquivHopf {St E : Type u} [Group St] [Group E] [Group.IsPerfect E]
    {p : St →* E} (hp : p.IsUniversalCentralExtension.{u}) :
    p.ker ≃* HopfSchurMultiplier E :=
  (universalCentralExtKerMulEquiv hp (isUniversalCentralExtension_canonicalCover.{u, u} E)).trans
    (centralCoverKerMulEquivHopf E)

/-- The total group `St` of any universal central extension `p : St →* E` has trivial first
integral homology `H₁(St; ℤ)`. -/
theorem subsingleton_H1_of_isUniversalCentralExtension {St E : Type} [Group St] [Group E]
    {p : St →* E} (hp : p.IsUniversalCentralExtension.{0}) :
    Subsingleton (groupHomology.H1 (Rep.trivial ℤ St ℤ)) :=
  have : Group.IsPerfect St := hp.isPerfect
  (isPerfect_iff_subsingleton_H1 St).mp inferInstance

/-- Given an exact pair `K₂ →[ι] St →[p] E` (`ι` injective with `ι.range = p.ker`), `K₂` is
canonically isomorphic to `p.ker`. -/
def centralExtKerMulEquiv {K₂ St E : Type*} [CommGroup K₂] [Group St] [Group E]
    {ι : K₂ →* St} {p : St →* E} (hι : Function.Injective ι) (hex : ι.range = p.ker) :
    K₂ ≃* p.ker :=
  MulEquiv.ofBijective
    (ι.codRestrict p.ker fun k ↦ hex ▸ ⟨k, rfl⟩)
    ⟨fun _ _ h ↦ hι (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      rw [← hex] at hy
      rcases hy with ⟨k, rfl⟩
      exact ⟨k, rfl⟩⟩

/-- Coercing `centralExtKerMulEquiv hι hex k` into `St` yields `ι k`. -/
@[scoped simp]
theorem coe_centralExtKerMulEquiv {K₂ St E : Type*} [CommGroup K₂] [Group St] [Group E]
    {ι : K₂ →* St} {p : St →* E} (hι : Function.Injective ι) (hex : ι.range = p.ker) (k : K₂) :
    ((centralExtKerMulEquiv hι hex k : p.ker) : St) = ι k := by
  rw [centralExtKerMulEquiv]
  rfl

/-- **Serre finiteness criterion for central extensions**: if `K₂ →[ι] St →[p] E` is exact at
`St` with `ι` injective and `p` a universal central extension of a perfect group `E` whose Hopf
Schur multiplier is finitely generated over `ℤ`, and if `ℚ ⊗[ℤ] Additive K₂` vanishes, then `K₂`
is finite. -/
theorem finite_of_centralExt_exact {K₂ St E : Type u} [CommGroup K₂] [Group St] [Group E]
    [Group.IsPerfect E] {ι : K₂ →* St} {p : St →* E} (hp : p.IsUniversalCentralExtension.{u})
    (hι : Function.Injective ι) (hex : ι.range = p.ker)
    (hH2_fg : Module.Finite ℤ (Additive (HopfSchurMultiplier E)))
    (hrat : Subsingleton (ℚ ⊗[ℤ] Additive K₂)) :
    Finite K₂ := by
  let eMul : K₂ ≃* HopfSchurMultiplier E :=
    (centralExtKerMulEquiv hι hex).trans (kerUniversalCentralExtEquivHopf hp)
  let eLin : Additive K₂ ≃ₗ[ℤ] Additive (HopfSchurMultiplier E) :=
    { eMul.toAdditive.toAddMonoidHom.toIntLinearMap with
      invFun := eMul.toAdditive.symm
      left_inv := fun x ↦ eMul.toAdditive.left_inv x
      right_inv := fun y ↦ eMul.toAdditive.right_inv y }
  have hfg : Module.Finite ℤ (Additive K₂) := (Module.Finite.equiv_iff eLin).mpr hH2_fg
  have hfinAdd : Finite (Additive K₂) :=
    PaperLib.Algebra.Module.AbelianSerreClass.finite_iff_fg_and_subsingleton_ratTensor.mpr
      ⟨hfg, hrat⟩
  exact Finite.of_equiv (Additive K₂) Additive.toMul

end UniversalCentralAndHopf

/-! ## 3. Sharpness Counterexample: `2ℤ ◁ ℤ` -/

section SharpnessCounterexample

/-- The subgroup of `Multiplicative ℤ` corresponding to `2ℤ ≤ ℤ`. -/
def evenMulSubgroup : Subgroup (Multiplicative ℤ) where
  carrier := {x | Even (Multiplicative.toAdd x)}
  one_mem' := ⟨0, rfl⟩
  mul_mem' ha hb := by change Even (Multiplicative.toAdd (_ * _)); rw [toAdd_mul]; exact ha.add hb
  inv_mem' ha := by change Even (Multiplicative.toAdd _⁻¹); rw [toAdd_inv]; exact ha.neg

/-- Membership characterization for `evenMulSubgroup`. -/
@[scoped simp]
theorem mem_evenMulSubgroup_iff (x : Multiplicative ℤ) :
    x ∈ evenMulSubgroup ↔ Even (Multiplicative.toAdd x) :=
  Iff.rfl

/-- `evenMulSubgroup` is normal in `Multiplicative ℤ` but is not perfect. -/
theorem normal_and_not_isPerfect_evenMulSubgroup :
    evenMulSubgroup.Normal ∧ ¬ Group.IsPerfect evenMulSubgroup := by
  refine ⟨inferInstance, fun hperf ↦ ?_⟩
  have : Subsingleton evenMulSubgroup := by
    rw [← Abelianization.subsingleton_iff_isPerfect] at hperf
    exact (Abelianization.of_bijective_iff.mpr inferInstance).injective.subsingleton
  have hne : (⟨Multiplicative.ofAdd 2, ⟨1, rfl⟩⟩ : evenMulSubgroup) ≠ 1 := by
    intro h
    have hval := congrArg (fun z : evenMulSubgroup ↦ Multiplicative.toAdd z.1) h
    simp at hval
  exact hne (Subsingleton.elim _ _)

/-- `(Multiplicative ℤ ⧸ evenMulSubgroup)ᵃᵇ` is finite, whereas `(Multiplicative ℤ)ᵃᵇ` is
infinite. -/
theorem finite_quotient_and_infinite_base_evenMulSubgroup :
    Finite (Group.Abelianization (Multiplicative ℤ ⧸ evenMulSubgroup)) ∧
      ¬ Finite (Group.Abelianization (Multiplicative ℤ)) := by
  have hq : Finite (Multiplicative ℤ ⧸ evenMulSubgroup) := by
    let f : Bool → Multiplicative ℤ ⧸ evenMulSubgroup := fun b ↦
      if b then 1 else QuotientGroup.mk (Multiplicative.ofAdd 1)
    refine Finite.of_surjective f fun q ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rcases Int.even_or_odd (Multiplicative.toAdd x) with hx | ⟨k, hk⟩
    · refine ⟨true, ?_⟩
      change (1 : Multiplicative ℤ ⧸ evenMulSubgroup) = QuotientGroup.mk x
      rw [eq_comm, QuotientGroup.eq_one_iff, mem_evenMulSubgroup_iff]
      exact hx
    · refine ⟨false, ?_⟩
      change QuotientGroup.mk (Multiplicative.ofAdd 1) = QuotientGroup.mk x
      rw [eq_comm, QuotientGroup.eq, mem_evenMulSubgroup_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd]
      refine ⟨-k, ?_⟩
      omega
  refine ⟨Finite.of_surjective _ Abelianization.of_surjective, fun hfin ↦ ?_⟩
  have hbij : Function.Bijective
      (Group.Abelianization.of : Multiplicative ℤ →* Group.Abelianization (Multiplicative ℤ)) :=
    Abelianization.of_bijective_iff.mpr inferInstance
  have hZ : Finite ℤ := Finite.of_equiv _
    (Additive.ofMul.symm.trans (Equiv.ofBijective _ hbij).symm)
  exact not_finite ℤ

/-- Because `evenMulSubgroup` is not perfect, neither the abelianizations nor the first integral
homology groups of `Multiplicative ℤ ⧸ evenMulSubgroup` and `Multiplicative ℤ` are isomorphic. -/
theorem isEmpty_evenMulSubgroup_quotient_abelianization_mulEquiv :
    IsEmpty (Group.Abelianization (Multiplicative ℤ ⧸ evenMulSubgroup) ≃*
        Group.Abelianization (Multiplicative ℤ)) ∧
      IsEmpty (groupHomology.H1 (Rep.trivial ℤ (Multiplicative ℤ ⧸ evenMulSubgroup) ℤ) ≃+
        groupHomology.H1 (Rep.trivial ℤ (Multiplicative ℤ) ℤ)) := by
  obtain ⟨hq, hinf⟩ := finite_quotient_and_infinite_base_evenMulSubgroup
  refine ⟨⟨fun e ↦ hinf (Finite.of_equiv _ e.toEquiv)⟩, ⟨fun e ↦ ?_⟩⟩
  have eAb : Additive (Group.Abelianization (Multiplicative ℤ ⧸ evenMulSubgroup)) ≃+
      Additive (Group.Abelianization (Multiplicative ℤ)) :=
    (H1TrivialIntAddEquiv (Multiplicative ℤ ⧸ evenMulSubgroup)).symm.trans <|
      e.trans (H1TrivialIntAddEquiv (Multiplicative ℤ))
  exact hinf (Finite.of_equiv _ eAb.toEquiv)

end SharpnessCounterexample

end PaperLib.GroupTheory.Abelianization.PerfectQuotient
