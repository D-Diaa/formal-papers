/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Geometric.WreathProduct.ICC
public import PaperLib.GroupTheory.Nilpotent.LocallyNilpotent
public import PaperLib.GroupTheory.Solvable.DerivedLength

import PaperLib.GroupTheory.Growth.Exponential
import PaperLib.GroupTheory.QuotientGroup.CentralQuotient

/-!
# Torsion-Free Central Quotients, FC-Centers, and Hall's Maximal Condition on Normal Subgroups

This module develops reusable structure theory for infinite locally nilpotent, FC-central, and
finitely generated metabelian groups, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Torsion-free locally nilpotent central quotients (Robinson 5.2.19)**:
   Power-saturation of arbitrary subset centralizers `Subgroup.powSaturated_centralizer` and centers
   `Subgroup.powSaturated_center` in torsion-free locally nilpotent groups, torsion-freeness of the
   central quotient `G ⧸ Subgroup.center G` and upper central quotients
   `G ⧸ Subgroup.upperCentralSeries G k`, and commutativity of any torsion-free locally nilpotent
   group whose central quotient is locally finite or periodic.
2. **FC-center functoriality, finite-index centralizers, and torsion-free commutativity
   (Robinson 14.5.9 / B. H. Neumann)**:
   Pullback and pushforward inclusions for `Group.fcCenter`, idempotence
   `Group.fcCenter ↥(Group.fcCenter G) = ⊤`, finite index of `Subgroup.centralizer (A : Set G)` for
   any finitely generated subgroup `A ≤ Group.fcCenter G`, periodicity of the derived subgroup of
   any FC-group via Schur's theorem, and commutativity `Group.instIsMulCommutativeFCCenter` of
   `Group.fcCenter G` for every torsion-free group `G`.
3. **Philip Hall's maximal condition on normal subgroups (`Group.HasMaxNormal`, P. Hall 1954)**:
   Ascending chain condition `Group.HasMaxNormal` on `{N : Subgroup G // N.Normal}`, equivalence
   with finite normal generation `Group.hasMaxNormal_iff_forall_normal_exists_finset_normalClosure`,
   surjective and quotient permanence, finite generation of `Group.fcCenter G` under
   `Group.HasMaxNormal G`, and Philip Hall's theorem `Group.instHasMaxNormalOfFGOfIsMetabelian`
   proved via Hilbert's Basis Theorem on `MonoidAlgebra ℤ (G ⧸ _root_.commutator G)`.
4. **Wreath-product permanence and `[Nontrivial]` sharpness witnesses**:
   Metabelianity of `RestrictedWreathProduct A Γ I` for commutative `A` and `Γ`, finite generation
   of `StandardRestrictedWreathProduct A Γ` for finitely generated `A` and `Γ`, the positive
   lamplighter witness `(ℤ/2ℤ) ≀ ℤ` (`HasMaxNormal` with non-finitely-generated normal base
   subgroup), and the negative witness `RestrictedBase (Multiplicative ℤ) ℕ` (commutative and
   torsion-free, hence metabelian, yet failing `HasMaxNormal`).

## Main definitions

- `Group.HasMaxNormal`: maximal condition (ascending chain condition) on normal subgroups of `G`.

## Main results

- `Subgroup.powSaturated_centralizer`, `Subgroup.powSaturated_center`,
  `Group.instIsMulTorsionFreeQuotientCenter`,
  `Group.instIsMulTorsionFreeQuotientUpperCentralSeries`,
  `Group.center_eq_top_of_isLocallyNilpotent_of_isMulTorsion_quotient_center`,
  `Group.isMulCommutative_of_isLocallyNilpotent_of_isMulTorsion_quotient_center`,
  `Group.isMulCommutative_of_isLocallyNilpotent_of_isLocallyFinite_quotient_center`
- `Group.comap_fcCenter_le_of_injective`, `Group.subgroupOf_fcCenter_le`,
  `Group.fcCenter_fcCenter_eq_top`, `Group.map_fcCenter_le_of_surjective`,
  `Group.centralizer_finiteIndex_of_finite_of_subset_fcCenter`,
  `Group.centralizer_finiteIndex_of_fg_of_le_fcCenter`,
  `Group.isMulTorsion_commutator_of_fcCenter_eq_top`,
  `Group.isMulCommutative_of_fcCenter_eq_top`, `Group.instIsMulCommutativeFCCenter`
- `Group.hasMaxNormal_iff`,
  `Group.hasMaxNormal_iff_forall_normal_exists_finset_normalClosure`,
  `Group.HasMaxNormal.exists_finset_normalClosure`,
  `Group.HasMaxNormal.of_surjective`, `Group.HasMaxNormal.quotient`, `MulEquiv.hasMaxNormal_iff`,
  `Group.instHasMaxNormalOfFinite`,
  `Group.fg_fcCenter_of_hasMaxNormal`, `Group.centralizer_fcCenter_finiteIndex_of_hasMaxNormal`
- `Subgroup.commutator_eq_normalClosure_image_commutatorElement`,
  `Group.instHasMaxNormalOfFGOfIsMetabelian`, `Group.instFGFCCenterOfFGOfIsMetabelian`,
  `Group.centralizer_fcCenter_finiteIndex_of_fg_of_isMetabelian`,
  `Group.hasMaxNormal_iff_fg_of_isMulCommutative`
- `RestrictedWreathProduct.instIsMetabelian`,
  `RestrictedBase.instIsMulCommutative`, `RestrictedBase.instIsMulTorsionFree`,
  `RestrictedBase.not_hasMaxNormal`,
  `RestrictedWreathProduct.not_fg_range_inl`,
  `StandardRestrictedWreathProduct.lamplighter_hasMaxNormal_and_not_fg_base`,
  `RestrictedBase.multiplicativeInt_nat_not_hasMaxNormal_witness`

## References

- P. Hall, *Finiteness conditions for soluble groups*, Proc. London Math. Soc. (3) **4** (1954),
  419–436, doi:10.1112/plms/s3-4.1.419.
- J. C. Lennox and D. J. S. Robinson, *The Theory of Infinite Soluble Groups*, Oxford University
  Press, 2004, ISBN 9780198507284, doi:10.1093/acprof:oso/9780198507284.001.0001.
- B. H. Neumann, *Groups with finite classes of conjugate elements*, Proc. London Math. Soc. (3)
  **1** (1951), 178–187, doi:10.1112/plms/s3-1.1.178.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics,
  vol. 80, Springer, 1996, Sections 5.2.19 and 14.5.9, ISBN 9781461264439,
  doi:10.1007/978-1-4419-8594-1.
-/

public section

open scoped commutatorElement IsMulCommutative

/-! ### 1. Torsion-Free Locally Nilpotent Central Quotients (Robinson 5.2.19) -/

namespace Subgroup

section CentralizerSaturation

variable {G : Type*} [Group G] [Group.IsLocallyNilpotent G] [IsMulTorsionFree G]

/-- In a torsion-free locally nilpotent group `G`, the centralizer `Subgroup.centralizer S` of any
subset `S : Set G` is power-saturated. -/
theorem powSaturated_centralizer (S : Set G) :
    (Subgroup.centralizer S).toSubmonoid.PowSaturated := by
  rw [Submonoid.powSaturated_iff_npow]
  intro n g hgn
  by_cases hn : n = 0
  · exact Or.inl hn
  · right
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    exact Subgroup.mem_centralizer_iff.mpr fun s hs ↦
      (Group.commute_of_commute_pow_of_isLocallyNilpotent hn_pos
        (Subgroup.mem_centralizer_iff.mp hgn s hs)).eq

/-- In a torsion-free locally nilpotent group `G`, the center `Subgroup.center G` is
power-saturated. -/
theorem powSaturated_center : (Subgroup.center G).toSubmonoid.PowSaturated := by
  rw [← Subgroup.centralizer_univ]
  exact powSaturated_centralizer Set.univ

end CentralizerSaturation

end Subgroup

namespace Group

section TorsionFreeCentralQuotient

variable {G : Type*} [Group G] [Group.IsLocallyNilpotent G] [IsMulTorsionFree G]

/-- **Robinson 5.2.19**: if `G` is a torsion-free locally nilpotent group, then its central
quotient `G ⧸ Subgroup.center G` is torsion-free. -/
instance instIsMulTorsionFreeQuotientCenter :
    IsMulTorsionFree (G ⧸ Subgroup.center G) :=
  QuotientGroup.isMulTorsionFree_iff_powSaturated.mpr Subgroup.powSaturated_center

/-- Every quotient `G ⧸ Subgroup.upperCentralSeries G k` of a torsion-free locally nilpotent group
`G` by a term of its upper central series is torsion-free. -/
instance instIsMulTorsionFreeQuotientUpperCentralSeries (k : ℕ) :
    IsMulTorsionFree (G ⧸ Subgroup.upperCentralSeries G k) := by
  induction k with
  | zero =>
    have hbot : Subgroup.upperCentralSeries G 0 = ⊥ := Subgroup.upperCentralSeries_zero G
    exact QuotientGroup.isMulTorsionFree_iff_powSaturated.mpr
      (hbot ▸ Subgroup.powSaturated_bot_iff_isMulTorsionFree.mpr ‹_›)
  | succ k ih =>
    set Zk := Subgroup.upperCentralSeries G k
    have hcomap : Subgroup.upperCentralSeries G (k + 1) =
        (Subgroup.center (G ⧸ Zk)).comap (QuotientGroup.mk' Zk) := by
      ext g
      rw [Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.mem_comap, Subgroup.mem_center_iff]
      refine ⟨fun hg q ↦ ?_, fun hg y ↦ ?_⟩
      · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
        apply (commutatorElement_eq_one_iff_mul_comm.mp ?_).symm
        rw [← QuotientGroup.mk'_apply Zk y, ← map_commutatorElement (QuotientGroup.mk' Zk),
          QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact hg y
      · rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
          commutatorElement_eq_one_iff_mul_comm]
        exact (hg (y : G ⧸ Zk)).symm
    have hpow_Z : (Subgroup.center (G ⧸ Zk)).toSubmonoid.PowSaturated :=
      @Subgroup.powSaturated_center (G ⧸ Zk) _ inferInstance ih
    exact QuotientGroup.isMulTorsionFree_iff_powSaturated.mpr
      (hcomap ▸ (QuotientGroup.powSaturated_comap_mk'_iff.mpr hpow_Z))

/-- If `G` is a torsion-free locally nilpotent group whose central quotient `G ⧸ Subgroup.center G`
is periodic (`IsMulTorsion`), then `Subgroup.center G = ⊤`. -/
theorem center_eq_top_of_isLocallyNilpotent_of_isMulTorsion_quotient_center
    (htor : IsMulTorsion (G ⧸ Subgroup.center G)) : Subgroup.center G = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [← QuotientGroup.eq_one_iff]
  exact isMulTorsionFree_iff_forall_isOfFinOrder.mp inferInstance (g : G ⧸ Subgroup.center G)
    (htor (g : G ⧸ Subgroup.center G))

/-- If `G` is a torsion-free locally nilpotent group whose central quotient `G ⧸ Subgroup.center G`
is periodic (`IsMulTorsion`), then `G` is commutative. -/
theorem isMulCommutative_of_isLocallyNilpotent_of_isMulTorsion_quotient_center
    (htor : IsMulTorsion (G ⧸ Subgroup.center G)) : IsMulCommutative G := by
  have hZ := center_eq_top_of_isLocallyNilpotent_of_isMulTorsion_quotient_center htor
  exact ⟨⟨fun x y ↦ Subgroup.mem_center_iff.mp (hZ ▸ Subgroup.mem_top y) x⟩⟩

/-- If `G` is a torsion-free locally nilpotent group whose central quotient `G ⧸ Subgroup.center G`
is locally finite, then `G` is commutative. -/
theorem isMulCommutative_of_isLocallyNilpotent_of_isLocallyFinite_quotient_center
    [TauCeti.Group.IsLocallyFinite (G ⧸ Subgroup.center G)] : IsMulCommutative G :=
  isMulCommutative_of_isLocallyNilpotent_of_isMulTorsion_quotient_center
    TauCeti.Group.IsLocallyFinite.isMulTorsion

end TorsionFreeCentralQuotient

/-! ### 2. FC-Center Centralizers and Torsion-Free Commutativity (Robinson 14.5.9) -/

section FCCenter

/-- Pulling back `Group.fcCenter G` along an injective homomorphism `f : K →* G` lands inside
`Group.fcCenter K`. -/
theorem comap_fcCenter_le_of_injective {K G : Type*} [Group K] [Group G] {f : K →* G}
    (hf : Function.Injective f) : (fcCenter G).comap f ≤ fcCenter K := by
  intro x hx
  rw [Subgroup.mem_comap, mem_fcCenter_iff] at hx
  rw [mem_fcCenter_iff]
  have hsub : f '' conjugatesOf x ⊆ conjugatesOf (f x) := by
    rintro _ ⟨y, hy, rfl⟩
    rcases isConj_iff.mp hy with ⟨c, rfl⟩
    exact isConj_iff.mpr ⟨f c, by simp⟩
  exact (hx.subset hsub).of_finite_image hf.injOn

/-- Intersecting `Group.fcCenter G` with any subgroup `H : Subgroup G` lands inside
`Group.fcCenter H`. -/
theorem subgroupOf_fcCenter_le {G : Type*} [Group G] (H : Subgroup G) :
    (fcCenter G).subgroupOf H ≤ fcCenter H :=
  comap_fcCenter_le_of_injective H.subtype_injective

/-- The FC-center of `↥(Group.fcCenter G)` is the whole group `⊤`. -/
@[simp, grind =]
theorem fcCenter_fcCenter_eq_top (G : Type*) [Group G] :
    fcCenter ↥(fcCenter G) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact subgroupOf_fcCenter_le (fcCenter G) x.2

/-- Pushing `Group.fcCenter G` forward along a surjective homomorphism `f : G →* Q` lands inside
`Group.fcCenter Q`. -/
theorem map_fcCenter_le_of_surjective {G Q : Type*} [Group G] [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) : (fcCenter G).map f ≤ fcCenter Q := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : (conjugatesOf x).Finite := mem_fcCenter_iff.mp hx
  rw [mem_fcCenter_iff]
  refine (hx'.image f).subset fun y hy ↦ ?_
  rcases isConj_iff.mp hy with ⟨q, rfl⟩
  obtain ⟨g, rfl⟩ := hf q
  exact ⟨g * x * g⁻¹, isConj_iff.mpr ⟨g, rfl⟩, by simp⟩

/-- If `S : Set G` is a finite subset contained in `Group.fcCenter G`, then `Subgroup.centralizer S`
has finite index in `G`. -/
theorem centralizer_finiteIndex_of_finite_of_subset_fcCenter {G : Type*} [Group G]
    {S : Set G} (hS : S.Finite) (hsub : S ⊆ fcCenter G) :
    (Subgroup.centralizer S).FiniteIndex := by
  classical
  let F : Finset G := hS.toFinset
  have hF : (F : Set G) = S := hS.coe_toFinset
  rw [← hF, Subgroup.centralizer_eq_iInf]
  change (⨅ s ∈ F, Subgroup.centralizer ({s} : Set G)).FiniteIndex
  exact Subgroup.finiteIndex_iInf' (fun s ↦ Subgroup.centralizer ({s} : Set G)) fun s hs ↦
    (mem_fcCenter_iff_centralizer_finiteIndex (H := G)).mp (hsub (hF ▸ hs))

/-- If `A : Subgroup G` is finitely generated and contained in `Group.fcCenter G`, then
`Subgroup.centralizer (A : Set G)` has finite index in `G`. -/
theorem centralizer_finiteIndex_of_fg_of_le_fcCenter {G : Type*} [Group G]
    {A : Subgroup G} [Group.FG A] (hA : A ≤ fcCenter G) :
    (Subgroup.centralizer (A : Set G)).FiniteIndex := by
  obtain ⟨S, hS, hS_fin⟩ := (Subgroup.fg_iff A).mp ((Group.fg_iff_subgroup_fg A).mp ‹_›)
  have hsub : S ⊆ fcCenter G := fun s hs ↦ hA (hS ▸ Subgroup.subset_closure hs)
  rw [← hS, Subgroup.centralizer_closure]
  exact centralizer_finiteIndex_of_finite_of_subset_fcCenter hS_fin hsub

/-- **B. H. Neumann's Commutator Periodicity Theorem (Robinson 14.5.9)**: in any FC-group `G`
(`Group.fcCenter G = ⊤`), every element of the derived subgroup `_root_.commutator G` has finite
order. -/
theorem isMulTorsion_commutator_of_fcCenter_eq_top {G : Type*} [Group G]
    (hfc : fcCenter G = ⊤) : IsMulTorsion ↥(_root_.commutator G) := by
  -- Step 1: Every element of `[G, G]` lies in `[K, K]` for some finitely generated `K ≤ G`.
  have hex_fin : ∀ z ∈ _root_.commutator G, ∃ S : Finset G,
      z ∈ (_root_.commutator (Subgroup.closure (S : Set G))).map
        (Subgroup.closure (S : Set G)).subtype := by
    intro z hz
    rw [commutator_eq_closure] at hz
    classical
    induction hz using Subgroup.closure_induction with
    | mem c hc =>
      obtain ⟨x, y, rfl⟩ := hc
      refine ⟨{x, y}, ?_⟩
      have hxK : x ∈ Subgroup.closure (({x, y} : Finset G) : Set G) :=
        Subgroup.subset_closure (by simp)
      have hyK : y ∈ Subgroup.closure (({x, y} : Finset G) : Set G) :=
        Subgroup.subset_closure (by simp)
      let xK : Subgroup.closure (({x, y} : Finset G) : Set G) := ⟨x, hxK⟩
      let yK : Subgroup.closure (({x, y} : Finset G) : Set G) := ⟨y, hyK⟩
      exact Subgroup.mem_map.mpr ⟨⁅xK, yK⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top xK) (Subgroup.mem_top yK), rfl⟩
    | one => exact ⟨∅, one_mem _⟩
    | mul u v _ _ ih₁ ih₂ =>
      obtain ⟨S₁, hu⟩ := ih₁
      obtain ⟨S₂, hv⟩ := ih₂
      refine ⟨S₁ ∪ S₂, ?_⟩
      let inc₁ := Subgroup.inclusion (Subgroup.closure_mono
        (Finset.coe_subset.mpr Finset.subset_union_left : (S₁ : Set G) ⊆ ↑(S₁ ∪ S₂)))
      let inc₂ := Subgroup.inclusion (Subgroup.closure_mono
        (Finset.coe_subset.mpr Finset.subset_union_right : (S₂ : Set G) ⊆ ↑(S₁ ∪ S₂)))
      obtain ⟨u₁, hu₁, rfl⟩ := Subgroup.mem_map.mp hu
      obtain ⟨v₁, hv₁, rfl⟩ := Subgroup.mem_map.mp hv
      have hu' : inc₁ u₁ ∈ _root_.commutator (Subgroup.closure (↑(S₁ ∪ S₂) : Set G)) := by
        rw [_root_.commutator_def] at hu₁ ⊢
        exact Subgroup.map_commutator (⊤ : Subgroup _) (⊤ : Subgroup _) inc₁ ▸
          Subgroup.mem_map_of_mem inc₁ hu₁ |> Subgroup.commutator_mono le_top le_top
      have hv' : inc₂ v₁ ∈ _root_.commutator (Subgroup.closure (↑(S₁ ∪ S₂) : Set G)) := by
        rw [_root_.commutator_def] at hv₁ ⊢
        exact Subgroup.map_commutator (⊤ : Subgroup _) (⊤ : Subgroup _) inc₂ ▸
          Subgroup.mem_map_of_mem inc₂ hv₁ |> Subgroup.commutator_mono le_top le_top
      exact Subgroup.mem_map.mpr ⟨inc₁ u₁ * inc₂ v₁, mul_mem hu' hv', rfl⟩
    | inv u _ ih =>
      obtain ⟨S, hu⟩ := ih
      exact ⟨S, inv_mem hu⟩
  -- Step 2: Apply Schur's theorem to `K`, whose center has finite index since `K` is FG FC.
  rintro ⟨z, hz⟩
  obtain ⟨S, hzS⟩ := hex_fin z hz
  let K : Subgroup G := Subgroup.closure (S : Set G)
  have hfcK : (⊤ : Subgroup K) ≤ fcCenter K := by
    refine le_trans ?_ (subgroupOf_fcCenter_le K)
    rw [hfc]
    exact fun _ _ ↦ Subgroup.mem_top _
  have : Group.FG ↥(⊤ : Subgroup K) :=
    IsMulFG.of_surjective Subgroup.topEquiv.symm Subgroup.topEquiv.symm.surjective
  have : (Subgroup.center K).FiniteIndex := by
    rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top]
    exact centralizer_finiteIndex_of_fg_of_le_fcCenter hfcK
  have : Finite (K ⧸ Subgroup.center K) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite ↥(_root_.commutator K) := inferInstance
  obtain ⟨u, huK, rfl⟩ := Subgroup.mem_map.mp hzS
  have hfin_u : IsOfFinOrder (⟨u, huK⟩ : _root_.commutator K) := isOfFinOrder_of_finite _
  have hfin_K : IsOfFinOrder u := Submonoid.isOfFinOrder_coe.mpr hfin_u
  have hfin_G : IsOfFinOrder (u : G) := Submonoid.isOfFinOrder_coe.mpr hfin_K
  exact Submonoid.isOfFinOrder_coe.mp hfin_G

/-- Every torsion-free FC-group (`Group.fcCenter G = ⊤`) is commutative. -/
theorem isMulCommutative_of_fcCenter_eq_top {G : Type*} [Group G] [IsMulTorsionFree G]
    (hfc : fcCenter G = ⊤) : IsMulCommutative G := by
  have htor := isMulTorsion_commutator_of_fcCenter_eq_top hfc
  have hbot : _root_.commutator G = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hfin : IsOfFinOrder x := Submonoid.isOfFinOrder_coe.mpr (htor ⟨x, hx⟩)
    exact Subgroup.mem_bot.mpr (isMulTorsionFree_iff_forall_isOfFinOrder.mp inferInstance x hfin)
  rwa [← commutator_eq_bot_iff]

/-- **Robinson 14.5.9**: for every torsion-free group `G`, the FC-center `↥(Group.fcCenter G)` is
commutative. -/
instance instIsMulCommutativeFCCenter {G : Type*} [Group G] [IsMulTorsionFree G] :
    IsMulCommutative ↥(fcCenter G) := by
  have : IsMulTorsionFree ↥(fcCenter G) :=
    isMulTorsionFree_iff_forall_isOfFinOrder.mpr fun x hx ↦
      Subtype.ext (isMulTorsionFree_iff_forall_isOfFinOrder.mp inferInstance x.1
        (Submonoid.isOfFinOrder_coe.mpr hx))
  exact isMulCommutative_of_fcCenter_eq_top (fcCenter_fcCenter_eq_top G)

end FCCenter

/-! ### 3. Maximal Condition on Normal Subgroups (`Group.HasMaxNormal`) and FC-Center FG -/

/-- A group `G` satisfies the **maximal condition on normal subgroups** (`Group.HasMaxNormal G`)
if the poset `{N : Subgroup G // N.Normal}` of normal subgroups of `G` satisfies the ascending
chain condition (`WellFoundedGT`). -/
@[mk_iff]
class HasMaxNormal (G : Type*) [Group G] : Prop where
  /-- Well-foundedness of strict containment `>` on normal subgroups of `G`. -/
  wellFoundedGT_normal : WellFoundedGT {N : Subgroup G // N.Normal}

attribute [instance] HasMaxNormal.wellFoundedGT_normal

section HasMaxNormalBasic

/-- `Group.HasMaxNormal G` holds iff every normal subgroup `N` of `G` is the normal closure in `G`
of a finite subset `S : Finset G` contained in `N`. -/
theorem hasMaxNormal_iff_forall_normal_exists_finset_normalClosure {G : Type*} [Group G] :
    HasMaxNormal G ↔
      ∀ (N : Subgroup G) [N.Normal],
        ∃ S : Finset G, (S : Set G) ⊆ N ∧ Subgroup.normalClosure (S : Set G) = N := by
  constructor
  · intro hG N hN
    classical
    let 𝒜 : Set {K : Subgroup G // K.Normal} :=
      {K | K.1 ≤ N ∧ ∃ S : Finset G, (S : Set G) ⊆ N ∧ Subgroup.normalClosure (S : Set G) = K.1}
    have h𝒜_ne : 𝒜.Nonempty :=
      ⟨⟨⊥, inferInstance⟩, bot_le, ∅, by simp, by simp [Subgroup.normalClosure_empty]⟩
    obtain ⟨M, hM_max⟩ := hG.wellFoundedGT_normal.exists_maximal 𝒜 h𝒜_ne
    obtain ⟨hMN, S, hSN, hSM⟩ := hM_max.prop
    refine ⟨S, hSN, hSM.trans (le_antisymm hMN fun x hx ↦ ?_)⟩
    by_contra hxM
    let S' : Finset G := insert x S
    have hS'N : (S' : Set G) ⊆ N := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hx hSN
    let M' : {K : Subgroup G // K.Normal} :=
      ⟨Subgroup.normalClosure (S' : Set G), Subgroup.normalClosure_normal⟩
    have hM'A : M' ∈ 𝒜 := ⟨Subgroup.normalClosure_le_normal hS'N, S', hS'N, rfl⟩
    have hle : M ≤ M' := by
      change M.1 ≤ M'.1
      rw [← hSM]
      exact Subgroup.normalClosure_mono (Finset.subset_insert x S)
    have heq : M = M' := hM_max.eq_of_le hM'A hle
    have hxM' : x ∈ M'.1 :=
      Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_insert_self x S))
    exact hxM (congrArg Subtype.val heq ▸ hxM')
  · intro h
    rw [hasMaxNormal_iff, wellFoundedGT_iff_monotone_chain_condition]
    intro a
    classical
    let U : Subgroup G := ⨆ k : ℕ, (a k).1
    have : ∀ k : ℕ, ((a k).1).Normal := fun k ↦ (a k).2
    obtain ⟨S, hSU, hS_nc⟩ := h U
    have hdir : Directed (· ≤ ·) (fun k : ℕ ↦ (a k).1) := a.monotone.directed_le
    have hex : ∀ s : S, ∃ k : ℕ, s.1 ∈ (a k).1 := fun s ↦
      (Subgroup.mem_iSup_of_directed hdir).mp (hSU s.2)
    choose idx hidx using hex
    let n : ℕ := Finset.univ.sup idx
    have hSn : (S : Set G) ⊆ (a n).1 := fun s hs ↦
      a.monotone (Finset.le_sup (f := idx) (Finset.mem_univ ⟨s, hs⟩)) (hidx ⟨s, hs⟩)
    have hU_le : U ≤ (a n).1 := by
      have : ((a n).1).Normal := (a n).2
      exact hS_nc ▸ Subgroup.normalClosure_le_normal hSn
    exact ⟨n, fun m hnm ↦ Subtype.ext (le_antisymm (a.monotone hnm) (le_iSup (fun k ↦ (a k).1) m
      |>.trans hU_le))⟩

/-- In a group satisfying `Group.HasMaxNormal`, every normal subgroup is the normal closure of a
finite subset of itself. -/
theorem HasMaxNormal.exists_finset_normalClosure {G : Type*} [Group G] [HasMaxNormal G]
    (N : Subgroup G) [N.Normal] :
    ∃ S : Finset G, (S : Set G) ⊆ N ∧ Subgroup.normalClosure (S : Set G) = N :=
  hasMaxNormal_iff_forall_normal_exists_finset_normalClosure.mp ‹_› N

/-- Surjective group homomorphisms preserve `Group.HasMaxNormal`. -/
theorem HasMaxNormal.of_surjective {G Q : Type*} [Group G] [Group Q] [HasMaxNormal G]
    (f : G →* Q) (hf : Function.Surjective f) : HasMaxNormal Q := by
  rw [hasMaxNormal_iff]
  let pull : {M : Subgroup Q // M.Normal} → {N : Subgroup G // N.Normal} :=
    fun M ↦ ⟨M.1.comap f, M.2.comap f⟩
  have hmono : Monotone pull := fun M₁ M₂ h ↦ Subgroup.comap_mono h
  have hinj : Function.Injective pull := fun M₁ M₂ h ↦ Subtype.ext <| by
    have hval : M₁.1.comap f = M₂.1.comap f := congrArg Subtype.val h
    rw [← Subgroup.map_comap_eq_self_of_surjective hf M₁.1,
      ← Subgroup.map_comap_eq_self_of_surjective hf M₂.1, hval]
  exact (hmono.strictMono_of_injective hinj).wellFoundedGT

/-- Every quotient of a group satisfying `Group.HasMaxNormal` by a normal subgroup also satisfies
`Group.HasMaxNormal`. -/
instance HasMaxNormal.quotient {G : Type*} [Group G] [HasMaxNormal G]
    (K : Subgroup G) [K.Normal] : HasMaxNormal (G ⧸ K) :=
  HasMaxNormal.of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)

/-- Group isomorphisms preserve and reflect `Group.HasMaxNormal`. -/
theorem _root_.MulEquiv.hasMaxNormal_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasMaxNormal G ↔ HasMaxNormal H :=
  ⟨fun _ ↦ HasMaxNormal.of_surjective e.toMonoidHom e.surjective,
   fun _ ↦ HasMaxNormal.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Every finite group satisfies `Group.HasMaxNormal`. -/
instance instHasMaxNormalOfFinite {G : Type*} [Group G] [Finite G] : HasMaxNormal G :=
  ⟨Finite.to_wellFoundedGT⟩

/-- If `G` satisfies `Group.HasMaxNormal`, then its FC-center `↥(Group.fcCenter G)` is finitely
generated. -/
theorem fg_fcCenter_of_hasMaxNormal {G : Type*} [Group G] [HasMaxNormal G] :
    Group.FG ↥(fcCenter G) := by
  obtain ⟨S, hS_sub, hS_nc⟩ := HasMaxNormal.exists_finset_normalClosure (fcCenter G)
  have hconj_eq : Subgroup.closure (⋃ s ∈ (S : Set G), conjugatesOf s) = fcCenter G := by
    rw [← hS_nc]
    refine le_antisymm (Subgroup.closure_le _ |>.mpr ?_) ?_
    · rintro x hx
      obtain ⟨s, hs, hsc⟩ := Set.mem_iUnion₂.mp hx
      rcases isConj_iff.mp hsc with ⟨c, rfl⟩
      exact (Subgroup.normalClosure_normal (s := (S : Set G))).conj_mem s
        (Subgroup.subset_normalClosure hs) c
    · have hnorm : (Subgroup.closure (⋃ s ∈ (S : Set G), conjugatesOf s)).Normal := by
        refine ⟨fun x hx g ↦ ?_⟩
        induction hx using Subgroup.closure_induction with
        | mem y hy =>
          obtain ⟨s, hs, hsy⟩ := Set.mem_iUnion₂.mp hy
          exact Subgroup.subset_closure <|
            Set.mem_iUnion₂.mpr ⟨s, hs, hsy.trans (isConj_iff.mpr ⟨g, rfl⟩)⟩
        | one => simp
        | mul _ _ _ _ ih₁ ih₂ => simpa [mul_assoc] using mul_mem ih₁ ih₂
        | inv _ _ ih => simpa [mul_assoc] using inv_mem ih
      exact Subgroup.normalClosure_le_normal fun s hs ↦
        Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨s, hs, IsConj.refl s⟩)
  have hfin : (⋃ s ∈ (S : Set G), conjugatesOf s).Finite :=
    S.finite_toSet.biUnion fun s hs ↦ mem_fcCenter_iff.mp (hS_sub hs)
  exact (Group.fg_iff_subgroup_fg (fcCenter G)).mpr
    ((Subgroup.fg_iff (fcCenter G)).mpr ⟨_, hconj_eq, hfin⟩)

/-- If `G` satisfies `Group.HasMaxNormal`, then `Subgroup.centralizer (Group.fcCenter G : Set G)`
has finite index in `G`. -/
theorem centralizer_fcCenter_finiteIndex_of_hasMaxNormal {G : Type*} [Group G]
    [HasMaxNormal G] : (Subgroup.centralizer (fcCenter G : Set G)).FiniteIndex := by
  have : Group.FG ↥(fcCenter G) := fg_fcCenter_of_hasMaxNormal
  exact centralizer_finiteIndex_of_fg_of_le_fcCenter le_rfl

end HasMaxNormalBasic

end Group

/-! ### 4. Philip Hall's Theorem for Finitely Generated Metabelian Groups (P. Hall 1954) -/

namespace Subgroup

/-- If `S : Set G` generates `G` as a group (`Subgroup.closure S = ⊤`), then `_root_.commutator G`
is the normal closure in `G` of `{⁅s, t⁆ | s ∈ S, t ∈ S}`. -/
theorem commutator_eq_normalClosure_image_commutatorElement {G : Type*} [Group G]
    {S : Set G} (hS : Subgroup.closure S = ⊤) :
    _root_.commutator G =
      Subgroup.normalClosure ((fun p : G × G ↦ ⁅p.1, p.2⁆) '' (S ×ˢ S)) := by
  set C : Set G := (fun p : G × G ↦ ⁅p.1, p.2⁆) '' (S ×ˢ S)
  set K : Subgroup G := Subgroup.normalClosure C
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)
  · let π := QuotientGroup.mk' K
    have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective K
    have hgenQ : Subgroup.closure (π '' S) = ⊤ := by
      rw [← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective π hπ_surj]
    have hcent_each : ∀ s ∈ S, Subgroup.centralizer ({π s} : Set (G ⧸ K)) = ⊤ := fun s hs ↦ by
      rw [eq_top_iff, ← hgenQ, Subgroup.closure_le]
      rintro _ ⟨t, ht, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro u hu
      rw [Set.mem_singleton_iff.mp hu]
      apply commutatorElement_eq_one_iff_mul_comm.mp
      rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure ⟨(s, t), ⟨hs, ht⟩, rfl⟩
    have hZ_top : Subgroup.center (G ⧸ K) = ⊤ := by
      rw [eq_top_iff, ← hgenQ, Subgroup.closure_le]
      rintro _ ⟨s, hs, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_center_iff]
      intro q
      exact (Subgroup.mem_centralizer_iff.mp (hcent_each s hs ▸ Subgroup.mem_top q) (π s) rfl).symm
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.mp (hZ_top ▸ Subgroup.mem_top (π y)) (π x)
  · rintro _ ⟨⟨s, t⟩, _, rfl⟩
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top s) (Subgroup.mem_top t)

end Subgroup

section HallProof

@[ext]
private structure MetabelianDerived (G : Type*) [Group G] where
  val : ↥(_root_.commutator G)

private instance {G : Type*} [Group G] [Group.IsMetabelian G] :
    AddCommGroup (MetabelianDerived G) where
  zero := ⟨1⟩
  add x y := ⟨x.val * y.val⟩
  neg x := ⟨x.val⁻¹⟩
  nsmul n x := ⟨x.val ^ n⟩
  zsmul z x := ⟨x.val ^ z⟩
  add_assoc x y z := by ext1; exact mul_assoc x.val y.val z.val
  zero_add x := by ext1; exact one_mul x.val
  add_zero x := by ext1; exact mul_one x.val
  nsmul_zero x := by ext1; exact pow_zero x.val
  nsmul_succ n x := by ext1; exact pow_succ x.val n
  zsmul_zero' x := by ext1; exact zpow_zero x.val
  zsmul_succ' n x := by
    ext1
    change x.val ^ ((n.succ : ℕ) : ℤ) = x.val ^ (n : ℤ) * x.val
    rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, zpow_add, zpow_one]
  zsmul_neg' n x := by
    ext1
    change x.val ^ Int.negSucc n = (x.val ^ ((n.succ : ℕ) : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast]
  neg_add_cancel x := by ext1; exact inv_mul_cancel x.val
  add_comm x y := by
    have : IsMulCommutative ↥(_root_.commutator G) :=
      Group.IsMetabelian.isMulCommutative_commutator
    ext1
    exact CommMagma.mul_comm x.val y.val

private def metabelianConjEnd {G : Type*} [Group G] [Group.IsMetabelian G] :
    (G ⧸ _root_.commutator G) →* Module.End ℤ (MetabelianDerived G) :=
  let ρ : (G ⧸ _root_.commutator G) →* MulAut ↥(_root_.commutator G) :=
    QuotientGroup.lift (_root_.commutator G) (MulAut.conjNormal (H := _root_.commutator G))
      fun m hm ↦ by
        have : IsMulCommutative ↥(_root_.commutator G) :=
          Group.IsMetabelian.isMulCommutative_commutator
        rw [MonoidHom.mem_ker]
        ext ⟨x, hx⟩
        change m * x * m⁻¹ = x
        have hcomm : (⟨m, hm⟩ : _root_.commutator G) * ⟨x, hx⟩ = ⟨x, hx⟩ * ⟨m, hm⟩ :=
          CommMagma.mul_comm _ _
        have hval : m * x = x * m := congrArg Subtype.val hcomm
        rw [hval, mul_inv_cancel_right]
  { toFun := fun q ↦
      { toFun := fun u ↦ ⟨ρ q u.val⟩
        map_add' := fun u v ↦ by ext1; exact map_mul (ρ q) u.val v.val
        map_smul' := fun z u ↦ by ext1; exact map_zpow (ρ q) u.val z }
    map_one' := by ext u : 2; simp [map_one]
    map_mul' := fun q₁ q₂ ↦ by ext u : 2; simp [map_mul] }

private noncomputable instance instModuleMonoidAlgebraMetabelianDerived
    {G : Type*} [Group G] [Group.IsMetabelian G] :
    Module (MonoidAlgebra ℤ (G ⧸ _root_.commutator G)) (MetabelianDerived G) :=
  Module.compHom (MetabelianDerived G)
    (MonoidAlgebra.lift ℤ (Module.End ℤ (MetabelianDerived G)) (G ⧸ _root_.commutator G)
      metabelianConjEnd).toRingHom

private lemma metabelianDerived_of_mk_smul_val {G : Type*} [Group G] [Group.IsMetabelian G]
    (g : G) (u : MetabelianDerived G) :
    ((MonoidAlgebra.of ℤ (G ⧸ _root_.commutator G) (g : G ⧸ _root_.commutator G) • u).val : G) =
      g * (u.val : G) * g⁻¹ := by
  let φ := MonoidAlgebra.lift ℤ (Module.End ℤ (MetabelianDerived G)) (G ⧸ _root_.commutator G)
    metabelianConjEnd
  have hsmul : MonoidAlgebra.of ℤ (G ⧸ _root_.commutator G) (g : G ⧸ _root_.commutator G) • u =
      φ (MonoidAlgebra.of ℤ (G ⧸ _root_.commutator G) (g : G ⧸ _root_.commutator G)) u := rfl
  rw [hsmul, MonoidAlgebra.lift_of]
  rfl

private def normalToMetabelianSubmodule {G : Type*} [Group G] [Group.IsMetabelian G]
    (N : {N : Subgroup G // N.Normal}) :
    Submodule (MonoidAlgebra ℤ (G ⧸ _root_.commutator G)) (MetabelianDerived G) where
  carrier := {u : MetabelianDerived G | (u.val : G) ∈ N.1}
  zero_mem' := N.1.one_mem
  add_mem' {u v} hu hv := N.1.mul_mem hu hv
  smul_mem' r u hu := by
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
      rw [zero_smul]
      exact N.1.one_mem
    | add r₁ r₂ ih₁ ih₂ =>
      rw [add_smul]
      exact N.1.mul_mem ih₁ ih₂
    | single q z =>
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      let φ := MonoidAlgebra.lift ℤ (Module.End ℤ (MetabelianDerived G))
        (G ⧸ _root_.commutator G) metabelianConjEnd
      have hsmul :
          MonoidAlgebra.single (g : G ⧸ _root_.commutator G) z • u =
            z • (metabelianConjEnd (g : G ⧸ _root_.commutator G) u) := by
        change φ (MonoidAlgebra.single (g : G ⧸ _root_.commutator G) z) u = _
        rw [MonoidAlgebra.lift_single]
        rfl
      rw [hsmul]
      change ((metabelianConjEnd (g : G ⧸ _root_.commutator G) u).val ^ z : G) ∈ N.1
      refine N.1.zpow_mem ?_ z
      change g * (u.val : G) * g⁻¹ ∈ N.1
      exact N.2.conj_mem _ hu g

end HallProof

namespace Group

/-- **Philip Hall's Theorem (1954)**: every finitely generated metabelian group satisfies the
maximal condition on normal subgroups (`Group.HasMaxNormal`). -/
instance instHasMaxNormalOfFGOfIsMetabelian {G : Type*} [Group G]
    [Group.FG G] [Group.IsMetabelian G] : HasMaxNormal G := by
  classical
  -- Step 1: The group ring `R = ℤ[G / G']` is Noetherian by Hilbert's Basis Theorem.
  set M := _root_.commutator G
  let Q := G ⧸ M
  let R := MonoidAlgebra ℤ Q
  have hQ_fg : Group.FG Q := QuotientGroup.fg M
  have hQ_mfg : Monoid.FG Q := Group.fg_iff_monoid_fg.mp hQ_fg
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  -- Step 2: `G'` is finitely generated as an `R`-module by commutators of generators of `G`.
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp ‹Group.FG G›
  let C_fin : Finset (MetabelianDerived G) :=
    (S ×ˢ S).image fun p ↦ ⟨⟨⁅p.1, p.2⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top p.1) (Subgroup.mem_top p.2)⟩⟩
  let W : Submodule R (MetabelianDerived G) := Submodule.span R (C_fin : Set (MetabelianDerived G))
  have hW_top : W = ⊤ := by
    let H : Subgroup G :=
      { carrier := {x : G | ∃ hx : x ∈ M, (⟨⟨x, hx⟩⟩ : MetabelianDerived G) ∈ W}
        one_mem' := ⟨M.one_mem, W.zero_mem⟩
        mul_mem' := fun ⟨hx, hux⟩ ⟨hy, huy⟩ ↦ ⟨M.mul_mem hx hy, W.add_mem hux huy⟩
        inv_mem' := fun ⟨hx, hux⟩ ↦ ⟨M.inv_mem hx, W.neg_mem hux⟩ }
    have hM_norm : M.Normal := inferInstance
    have hH_norm : H.Normal := ⟨fun x ⟨hx, hux⟩ g ↦ by
      refine ⟨hM_norm.conj_mem x hx g, ?_⟩
      have heq : (⟨⟨g * x * g⁻¹, hM_norm.conj_mem x hx g⟩⟩ : MetabelianDerived G) =
          MonoidAlgebra.of ℤ Q (g : Q) • ⟨⟨x, hx⟩⟩ := by
        ext1; apply Subtype.ext
        exact (metabelianDerived_of_mk_smul_val g ⟨⟨x, hx⟩⟩).symm
      rw [heq]
      exact W.smul_mem _ hux⟩
    have hM_le_H : M ≤ H := by
      change _root_.commutator G ≤ H
      rw [Subgroup.commutator_eq_normalClosure_image_commutatorElement hS]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      refine ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top s) (Subgroup.mem_top t),
        Submodule.subset_span ?_⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩)
    rw [eq_top_iff]
    rintro ⟨⟨x, hx⟩⟩ _
    obtain ⟨_, hmem⟩ := hM_le_H hx
    exact hmem
  have : Module.Finite R (MetabelianDerived G) := Module.Finite.of_fg_top ⟨C_fin, hW_top⟩
  have : IsNoetherian R (MetabelianDerived G) := inferInstance
  -- Step 3: Embed normal subgroups strictly monotonically into `Submodule R M × Subgroup Q`.
  have hwfQ : WellFoundedGT (Subgroup Q) :=
    (Subgroup.toAddSubgroup.trans AddSubgroup.toIntSubmodule).strictMono.wellFoundedGT
  let Φ : {N : Subgroup G // N.Normal} → Submodule R (MetabelianDerived G) × Subgroup Q :=
    fun N ↦ (normalToMetabelianSubmodule N, N.1.map (QuotientGroup.mk' M))
  have hΦ : StrictMono Φ := by
    intro N₁ N₂ hlt
    have hle : Φ N₁ ≤ Φ N₂ :=
      ⟨fun _ hu ↦ hlt.le hu, Subgroup.map_mono hlt.le⟩
    refine lt_of_le_of_ne hle fun heq ↦ hlt.ne (Subtype.ext (le_antisymm hlt.le fun x hx₂ ↦ ?_))
    have hmap_eq : N₁.1.map (QuotientGroup.mk' M) = N₂.1.map (QuotientGroup.mk' M) :=
      congrArg Prod.snd heq
    have hmod_eq : normalToMetabelianSubmodule N₁ = normalToMetabelianSubmodule N₂ :=
      congrArg Prod.fst heq
    obtain ⟨y, hy₁, hyx⟩ := Subgroup.mem_map.mp
      (hmap_eq ▸ Subgroup.mem_map_of_mem (QuotientGroup.mk' M) hx₂)
    have hdiffM : y⁻¹ * x ∈ M := by
      rw [← QuotientGroup.ker_mk' M, MonoidHom.mem_ker, map_mul, map_inv, hyx, inv_mul_cancel]
    have hdiffN₂ : (⟨⟨y⁻¹ * x, hdiffM⟩⟩ : MetabelianDerived G) ∈ normalToMetabelianSubmodule N₂ :=
      N₂.1.mul_mem (N₂.1.inv_mem (hlt.le hy₁)) hx₂
    rw [← hmod_eq] at hdiffN₂
    have hyx_N₁ : y⁻¹ * x ∈ N₁.1 := hdiffN₂
    simpa only [mul_inv_cancel_left] using N₁.1.mul_mem hy₁ hyx_N₁
  exact ⟨hΦ.wellFoundedGT⟩

/-- **Corollary of Hall's Theorem**: for every finitely generated metabelian group `G`, the
FC-center `↥(Group.fcCenter G)` is finitely generated. -/
instance instFGFCCenterOfFGOfIsMetabelian {G : Type*} [Group G]
    [Group.FG G] [Group.IsMetabelian G] : Group.FG ↥(fcCenter G) :=
  fg_fcCenter_of_hasMaxNormal

/-- For every finitely generated metabelian group `G`, the centralizer of `Group.fcCenter G` has
finite index in `G`. -/
theorem centralizer_fcCenter_finiteIndex_of_fg_of_isMetabelian {G : Type*} [Group G]
    [Group.FG G] [Group.IsMetabelian G] :
    (Subgroup.centralizer (fcCenter G : Set G)).FiniteIndex :=
  centralizer_fcCenter_finiteIndex_of_hasMaxNormal

/-- For a commutative group `B`, `Group.HasMaxNormal B` holds if and only if `Group.FG B`. -/
theorem hasMaxNormal_iff_fg_of_isMulCommutative {B : Type*} [Group B] [IsMulCommutative B] :
    HasMaxNormal B ↔ Group.FG B := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨S, _, hS_nc⟩ := HasMaxNormal.exists_finset_normalClosure (⊤ : Subgroup B)
  have hnorm : (Subgroup.closure (S : Set B)).Normal := inferInstance
  have htop : Subgroup.closure (S : Set B) = ⊤ :=
    top_unique (hS_nc ▸ Subgroup.normalClosure_le_normal Subgroup.subset_closure)
  exact Group.fg_iff.mpr ⟨(S : Set B), htop, S.finite_toSet⟩

end Group

/-! ### 5. Wreath-Product Permanence and `[Nontrivial]` Sharpness Witnesses -/

namespace RestrictedBase

/-- If `A` is commutative, then `RestrictedBase A I` is commutative. -/
instance instIsMulCommutative {A I : Type*} [Group A] [IsMulCommutative A] :
    IsMulCommutative (RestrictedBase A I) :=
  ⟨⟨fun f g ↦ RestrictedBase.ext fun i ↦ CommMagma.mul_comm ((f : I → A) i) ((g : I → A) i)⟩⟩

/-- If `A` is torsion-free, then `RestrictedBase A I` is torsion-free. -/
instance instIsMulTorsionFree {A I : Type*} [Group A] [IsMulTorsionFree A] :
    IsMulTorsionFree (RestrictedBase A I) :=
  Group.isMulTorsionFree_iff_forall_isOfFinOrder.mpr fun f hf ↦ RestrictedBase.ext fun i ↦ by
    let ev : RestrictedBase A I →* A :=
      (Pi.evalMonoidHom (fun _ : I ↦ A) i).comp (Subgroup.restrictedPi I A).subtype
    exact Group.isMulTorsionFree_iff_forall_isOfFinOrder.mp inferInstance
      ((f : I → A) i) (ev.isOfFinOrder hf)

/-- For any nontrivial commutative group `A` and infinite index type `I`, `RestrictedBase A I`
does not satisfy `Group.HasMaxNormal`. -/
theorem not_hasMaxNormal {A I : Type*} [Group A] [IsMulCommutative A]
    [Nontrivial A] [Infinite I] : ¬ Group.HasMaxNormal (RestrictedBase A I) :=
  fun h ↦ not_fg (Group.hasMaxNormal_iff_fg_of_isMulCommutative.mp h)

/-- **Negative sharpness witness**: `RestrictedBase (Multiplicative ℤ) ℕ` (`⨁_{n ∈ ℕ} ℤ`) is
nontrivial, torsion-free, and commutative (hence metabelian), yet fails `Group.HasMaxNormal`
because it is not finitely generated. -/
theorem multiplicativeInt_nat_not_hasMaxNormal_witness :
    let B := RestrictedBase (Multiplicative ℤ) ℕ
    Nontrivial B ∧ IsMulTorsionFree B ∧ IsMulCommutative B ∧
      Group.IsMetabelian B ∧ ¬ Group.HasMaxNormal B := by
  intro B
  have hnt : Nontrivial B := RestrictedBase.nontrivial_iff.mpr ⟨inferInstance, inferInstance⟩
  exact ⟨hnt, inferInstance, inferInstance, inferInstance, not_hasMaxNormal⟩

end RestrictedBase

namespace RestrictedWreathProduct

/-- If `A` and `Γ` are commutative groups, then `RestrictedWreathProduct A Γ I` is metabelian for
every left `Γ`-set `I`. -/
instance instIsMetabelian {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]
    [IsMulCommutative A] [IsMulCommutative Γ] :
    Group.IsMetabelian (RestrictedWreathProduct A Γ I) := by
  rw [Group.isMetabelian_iff_isMulCommutative_commutator]
  have hle : _root_.commutator (RestrictedWreathProduct A Γ I) ≤
      (SemidirectProduct.rightHom : RestrictedWreathProduct A Γ I →* Γ).ker := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact CommMagma.mul_comm _ _
  refine ⟨⟨fun u v ↦ Subtype.ext ?_⟩⟩
  have hu : u.1.right = 1 := hle u.2
  have hv : v.1.right = 1 := hle v.2
  have hu_inl : SemidirectProduct.inl u.1.left = u.1 := SemidirectProduct.ext rfl hu.symm
  have hv_inl : SemidirectProduct.inl v.1.left = v.1 := SemidirectProduct.ext rfl hv.symm
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hu_inl, ← hv_inl, ← map_mul, ← map_mul,
    CommMagma.mul_comm u.1.left v.1.left]

/-- When `A` is nontrivial and `I` is infinite, the normal base subgroup
`SemidirectProduct.inl.range` of `RestrictedWreathProduct A Γ I` is not finitely generated. -/
theorem not_fg_range_inl {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]
    [Nontrivial A] [Infinite I] :
    ¬ (SemidirectProduct.inl : RestrictedBase A I →* RestrictedWreathProduct A Γ I).range.FG := by
  intro hfg
  have hfg_sub : Group.FG
      ↥(SemidirectProduct.inl : RestrictedBase A I →* RestrictedWreathProduct A Γ I).range :=
    (Group.fg_iff_subgroup_fg _).mpr hfg
  let e : RestrictedBase A I ≃*
      ↥(SemidirectProduct.inl : RestrictedBase A I →* RestrictedWreathProduct A Γ I).range :=
    MonoidHom.ofInjective SemidirectProduct.inl_injective
  exact RestrictedBase.not_fg (IsMulFG.of_surjective e.symm.toMonoidHom e.symm.surjective)

end RestrictedWreathProduct

namespace StandardRestrictedWreathProduct

/-- **Positive witness and non-heredity to normal subgroups**: the lamplighter group
`L = (ℤ/2ℤ) ≀ ℤ` (`StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)`)
is nontrivial, finitely generated, and metabelian, hence satisfies `Group.HasMaxNormal`, even
though its normal base subgroup `SemidirectProduct.inl.range` is not finitely generated and does
not satisfy `Group.HasMaxNormal`. -/
theorem lamplighter_hasMaxNormal_and_not_fg_base :
    let L := StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)
    let B := (SemidirectProduct.inl :
      RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ) →* L).range
    Nontrivial L ∧ Group.FG L ∧ Group.IsMetabelian L ∧ Group.HasMaxNormal L ∧
      ¬ B.FG ∧ ¬ Group.HasMaxNormal ↥B := by
  intro L B
  have : Group.FG (Multiplicative ℤ) := AddGroup.fg_iff_mul_fg.mp inferInstance
  let eB : RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ) ≃* ↥B :=
    MonoidHom.ofInjective SemidirectProduct.inl_injective
  have hnotMaxB : ¬ Group.HasMaxNormal ↥B := fun hB ↦
    RestrictedBase.not_hasMaxNormal (eB.hasMaxNormal_iff.mpr hB)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    RestrictedWreathProduct.not_fg_range_inl, hnotMaxB⟩

end StandardRestrictedWreathProduct

end

