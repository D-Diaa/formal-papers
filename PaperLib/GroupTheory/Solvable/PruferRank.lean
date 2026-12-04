/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import TauCeti.GroupTheory.LocallyFinite

import PaperLib.GroupTheory.Growth.Exponential

/-!
# Group Subquotients, Prüfer Rank, Extension Permanence, and Infinite-Rank Wreath Products

This module develops the general theory of group subquotients (`PaperLib.Group.IsSubquotient`) and
finite Prüfer rank (`PaperLib.Group.HasFiniteRank`) under standard Lean axioms, together with
extension closure and infinite-rank obstructions for restricted direct products, standard restricted
wreath products, and infinite-rank free abelian groups:

1. **Group subquotients (`PaperLib.Group.IsSubquotient`)**: universe-polymorphic definition of `Q`
   as a quotient `H ⧸ K` of a subgroup `H ≤ G`, equivalent characterizations via surjective
   homomorphisms `H →* Q` and ambient subgroups `K ≤ H ≤ G`, preorder laws (`refl`, `trans`),
   isomorphism invariance, and downward permanence of solvability, metabelianity, local finiteness,
   and virtual abelianity.
2. **Prüfer rank / finite rank (`PaperLib.Group.HasFiniteRank`)**: uniform generator bounds on
   finitely generated subgroups, equivalent `ℕ` and `Finset`-closure formulations,
   subgroup/quotient/surjection/subquotient permanence, two-way extension closure
   `HasFiniteRank G ↔ HasFiniteRank N ∧ HasFiniteRank (G ⧸ N)`, direct-product and finite-product
   instances, and finite-rank results for finite groups, cyclic groups, finitely generated
   commutative groups, and finitely generated virtually abelian groups.
3. **Infinite-rank wreath products and free abelian groups**: proof that `RestrictedBase A I`
   (`[Nontrivial A] [Infinite I]`), `StandardRestrictedWreathProduct A Γ`
   (`[Nontrivial A] [Infinite Γ]`), and `Multiplicative (ι →₀ ℤ)` (`[Infinite ι]`) do not have
   finite Prüfer rank, together with `[Nontrivial]` separation witnesses on `Multiplicative ℤ` and
   the lamplighter group
   `StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)`.

## Main definitions

- `PaperLib.Group.IsSubquotient`: group subquotient (section) relation `Q ≃* (H ⧸ K)`.
- `PaperLib.Group.HasFiniteRank`: finite Prüfer (special) rank typeclass.

## Main results

- `PaperLib.Group.isSubquotient_iff_exists_surjective`,
  `PaperLib.Group.isSubquotient_iff_exists_subgroupOf`, `PaperLib.Group.IsSubquotient.refl`,
  `PaperLib.Group.IsSubquotient.trans`, `PaperLib.MulEquiv.isSubquotient_congr`,
  `PaperLib.Group.IsSubquotient.isSolvable`, `PaperLib.Group.IsSubquotient.isMetabelian`,
  `PaperLib.Group.IsSubquotient.isLocallyFinite`, `PaperLib.Group.IsSubquotient.isVirtuallyAbelian`.
- `PaperLib.Group.hasFiniteRank_iff`, `PaperLib.Group.hasFiniteRank_iff_exists_nat`,
  `PaperLib.Group.hasFiniteRank_iff_finset`, `PaperLib.MulEquiv.hasFiniteRank_iff`,
  `PaperLib.Group.HasFiniteRank.subgroup`, `PaperLib.Group.HasFiniteRank.of_injective`,
  `PaperLib.Group.HasFiniteRank.of_surjective`, `PaperLib.Group.HasFiniteRank.quotient`,
  `PaperLib.Group.IsSubquotient.hasFiniteRank`, `PaperLib.Group.hasFiniteRank_extension_iff`,
  `PaperLib.Group.HasFiniteRank.prod`, `PaperLib.Group.HasFiniteRank.pi`,
  `PaperLib.Group.HasFiniteRank.of_finite`, `PaperLib.Group.HasFiniteRank.of_isCyclic`,
  `PaperLib.Group.HasFiniteRank.of_isMulCommutative_fg`,
  `PaperLib.Group.HasFiniteRank.of_isVirtuallyAbelian`.
- `PaperLib.RestrictedBase.not_hasFiniteRank`, `PaperLib.RestrictedWreathProduct.not_hasFiniteRank`,
  `PaperLib.StandardRestrictedWreathProduct.not_hasFiniteRank`,
  `PaperLib.Group.not_hasFiniteRank_multiplicative_finsupp_int`,
  `PaperLib.RestrictedWreathProduct.instIsMetabelianOfIsMulCommutative`,
  `PaperLib.Group.hasFiniteRank_multiplicative_int`,
  `PaperLib.StandardRestrictedWreathProduct.lamplighter_fg_isMetabelian_not_hasFiniteRank`.

## References

- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics
  **80**, Springer-Verlag, New York, 1996, `doi:10.1007/978-1-4419-8594-1`.
-/

public section

namespace PaperLib

/-! ### 1. Group Subquotients (`PaperLib.Group.IsSubquotient`) -/

section Subquotient

namespace Group

open _root_.Group

/-- A group `Q` is a **subquotient** (or **section**) of a group `G` if there exist a subgroup
`H ≤ G` and a normal subgroup `K` of `H` such that `Q` is isomorphic to `H ⧸ K`. -/
@[expose]
def IsSubquotient (Q : Type*) [Group Q] (G : Type*) [Group G] : Prop :=
  ∃ (H : Subgroup G) (K : Subgroup H) (_ : K.Normal), Nonempty (Q ≃* (H ⧸ K))

/-- Definitional unfolding of `Group.IsSubquotient`. -/
theorem isSubquotient_def (Q : Type*) [Group Q] (G : Type*) [Group G] :
    IsSubquotient Q G =
      ∃ (H : Subgroup G) (K : Subgroup H) (_ : K.Normal), Nonempty (Q ≃* (H ⧸ K)) :=
  rfl

/-- Definitional characterization of `Group.IsSubquotient`. -/
@[grind =]
theorem isSubquotient_iff {Q : Type*} [Group Q] {G : Type*} [Group G] :
    IsSubquotient Q G ↔
      ∃ (H : Subgroup G) (K : Subgroup H) (_ : K.Normal), Nonempty (Q ≃* (H ⧸ K)) :=
  Iff.rfl

/-- `Q` is a subquotient of `G` if and only if `Q` is a surjective homomorphic image of a subgroup
`H ≤ G`. -/
theorem isSubquotient_iff_exists_surjective {Q : Type*} [Group Q] {G : Type*} [Group G] :
    IsSubquotient Q G ↔ ∃ (H : Subgroup G) (f : H →* Q), Function.Surjective f := by
  refine ⟨fun ⟨H, K, _, ⟨e⟩⟩ ↦ ⟨H, e.symm.toMonoidHom.comp (QuotientGroup.mk' K),
    e.symm.surjective.comp (QuotientGroup.mk'_surjective K)⟩,
    fun ⟨H, f, hf⟩ ↦ ⟨H, f.ker, inferInstance,
      ⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm⟩⟩⟩

/-- `Q` is a subquotient of `G` if and only if there exist subgroups `K ≤ H` of `G` such that
`K.subgroupOf H` is normal in `H` and `Q` is isomorphic to `H ⧸ K.subgroupOf H`. -/
theorem isSubquotient_iff_exists_subgroupOf {Q : Type*} [Group Q] {G : Type*} [Group G] :
    IsSubquotient Q G ↔
      ∃ (H K : Subgroup G), K ≤ H ∧
        ∃ (_ : (K.subgroupOf H).Normal), Nonempty (Q ≃* (H ⧸ K.subgroupOf H)) := by
  refine ⟨fun ⟨H, K, hK, ⟨e⟩⟩ ↦ ⟨H, K.map H.subtype, Subgroup.map_subtype_le K, ?_⟩,
    fun ⟨H, K, _, hK, ⟨e⟩⟩ ↦ ⟨H, K.subgroupOf H, hK, ⟨e⟩⟩⟩
  have hsub : (K.map H.subtype).subgroupOf H = K :=
    K.comap_map_eq_self_of_injective H.subtype_injective
  have hK' : ((K.map H.subtype).subgroupOf H).Normal := by rwa [hsub]
  exact ⟨hK', ⟨e.trans (QuotientGroup.quotientMulEquivOfEq hsub.symm)⟩⟩

/-- Every surjective homomorphic image of `G` is a subquotient of `G`. -/
theorem IsSubquotient.of_surjective {Q G : Type*} [Group Q] [Group G] {f : G →* Q}
    (hf : Function.Surjective f) : IsSubquotient Q G :=
  isSubquotient_iff_exists_surjective.mpr
    ⟨⊤, f.comp (⊤ : Subgroup G).subtype,
      fun q ↦ let ⟨g, hg⟩ := hf q; ⟨⟨g, Subgroup.mem_top g⟩, hg⟩⟩

/-- Every group is a subquotient of itself. -/
theorem IsSubquotient.refl (G : Type*) [Group G] : IsSubquotient G G :=
  IsSubquotient.of_surjective (f := MonoidHom.id G) Function.surjective_id

/-- Any group isomorphic to `G` is a subquotient of `G`. -/
theorem IsSubquotient.of_mulEquiv {Q G : Type*} [Group Q] [Group G] (e : Q ≃* G) :
    IsSubquotient Q G :=
  IsSubquotient.of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

/-- Every subgroup `H ≤ G` is a subquotient of `G`. -/
theorem IsSubquotient.of_subgroup {G : Type*} [Group G] (H : Subgroup G) :
    IsSubquotient H G :=
  isSubquotient_iff_exists_surjective.mpr ⟨H, MonoidHom.id H, Function.surjective_id⟩

/-- Every quotient `G ⧸ N` of `G` by a normal subgroup `N` is a subquotient of `G`. -/
theorem IsSubquotient.of_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    IsSubquotient (G ⧸ N) G :=
  IsSubquotient.of_surjective (QuotientGroup.mk'_surjective N)

/-- Transitivity of the subquotient relation across arbitrary universes: a subquotient of a
subquotient of `G` is a subquotient of `G`. -/
theorem IsSubquotient.trans {R Q G : Type*} [Group R] [Group Q] [Group G]
    (hRQ : IsSubquotient R Q) (hQG : IsSubquotient Q G) : IsSubquotient R G := by
  obtain ⟨HQ, g, hg⟩ := isSubquotient_iff_exists_surjective.mp hRQ
  obtain ⟨HG, f, hf⟩ := isSubquotient_iff_exists_surjective.mp hQG
  let K : Subgroup HG := HQ.comap f
  let H' : Subgroup G := K.map HG.subtype
  let eK : H' ≃* K := (Subgroup.equivMapOfInjective K HG.subtype HG.subtype_injective).symm
  let φ : K →* HQ := (f.comp K.subtype).codRestrict HQ fun x ↦ x.2
  have hφ : Function.Surjective φ := fun q ↦ by
    obtain ⟨x, hx⟩ := hf q.1
    have hxK : x ∈ K := by rw [Subgroup.mem_comap, hx]; exact q.2
    exact ⟨⟨x, hxK⟩, Subtype.ext hx⟩
  exact isSubquotient_iff_exists_surjective.mpr
    ⟨H', g.comp (φ.comp eK.toMonoidHom), hg.comp (hφ.comp eK.surjective)⟩

end Group

namespace MulEquiv

/-- `PaperLib.Group.IsSubquotient` is invariant under group isomorphisms in both arguments. -/
theorem isSubquotient_congr {Q₁ Q₂ G₁ G₂ : Type*} [Group Q₁] [Group Q₂]
    [Group G₁] [Group G₂] (eQ : Q₁ ≃* Q₂) (eG : G₁ ≃* G₂) :
    Group.IsSubquotient Q₁ G₁ ↔ Group.IsSubquotient Q₂ G₂ :=
  ⟨fun h ↦ (Group.IsSubquotient.of_mulEquiv eQ.symm).trans
    (h.trans (Group.IsSubquotient.of_mulEquiv eG)),
    fun h ↦ (Group.IsSubquotient.of_mulEquiv eQ).trans
      (h.trans (Group.IsSubquotient.of_mulEquiv eG.symm))⟩

end MulEquiv

namespace Group

open _root_.Group

/-- Every subquotient of a solvable group is solvable. -/
theorem IsSubquotient.isSolvable {Q G : Type*} [Group Q] [Group G] [_root_.Group.IsSolvable G]
    (h : IsSubquotient Q G) : _root_.Group.IsSolvable Q := by
  obtain ⟨H, f, hf⟩ := isSubquotient_iff_exists_surjective.mp h
  exact isSolvable_of_surjective hf

/-- Every subquotient of a metabelian group is metabelian. -/
theorem IsSubquotient.isMetabelian {Q G : Type*} [Group Q] [Group G] [IsMetabelian G]
    (h : IsSubquotient Q G) : IsMetabelian Q := by
  obtain ⟨H, K, _, ⟨e⟩⟩ := h
  exact e.symm.isMetabelian_congr.mp inferInstance

/-- Every subquotient of a locally finite group is locally finite. -/
theorem IsSubquotient.isLocallyFinite {Q G : Type*} [Group Q] [Group G]
    [TauCeti.Group.IsLocallyFinite G] (h : IsSubquotient Q G) :
    TauCeti.Group.IsLocallyFinite Q := by
  obtain ⟨H, f, hf⟩ := isSubquotient_iff_exists_surjective.mp h
  refine ⟨fun s hs ↦ ?_⟩
  let t : Set H := Function.surjInv hf '' s
  have htG : (H.subtype '' t).Finite := (hs.image (Function.surjInv hf)).image H.subtype
  have hfinG : Finite (Subgroup.closure (H.subtype '' t)) :=
    TauCeti.Group.IsLocallyFinite.finite_closure (H.subtype '' t) htG
  have hmap_sub : (Subgroup.closure t).map H.subtype = Subgroup.closure (H.subtype '' t) :=
    MonoidHom.map_closure H.subtype t
  let e_sub : Subgroup.closure t ≃* Subgroup.closure (H.subtype '' t) :=
    (Subgroup.equivMapOfInjective (Subgroup.closure t) H.subtype H.subtype_injective).trans
      (MulEquiv.subgroupCongr hmap_sub)
  have hfinH : Finite (Subgroup.closure t) := Finite.of_equiv _ e_sub.symm.toEquiv
  have hf_img : f '' t = s := by
    ext q
    simp only [t, Set.mem_image]
    refine ⟨fun ⟨_, ⟨y, hy, rfl⟩, hfy⟩ ↦ hfy ▸ (Function.surjInv_eq hf y).symm ▸ hy,
      fun hq ↦ ⟨Function.surjInv hf q, ⟨q, hq, rfl⟩, Function.surjInv_eq hf q⟩⟩
  have hmap_f : (Subgroup.closure t).map f = Subgroup.closure s := by
    rw [MonoidHom.map_closure, hf_img]
  let ψ : Subgroup.closure t →* Subgroup.closure s :=
    (f.comp (Subgroup.closure t).subtype).codRestrict (Subgroup.closure s) fun x ↦ by
      rw [← hmap_f]; exact ⟨x.1, x.2, rfl⟩
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    have hy : y.1 ∈ (Subgroup.closure t).map f := hmap_f.symm ▸ y.2
    obtain ⟨x, hx, hfx⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  exact Finite.of_surjective ψ hψ_surj

/-- Every subquotient of a virtually abelian group is virtually abelian. -/
theorem IsSubquotient.isVirtuallyAbelian {Q G : Type*} [Group Q] [Group G]
    (hG : IsVirtuallyAbelian G) (h : IsSubquotient Q G) : IsVirtuallyAbelian Q := by
  obtain ⟨H, f, hf⟩ := isSubquotient_iff_exists_surjective.mp h
  obtain ⟨K, hK_comm, hK_fi⟩ := (isVirtuallyAbelian_iff _).mp (hG.subgroup H)
  have : K.FiniteIndex := hK_fi
  exact (isVirtuallyAbelian_iff _).mpr
    ⟨K.map f, inferInstance, Subgroup.FiniteIndex.map_of_surjective K hf⟩

end Group

end Subquotient

/-! ### 2. Prüfer Rank / Finite Rank (`PaperLib.Group.HasFiniteRank`) -/

section PruferRank

namespace Group

open _root_.Group

/-- A group `G` has **finite Prüfer rank** (or **finite special rank**) if there exists an integer
`k ≥ 1` such that every finitely generated subgroup `H ≤ G` satisfies `_root_.Group.rank H ≤ k`. -/
@[mk_iff]
class HasFiniteRank (G : Type*) [Group G] : Prop where
  /-- Uniform bound `k ≥ 1` on `_root_.Group.rank H` across all finitely generated subgroups
  `H ≤ G`. -/
  exists_rank_bound : ∃ k ≥ 1, ∀ (H : Subgroup G) [Group.FG H], Group.rank H ≤ k

private lemma exists_finset_closure_eq_of_fg {G : Type*} [Group G] (H : Subgroup G)
    (hH : H.FG) :
    ∃ S : Finset G, (S : Set G) ⊆ H ∧ S.card = Group.rank H ∧
      Subgroup.closure (S : Set G) = H := by
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  obtain ⟨T, hT_card, hT_cl⟩ := Group.rank_spec H
  let S : Finset G := T.map ⟨Subtype.val, Subtype.coe_injective⟩
  refine ⟨S, ?_, ?_, ?_⟩
  · rintro g hg
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hg
    exact t.2
  · rw [Finset.card_map, hT_card]
  · rw [Finset.coe_map, Function.Embedding.coeFn_mk, ← H.coe_subtype,
      ← MonoidHom.map_closure, hT_cl, Subgroup.map_top, Subgroup.range_subtype]

private lemma exists_finset_lift_map_eq {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    {H : Subgroup G} {K : Subgroup Q} {Ubar : Finset Q}
    (hUbar_sub : (Ubar : Set Q) ⊆ H.map f) (hUbar_cl : Subgroup.closure (Ubar : Set Q) = K) :
    ∃ U : Finset G, (U : Set G) ⊆ H ∧ U.card ≤ Ubar.card ∧
      (Subgroup.closure (U : Set G)).map f = K := by
  classical
  have hexU : ∀ q : Ubar, ∃ u ∈ H, f u = q.1 := fun q ↦ hUbar_sub q.2
  choose liftU hliftU_H hliftU_f using hexU
  let U : Finset G := Ubar.attach.image liftU
  refine ⟨U, ?_, ?_, ?_⟩
  · rintro g hg
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hg
    exact hliftU_H q
  · exact Finset.card_image_le.trans (by rw [Finset.card_attach])
  · rw [MonoidHom.map_closure]
    have hfU : f '' (U : Set G) = (Ubar : Set Q) := by
      ext q
      simp only [Set.mem_image, Finset.mem_coe]
      refine ⟨fun ⟨g, hg, hfq⟩ ↦ ?_, fun hq ↦ ?_⟩
      · obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hg
        rw [← hfq, hliftU_f q']
        exact q'.2
      · exact ⟨liftU ⟨q, hq⟩, Finset.mem_image_of_mem liftU (Finset.mem_attach _ ⟨q, hq⟩),
          hliftU_f ⟨q, hq⟩⟩
    rw [hfU, hUbar_cl]

/-- Equivalent characterization of `Group.HasFiniteRank` without requiring `k ≥ 1`. -/
theorem hasFiniteRank_iff_exists_nat {G : Type*} [Group G] :
    HasFiniteRank G ↔ ∃ k : ℕ, ∀ (H : Subgroup G) [Group.FG H], Group.rank H ≤ k :=
  ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨⟨max k 1, le_max_right k 1, fun H _ ↦ (hk H).trans (le_max_left k 1)⟩⟩⟩

/-- Equivalent characterization of `Group.HasFiniteRank` in terms of finite generating subsets of
bounded cardinality inside `G`. -/
theorem hasFiniteRank_iff_finset {G : Type*} [Group G] :
    HasFiniteRank G ↔ ∃ k ≥ 1, ∀ H : Subgroup G, H.FG →
      ∃ S : Finset G, (S : Set G) ⊆ H ∧ S.card ≤ k ∧ Subgroup.closure (S : Set G) = H := by
  rw [hasFiniteRank_iff]
  refine ⟨fun ⟨k, hk1, hk⟩ ↦ ⟨k, hk1, fun H hH ↦ ?_⟩, fun ⟨k, hk1, hk⟩ ↦ ⟨k, hk1, fun H hFG ↦ ?_⟩⟩
  · obtain ⟨S, hS_sub, hS_card, hS_cl⟩ := exists_finset_closure_eq_of_fg H hH
    have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
    exact ⟨S, hS_sub, hS_card.trans_le (hk H), hS_cl⟩
  · obtain ⟨S, -, hS_card, hS_cl⟩ := hk H ((Group.fg_iff_subgroup_fg H).mp hFG)
    exact (Subgroup.rank_congr hS_cl).symm.trans_le
      ((Subgroup.rank_closure_finset_le_card S).trans hS_card)

/-- Every subgroup of a group of finite Prüfer rank has finite Prüfer rank. -/
instance HasFiniteRank.subgroup {G : Type*} [Group G] [HasFiniteRank G] (H : Subgroup G) :
    HasFiniteRank H := by
  obtain ⟨k, hk1, hk⟩ := HasFiniteRank.exists_rank_bound (G := G)
  refine ⟨⟨k, hk1, fun K _ ↦ ?_⟩⟩
  let e : K ≃* K.map H.subtype := Subgroup.equivMapOfInjective K H.subtype H.subtype_injective
  have : Group.FG (K.map H.subtype) := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  exact (Group.rank_congr e).trans_le (hk (K.map H.subtype))

/-- Finite Prüfer rank pulls back along any injective group homomorphism `f : H →* G`. -/
theorem HasFiniteRank.of_injective {H G : Type*} [Group H] [Group G] [HasFiniteRank G]
    (f : H →* G) (hf : Function.Injective f) : HasFiniteRank H := by
  obtain ⟨k, hk1, hk⟩ := HasFiniteRank.exists_rank_bound (G := G)
  refine ⟨⟨k, hk1, fun K _ ↦ ?_⟩⟩
  let e : K ≃* K.map f := Subgroup.equivMapOfInjective K f hf
  have : Group.FG (K.map f) := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  exact (Group.rank_congr e).trans_le (hk (K.map f))

/-- Finite Prüfer rank transfers forward along any surjective group homomorphism `f : G →* Q`. -/
theorem HasFiniteRank.of_surjective {G Q : Type*} [Group G] [Group Q] [HasFiniteRank G]
    (f : G →* Q) (hf : Function.Surjective f) : HasFiniteRank Q := by
  obtain ⟨k, hk1, hk⟩ := HasFiniteRank.exists_rank_bound (G := G)
  refine ⟨⟨k, hk1, fun K _ ↦ ?_⟩⟩
  obtain ⟨Ubar, -, -, hUbar_cl⟩ :=
    exists_finset_closure_eq_of_fg K ((Group.fg_iff_subgroup_fg K).mp inferInstance)
  have hUbar_top : (Ubar : Set Q) ⊆ (⊤ : Subgroup G).map f := by
    intro q _
    obtain ⟨g, hg⟩ := hf q
    exact ⟨g, Subgroup.mem_top g, hg⟩
  obtain ⟨U, -, -, hU_map⟩ := exists_finset_lift_map_eq f hUbar_top hUbar_cl
  let L : Subgroup G := Subgroup.closure (U : Set G)
  let φ : L →* K := (f.comp L.subtype).codRestrict K fun x ↦ by
    rw [← hU_map]; exact ⟨x.1, x.2, rfl⟩
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    have hy : y.1 ∈ L.map f := hU_map.symm ▸ y.2
    obtain ⟨x, hx, hfx⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  exact (Group.rank_le_of_surjective φ hφ_surj).trans (hk L)

end Group

namespace MulEquiv

/-- Group isomorphisms preserve `PaperLib.Group.HasFiniteRank`. -/
theorem hasFiniteRank_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.HasFiniteRank G₁ ↔ Group.HasFiniteRank G₂ :=
  ⟨fun _ ↦ Group.HasFiniteRank.of_surjective e.toMonoidHom e.surjective,
    fun _ ↦ Group.HasFiniteRank.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

end MulEquiv

namespace Group

open _root_.Group

/-- Every quotient of a group of finite Prüfer rank by a normal subgroup has finite Prüfer rank. -/
instance HasFiniteRank.quotient {G : Type*} [Group G] [HasFiniteRank G]
    (N : Subgroup G) [N.Normal] : HasFiniteRank (G ⧸ N) :=
  HasFiniteRank.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Every subquotient of a group of finite Prüfer rank has finite Prüfer rank. -/
theorem IsSubquotient.hasFiniteRank {Q G : Type*} [Group Q] [Group G] [HasFiniteRank G]
    (h : IsSubquotient Q G) : HasFiniteRank Q := by
  obtain ⟨H, f, hf⟩ := isSubquotient_iff_exists_surjective.mp h
  exact HasFiniteRank.of_surjective f hf

/-- **Extension closure of finite Prüfer rank**: for any normal subgroup `N` of `G`, `G` has finite
Prüfer rank if and only if both `N` and `G ⧸ N` have finite Prüfer rank. -/
theorem hasFiniteRank_extension_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    HasFiniteRank G ↔ HasFiniteRank N ∧ HasFiniteRank (G ⧸ N) := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨hN, hQ⟩ ↦ ?_⟩
  classical
  obtain ⟨a, _, ha⟩ := (hasFiniteRank_iff_finset (G := N)).mp hN
  obtain ⟨b, _, hb⟩ := (hasFiniteRank_iff_finset (G := G ⧸ N)).mp hQ
  refine (hasFiniteRank_iff_finset (G := G)).mpr ⟨b + a, by omega, fun H hH ↦ ?_⟩
  -- Step 1: Extract a finite generating set `S` for `H` and lift a generating set `U` for `π(H)`.
  obtain ⟨S, hSH, -, hS_cl⟩ := exists_finset_closure_eq_of_fg H hH
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hHbar_fg : (H.map π).FG := by
    have : Group.FG (H.map π) :=
      Group.fg_of_surjective (f := π.subgroupMap H) (π.subgroupMap_surjective H)
    exact (Group.fg_iff_subgroup_fg (H.map π)).mp inferInstance
  obtain ⟨Ubar, hUbar_sub, hUbar_card, hUbar_cl⟩ := hb (H.map π) hHbar_fg
  obtain ⟨U, hU_sub, hU_card_le, hU_map⟩ := exists_finset_lift_map_eq π hUbar_sub hUbar_cl
  have hU_card : U.card ≤ b := hU_card_le.trans hUbar_card
  -- Step 2: Project discrepancies from `S` modulo `⟨U⟩` into `N` and bound their closure in `N`.
  have hexS : ∀ s : S, ∃ u ∈ Subgroup.closure (U : Set G), π u = π s.1 := fun s ↦ by
    have hs_mem : π s.1 ∈ H.map π := ⟨s.1, hSH s.2, rfl⟩
    rw [← hU_map] at hs_mem
    exact hs_mem
  choose wordU hwordU_mem hwordU_π using hexS
  let remN : S → N := fun s ↦ ⟨(wordU s)⁻¹ * s.1, by
    rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, hwordU_π s,
      inv_mul_cancel]⟩
  have hremN_H : ∀ s : S, (remN s : G) ∈ H := fun s ↦
    H.mul_mem (H.inv_mem ((Subgroup.closure_le H).mpr hU_sub (hwordU_mem s))) (hSH s.2)
  let K : Subgroup N := Subgroup.closure ((S.attach.image remN : Finset N) : Set N)
  have hK_le : K ≤ H.subgroupOf N := by
    rw [Subgroup.closure_le]
    rintro x hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
    exact hremN_H s
  obtain ⟨V_N, hVN_sub, hVN_card, hVN_cl⟩ :=
    ha K ((Group.fg_iff_subgroup_fg K).mp inferInstance)
  let V : Finset G := V_N.map ⟨Subtype.val, Subtype.coe_injective⟩
  have hV_sub : (V : Set G) ⊆ H := by
    rintro g hg
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hg
    exact hK_le (hVN_sub hv)
  have hV_card : V.card ≤ a := by rw [Finset.card_map]; exact hVN_card
  -- Step 3: Conclude that `U ∪ V` generates `H` with at most `b + a` elements.
  refine ⟨U ∪ V, ?_, (Finset.card_union_le U V).trans (Nat.add_le_add hU_card hV_card), ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hU_sub hV_sub
  · refine le_antisymm ((Subgroup.closure_le H).mpr ?_) ?_
    · rw [Finset.coe_union]
      exact Set.union_subset hU_sub hV_sub
    · rw [← hS_cl, Subgroup.closure_le]
      intro s hs
      have hu_mem : wordU ⟨s, hs⟩ ∈ Subgroup.closure ((U ∪ V : Finset G) : Set G) :=
        Subgroup.closure_mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
          (hwordU_mem ⟨s, hs⟩)
      have hn_K : remN ⟨s, hs⟩ ∈ Subgroup.closure (V_N : Set N) := by
        rw [hVN_cl]
        exact Subgroup.subset_closure (Finset.mem_image_of_mem remN (Finset.mem_attach S ⟨s, hs⟩))
      have hn_V : (remN ⟨s, hs⟩ : G) ∈ Subgroup.closure (V : Set G) := by
        have hmapV :
            (Subgroup.closure (V_N : Set N)).map N.subtype = Subgroup.closure (V : Set G) := by
          rw [MonoidHom.map_closure, Finset.coe_map, Function.Embedding.coeFn_mk, N.coe_subtype]
        rw [← hmapV]
        exact ⟨remN ⟨s, hs⟩, hn_K, rfl⟩
      have hn_mem : (remN ⟨s, hs⟩ : G) ∈ Subgroup.closure ((U ∪ V : Finset G) : Set G) :=
        Subgroup.closure_mono (by rw [Finset.coe_union]; exact Set.subset_union_right) hn_V
      have hmul := (Subgroup.closure ((U ∪ V : Finset G) : Set G)).mul_mem hu_mem hn_mem
      rw [SetLike.mem_coe]
      simpa only [remN, mul_inv_cancel_left] using hmul

/-- Binary direct products preserve `PaperLib.Group.HasFiniteRank`. -/
instance HasFiniteRank.prod {G₁ G₂ : Type*} [Group G₁] [Group G₂] [HasFiniteRank G₁]
    [HasFiniteRank G₂] : HasFiniteRank (G₁ × G₂) := by
  let N : Subgroup (G₁ × G₂) := (MonoidHom.snd G₁ G₂).ker
  let eN : G₁ ≃* N :=
    { toFun := fun x ↦ ⟨(x, 1), rfl⟩
      invFun := fun y ↦ y.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ Subtype.ext (Prod.ext rfl y.2.symm)
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (one_mul 1).symm) }
  let eQ : (G₁ × G₂) ⧸ N ≃* G₂ :=
    QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd G₁ G₂) Prod.snd_surjective
  exact (hasFiniteRank_extension_iff N).mpr
    ⟨(MulEquiv.hasFiniteRank_iff eN).mp inferInstance,
      (MulEquiv.hasFiniteRank_iff eQ).mpr inferInstance⟩

/-- Every finite group has finite Prüfer rank. -/
instance HasFiniteRank.of_finite {G : Type*} [Group G] [Finite G] : HasFiniteRank G := by
  refine hasFiniteRank_iff_exists_nat.mpr ⟨Nat.card G, fun H _ ↦ ?_⟩
  have : Fintype H := Fintype.ofFinite H
  have hcl : Subgroup.closure ((Finset.univ : Finset H) : Set H) = ⊤ := by
    rw [Finset.coe_univ, Subgroup.closure_univ]
  have hle : Group.rank H ≤ Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact Group.rank_le hcl
  exact hle.trans (Nat.card_le_card_of_injective H.subtype H.subtype_injective)

/-- Finite indexed direct products preserve `PaperLib.Group.HasFiniteRank`. -/
instance HasFiniteRank.pi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, HasFiniteRank (G i)] : HasFiniteRank (∀ i, G i) := by
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  suffices ∀ (n : ℕ) (F : Fin n → Type _) [∀ j, Group (F j)] [∀ j, HasFiniteRank (F j)],
      HasFiniteRank (∀ j, F j) by
    have : HasFiniteRank (∀ j : Fin d, G (e.symm j)) := this d (fun j ↦ G (e.symm j))
    let φ : (∀ i : ι, G i) →* (∀ j : Fin d, G (e.symm j)) :=
      { toFun := fun f j ↦ f (e.symm j)
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    refine HasFiniteRank.of_injective φ fun f₁ f₂ h ↦ funext fun i ↦ ?_
    have heq : f₁ (e.symm (e i)) = f₂ (e.symm (e i)) := congrFun h (e i)
    have hi : e.symm (e i) = i := e.symm_apply_apply i
    revert heq
    rw [hi]
    exact id
  intro n
  induction n with
  | zero =>
    intro F _ _
    infer_instance
  | succ n ih =>
    intro F _ _
    let eSucc : (F 0 × ∀ j : Fin n, F j.succ) ≃* (∀ j : Fin (n + 1), F j) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        left_inv := fun p ↦
          Prod.ext (Fin.cons_zero p.1 p.2) (funext fun j ↦ Fin.cons_succ p.1 p.2 j)
        right_inv := fun f ↦ funext (Fin.cases rfl fun j ↦ rfl)
        map_mul' := fun p₁ p₂ ↦ funext (Fin.cases rfl fun j ↦ rfl) }
    have : HasFiniteRank (∀ j : Fin n, F j.succ) := ih (fun j ↦ F j.succ)
    exact (MulEquiv.hasFiniteRank_iff eSucc).mp inferInstance

/-- Every cyclic group has finite Prüfer rank (bounded by `1`). -/
instance HasFiniteRank.of_isCyclic {G : Type*} [Group G] [IsCyclic G] : HasFiniteRank G := by
  refine ⟨⟨1, le_rfl, fun H _ ↦ ?_⟩⟩
  have : IsCyclic H := Subgroup.isCyclic H
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := H)
  have hcl : Subgroup.closure (({x} : Finset H) : Set H) = ⊤ := by
    rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure, eq_top_iff]
    exact fun y _ ↦ hx y
  exact (Group.rank_le hcl).trans (Finset.card_singleton x).le

/-- Every finitely generated commutative group has finite Prüfer rank. -/
theorem HasFiniteRank.of_isMulCommutative_fg {G : Type*} [Group G] [IsMulCommutative G]
    [Group.FG G] : HasFiniteRank G := by
  classical
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := mul_comm' }
  obtain ⟨S, -, hS_cl⟩ := Group.rank_spec G
  let d := S.card
  let e : Fin d ≃ S := S.equivFin.symm
  let Φ : (Fin d → Multiplicative ℤ) →* G :=
    { toFun := fun f ↦ ∏ i : Fin d, (e i : G) ^ Multiplicative.toAdd (f i)
      map_one' := by simp
      map_mul' := fun f₁ f₂ ↦ by
        simp only [Pi.mul_apply, toAdd_mul, zpow_add, Finset.prod_mul_distrib] }
  have hΦ_surj : Function.Surjective Φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hS_cl, Subgroup.closure_le]
    intro s hs
    let i₀ : Fin d := e.symm ⟨s, hs⟩
    let singleOne : Fin d → Multiplicative ℤ :=
      fun i ↦ if i = i₀ then Multiplicative.ofAdd (1 : ℤ) else 1
    refine ⟨singleOne, ?_⟩
    change (∏ i : Fin d, (e i : G) ^ Multiplicative.toAdd (singleOne i)) = s
    rw [Finset.prod_eq_single i₀]
    · simp [singleOne, i₀]
    · intro j _ hj
      simp [singleOne, hj]
    · intro hi₀
      exact (hi₀ (Finset.mem_univ i₀)).elim
  exact HasFiniteRank.of_surjective Φ hΦ_surj

/-- Every finitely generated virtually abelian group has finite Prüfer rank. -/
theorem HasFiniteRank.of_isVirtuallyAbelian {G : Type*} [Group G] [Group.FG G]
    (h : IsVirtuallyAbelian G) : HasFiniteRank G := by
  obtain ⟨H, hH_comm, hH_fi⟩ := (isVirtuallyAbelian_iff _).mp h
  have : H.FiniteIndex := hH_fi
  let N : Subgroup G := H.normalCore
  have : IsMulCommutative N :=
    ⟨⟨fun a b ↦ Subtype.ext <| congrArg (Subtype.val : H → G) <|
      mul_comm' (⟨a.1, H.normalCore_le a.2⟩ : H) ⟨b.1, H.normalCore_le b.2⟩⟩⟩
  have : Group.FG N := (fg_iff_fg_of_finiteIndex N).mp ‹Group.FG G›
  have hN_rank : HasFiniteRank N := HasFiniteRank.of_isMulCommutative_fg
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  exact (hasFiniteRank_extension_iff N).mpr ⟨hN_rank, inferInstance⟩

end Group

end PruferRank

/-! ### 3. Infinite Rank of Wreath Products & Infinite-Rank Free Abelian Groups -/

section InfiniteRank

private lemma pow_eq_one_pi_multiplicative_zmod {d m : ℕ}
    (q : Fin d → Multiplicative (ZMod m)) : q ^ m = 1 := by
  funext j
  rw [Pi.pow_apply, Pi.one_apply, ← ofAdd_toAdd (q j), ← ofAdd_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, ofAdd_zero]

private lemma le_rank_pi_multiplicative_zmod (d m : ℕ) (hm : 2 ≤ m) :
    have : NeZero m := ⟨by omega⟩
    d ≤ Group.rank (Fin d → Multiplicative (ZMod m)) := by
  intro _
  classical
  have : Fact (1 < m) := ⟨by omega⟩
  -- Step 1: Build a surjective homomorphism `(T → Multiplicative (ZMod m)) →* Q` from a minimal
  -- generating finset `T`.
  let Q := Fin d → Multiplicative (ZMod m)
  obtain ⟨T, hT_card, hT_cl⟩ := Group.rank_spec Q
  let E : (T → Multiplicative (ZMod m)) →* Q :=
    { toFun := fun f ↦ ∏ t : T, (t : Q) ^ (Multiplicative.toAdd (f t)).val
      map_one' := by simp
      map_mul' := fun f₁ f₂ ↦ by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        let u : ZMod m := Multiplicative.toAdd (f₁ t)
        let v : ZMod m := Multiplicative.toAdd (f₂ t)
        change (t : Q) ^ (u + v).val = (t : Q) ^ u.val * (t : Q) ^ v.val
        rw [← pow_add, ZMod.val_add]
        conv_rhs => rw [← Nat.div_add_mod (u.val + v.val) m]
        rw [pow_add, pow_mul, pow_eq_one_pi_multiplicative_zmod, one_pow, one_mul] }
  have hE_surj : Function.Surjective E := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hT_cl, Subgroup.closure_le]
    intro q hq
    let t₀ : T := ⟨q, hq⟩
    let singleOne : T → Multiplicative (ZMod m) :=
      fun t ↦ if t = t₀ then Multiplicative.ofAdd (1 : ZMod m) else 1
    refine ⟨singleOne, ?_⟩
    change (∏ t : T, (t : Q) ^ (Multiplicative.toAdd (singleOne t)).val) = q
    rw [Finset.prod_eq_single t₀]
    · simp [singleOne, t₀, ZMod.val_one]
    · intro t _ ht
      simp [singleOne, ht]
    · intro ht₀
      exact (ht₀ (Finset.mem_univ t₀)).elim
  -- Step 2: Compare finite cardinalities `m ^ d ≤ m ^ T.card` to conclude `d ≤ T.card`.
  have hcard : Fintype.card Q ≤ Fintype.card (T → Multiplicative (ZMod m)) :=
    Fintype.card_le_of_surjective E hE_surj
  have hcm : Fintype.card (Multiplicative (ZMod m)) = m :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card m)
  have hcardQ : Fintype.card Q = m ^ d := by
    change Fintype.card (Fin d → Multiplicative (ZMod m)) = m ^ d
    rw [Fintype.card_fun, hcm, Fintype.card_fin]
  have hcardDom : Fintype.card (T → Multiplicative (ZMod m)) = m ^ T.card := by
    rw [Fintype.card_fun, hcm, Fintype.card_coe]
  rw [hcardQ, hcardDom] at hcard
  exact ((Nat.pow_le_pow_iff_right (by omega : 1 < m)).mp hcard).trans_eq hT_card

private lemma exists_surjective_zpowers_zmod {A : Type*} [Group A] {a : A} (ha : a ≠ 1) :
    ∃ (m : ℕ) (_ : 2 ≤ m) (ψ : Subgroup.zpowers a →* Multiplicative (ZMod m)),
      Function.Surjective ψ ∧
        ∀ n : ℤ, ψ ⟨a ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩ =
          Multiplicative.ofAdd (n : ZMod m) := by
  -- Step 1: Choose `m ≥ 2` dividing `orderOf a` (using `m = 2` when `a` has infinite order).
  let m : ℕ := if orderOf a = 0 then 2 else orderOf a
  have hm2 : 2 ≤ m := by
    by_cases h0 : orderOf a = 0
    · simp [m, h0]
    · have hne1 : orderOf a ≠ 1 := mt orderOf_eq_one_iff.mp ha
      simp only [m, h0, ↓reduceIte]
      omega
  have hdvd : (m : ℤ) ∣ (orderOf a : ℤ) := by by_cases h0 : orderOf a = 0 <;> simp [m, h0]
  -- Step 2: Factor the canonical quotient `Multiplicative ℤ →* Multiplicative (ZMod m)` through
  -- `Subgroup.zpowers a`.
  let castHom : Multiplicative ℤ →* Multiplicative (ZMod m) :=
    (Int.castAddHom (ZMod m)).toMultiplicative
  let p : Multiplicative ℤ →* Subgroup.zpowers a :=
    { toFun := fun x ↦ ⟨a ^ Multiplicative.toAdd x,
        Subgroup.mem_zpowers_iff.mpr ⟨Multiplicative.toAdd x, rfl⟩⟩
      map_one' := Subtype.ext (zpow_zero a)
      map_mul' := fun x y ↦ Subtype.ext (zpow_add a _ _) }
  have hp : Function.Surjective p := fun z ↦ by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp z.2
    exact ⟨Multiplicative.ofAdd n, Subtype.ext hn⟩
  have hker : p.ker ≤ castHom.ker := fun x hx ↦ by
    let z : ℤ := Multiplicative.toAdd x
    have hx1 : a ^ z = a ^ (0 : ℤ) := by
      rw [zpow_zero]
      exact congrArg Subtype.val hx
    have hmod : z ≡ 0 [ZMOD (m : ℤ)] :=
      (zpow_eq_zpow_iff_modEq.mp hx1).of_dvd hdvd
    have hcast : (z : ZMod m) = 0 := by
      simpa using (ZMod.intCast_eq_intCast_iff z 0 m).mpr hmod
    rw [MonoidHom.mem_ker]
    exact Multiplicative.toAdd.injective (by simpa [castHom, z] using hcast)
  let eZ : Multiplicative ℤ ⧸ p.ker ≃* Subgroup.zpowers a :=
    QuotientGroup.quotientKerEquivOfSurjective p hp
  let ψ : Subgroup.zpowers a →* Multiplicative (ZMod m) :=
    (QuotientGroup.lift p.ker castHom hker).comp eZ.symm.toMonoidHom
  have hψp : ∀ n : ℤ, ψ (p (Multiplicative.ofAdd n)) = Multiplicative.ofAdd (n : ZMod m) := by
    intro n
    have heZ : eZ.symm (p (Multiplicative.ofAdd n)) =
        QuotientGroup.mk (Multiplicative.ofAdd n) :=
      eZ.symm_apply_eq.mpr rfl
    simp [ψ, heZ, castHom]
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    have : NeZero m := ⟨by omega⟩
    let n : ℤ := (Multiplicative.toAdd y).val
    refine ⟨p (Multiplicative.ofAdd n), ?_⟩
    rw [hψp n]
    simp [n]
  exact ⟨m, hm2, ψ, hψ_surj, hψp⟩

namespace RestrictedBase

open _root_.RestrictedBase

/-- Over an infinite index type `I` with nontrivial base group `A`, the restricted direct product
`RestrictedBase A I` does not have finite Prüfer rank. -/
theorem not_hasFiniteRank {A I : Type*} [Group A] [Nontrivial A] [Infinite I] :
    ¬ Group.HasFiniteRank (RestrictedBase A I) := by
  intro hRank
  classical
  -- Step 1: Pick a nontrivial element `a ∈ A`, a cyclic quotient `⟨a⟩ ↠ ZMod m`, and `k + 1`
  -- distinct coordinates generating `H ≤ RestrictedBase A I`.
  obtain ⟨k, -, hk⟩ := hRank.exists_rank_bound
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  obtain ⟨m, hm2, ψ, -, hψ⟩ := exists_surjective_zpowers_zmod ha
  have : NeZero m := ⟨by omega⟩
  let ι : Fin (k + 1) ↪ I := Fin.valEmbedding.trans (Infinite.natEmbedding I)
  let S : Finset (RestrictedBase A I) := Finset.univ.image fun j : Fin (k + 1) ↦ single (ι j) a
  let H : Subgroup (RestrictedBase A I) := Subgroup.closure (S : Set (RestrictedBase A I))
  -- Step 2: Project `H` onto `Fin (k + 1) → Multiplicative (ZMod m)` and verify surjectivity.
  let evalHom (j : Fin (k + 1)) : RestrictedBase A I →* A :=
    (Pi.evalMonoidHom (fun _ : I ↦ A) (ι j)).comp (Subgroup.restrictedPi I A).subtype
  have hmemZ : ∀ (j : Fin (k + 1)) {f : RestrictedBase A I},
      f ∈ H → (f : I → A) (ι j) ∈ Subgroup.zpowers a := fun j {f} hf ↦ by
    have hle : H ≤ (Subgroup.zpowers a).comap (evalHom j) := by
      rw [Subgroup.closure_le]
      rintro g hg
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hg
      by_cases hjj : j = j'
      · subst hjj
        change ((single (ι j) a : RestrictedBase A I) : I → A) (ι j) ∈ Subgroup.zpowers a
        rw [single_apply_self]
        exact Subgroup.mem_zpowers a
      · change ((single (ι j') a : RestrictedBase A I) : I → A) (ι j) ∈ Subgroup.zpowers a
        rw [single_apply_of_ne (ι.injective.ne hjj)]
        exact one_mem _
    exact hle hf
  let coordHom (j : Fin (k + 1)) : H →* Multiplicative (ZMod m) :=
    ψ.comp (((evalHom j).comp H.subtype).codRestrict (Subgroup.zpowers a) fun f ↦ hmemZ j f.2)
  let Φ : H →* (Fin (k + 1) → Multiplicative (ZMod m)) := MonoidHom.pi coordHom
  have hΦ_surj : Function.Surjective Φ := fun w ↦ by
    let expW (j' : Fin (k + 1)) : ℤ := (Multiplicative.toAdd (w j')).val
    let gH : Fin (k + 1) → H := fun j' ↦ ⟨single (ι j') (a ^ expW j'), by
      rw [map_zpow]
      exact H.zpow_mem
        (Subgroup.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ j'))) _⟩
    refine ⟨(List.ofFn gH).prod, funext fun j ↦ ?_⟩
    have hprod : Φ (List.ofFn gH).prod = ∏ j' : Fin (k + 1), Φ (gH j') := by
      rw [map_list_prod, List.map_ofFn, List.prod_ofFn]; rfl
    rw [hprod, Finset.prod_apply, Finset.prod_eq_single j]
    · change ψ ⟨((single (ι j) (a ^ expW j) : RestrictedBase A I) : I → A) (ι j), _⟩ = w j
      have hsub : (⟨((single (ι j) (a ^ expW j) : RestrictedBase A I) : I → A) (ι j),
          hmemZ j (gH j).2⟩ : Subgroup.zpowers a) =
          ⟨a ^ expW j, Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩⟩ :=
        Subtype.ext (single_apply_self (ι j) _)
      rw [hsub, hψ]
      simp [expW]
    · intro j' _ hjj'
      change ψ ⟨((single (ι j') (a ^ expW j') : RestrictedBase A I) : I → A) (ι j), _⟩ = 1
      have hsub : (⟨((single (ι j') (a ^ expW j') : RestrictedBase A I) : I → A) (ι j),
          hmemZ j (gH j').2⟩ : Subgroup.zpowers a) = 1 :=
        Subtype.ext (single_apply_of_ne (ι.injective.ne (Ne.symm hjj')) _)
      rw [hsub, map_one]
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  -- Step 3: Derive `k + 1 ≤ Group.rank H ≤ k`, contradicting the uniform bound `k`.
  have hle1 : k + 1 ≤ Group.rank (Fin (k + 1) → Multiplicative (ZMod m)) :=
    le_rank_pi_multiplicative_zmod (k + 1) m hm2
  have hle2 : Group.rank (Fin (k + 1) → Multiplicative (ZMod m)) ≤ Group.rank H :=
    Group.rank_le_of_surjective Φ hΦ_surj
  have hle3 : Group.rank H ≤ k := hk H
  omega

end RestrictedBase

namespace RestrictedWreathProduct

/-- Whenever `A` is nontrivial and `I` is infinite, the permutational restricted wreath product
`RestrictedWreathProduct A Γ I` does not have finite Prüfer rank. -/
theorem not_hasFiniteRank {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I] [Nontrivial A]
    [Infinite I] : ¬ Group.HasFiniteRank (RestrictedWreathProduct A Γ I) :=
  fun _ ↦ RestrictedBase.not_hasFiniteRank
    (Group.HasFiniteRank.of_injective
      (SemidirectProduct.inl : RestrictedBase A I →* RestrictedWreathProduct A Γ I)
      SemidirectProduct.inl_injective)

end RestrictedWreathProduct

namespace StandardRestrictedWreathProduct

/-- Whenever `A` is nontrivial and `Γ` is infinite, the standard restricted wreath product
`StandardRestrictedWreathProduct A Γ` does not have finite Prüfer rank. -/
theorem not_hasFiniteRank {A Γ : Type*} [Group A] [Group Γ] [Nontrivial A] [Infinite Γ] :
    ¬ Group.HasFiniteRank (StandardRestrictedWreathProduct A Γ) :=
  RestrictedWreathProduct.not_hasFiniteRank

end StandardRestrictedWreathProduct

namespace Group

/-- Over an infinite index type `ι`, the free abelian group `Multiplicative (ι →₀ ℤ)` does not have
finite Prüfer rank. -/
theorem not_hasFiniteRank_multiplicative_finsupp_int {ι : Type*} [Infinite ι] :
    ¬ HasFiniteRank (Multiplicative (ι →₀ ℤ)) := by
  intro _
  let Φ : Multiplicative (ι →₀ ℤ) →* RestrictedBase (Multiplicative (ZMod 2)) ι :=
    { toFun := fun x ↦
        ⟨fun i ↦ Multiplicative.ofAdd (((Multiplicative.toAdd x) i : ℤ) : ZMod 2), by
          rw [Subgroup.mem_restrictedPi]
          refine (Multiplicative.toAdd x).support.finite_toSet.subset fun i hi ↦ ?_
          rw [Function.mem_mulSupport] at hi
          rw [Finset.mem_coe, Finsupp.mem_support_iff]
          intro h0
          exact hi (by simp [h0])⟩
      map_one' := _root_.RestrictedBase.ext fun _ ↦ rfl
      map_mul' := fun x y ↦ _root_.RestrictedBase.ext fun i ↦ by
        change Multiplicative.ofAdd (((Multiplicative.toAdd (x * y)) i : ℤ) : ZMod 2) =
          Multiplicative.ofAdd (((Multiplicative.toAdd x) i : ℤ) : ZMod 2) *
            Multiplicative.ofAdd (((Multiplicative.toAdd y) i : ℤ) : ZMod 2)
        rw [toAdd_mul, Finsupp.add_apply, Int.cast_add, ofAdd_add] }
  have hΦ_surj : Function.Surjective Φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← _root_.RestrictedBase.iSup_range_single,
      iSup_le_iff]
    rintro i _ ⟨c, rfl⟩
    classical
    refine ⟨Multiplicative.ofAdd (Finsupp.single i ((Multiplicative.toAdd c).val : ℤ)),
      _root_.RestrictedBase.ext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      simp [Φ]
    · simp [Φ, Finsupp.single_eq_of_ne hji, _root_.RestrictedBase.single_apply_of_ne hji]
  exact RestrictedBase.not_hasFiniteRank (HasFiniteRank.of_surjective Φ hΦ_surj)

end Group

/-! ### 4. Metabelianity of Commutative Wreath Products & `[Nontrivial]` Witnesses -/

namespace RestrictedWreathProduct

/-- When both `A` and `Γ` are commutative groups, the permutational restricted wreath product
`RestrictedWreathProduct A Γ I` is metabelian. -/
instance instIsMetabelianOfIsMulCommutative {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]
    [IsMulCommutative A] [IsMulCommutative Γ] :
    _root_.Group.IsMetabelian (RestrictedWreathProduct A Γ I) :=
  ⟨_root_.RestrictedWreathProduct.derivedSeries_two_eq_bot_of_isMulCommutative⟩

end RestrictedWreathProduct

namespace Group

/-- Positive `[Nontrivial]` witness: the infinite cyclic group `Multiplicative ℤ` is nontrivial,
infinite, and has finite Prüfer rank. -/
theorem hasFiniteRank_multiplicative_int :
    Nontrivial (Multiplicative ℤ) ∧ Infinite (Multiplicative ℤ) ∧
      HasFiniteRank (Multiplicative ℤ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end Group

namespace StandardRestrictedWreathProduct

/-- Negative / separation `[Nontrivial]` witness: the lamplighter group
`StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)` is nontrivial,
infinite, finitely generated, and metabelian, yet does not have finite Prüfer rank. -/
theorem lamplighter_fg_isMetabelian_not_hasFiniteRank :
    let L := StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)
    Nontrivial L ∧ Infinite L ∧ _root_.Group.FG L ∧ _root_.Group.IsMetabelian L ∧
      ¬ Group.HasFiniteRank L :=
  ⟨inferInstance,
    (_root_.RestrictedWreathProduct.infinite_iff).mpr (Or.inl inferInstance),
    inferInstance, inferInstance, not_hasFiniteRank⟩

end StandardRestrictedWreathProduct

end InfiniteRank

end PaperLib
