/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Quotient.NormalClosure

import PaperLib.GroupTheory.Quotient.TwoGenerator
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Property F(2), SQ-Universal Groups, and Non-Simplicity Criteria

Combining subgroup congruence extension (`Subgroup.HasCongruenceExtension`) with the
Neumann–Neumann realization of every countable group inside a quotient of `FreeGroup (Fin 2)`
shows that any group containing a congruence-extendable rank-two free subgroup is SQ-universal
(subquotient-universal), meaning every countable group embeds injectively into one of its
quotients. All results are proved unconditionally under standard Lean axioms.

We establish universe-independent elimination for `PaperLib.Group.IsSQUniversal`, upward
inheritance along surjective homomorphisms and quotients, isomorphism invariance of
`PaperLib.Group.IsSQUniversal` and `PaperLib.Group.HasPropertyF2`, the implication from
`PaperLib.Group.HasPropertyF2` to `PaperLib.Group.IsSQUniversal`, existence of rank-two free
subgroups inside SQ-universal groups, countable embeddings into simple SQ-universal groups,
non-simplicity of infinite cyclic groups and dihedral groups `DihedralGroup n` for `n ≠ 1`, the
resulting non-simplicity trichotomy, satisfiability on `FreeGroup (Fin 2)`, and failure on
commutative groups such as `Multiplicative ℤ`.

## Main definitions

* `PaperLib.Group.HasPropertyF2`, `PaperLib.Group.hasPropertyF2_iff`: groups containing a
  congruence-extendable subgroup isomorphic to `FreeGroup (Fin 2)`.
* `PaperLib.Group.IsSQUniversal`, `PaperLib.Group.isSQUniversal_iff`: groups whose quotients
  embed every countable group in the same universe.

## Main results

* `PaperLib.Group.IsSQUniversal.exists_normal_and_injective_univ`,
  `PaperLib.Group.isSQUniversal_iff_forall_univ`: universe-independent countable quotient embeddings
  via `FreeGroup (Fin 2)` quotients.
* `PaperLib.Group.IsSQUniversal.of_surjective`, `PaperLib.Group.IsSQUniversal.of_quotient`,
  `PaperLib.Group.IsSQUniversal.of_mulEquiv`, `PaperLib.MulEquiv.isSQUniversal_iff`,
  `PaperLib.Group.HasPropertyF2.of_mulEquiv`, `PaperLib.MulEquiv.hasPropertyF2_iff`: surjective
  pullback and cross-universe isomorphism invariance.
* `PaperLib.Group.HasPropertyF2.of_retract`,
  `PaperLib.Group.HasPropertyF2.of_split_freeGroup_fin_two`,
  `PaperLib.FreeGroup.instHasPropertyF2FinTwo`, `PaperLib.Group.HasPropertyF2.instIsSQUniversal`,
  `PaperLib.Group.HasPropertyF2.isSQUniversal`,
  `PaperLib.Group.IsSQUniversal.exists_injective_freeGroup_fin_two`,
  `PaperLib.Group.IsSQUniversal.exists_subgroup_mulEquiv_freeGroup_fin_two`: retract criteria,
  SQ-universality of groups with Property `F(2)`, and rank-two free subgroups of SQ-universal
  groups.
* `PaperLib.Group.IsSQUniversal.exists_injective_of_isSimpleGroup`,
  `PaperLib.Group.IsSQUniversal.exists_injective_prod_freeGroup_fin_two_of_isSimpleGroup`,
  `PaperLib.Group.IsSQUniversal.not_isSimpleGroup_of_not_exists_injective_prod_freeGroup_fin_two`:
  embeddings of countable groups and `FreeGroup (Fin 2) × FreeGroup (Fin 2)` into simple
  SQ-universal groups.
* `PaperLib.Group.finite_of_zpowers_eq_top_of_pow_eq_one`,
  `PaperLib.Group.finite_of_zpowers_eq_top_of_zpow_eq_one`,
  `PaperLib.Group.not_isSimpleGroup_of_infinite_of_isCyclic`,
  `PaperLib.DihedralGroup.not_isSimpleGroup`, `PaperLib.DihedralGroup.not_isSimpleGroup_zero`,
  `PaperLib.DihedralGroup.not_isSimpleGroup_of_mulEquiv_zero`,
  `PaperLib.Group.not_isSimpleGroup_of_trichotomy`: non-simplicity of infinite cyclic groups,
  dihedral groups `DihedralGroup n` (`n ≠ 1`), and groups satisfying the cyclic, infinite
  dihedral, or SQ-universal trichotomy without `FreeGroup (Fin 2) × FreeGroup (Fin 2)` subgroups.
* `PaperLib.FreeGroup.instIsSQUniversalFinTwo`,
  `PaperLib.Group.not_hasPropertyF2_of_isMulCommutative`,
  `PaperLib.Group.not_hasPropertyF2_of_commGroup`,
  `PaperLib.Group.not_isSQUniversal_of_isMulCommutative`,
  `PaperLib.Group.not_isSQUniversal_of_commGroup`,
  `PaperLib.Group.not_hasPropertyF2_multiplicative_int`,
  `PaperLib.Group.not_isSQUniversal_multiplicative_int`: positive witness on `FreeGroup (Fin 2)` and
  failure on commutative groups and `Multiplicative ℤ`.

## References

* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (1977), Springer-Verlag, Ch. IV, ISBN
  3-540-07642-5.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2-5, 12,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, Ch.
  3, ISBN 1-85233-587-4, Zbl 1003.00001.

## Tags

SQ-universal group, Property F(2), congruence extension, free group, non-simple group
-/

public section

namespace PaperLib

namespace Group

/-! ### Part 1: Property `F(2)` and SQ-Universal Groups -/

section Defs

universe u

/-- A group `G` has Property `F(2)` if there exists a subgroup `F ≤ G` isomorphic to the rank-two
free group `FreeGroup (Fin 2)` such that `F` satisfies `Subgroup.HasCongruenceExtension`. -/
class HasPropertyF2 (G : Type u) [_root_.Group G] : Prop where
  /-- Existence of a congruence-extendable subgroup isomorphic to `FreeGroup (Fin 2)`. -/
  exists_subgroup :
    ∃ F : Subgroup G, Nonempty (F ≃* FreeGroup (Fin 2)) ∧ F.HasCongruenceExtension

/-- Unfolding characterization of `PaperLib.Group.HasPropertyF2`. -/
theorem hasPropertyF2_iff (G : Type u) [_root_.Group G] :
    HasPropertyF2 G ↔
      ∃ F : Subgroup G, Nonempty (F ≃* FreeGroup (Fin 2)) ∧ F.HasCongruenceExtension :=
  ⟨fun h ↦ h.exists_subgroup, fun h ↦ ⟨h⟩⟩

/-- A group `G` in universe `u` is SQ-universal (subquotient-universal) if for every countable
group `C` in universe `u`, there exist a normal subgroup `N ◁ G` and an injective group
homomorphism `C →* G ⧸ N`. -/
class IsSQUniversal (G : Type u) [_root_.Group G] : Prop where
  /-- Every countable group in the same universe embeds injectively into a quotient of `G`. -/
  exists_normal_and_injective :
    ∀ (C : Type u) [_root_.Group C] [Countable C],
      ∃ (N : Subgroup G) (_ : N.Normal) (f : C →* G ⧸ N), Function.Injective f

/-- Unfolding characterization of `PaperLib.Group.IsSQUniversal`. -/
theorem isSQUniversal_iff (G : Type u) [_root_.Group G] :
    IsSQUniversal G ↔
      ∀ (C : Type u) [_root_.Group C] [Countable C],
        ∃ (N : Subgroup G) (_ : N.Normal) (f : C →* G ⧸ N), Function.Injective f :=
  ⟨fun h ↦ h.exists_normal_and_injective, fun h ↦ ⟨h⟩⟩

end Defs

/-! ### Part 2: Universe Elimination, Surjective Pullback, and Isomorphism Invariance -/

section Invariance

universe u v w

private lemma countable_freeGroup_fin_two : Countable (FreeGroup (Fin 2)) :=
  FreeGroup.toWord_injective.countable

private lemma exists_normal_and_injective_of_forall_univ {G : Type u} [_root_.Group G]
    (hG : ∀ (D : Type v) [_root_.Group D] [Countable D],
      ∃ (N : Subgroup G) (_ : N.Normal) (f : D →* G ⧸ N), Function.Injective f)
    (C : Type w) [_root_.Group C] [Countable C] :
    ∃ (N : Subgroup G) (_ : N.Normal) (f : C →* G ⧸ N), Function.Injective f := by
  obtain ⟨K, _, j, hj⟩ := _root_.Group.exists_normal_freeGroup_fin_two_and_injective C
  have hF2 : Countable (FreeGroup (Fin 2)) := countable_freeGroup_fin_two
  have hQ0 : Countable (FreeGroup (Fin 2) ⧸ K) := (QuotientGroup.mk'_surjective K).countable
  have hUL : Countable (ULift.{v} (FreeGroup (Fin 2) ⧸ K)) := Equiv.ulift.injective.countable
  obtain ⟨N, hN, f₀, hf₀⟩ := hG (ULift.{v} (FreeGroup (Fin 2) ⧸ K))
  exact ⟨N, hN,
    (f₀.comp (MulEquiv.ulift (α := FreeGroup (Fin 2) ⧸ K)).symm.toMonoidHom).comp j,
    hf₀.comp ((MulEquiv.ulift (α := FreeGroup (Fin 2) ⧸ K)).symm.injective.comp hj)⟩

/-- Universe-independent elimination for `PaperLib.Group.IsSQUniversal`: if `G` is SQ-universal,
then every countable group `C` in any universe embeds injectively into `G ⧸ N` for some normal
subgroup `N ◁ G`. -/
theorem IsSQUniversal.exists_normal_and_injective_univ {G : Type u} [_root_.Group G]
    [IsSQUniversal G] (C : Type v) [_root_.Group C] [Countable C] :
    ∃ (N : Subgroup G) (_ : N.Normal) (f : C →* G ⧸ N), Function.Injective f :=
  exists_normal_and_injective_of_forall_univ IsSQUniversal.exists_normal_and_injective C

/-- A group `G` in universe `u` is SQ-universal if and only if every countable group `C` in a
given universe `v` embeds injectively into a quotient `G ⧸ N` by some normal subgroup `N ◁ G`. -/
theorem isSQUniversal_iff_forall_univ (G : Type u) [_root_.Group G] :
    IsSQUniversal G ↔
      ∀ (C : Type v) [_root_.Group C] [Countable C],
        ∃ (N : Subgroup G) (_ : N.Normal) (f : C →* G ⧸ N), Function.Injective f :=
  ⟨fun _ C _ _ ↦ IsSQUniversal.exists_normal_and_injective_univ C,
   fun h ↦ ⟨fun C _ _ ↦ exists_normal_and_injective_of_forall_univ h C⟩⟩

/-- Upward inheritance of `PaperLib.Group.IsSQUniversal` along a surjective group homomorphism
`q : G →* Q`. -/
theorem IsSQUniversal.of_surjective {G : Type u} {Q : Type v} [_root_.Group G] [_root_.Group Q]
    [IsSQUniversal Q] (q : G →* Q) (hq : Function.Surjective q) : IsSQUniversal G where
  exists_normal_and_injective C _ _ := by
    obtain ⟨N, _, f, hf⟩ := IsSQUniversal.exists_normal_and_injective_univ (G := Q) C
    let π : G →* Q ⧸ N := (QuotientGroup.mk' N).comp q
    have hπ : Function.Surjective π := (QuotientGroup.mk'_surjective N).comp hq
    let e : G ⧸ π.ker ≃* Q ⧸ N := QuotientGroup.quotientKerEquivOfSurjective π hπ
    exact ⟨π.ker, inferInstance, e.symm.toMonoidHom.comp f, e.symm.injective.comp hf⟩

/-- If a quotient `G ⧸ N` by a normal subgroup `N ◁ G` is SQ-universal, then `G` is
SQ-universal. -/
theorem IsSQUniversal.of_quotient {G : Type u} [_root_.Group G] (N : Subgroup G) [N.Normal]
    [IsSQUniversal (G ⧸ N)] : IsSQUniversal G :=
  IsSQUniversal.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Forward transfer of `PaperLib.Group.IsSQUniversal` along a group isomorphism `e : G ≃* H`. -/
theorem IsSQUniversal.of_mulEquiv {G : Type u} {H : Type v} [_root_.Group G] [_root_.Group H]
    [IsSQUniversal G] (e : G ≃* H) : IsSQUniversal H :=
  IsSQUniversal.of_surjective e.symm.toMonoidHom e.symm.surjective

/-- Forward transfer of `PaperLib.Group.HasPropertyF2` along a group isomorphism `e : G ≃* H`. -/
theorem HasPropertyF2.of_mulEquiv {G : Type u} {H : Type v} [_root_.Group G] [_root_.Group H]
    [HasPropertyF2 G] (e : G ≃* H) : HasPropertyF2 H where
  exists_subgroup := by
    obtain ⟨F, ⟨eF⟩, hF⟩ := HasPropertyF2.exists_subgroup (G := G)
    exact ⟨F.map (e : G →* H), ⟨(e.subgroupMap F).symm.trans eF⟩, hF.map_mulEquiv e⟩

end Invariance

end Group

namespace MulEquiv

universe u v

/-- Isomorphism invariance of `PaperLib.Group.IsSQUniversal` across universes. -/
theorem isSQUniversal_iff {G : Type u} {H : Type v} [_root_.Group G] [_root_.Group H] (e : G ≃* H) :
    Group.IsSQUniversal G ↔ Group.IsSQUniversal H :=
  ⟨fun _ ↦ Group.IsSQUniversal.of_mulEquiv e, fun _ ↦ Group.IsSQUniversal.of_mulEquiv e.symm⟩

/-- Isomorphism invariance of `PaperLib.Group.HasPropertyF2` across universes. -/
theorem hasPropertyF2_iff {G : Type u} {H : Type v} [_root_.Group G] [_root_.Group H] (e : G ≃* H) :
    Group.HasPropertyF2 G ↔ Group.HasPropertyF2 H :=
  ⟨fun _ ↦ Group.HasPropertyF2.of_mulEquiv e, fun _ ↦ Group.HasPropertyF2.of_mulEquiv e.symm⟩

end MulEquiv

/-! ### Part 3: Retracts, Property `F(2)` Implies SQ-Universality, and Rank-Two Free Subgroups -/

namespace Group

section PropertyF2AndFreeSubgroups

universe u

private lemma not_exists_injective_freeGroup_fin_two_of_isMulCommutative {G : Type u}
    [_root_.Group G] [IsMulCommutative G] :
    ¬ ∃ φ : FreeGroup (Fin 2) →* G, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  have hcomm : Commute (FreeGroup.of (0 : Fin 2)) (FreeGroup.of 1) :=
    show FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 = FreeGroup.of 1 * FreeGroup.of 0 from
      hφ (by simp only [map_mul, mul_comm'])
  exact absurd (FreeGroup.eq_of_commute_of_of hcomm) (by decide)

/-- Any group `G` containing a subgroup `F ≤ G` isomorphic to `FreeGroup (Fin 2)` that is a
retract of `G` satisfies `PaperLib.Group.HasPropertyF2`. -/
theorem HasPropertyF2.of_retract {G : Type u} [_root_.Group G] {F : Subgroup G}
    (hF : Nonempty (F ≃* FreeGroup (Fin 2))) (r : G →* F) (hr : ∀ x : F, r x = x) :
    HasPropertyF2 G :=
  ⟨⟨F, hF, Subgroup.HasCongruenceExtension.of_retract r hr⟩⟩

/-- Any group `G` admitting homomorphisms `ι : FreeGroup (Fin 2) →* G` and
`π : G →* FreeGroup (Fin 2)` satisfying `∀ x, π (ι x) = x` has Property `F(2)`. -/
theorem HasPropertyF2.of_split_freeGroup_fin_two {G : Type u} [_root_.Group G]
    (ι : FreeGroup (Fin 2) →* G) (π : G →* FreeGroup (Fin 2))
    (hsplit : ∀ x : FreeGroup (Fin 2), π (ι x) = x) : HasPropertyF2 G := by
  let e : FreeGroup (Fin 2) ≃* ι.range :=
    MonoidHom.ofInjective (Function.LeftInverse.injective hsplit)
  refine HasPropertyF2.of_retract ⟨e.symm⟩ (e.toMonoidHom.comp π) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, MonoidHom.ofInjective_apply,
    hsplit]

/-- No group with commutative multiplication satisfies `PaperLib.Group.HasPropertyF2`. -/
theorem not_hasPropertyF2_of_isMulCommutative (G : Type u) [_root_.Group G] [IsMulCommutative G] :
    ¬ HasPropertyF2 G := by
  rintro ⟨⟨F, ⟨eF⟩, -⟩⟩
  exact not_exists_injective_freeGroup_fin_two_of_isMulCommutative
    ⟨F.subtype.comp eF.symm.toMonoidHom, Subtype.val_injective.comp eF.symm.injective⟩

/-- No commutative group satisfies `PaperLib.Group.HasPropertyF2`. -/
theorem not_hasPropertyF2_of_commGroup (G : Type u) [CommGroup G] : ¬ HasPropertyF2 G :=
  not_hasPropertyF2_of_isMulCommutative G

namespace HasPropertyF2

/-- Every group satisfying `PaperLib.Group.HasPropertyF2` is SQ-universal. -/
instance (priority := 100) instIsSQUniversal (G : Type u) [_root_.Group G] [HasPropertyF2 G] :
    IsSQUniversal G where
  exists_normal_and_injective C _ _ := by
    obtain ⟨F, ⟨eF⟩, hF⟩ := HasPropertyF2.exists_subgroup (G := G)
    obtain ⟨K, _, j, hj⟩ := _root_.Group.exists_normal_freeGroup_fin_two_and_injective C
    let ψ : F →* FreeGroup (Fin 2) ⧸ K := (QuotientGroup.mk' K).comp eF.toMonoidHom
    have hψ : Function.Surjective ψ := (QuotientGroup.mk'_surjective K).comp eF.surjective
    let eQ : F ⧸ ψ.ker ≃* FreeGroup (Fin 2) ⧸ K :=
      QuotientGroup.quotientKerEquivOfSurjective ψ hψ
    exact ⟨Subgroup.normalClosure (Subtype.val '' (ψ.ker : Set F)), inferInstance,
      ((F.quotientToNormalClosureQuotient ψ.ker).comp eQ.symm.toMonoidHom).comp j,
      (hF.injective_quotientToNormalClosureQuotient ψ.ker).comp (eQ.symm.injective.comp hj)⟩

/-- Every group with Property `F(2)` is SQ-universal. -/
theorem isSQUniversal {G : Type u} [_root_.Group G] (h : HasPropertyF2 G) : IsSQUniversal G :=
  @instIsSQUniversal G _ h

end HasPropertyF2

/-- Every SQ-universal group admits an injective group homomorphism from `FreeGroup (Fin 2)`. -/
theorem IsSQUniversal.exists_injective_freeGroup_fin_two {G : Type u} [_root_.Group G]
    [IsSQUniversal G] : ∃ φ : FreeGroup (Fin 2) →* G, Function.Injective φ := by
  have : Countable (FreeGroup (Fin 2)) := countable_freeGroup_fin_two
  obtain ⟨N, _, f, hf⟩ :=
    IsSQUniversal.exists_normal_and_injective_univ (G := G) (FreeGroup (Fin 2))
  choose g hg using fun i : Fin 2 ↦ QuotientGroup.mk'_surjective N (f (FreeGroup.of i))
  let φ : FreeGroup (Fin 2) →* G := FreeGroup.lift g
  have hcomp (w : FreeGroup (Fin 2)) : QuotientGroup.mk' N (φ w) = f w := by
    have h1 := FreeGroup.lift_unique ((QuotientGroup.mk' N).comp φ)
      (f := fun i ↦ QuotientGroup.mk' N (g i))
      (fun i ↦ by simp only [MonoidHom.comp_apply, φ, FreeGroup.lift_apply_of]) (x := w)
    have h2 := FreeGroup.lift_unique f (f := fun i ↦ QuotientGroup.mk' N (g i))
      (fun i ↦ (hg i).symm) (x := w)
    exact h1.trans h2.symm
  exact ⟨φ, fun _ _ hxy ↦ hf (by rw [← hcomp, ← hcomp, hxy])⟩

/-- Every SQ-universal group contains a subgroup isomorphic to `FreeGroup (Fin 2)`. -/
theorem IsSQUniversal.exists_subgroup_mulEquiv_freeGroup_fin_two {G : Type u} [_root_.Group G]
    [IsSQUniversal G] : ∃ F : Subgroup G, Nonempty (F ≃* FreeGroup (Fin 2)) := by
  obtain ⟨φ, hφ⟩ := IsSQUniversal.exists_injective_freeGroup_fin_two (G := G)
  exact ⟨φ.range, ⟨(MonoidHom.ofInjective hφ).symm⟩⟩

end PropertyF2AndFreeSubgroups

end Group

namespace FreeGroup

/-- The rank-two free group `FreeGroup (Fin 2)` satisfies `PaperLib.Group.HasPropertyF2`. -/
instance instHasPropertyF2FinTwo : Group.HasPropertyF2 (_root_.FreeGroup (Fin 2)) :=
  ⟨⟨⊤, ⟨Subgroup.topEquiv⟩, inferInstance⟩⟩

end FreeGroup

/-! ### Part 4: Simple SQ-Universal Groups and Non-Simplicity Trichotomy -/

namespace DihedralGroup

universe u

/-- For every `n ≠ 1`, the dihedral group `DihedralGroup n` (including the infinite dihedral group
`DihedralGroup 0`) is not simple. -/
theorem not_isSimpleGroup {n : ℕ} (hn : n ≠ 1) : ¬ IsSimpleGroup (_root_.DihedralGroup n) := by
  intro hS
  rcases hS.eq_bot_or_eq_top_of_normal (TauCeti.dihedralRotations n) with hbot | htop
  · have hr1 : _root_.DihedralGroup.r (1 : ZMod n) = 1 :=
      Subgroup.mem_bot.mp (hbot ▸ TauCeti.r_mem_dihedralRotations 1)
    have hord := congrArg orderOf hr1
    rw [_root_.DihedralGroup.orderOf_r_one, orderOf_one] at hord
    exact hn hord
  · exact TauCeti.sr_notMem_dihedralRotations (0 : ZMod n) (htop ▸ Subgroup.mem_top _)

/-- The infinite dihedral group `DihedralGroup 0` is not simple. -/
theorem not_isSimpleGroup_zero : ¬ IsSimpleGroup (_root_.DihedralGroup 0) :=
  not_isSimpleGroup Nat.zero_ne_one

/-- Any group isomorphic to the infinite dihedral group `DihedralGroup 0` is not simple. -/
theorem not_isSimpleGroup_of_mulEquiv_zero {G : Type u} [_root_.Group G]
    (e : G ≃* _root_.DihedralGroup 0) : ¬ IsSimpleGroup G :=
  fun hS ↦ not_isSimpleGroup_zero (e.isSimpleGroup_congr.mp hS)

end DihedralGroup

namespace Group

section SimpleAndTrichotomy

universe u v

/-- If `G` is both SQ-universal and simple, then every countable group `C` (in any universe)
embeds injectively into `G`. -/
theorem IsSQUniversal.exists_injective_of_isSimpleGroup {G : Type u} [_root_.Group G]
    [IsSQUniversal G] [IsSimpleGroup G] (C : Type v) [_root_.Group C] [Countable C] :
    ∃ φ : C →* G, Function.Injective φ := by
  have : Countable (Equiv.Perm (Fin 2)) := DFunLike.coe_injective.countable
  obtain ⟨N, hN, f, hf⟩ :=
    IsSQUniversal.exists_normal_and_injective_univ (G := G) (C × Equiv.Perm (Fin 2))
  rcases hN.eq_bot_or_eq_top with hbot | htop
  · let eG : G ⧸ N ≃* G :=
      (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
    exact ⟨eG.toMonoidHom.comp (f.comp (MonoidHom.inl C (Equiv.Perm (Fin 2)))),
      eG.injective.comp (hf.comp fun _ _ h ↦ congrArg Prod.fst h)⟩
  · exfalso
    have h1 : f (1, Equiv.swap (0 : Fin 2) 1) = f 1 := by
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N (f (1, Equiv.swap 0 1))
      rw [← hx, map_one]
      exact (QuotientGroup.eq_one_iff x).mpr (htop ▸ Subgroup.mem_top x)
    have hswap : Equiv.swap (0 : Fin 2) 1 = 1 := congrArg Prod.snd (hf h1)
    have h01 : (Equiv.swap (0 : Fin 2) 1) 0 = (1 : Equiv.Perm (Fin 2)) 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) hswap
    exact absurd h01 (by decide)

/-- Every simple SQ-universal group admits an injective group homomorphism from the direct product
`FreeGroup (Fin 2) × FreeGroup (Fin 2)`. -/
theorem IsSQUniversal.exists_injective_prod_freeGroup_fin_two_of_isSimpleGroup {G : Type u}
    [_root_.Group G] [IsSQUniversal G] [IsSimpleGroup G] :
    ∃ φ : _root_.FreeGroup (Fin 2) × _root_.FreeGroup (Fin 2) →* G, Function.Injective φ :=
  have : Countable (_root_.FreeGroup (Fin 2)) := countable_freeGroup_fin_two
  IsSQUniversal.exists_injective_of_isSimpleGroup
    (_root_.FreeGroup (Fin 2) × _root_.FreeGroup (Fin 2))

/-- If `G` is SQ-universal and `FreeGroup (Fin 2) × FreeGroup (Fin 2)` does not embed injectively
into `G`, then `G` is not simple. -/
theorem IsSQUniversal.not_isSimpleGroup_of_not_exists_injective_prod_freeGroup_fin_two
    {G : Type u} [_root_.Group G] [IsSQUniversal G]
    (h : ¬ ∃ φ : _root_.FreeGroup (Fin 2) × _root_.FreeGroup (Fin 2) →* G, Function.Injective φ) :
    ¬ IsSimpleGroup G :=
  fun hS ↦ h (@IsSQUniversal.exists_injective_prod_freeGroup_fin_two_of_isSimpleGroup G _ _ hS)

/-- If `G` is generated by a single element `g₀` satisfying `g₀ ^ m = 1` for some positive natural
number `0 < m`, then `G` is finite. -/
theorem finite_of_zpowers_eq_top_of_pow_eq_one {G : Type u} [_root_.Group G] {g₀ : G} {m : ℕ}
    (hgen : Subgroup.zpowers g₀ = ⊤) (hm : 0 < m) (hpow : g₀ ^ m = 1) : Finite G := by
  have : Finite (Subgroup.zpowers g₀) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow⟩).finite_zpowers
  have : Finite (⊤ : Subgroup G) := hgen ▸ this
  exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv

/-- If `G` is generated by a single element `g₀` satisfying `g₀ ^ m = 1` for some positive integer
`0 < m`, then `G` is finite. -/
theorem finite_of_zpowers_eq_top_of_zpow_eq_one {G : Type u} [_root_.Group G] {g₀ : G} {m : ℤ}
    (hgen : Subgroup.zpowers g₀ = ⊤) (hm : 0 < m) (hpow : g₀ ^ m = 1) : Finite G :=
  finite_of_zpowers_eq_top_of_pow_eq_one (m := m.toNat) hgen (by omega)
    (by rw [← zpow_natCast, Int.toNat_of_nonneg hm.le, hpow])

/-- Every infinite cyclic group is not simple. -/
theorem not_isSimpleGroup_of_infinite_of_isCyclic {G : Type u} [_root_.Group G] [Infinite G]
    [IsCyclic G] : ¬ IsSimpleGroup G := fun _ ↦
  have : Finite G := @IsSimpleGroup.finite G IsCyclic.commGroup ‹_›
  not_finite G

/-- If `G` is an infinite group into which `FreeGroup (Fin 2) × FreeGroup (Fin 2)` does not embed
injectively, and `G` is cyclic, isomorphic to `DihedralGroup 0`, or SQ-universal, then `G` is not
simple. -/
theorem not_isSimpleGroup_of_trichotomy {G : Type u} [_root_.Group G] [Infinite G]
    (hprod :
      ¬ ∃ φ : _root_.FreeGroup (Fin 2) × _root_.FreeGroup (Fin 2) →* G, Function.Injective φ)
    (htri : IsCyclic G ∨ Nonempty (G ≃* _root_.DihedralGroup 0) ∨ IsSQUniversal G) :
    ¬ IsSimpleGroup G := by
  rcases htri with hcyc | ⟨⟨e⟩⟩ | hsq
  · exact @not_isSimpleGroup_of_infinite_of_isCyclic G _ _ hcyc
  · exact DihedralGroup.not_isSimpleGroup_of_mulEquiv_zero e
  · exact @IsSQUniversal.not_isSimpleGroup_of_not_exists_injective_prod_freeGroup_fin_two
      G _ hsq hprod

end SimpleAndTrichotomy

/-! ### Part 5: Satisfiability on `FreeGroup (Fin 2)` and Failure on Commutative Groups -/

section Witnesses

universe u

/-- No group with commutative multiplication is SQ-universal. -/
theorem not_isSQUniversal_of_isMulCommutative (G : Type u) [_root_.Group G] [IsMulCommutative G] :
    ¬ IsSQUniversal G :=
  fun h ↦ not_exists_injective_freeGroup_fin_two_of_isMulCommutative
    (@IsSQUniversal.exists_injective_freeGroup_fin_two G _ h)

/-- No commutative group is SQ-universal. -/
theorem not_isSQUniversal_of_commGroup (G : Type u) [CommGroup G] : ¬ IsSQUniversal G :=
  not_isSQUniversal_of_isMulCommutative G

/-- The nontrivial infinite cyclic group `Multiplicative ℤ` does not satisfy
`PaperLib.Group.HasPropertyF2`. -/
theorem not_hasPropertyF2_multiplicative_int : ¬ HasPropertyF2 (Multiplicative ℤ) :=
  not_hasPropertyF2_of_commGroup (Multiplicative ℤ)

/-- The nontrivial infinite cyclic group `Multiplicative ℤ` is not SQ-universal. -/
theorem not_isSQUniversal_multiplicative_int : ¬ IsSQUniversal (Multiplicative ℤ) :=
  not_isSQUniversal_of_commGroup (Multiplicative ℤ)

end Witnesses

end Group

namespace FreeGroup

/-- The rank-two free group `FreeGroup (Fin 2)` is SQ-universal. -/
instance instIsSQUniversalFinTwo : Group.IsSQUniversal (_root_.FreeGroup (Fin 2)) :=
  inferInstance

end FreeGroup

end PaperLib

end
