/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Torsion.Homocyclic

import Mathlib.Data.DFinsupp.Encodable
import TauCeti.GroupTheory.Torsion

/-!
# Countable Subsemigroups of Bounded Torsion and Bounded-Exponent Abelian Groups

Group-theoretic core for the countability of countable subdirect powers of finite abelian groups
(Hickin--Plotkin 1981, McKenzie 1982; cf. Clayton--Ruškuc 2022): nonempty subsemigroups of
bounded-torsion groups (and finite-group direct powers `X → G`) are subgroups; countable
bounded-exponent abelian groups are classified by countable multiplicity profiles via primary
decomposition and Prüfer's first theorem; and finite commutative groups have countably many
isomorphism classes of countable nonempty subsemigroups (and subgroups) of `ℕ → G`.

## Main declarations

- `PaperLib.Group.subgroupOfSubsemigroupOfPowEqOne`,
  `PaperLib.Group.subsemigroupMulEquivSubgroupOfPowEqOne`,
  `PaperLib.Group.exists_subgroup_of_subsemigroup_of_pow_eq_one`,
  `PaperLib.Group.pi_pow_natCard_eq_one`,
  `PaperLib.Group.exists_subgroup_of_subsemigroup_pi_of_finite`
- `PaperLib.AddCommGroup.BoundedAbelianIndex`,
  `PaperLib.AddCommGroup.instFiniteBoundedAbelianIndex`,
  `PaperLib.AddCommGroup.instCountableBoundedAbelianProfile`,
  `PaperLib.AddCommGroup.BoundedAbelianModel`, `PaperLib.AddCommGroup.boundedAbelianModelEquiv`,
  `PaperLib.AddCommGroup.zmodFourProdZmodTwoEquiv`,
  `PaperLib.AddCommGroup.exists_addEquiv_boundedAbelianModel_of_countable`
- `PaperLib.Group.exists_mulEquiv_multiplicative_boundedAbelianModel_of_countable`,
  `PaperLib.Group.subsemigroupMulEquivSetoid`, `PaperLib.Group.subgroupMulEquivSetoid`,
  `PaperLib.Group.countable_quotient_of_subsemigroup_pi_family`,
  `PaperLib.Group.countable_quotient_mulEquiv_subsemigroup_pi`,
  `PaperLib.Group.countable_quotient_mulEquiv_of_finite_commGroup_subsemigroup`,
  `PaperLib.Group.cardinalMk_quotient_mulEquiv_of_finite_commGroup_subsemigroup`,
  `PaperLib.Group.countable_quotient_mulEquiv_of_finite_commGroup_subgroup`,
  `PaperLib.Group.cardinalMk_quotient_mulEquiv_of_finite_commGroup_subgroup`
- `PaperLib.AddCommGroup.zmodFourProdZmodTwoProfile`,
  `PaperLib.AddCommGroup.exists_nontrivial_zmodFourProdZmodTwo_boundedAbelianModel`,
  `PaperLib.Group.exists_nontrivial_top_subsemigroup_pi_bool_zmodTwo`,
  `PaperLib.Group.exists_nontrivial_subsemigroup_not_subgroup_of_unbounded`,
  `PaperLib.Group.exists_nontrivial_quotient_mulEquiv_zmodTwo`
-/

public section

open scoped DirectSum

namespace PaperLib

/-! ### Nonempty Subsemigroups of Bounded Torsion Groups -/
section BoundedTorsionSubsemigroups
namespace Group

@[to_additive]
private lemma subsemigroup_pow_succ_mem {H : Type*} [Monoid H] (T : Subsemigroup H)
    {x : H} (hx : x ∈ T) : ∀ m : ℕ, x ^ (m + 1) ∈ T
  | 0 => by simpa using hx
  | m + 1 => by rw [pow_succ]; exact T.mul_mem (subsemigroup_pow_succ_mem T hx m) hx

@[to_additive]
private lemma one_mem_of_pow_eq_one {H : Type*} [Group H] (T : Subsemigroup H)
    (hne : (T : Set H).Nonempty) {n : ℕ} (hn : 0 < n) (hpow : ∀ x : H, x ^ n = 1) :
    (1 : H) ∈ T := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [← hpow x₀, (Nat.sub_add_cancel hn).symm]; exact subsemigroup_pow_succ_mem T hx₀ (n - 1)

/-- Subgroup formed by a nonempty subsemigroup `T` of a group `H` with `∀ x : H, x ^ n = 1`
(`0 < n`). -/
@[expose, to_additive /-- Additive subgroup formed by a nonempty additive subsemigroup `T` of an
additive group `H` with `∀ x : H, n • x = 0` (`0 < n`). -/]
def subgroupOfSubsemigroupOfPowEqOne {H : Type*} [Group H] (T : Subsemigroup H)
    (hne : (T : Set H).Nonempty) {n : ℕ} (hn : 0 < n) (hpow : ∀ x : H, x ^ n = 1) :
    Subgroup H where
  carrier := T
  mul_mem' := T.mul_mem
  one_mem' := by exact one_mem_of_pow_eq_one T hne hn hpow
  inv_mem' := fun {x} hx ↦ by
    rw [inv_eq_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hn, hpow x])]
    rcases Nat.eq_or_lt_of_le hn with rfl | _
    · simpa using one_mem_of_pow_eq_one T hne hn hpow
    · rw [show n - 1 = (n - 2) + 1 by omega]; exact subsemigroup_pow_succ_mem T hx (n - 2)

/-- Definitional unfolding of `PaperLib.Group.subgroupOfSubsemigroupOfPowEqOne`. -/
@[to_additive
  /-- Definitional unfolding of `PaperLib.AddGroup.addSubgroupOfAddSubsemigroupOfNsmulEqZero`. -/]
lemma subgroupOfSubsemigroupOfPowEqOne_def {H : Type*} [Group H] (T : Subsemigroup H)
    (hne : (T : Set H).Nonempty) {n : ℕ} (hn : 0 < n) (hpow : ∀ x : H, x ^ n = 1) :
    (subgroupOfSubsemigroupOfPowEqOne T hne hn hpow : Set H) = T := rfl

@[to_additive (attr := simp, grind =)]
lemma coe_subgroupOfSubsemigroupOfPowEqOne {H : Type*} [Group H] (T : Subsemigroup H)
    (hne : (T : Set H).Nonempty) {n : ℕ} (hn : 0 < n) (hpow : ∀ x : H, x ^ n = 1) :
    (subgroupOfSubsemigroupOfPowEqOne T hne hn hpow : Set H) = T := rfl

@[to_additive (attr := simp, grind =)]
lemma mem_subgroupOfSubsemigroupOfPowEqOne {H : Type*} [Group H] (T : Subsemigroup H)
    (hne : (T : Set H).Nonempty) {n : ℕ} (hn : 0 < n) (hpow : ∀ x : H, x ^ n = 1) {x : H} :
    x ∈ subgroupOfSubsemigroupOfPowEqOne T hne hn hpow ↔ x ∈ T := Iff.rfl

/-- Multiplicative equivalence between `T` and `PaperLib.Group.subgroupOfSubsemigroupOfPowEqOne`. -/
@[expose, to_additive /-- Additive equivalence between `T` and
`PaperLib.AddGroup.addSubgroupOfAddSubsemigroupOfNsmulEqZero`. -/]
def subsemigroupMulEquivSubgroupOfPowEqOne {H : Type*} [Group H] (T : Subsemigroup H)
    (hne : (T : Set H).Nonempty) {n : ℕ} (hn : 0 < n) (hpow : ∀ x : H, x ^ n = 1) :
    T ≃* subgroupOfSubsemigroupOfPowEqOne T hne hn hpow where
  toFun x := ⟨x.1, x.2⟩; invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.Group.subsemigroupMulEquivSubgroupOfPowEqOne`. -/
@[to_additive
  /-- Definitional unfolding of `PaperLib.AddGroup.addSubsemigroupAddEquivAddSubgroup`. -/]
lemma subsemigroupMulEquivSubgroupOfPowEqOne_def {H : Type*} [Group H] (T : Subsemigroup H)
    (hne : (T : Set H).Nonempty) {n : ℕ} (hn : 0 < n) (hpow : ∀ x : H, x ^ n = 1) :
    subsemigroupMulEquivSubgroupOfPowEqOne T hne hn hpow =
      ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ := rfl

@[to_additive (attr := simp, grind =)]
lemma coe_subsemigroupMulEquivSubgroupOfPowEqOne_apply {H : Type*} [Group H] (T : Subsemigroup H)
    (hne : (T : Set H).Nonempty) {n : ℕ} (hn : 0 < n) (hpow : ∀ x : H, x ^ n = 1) (x : T) :
    (subsemigroupMulEquivSubgroupOfPowEqOne T hne hn hpow x : H) = x.1 := rfl

@[to_additive (attr := simp, grind =)]
lemma coe_subsemigroupMulEquivSubgroupOfPowEqOne_symm_apply {H : Type*} [Group H]
    (T : Subsemigroup H) (hne : (T : Set H).Nonempty) {n : ℕ} (hn : 0 < n)
    (hpow : ∀ x : H, x ^ n = 1) (x : subgroupOfSubsemigroupOfPowEqOne T hne hn hpow) :
    ((subsemigroupMulEquivSubgroupOfPowEqOne T hne hn hpow).symm x : H) = x.1 := rfl

/-- Every nonempty subsemigroup `T` of a group `H` satisfying `∀ x : H, x ^ n = 1` (`0 < n`) is
the carrier of a subgroup of `H`. -/
@[to_additive /-- Every nonempty additive subsemigroup `T` of an additive group `H` satisfying
`∀ x : H, n • x = 0` (`0 < n`) is the carrier of an additive subgroup of `H`. -/]
theorem exists_subgroup_of_subsemigroup_of_pow_eq_one {H : Type*} [Group H] (T : Subsemigroup H)
    (hne : (T : Set H).Nonempty) {n : ℕ} (hn : 0 < n) (hpow : ∀ x : H, x ^ n = 1) :
    ∃ K : Subgroup H, (K : Set H) = T :=
  ⟨subgroupOfSubsemigroupOfPowEqOne T hne hn hpow, rfl⟩

/-- Every element of `X → G` for a group `G` satisfies `x ^ Nat.card G = 1`. -/
@[to_additive (attr := simp, grind =) /-- Every element of `X → G` for an additive group `G`
satisfies `Nat.card G • x = 0`. -/]
theorem pi_pow_natCard_eq_one {X G : Type*} [Group G] (x : X → G) :
    x ^ Nat.card G = 1 := by ext i; exact pow_card_eq_one'

/-- Every nonempty subsemigroup `T ≤ (X → G)` for a finite group `G` is the carrier of a
`Subgroup (X → G)` whose elements all satisfy `x ^ Nat.card G = 1`. -/
@[to_additive /-- Every nonempty additive subsemigroup `T ≤ (X → G)` for a finite additive group
`G` is the carrier of an `AddSubgroup (X → G)` whose elements all satisfy `Nat.card G • x = 0`. -/]
theorem exists_subgroup_of_subsemigroup_pi_of_finite {X G : Type*} [Group G] [Finite G]
    (T : Subsemigroup (X → G)) (hne : (T : Set (X → G)).Nonempty) :
    ∃ K : Subgroup (X → G), (K : Set (X → G)) = T ∧ ∀ x : K, x ^ Nat.card G = 1 :=
  ⟨subgroupOfSubsemigroupOfPowEqOne T hne Nat.card_pos pi_pow_natCard_eq_one, rfl,
    fun x ↦ Subtype.ext (pi_pow_natCard_eq_one (x : X → G))⟩

end Group
end BoundedTorsionSubsemigroups

/-! ### Countably Many Isomorphism Classes of Countable Bounded-Exponent Abelian Groups -/
section BoundedAbelianModels
namespace AddCommGroup

/-- Canonical prime-exponent index type for bounded-exponent abelian groups of exponent `N`. -/
abbrev BoundedAbelianIndex (N : ℕ) : Type :=
  { p : ℕ // p.Prime ∧ p ∣ N } × { e : ℕ // 1 ≤ e ∧ e ≤ N }

/-- Definitional unfolding of `PaperLib.AddCommGroup.BoundedAbelianIndex`. -/
lemma boundedAbelianIndex_def (N : ℕ) :
    BoundedAbelianIndex N = ({ p : ℕ // p.Prime ∧ p ∣ N } × { e : ℕ // 1 ≤ e ∧ e ≤ N }) := rfl

/-- Finiteness of `PaperLib.AddCommGroup.BoundedAbelianIndex N` for every `N : ℕ`. -/
instance instFiniteBoundedAbelianIndex (N : ℕ) : Finite (BoundedAbelianIndex N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : IsEmpty { e : ℕ // 1 ≤ e ∧ e ≤ 0 } := ⟨fun ⟨_, _, h0⟩ ↦ by omega⟩
    exact inferInstanceAs (Finite ({ p : ℕ // p.Prime ∧ p ∣ 0 } × { e : ℕ // 1 ≤ e ∧ e ≤ 0 }))
  · have : Finite { p : ℕ // p.Prime ∧ p ∣ N } := Finite.of_injective
      (fun p : { p : ℕ // p.Prime ∧ p ∣ N } ↦
        (⟨p.1, Nat.lt_succ_of_le (Nat.le_of_dvd hN p.2.2)⟩ : Fin (N + 1)))
      fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
    have : Finite { e : ℕ // 1 ≤ e ∧ e ≤ N } := Finite.of_injective
      (fun e : { e : ℕ // 1 ≤ e ∧ e ≤ N } ↦ (⟨e.1, Nat.lt_succ_of_le e.2.2⟩ : Fin (N + 1)))
      fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
    exact inferInstanceAs (Finite ({ p : ℕ // p.Prime ∧ p ∣ N } × { e : ℕ // 1 ≤ e ∧ e ≤ N }))

/-- Countability of the multiplicity profile space `BoundedAbelianIndex N → Option ℕ`. -/
instance instCountableBoundedAbelianProfile (N : ℕ) :
    Countable (BoundedAbelianIndex N → Option ℕ) :=
  have : Finite (BoundedAbelianIndex N) := instFiniteBoundedAbelianIndex N; inferInstance

/-- Canonical bounded-exponent countable abelian model group attached to `profile`, where `none`
gives countably infinite multiplicity `ℕ` and `some k` gives finite multiplicity `Fin k`. -/
@[expose] def BoundedAbelianModel (N : ℕ) (profile : BoundedAbelianIndex N → Option ℕ) : Type :=
  DirectSum (BoundedAbelianIndex N) fun pe ↦
    DirectSum (Option.rec ℕ Fin (profile pe)) fun _ ↦ ZMod (pe.1.1 ^ pe.2.1)

/-- Definitional unfolding of `PaperLib.AddCommGroup.BoundedAbelianModel`. -/
lemma boundedAbelianModel_def (N : ℕ) (profile : BoundedAbelianIndex N → Option ℕ) :
    BoundedAbelianModel N profile = (DirectSum (BoundedAbelianIndex N) fun pe ↦
      DirectSum (Option.rec ℕ Fin (profile pe)) fun _ ↦ ZMod (pe.1.1 ^ pe.2.1)) := rfl

/-- Additive commutative group structure on
`PaperLib.AddCommGroup.BoundedAbelianModel N profile`. -/
instance instAddCommGroupBoundedAbelianModel (N : ℕ) (profile : BoundedAbelianIndex N → Option ℕ) :
    AddCommGroup (BoundedAbelianModel N profile) :=
  inferInstanceAs (AddCommGroup (DirectSum (BoundedAbelianIndex N) fun pe ↦
    DirectSum (Option.rec ℕ Fin (profile pe)) fun _ ↦ ZMod (pe.1.1 ^ pe.2.1)))

/-- Countability of `PaperLib.AddCommGroup.BoundedAbelianModel N profile`. -/
instance instCountableBoundedAbelianModel (N : ℕ) (profile : BoundedAbelianIndex N → Option ℕ) :
    Countable (BoundedAbelianModel N profile) := by
  have : ∀ pe, Countable (Option.rec ℕ Fin (profile pe)) :=
    fun pe ↦ by cases profile pe <;> infer_instance
  have : ∀ pe (_ : Option.rec ℕ Fin (profile pe)), Countable (ZMod (pe.1.1 ^ pe.2.1)) :=
    fun pe _ ↦
      have : NeZero (pe.1.1 ^ pe.2.1) := ⟨(pow_pos pe.1.2.1.pos pe.2.1).ne'⟩; inferInstance
  have : ∀ pe, Countable (DirectSum (Option.rec ℕ Fin (profile pe)) fun _ ↦
      ZMod (pe.1.1 ^ pe.2.1)) := fun pe ↦
    inferInstanceAs (Countable (Π₀ _ : Option.rec ℕ Fin (profile pe), ZMod (pe.1.1 ^ pe.2.1)))
  exact inferInstanceAs (Countable (Π₀ pe : BoundedAbelianIndex N,
    DirectSum (Option.rec ℕ Fin (profile pe)) fun _ ↦ ZMod (pe.1.1 ^ pe.2.1)))

/-- `DFunLike` instance on `PaperLib.AddCommGroup.BoundedAbelianModel N profile`. -/
instance instDFunLikeBoundedAbelianModel (N : ℕ) (profile : BoundedAbelianIndex N → Option ℕ) :
    DFunLike (BoundedAbelianModel N profile) (BoundedAbelianIndex N)
      (fun pe ↦ DirectSum (Option.rec ℕ Fin (profile pe)) fun _ ↦ ZMod (pe.1.1 ^ pe.2.1)) :=
  inferInstanceAs (DFunLike (DirectSum (BoundedAbelianIndex N) fun pe ↦
    DirectSum (Option.rec ℕ Fin (profile pe)) fun _ ↦ ZMod (pe.1.1 ^ pe.2.1)) _ _)

/-- Extensionality for `PaperLib.AddCommGroup.BoundedAbelianModel N profile`. -/
@[ext] theorem BoundedAbelianModel.ext {N : ℕ} {profile : BoundedAbelianIndex N → Option ℕ}
    {x y : BoundedAbelianModel N profile} (h : ∀ pe, x pe = y pe) : x = y := DFinsupp.ext h

/-- Canonical additive equivalence identifying `PaperLib.AddCommGroup.BoundedAbelianModel N profile`
with its underlying nested `DirectSum`. -/
@[expose] def boundedAbelianModelEquiv (N : ℕ) (profile : BoundedAbelianIndex N → Option ℕ) :
    BoundedAbelianModel N profile ≃+ (DirectSum (BoundedAbelianIndex N) fun pe ↦
      DirectSum (Option.rec ℕ Fin (profile pe)) fun _ ↦ ZMod (pe.1.1 ^ pe.2.1)) := AddEquiv.refl _

/-- Definitional unfolding of `PaperLib.AddCommGroup.boundedAbelianModelEquiv`. -/
lemma boundedAbelianModelEquiv_def (N : ℕ) (profile : BoundedAbelianIndex N → Option ℕ) :
    boundedAbelianModelEquiv N profile = AddEquiv.refl _ := rfl

@[simp, grind =] lemma boundedAbelianModelEquiv_apply {N : ℕ}
    {profile : BoundedAbelianIndex N → Option ℕ} (x : BoundedAbelianModel N profile) :
    boundedAbelianModelEquiv N profile x = x := rfl

@[simp, grind =] lemma boundedAbelianModelEquiv_symm_apply {N : ℕ}
    {profile : BoundedAbelianIndex N → Option ℕ} (x : DirectSum (BoundedAbelianIndex N) fun pe ↦
      DirectSum (Option.rec ℕ Fin (profile pe)) fun _ ↦ ZMod (pe.1.1 ^ pe.2.1)) :
    (boundedAbelianModelEquiv N profile).symm x = x := rfl

private noncomputable def directSumSubtypeEquivOfSubsingleton {ι : Type*} (P : ι → Prop)
    (β : ι → Type*) [∀ i, AddCommMonoid (β i)] (hsub : ∀ i, ¬ P i → Subsingleton (β i)) :
    (⨁ i, β i) ≃+ ⨁ i : Subtype P, β i.1 := by
  classical
  let fwd : (⨁ i, β i) →+ ⨁ i : Subtype P, β i.1 := DirectSum.toAddMonoid fun i ↦
    if hi : P i then DirectSum.of (fun j : Subtype P ↦ β j.1) ⟨i, hi⟩ else 0
  let bwd : (⨁ i : Subtype P, β i.1) →+ ⨁ i, β i := DirectSum.toAddMonoid fun j ↦ DirectSum.of β j.1
  refine { toFun := fwd, invFun := bwd, map_add' := fwd.map_add, left_inv := ?_, right_inv := ?_ }
  · intro x; change (bwd.comp fwd) x = AddMonoidHom.id _ x; congr 1
    refine DirectSum.addHom_ext fun i a ↦ ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, fwd]; rw [DirectSum.toAddMonoid_of]
    split_ifs with hi
    · simp [bwd]
    · have : Subsingleton (β i) := hsub i hi; simp [Subsingleton.elim a 0]
  · intro y; change (fwd.comp bwd) y = AddMonoidHom.id _ y; congr 1
    refine DirectSum.addHom_ext fun j a ↦ ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, bwd]; rw [DirectSum.toAddMonoid_of]
    simp [fwd, j.2]

private def zmodAddEquivOfEq {m n : ℕ} (h : m = n) : ZMod m ≃+ ZMod n := h ▸ AddEquiv.refl _

private lemma exists_option_nat_equiv_of_countable.{v} (F : Type v) [Countable F] :
    ∃ o : Option ℕ, Nonempty (F ≃ Option.rec ℕ Fin o) := by
  rcases finite_or_infinite F with _ | _
  · obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin F; exact ⟨some k, ⟨e⟩⟩
  · exact ⟨none, nonempty_equiv_of_countable⟩

private lemma exists_primary_decomposition_profile.{u} {A : Type u} [AddCommGroup A] [Countable A]
    {N : ℕ} (hN : 1 ≤ N) (hbound : ∀ x : A, N • x = 0) (p : { p : ℕ // p.Prime ∧ p ∣ N }) :
    ∃ f : { e : ℕ // 1 ≤ e ∧ e ≤ N } → Option ℕ,
      Nonempty (_root_.AddCommGroup.primaryComponent A p.1 ≃+
        ⨁ e : { e : ℕ // 1 ≤ e ∧ e ≤ N }, ⨁ _ : Option.rec ℕ Fin (f e), ZMod (p.1 ^ e.1)) := by
  classical
  let B := _root_.AddCommGroup.primaryComponent A p.1; let m : ℕ := N.factorization p.1
  have hm_le : m ≤ N :=
    Nat.le_trans (Nat.le_mul_of_pos_left m p.2.1.pos) Nat.mul_factorization_le
  have hB_bound : ∀ y : B, p.1 ^ m • y = 0 := fun y ↦ Subtype.ext <| by
    rw [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero]
    exact _root_.TauCeti.AddCommGroup.pow_nsmul_eq_zero_of_mem_primaryComponent
      (Nat.coprime_ordCompl p.2.1 (Nat.ne_of_gt hN))
      (by rw [Nat.ordProj_mul_ordCompl_eq_self N p.1]; exact hbound y.1) y.2
  obtain ⟨κ, e, he, ⟨eB⟩⟩ :=
    _root_.AddCommGroup.exists_addEquiv_directSum_zmod_prime_pow_of_pow_nsmul_eq_zero
      p.2.1 m hB_bound
  have : Countable (⨁ i : κ, ZMod (p.1 ^ e i)) := Countable.of_equiv B eB.toEquiv
  have hκ_inj : Function.Injective
      (fun i : κ ↦ DirectSum.of (fun j : κ ↦ ZMod (p.1 ^ e j)) i 1) := fun i j hij ↦ by
    by_contra hne
    have hval := DFunLike.congr_fun hij i
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne j i _ hne] at hval
    have : Fact (1 < p.1 ^ e i) := ⟨one_lt_pow₀ p.2.1.one_lt (Nat.ne_of_gt (he i).1)⟩
    exact one_ne_zero hval
  have : Countable κ := hκ_inj.countable
  let E := { e₀ : ℕ // 1 ≤ e₀ ∧ e₀ ≤ N }
  let idx : κ → ULift.{u} E := fun i ↦ ULift.up ⟨e i, (he i).1, (he i).2.trans hm_le⟩
  choose f hf using fun e₀ : E ↦
    exists_option_nat_equiv_of_countable { i : κ // idx i = ULift.up e₀ }
  let e_fib : (⨁ i : κ, ZMod (p.1 ^ e i)) ≃+
      ⨁ (e₀ : E) (_ : Option.rec ℕ Fin (f e₀)), ZMod (p.1 ^ e₀.1) := by
    refine (DirectSum.sigmaFiberAddEquiv idx).trans
      ((DirectSum.equivCongrLeft Equiv.ulift).trans (DFinsupp.mapRange.addEquiv fun e₀ ↦ ?_))
    let e_cast : (⨁ i : { i : κ // idx i = ULift.up e₀ }, ZMod (p.1 ^ e i.1)) ≃+
        ⨁ _ : { i : κ // idx i = ULift.up e₀ }, ZMod (p.1 ^ e₀.1) :=
      DFinsupp.mapRange.addEquiv fun i ↦
        zmodAddEquivOfEq (congrArg (fun k ↦ p.1 ^ k) (congrArg (fun x ↦ x.down.1) i.2))
    exact e_cast.trans (DirectSum.equivCongrLeft (hf e₀).some)
  exact ⟨f, ⟨eB.trans e_fib⟩⟩

/-- Every countable additive commutative group `A` (in any universe `u`) annihilated by `N ≥ 1`
is additively isomorphic to `PaperLib.AddCommGroup.BoundedAbelianModel N profile` for some profile
`profile : PaperLib.AddCommGroup.BoundedAbelianIndex N → Option ℕ`. -/
theorem exists_addEquiv_boundedAbelianModel_of_countable.{u} {A : Type u} [AddCommGroup A]
    [Countable A] {N : ℕ} (hN : 1 ≤ N) (hbound : ∀ x : A, N • x = 0) :
    ∃ profile : BoundedAbelianIndex N → Option ℕ,
      Nonempty (A ≃+ BoundedAbelianModel N profile) := by
  classical
  have hTor : IsAddTorsion A := fun x ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hN, hbound x⟩
  have hsub_ndvd : ∀ p : Nat.Primes, ¬ (p.1 ∣ N) →
      Subsingleton (_root_.AddCommGroup.primaryComponent A p.1) := fun p hp_ndvd ↦
    subsingleton_of_forall_eq 0 fun ⟨x, k, hk⟩ ↦ Subtype.ext <| AddSubgroup.mem_bot.mp <|
      AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥) hk (hbound x)
        ((p.2.coprime_iff_not_dvd.mpr hp_ndvd).pow_left k)
  let ePrime : { p : Nat.Primes // p.1 ∣ N } ≃ { p : ℕ // p.Prime ∧ p ∣ N } :=
    ⟨fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have e_p : A ≃+
      ⨁ p : { p : ℕ // p.Prime ∧ p ∣ N }, _root_.AddCommGroup.primaryComponent A p.1 :=
    (hTor.primaryDirectSumEquiv.symm.trans (directSumSubtypeEquivOfSubsingleton
      (fun p : Nat.Primes ↦ p.1 ∣ N) (fun p ↦ _root_.AddCommGroup.primaryComponent A p.1)
      hsub_ndvd)).trans (DirectSum.equivCongrLeft ePrime)
  choose f hf using fun p : { p : ℕ // p.Prime ∧ p ∣ N } ↦
    exists_primary_decomposition_profile hN hbound p
  let profile : BoundedAbelianIndex N → Option ℕ := fun pe ↦ f pe.1 pe.2
  let δ : { p : ℕ // p.Prime ∧ p ∣ N } → { e : ℕ // 1 ≤ e ∧ e ≤ N } → Type :=
    fun p e ↦ ⨁ _ : Option.rec ℕ Fin (profile (p, e)), ZMod (p.1 ^ e.1)
  have e_comp := DFinsupp.mapRange.addEquiv fun p ↦ (hf p).some
  have e_uncurry := (DirectSum.sigmaCurryEquiv (δ := δ)).symm.trans
    ((DirectSum.equivCongrLeft (Equiv.sigmaEquivProd _ _)).trans
      (boundedAbelianModelEquiv N profile).symm)
  exact ⟨profile, ⟨(e_p.trans e_comp).trans e_uncurry⟩⟩

end AddCommGroup
end BoundedAbelianModels

/-! ### Countable Quotients by Multiplicative Isomorphism -/
section MultiplicativeQuotients
namespace Group

/-- Multiplicative counterpart of
`PaperLib.AddCommGroup.exists_addEquiv_boundedAbelianModel_of_countable`. -/
theorem exists_mulEquiv_multiplicative_boundedAbelianModel_of_countable.{u} {G : Type u}
    [CommGroup G] [Countable G] {N : ℕ} (hN : 1 ≤ N) (hpow : ∀ x : G, x ^ N = 1) :
    ∃ profile : AddCommGroup.BoundedAbelianIndex N → Option ℕ,
      Nonempty (G ≃* Multiplicative (AddCommGroup.BoundedAbelianModel N profile)) := by
  have : Countable (Additive G) := Countable.of_equiv G Additive.ofMul
  have hbound : ∀ x : Additive G, N • x = 0 := fun x ↦ by
    change Additive.ofMul (Additive.toMul x ^ N) = Additive.ofMul 1; rw [hpow]
  obtain ⟨profile, ⟨e⟩⟩ := AddCommGroup.exists_addEquiv_boundedAbelianModel_of_countable hN hbound
  exact ⟨profile, ⟨AddEquiv.toMultiplicativeRight e⟩⟩

/-- Equivalence relation on subsemigroups of `H` induced by `Nonempty (T₁ ≃* T₂)`. -/
@[expose] def subsemigroupMulEquivSetoid (H : Type*) [Mul H] : Setoid (Subsemigroup H) where
  r T₁ T₂ := Nonempty (T₁ ≃* T₂)
  iseqv := ⟨fun T ↦ ⟨MulEquiv.refl T⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Definitional unfolding of `PaperLib.Group.subsemigroupMulEquivSetoid`. -/
lemma subsemigroupMulEquivSetoid_def (H : Type*) [Mul H] : subsemigroupMulEquivSetoid H =
    ⟨fun T₁ T₂ ↦ Nonempty (T₁ ≃* T₂),
      ⟨fun T ↦ ⟨MulEquiv.refl T⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩⟩ := rfl

@[simp, grind =] lemma subsemigroupMulEquivSetoid_iff {H : Type*} [Mul H]
    {T₁ T₂ : Subsemigroup H} : (subsemigroupMulEquivSetoid H).r T₁ T₂ ↔ Nonempty (T₁ ≃* T₂) :=
  Iff.rfl

/-- Equivalence relation on subgroups of `H` induced by `Nonempty (K₁ ≃* K₂)`. -/
@[expose] def subgroupMulEquivSetoid (H : Type*) [Group H] : Setoid (Subgroup H) where
  r K₁ K₂ := Nonempty (K₁ ≃* K₂)
  iseqv := ⟨fun K ↦ ⟨MulEquiv.refl K⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Definitional unfolding of `PaperLib.Group.subgroupMulEquivSetoid`. -/
lemma subgroupMulEquivSetoid_def (H : Type*) [Group H] : subgroupMulEquivSetoid H =
    ⟨fun K₁ K₂ ↦ Nonempty (K₁ ≃* K₂),
      ⟨fun K ↦ ⟨MulEquiv.refl K⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩⟩ := rfl

@[simp, grind =] lemma subgroupMulEquivSetoid_iff {H : Type*} [Group H] {K₁ K₂ : Subgroup H} :
    (subgroupMulEquivSetoid H).r K₁ K₂ ↔ Nonempty (K₁ ≃* K₂) := Iff.rfl

private def mulEquivCongrArg {α : Type*} {M : α → Type*} [∀ a, Mul (M a)] {a b : α}
    (h : a = b) : M a ≃* M b := h ▸ MulEquiv.refl _

private lemma countable_quotient_of_exists_mulEquiv_model {α : Type*} (s : Setoid α)
    (M : α → Type*) [∀ a, Mul (M a)] (hr : ∀ a b, Nonempty (M a ≃* M b) → s.r a b) (N : ℕ)
    (hmodel : ∀ a : α, ∃ profile : AddCommGroup.BoundedAbelianIndex N → Option ℕ,
      Nonempty (M a ≃* Multiplicative (AddCommGroup.BoundedAbelianModel N profile))) :
    Countable (Quotient s) := by
  let pick : Quotient s → (AddCommGroup.BoundedAbelianIndex N → Option ℕ) :=
    fun q ↦ Classical.choose (hmodel (Quotient.out q))
  refine Function.Injective.countable (f := pick) fun q₁ q₂ hq ↦ ?_
  obtain ⟨e₁⟩ := Classical.choose_spec (hmodel (Quotient.out q₁))
  obtain ⟨e₂⟩ := Classical.choose_spec (hmodel (Quotient.out q₂))
  have e_eq := mulEquivCongrArg
    (M := fun p ↦ Multiplicative (AddCommGroup.BoundedAbelianModel N p)) hq
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  exact Quotient.sound (hr _ _ ⟨e₁.trans (e_eq.trans e₂.symm)⟩)

/-- For a finite commutative group `G` and any family `T : α → Subsemigroup (X → G)` of countable
nonempty subsemigroups, any quotient of `α` identifying multiplicatively isomorphic members is
countable. -/
theorem countable_quotient_of_subsemigroup_pi_family {α X G : Type*} [CommGroup G] [Finite G]
    (s : Setoid α) (T : α → Subsemigroup (X → G)) (hne : ∀ a, (T a : Set (X → G)).Nonempty)
    (hcnt : ∀ a, Countable (T a)) (hr : ∀ a b, Nonempty (T a ≃* T b) → s.r a b) :
    Countable (Quotient s) := by
  refine countable_quotient_of_exists_mulEquiv_model s (fun a ↦ T a) hr (Nat.card G) fun a ↦ ?_
  let K := subgroupOfSubsemigroupOfPowEqOne (T a) (hne a) (Nat.card_pos (α := G))
    pi_pow_natCard_eq_one
  let eTK : T a ≃* K := subsemigroupMulEquivSubgroupOfPowEqOne (T a) (hne a)
    (Nat.card_pos (α := G)) pi_pow_natCard_eq_one
  have : Countable (T a) := hcnt a
  have : Countable K := Countable.of_equiv (T a) eTK.toEquiv
  obtain ⟨profile, ⟨eKM⟩⟩ := exists_mulEquiv_multiplicative_boundedAbelianModel_of_countable
    (Nat.card_pos (α := G)) fun x : K ↦ Subtype.ext (pi_pow_natCard_eq_one x.1)
  exact ⟨profile, ⟨eTK.trans eKM⟩⟩

/-- For a finite commutative group `G` and any index type `X`, the quotient of countable nonempty
subsemigroups `{ T : Subsemigroup (X → G) // (T : Set (X → G)).Nonempty ∧ Countable T }` by
multiplicative isomorphism is countable. -/
theorem countable_quotient_mulEquiv_subsemigroup_pi (X G : Type*) [CommGroup G] [Finite G] :
    Countable (Quotient ((subsemigroupMulEquivSetoid (X → G)).comap (Subtype.val :
      { T : Subsemigroup (X → G) // (T : Set (X → G)).Nonempty ∧ Countable T } → _))) :=
  countable_quotient_of_subsemigroup_pi_family _ Subtype.val (fun T ↦ T.2.1) (fun T ↦ T.2.2)
    fun _ _ h ↦ h

/-- For a finite commutative group `G`, the quotient of countable nonempty subsemigroups
`{ T : Subsemigroup (ℕ → G) // (T : Set (ℕ → G)).Nonempty ∧ Countable T }` by multiplicative
isomorphism is countable. -/
theorem countable_quotient_mulEquiv_of_finite_commGroup_subsemigroup (G : Type*) [CommGroup G]
    [Finite G] : Countable (Quotient ((subsemigroupMulEquivSetoid (ℕ → G)).comap (Subtype.val :
      { T : Subsemigroup (ℕ → G) // (T : Set (ℕ → G)).Nonempty ∧ Countable T } → _))) :=
  countable_quotient_mulEquiv_subsemigroup_pi ℕ G

/-- Cardinality bound (`≤ ℵ₀`) for the quotient of countable nonempty subsemigroups of `ℕ → G`
by multiplicative isomorphism, for finite commutative `G`. -/
theorem cardinalMk_quotient_mulEquiv_of_finite_commGroup_subsemigroup (G : Type*) [CommGroup G]
    [Finite G] : Cardinal.mk (Quotient ((subsemigroupMulEquivSetoid (ℕ → G)).comap (Subtype.val :
      { T : Subsemigroup (ℕ → G) // (T : Set (ℕ → G)).Nonempty ∧ Countable T } → _))) ≤
      Cardinal.aleph0 :=
  have : Countable _ := countable_quotient_mulEquiv_of_finite_commGroup_subsemigroup G
  Cardinal.mk_le_aleph0

/-- For a finite commutative group `G`, the quotient of countable subgroups
`{ K : Subgroup (ℕ → G) // Countable K }` by multiplicative isomorphism is countable. -/
theorem countable_quotient_mulEquiv_of_finite_commGroup_subgroup (G : Type*) [CommGroup G]
    [Finite G] : Countable (Quotient ((subgroupMulEquivSetoid (ℕ → G)).comap
      (Subtype.val : { K : Subgroup (ℕ → G) // Countable K } → _))) := by
  refine countable_quotient_of_exists_mulEquiv_model _ (fun K ↦ K.1) (fun _ _ h ↦ h)
    (Nat.card G) fun K ↦ ?_
  have : Countable K.1 := K.2
  exact exists_mulEquiv_multiplicative_boundedAbelianModel_of_countable (Nat.card_pos (α := G))
    fun x : K.1 ↦ Subtype.ext (pi_pow_natCard_eq_one x.1)

/-- Cardinality bound (`≤ ℵ₀`) for the quotient of countable subgroups of `ℕ → G` by
multiplicative isomorphism, for finite commutative `G`. -/
theorem cardinalMk_quotient_mulEquiv_of_finite_commGroup_subgroup (G : Type*) [CommGroup G]
    [Finite G] : Cardinal.mk (Quotient ((subgroupMulEquivSetoid (ℕ → G)).comap
      (Subtype.val : { K : Subgroup (ℕ → G) // Countable K } → _))) ≤ Cardinal.aleph0 :=
  have : Countable _ := countable_quotient_mulEquiv_of_finite_commGroup_subgroup G
  Cardinal.mk_le_aleph0

end Group
end MultiplicativeQuotients

/-! ### Concrete `[Nontrivial]` Witnesses and Sharpness -/
section ConcreteWitnesses
namespace AddCommGroup

/-- Concrete multiplicity profile for `ZMod 4 × ZMod 2` in `BoundedAbelianModel 4`. -/
abbrev zmodFourProdZmodTwoProfile (pe : BoundedAbelianIndex 4) : Option ℕ :=
  if pe.2.1 = 1 ∨ pe.2.1 = 2 then some 1 else some 0

/-- Definitional unfolding of `PaperLib.AddCommGroup.zmodFourProdZmodTwoProfile`. -/
lemma zmodFourProdZmodTwoProfile_def (pe : BoundedAbelianIndex 4) :
    zmodFourProdZmodTwoProfile pe =
      if pe.2.1 = 1 ∨ pe.2.1 = 2 then some 1 else some 0 := rfl

/-- Explicit additive equivalence identifying `ZMod 4 × ZMod 2` with
`PaperLib.AddCommGroup.BoundedAbelianModel 4 PaperLib.AddCommGroup.zmodFourProdZmodTwoProfile`. -/
noncomputable def zmodFourProdZmodTwoEquiv :
    (ZMod 4 × ZMod 2) ≃+ BoundedAbelianModel 4 zmodFourProdZmodTwoProfile := by
  let eq4 : BoundedAbelianIndex 4 ≃ Fin 4 :=
    ⟨fun pe ↦ ⟨pe.2.1 - 1, by have := pe.2.2; omega⟩,
     fun k ↦ (⟨2, Nat.prime_two, by decide⟩, ⟨k.1 + 1, by omega, by omega⟩),
     fun ⟨⟨p, hp, hpd⟩, ⟨_, _, _⟩⟩ ↦ by
       have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
         (hp.dvd_of_dvd_pow (by exact hpd : p ∣ 2 ^ 2))
       subst hp2; exact Prod.ext rfl (Subtype.ext (by dsimp only; omega)),
     fun _ ↦ Fin.ext (by simp)⟩
  let β := fun pe : BoundedAbelianIndex 4 ↦
    DirectSum (Option.rec ℕ Fin (zmodFourProdZmodTwoProfile pe)) fun _ ↦ ZMod (pe.1.1 ^ pe.2.1)
  let eModel := ((boundedAbelianModelEquiv 4 zmodFourProdZmodTwoProfile).trans
    (DirectSum.equivCongrLeft eq4)).trans (DirectSum.addEquivProd fun k ↦ β (eq4.symm k))
  let e₀ : β (eq4.symm 0) ≃+ ZMod 2 := DirectSum.id (ZMod 2) (Fin 1)
  let e₁ : β (eq4.symm 1) ≃+ ZMod 4 := DirectSum.id (ZMod 4) (Fin 1)
  have e₂ : Subsingleton (β (eq4.symm 2)) := inferInstanceAs (Subsingleton (⨁ _ : Fin 0, ZMod 8))
  have e₃ : Subsingleton (β (eq4.symm 3)) := inferInstanceAs (Subsingleton (⨁ _ : Fin 0, ZMod 16))
  let toFin : (ZMod 4 × ZMod 2) →+ (∀ k : Fin 4, β (eq4.symm k)) :=
    { toFun := fun (a, b) k ↦ match k with
        | 0 => e₀.symm b | 1 => e₁.symm a | 2 => 0 | 3 => 0
      map_zero' := by funext k; fin_cases k <;> simp
      map_add' := fun _ _ ↦ by funext k; fin_cases k <;> simp }
  let fromFin : (∀ k : Fin 4, β (eq4.symm k)) →+ (ZMod 4 × ZMod 2) :=
    { toFun := fun f ↦ (e₁ (f 1), e₀ (f 0)), map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  have hright : ∀ f, toFin (fromFin f) = f := fun f ↦ by
    funext k; fin_cases k
    · exact e₀.symm_apply_apply (f 0)
    · exact e₁.symm_apply_apply (f 1)
    · exact @Subsingleton.elim _ e₂ 0 (f 2)
    · exact @Subsingleton.elim _ e₃ 0 (f 3)
  let eProd : (ZMod 4 × ZMod 2) ≃+ (∀ k : Fin 4, β (eq4.symm k)) :=
    ⟨⟨toFin, fromFin, fun ⟨a, b⟩ ↦ Prod.ext (e₁.apply_symm_apply a) (e₀.apply_symm_apply b),
      hright⟩, toFin.map_add⟩
  exact eProd.trans eModel.symm

/-- Concrete `[Nontrivial]` witness for bounded-exponent abelian classification: `ZMod 4 × ZMod 2`
is nontrivial, annihilated by `4`, and additively isomorphic to
`PaperLib.AddCommGroup.BoundedAbelianModel 4 PaperLib.AddCommGroup.zmodFourProdZmodTwoProfile`. -/
theorem exists_nontrivial_zmodFourProdZmodTwo_boundedAbelianModel :
    Nontrivial (ZMod 4 × ZMod 2) ∧ (∀ x : ZMod 4 × ZMod 2, 4 • x = 0) ∧
      Nonempty ((ZMod 4 × ZMod 2) ≃+ BoundedAbelianModel 4 zmodFourProdZmodTwoProfile) :=
  ⟨inferInstance, by decide, ⟨zmodFourProdZmodTwoEquiv⟩⟩

end AddCommGroup

namespace Group
private lemma nontrivial_pi_bool_zmodTwo : Nontrivial (Bool → Multiplicative (ZMod 2)) :=
  ⟨fun _ ↦ Multiplicative.ofAdd 0, fun _ ↦ Multiplicative.ofAdd 1, fun h ↦
    (by decide : (0 : ZMod 2) ≠ 1) (Multiplicative.ofAdd.injective (congrFun h true))⟩

/-- Concrete `[Nontrivial]` witness for bounded-torsion subsemigroups:
`⊤ : Subsemigroup (Bool → Multiplicative (ZMod 2))` is the carrier of a subgroup whose elements
all satisfy `x ^ Nat.card (Multiplicative (ZMod 2)) = 1`. -/
theorem exists_nontrivial_top_subsemigroup_pi_bool_zmodTwo :
    Nontrivial (Bool → Multiplicative (ZMod 2)) ∧
      ∃ K : Subgroup (Bool → Multiplicative (ZMod 2)),
        (K : Set (Bool → Multiplicative (ZMod 2))) =
          (⊤ : Subsemigroup (Bool → Multiplicative (ZMod 2))) ∧
        ∀ x : K, x ^ Nat.card (Multiplicative (ZMod 2)) = 1 :=
  ⟨nontrivial_pi_bool_zmodTwo, exists_subgroup_of_subsemigroup_pi_of_finite
    (⊤ : Subsemigroup (Bool → Multiplicative (ZMod 2))) ⟨1, trivial⟩⟩

/-- Sharpness witness: neither the bounded-torsion hypothesis nor nonemptiness in
`PaperLib.Group.exists_subgroup_of_subsemigroup_of_pow_eq_one` can be dropped, witnessed on
`Multiplicative ℤ` and `Bool → Multiplicative (ZMod 2)`. -/
theorem exists_nontrivial_subsemigroup_not_subgroup_of_unbounded :
    (Nontrivial (Multiplicative ℤ) ∧
      ∃ T : Subsemigroup (Multiplicative ℤ), (T : Set (Multiplicative ℤ)).Nonempty ∧
        ¬ ∃ K : Subgroup (Multiplicative ℤ), (K : Set (Multiplicative ℤ)) = T) ∧
    (Nontrivial (Bool → Multiplicative (ZMod 2)) ∧
      ¬ ∃ K : Subgroup (Bool → Multiplicative (ZMod 2)),
        (K : Set (Bool → Multiplicative (ZMod 2))) =
          (⊥ : Subsemigroup (Bool → Multiplicative (ZMod 2)))) := by
  refine ⟨⟨inferInstance, ?_⟩, ⟨nontrivial_pi_bool_zmodTwo, fun ⟨K, hK⟩ ↦ ?_⟩⟩
  · let T : Subsemigroup (Multiplicative ℤ) :=
      { carrier := { x | 0 ≤ Multiplicative.toAdd x }
        mul_mem' := fun {a b} hx hy ↦ by simpa using add_nonneg hx hy }
    refine ⟨T, ⟨Multiplicative.ofAdd 0, by simp [T]⟩, fun ⟨K, hK⟩ ↦ ?_⟩
    have hinv_mem := K.inv_mem (show Multiplicative.ofAdd (1 : ℤ) ∈ K by
      rw [← SetLike.mem_coe, hK]; exact (by omega : (0 : ℤ) ≤ 1))
    rw [← SetLike.mem_coe, hK] at hinv_mem; change (0 : ℤ) ≤ -1 at hinv_mem; omega
  · have h1 := K.one_mem; rw [← SetLike.mem_coe, hK, Subsemigroup.coe_bot] at h1; exact h1

/-- Non-vacuity witness for
`PaperLib.Group.countable_quotient_mulEquiv_of_finite_commGroup_subsemigroup`:
for `G := Multiplicative (ZMod 2)`, the quotient of countable nonempty subsemigroups of `ℕ → G` by
multiplicative isomorphism is nontrivial. -/
theorem exists_nontrivial_quotient_mulEquiv_zmodTwo :
    Nontrivial (Quotient ((subsemigroupMulEquivSetoid (ℕ → Multiplicative (ZMod 2))).comap
      (Subtype.val : { T : Subsemigroup (ℕ → Multiplicative (ZMod 2)) //
        (T : Set (ℕ → Multiplicative (ZMod 2))).Nonempty ∧ Countable T } → _))) := by
  let G := Multiplicative (ZMod 2)
  let T₁ : Subsemigroup (ℕ → G) := { carrier := {1}, mul_mem' := by rintro a b rfl rfl; simp }
  let T₂ : Subsemigroup (ℕ → G) :=
    ⟨Set.range (fun (g : G) (_ : ℕ) ↦ g), by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩⟩
  have : Subsingleton T₁ := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (ha.trans hb.symm)⟩
  have : Finite T₂ :=
    Finite.of_surjective (fun g : G ↦ (⟨fun _ ↦ g, ⟨g, rfl⟩⟩ : T₂)) fun ⟨_, g, rfl⟩ ↦ ⟨g, rfl⟩
  refine ⟨⟨Quotient.mk _ ⟨T₁, ⟨1, rfl⟩, inferInstance⟩,
    Quotient.mk _ ⟨T₂, ⟨1, ⟨1, rfl⟩⟩, inferInstance⟩, fun heq ↦ ?_⟩⟩
  obtain ⟨e⟩ := Quotient.exact heq
  exact (show (⟨fun _ ↦ .ofAdd 0, ⟨.ofAdd 0, rfl⟩⟩ : T₂) ≠ ⟨fun _ ↦ .ofAdd 1, ⟨.ofAdd 1, rfl⟩⟩ from
    fun h ↦ (by decide : (0 : ZMod 2) ≠ 1)
      (Multiplicative.ofAdd.injective (congrFun (congrArg Subtype.val h) 0)))
    (e.symm.injective (Subsingleton.elim _ _))
end Group
end ConcreteWitnesses

end PaperLib
