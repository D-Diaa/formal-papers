/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Order.LeftOrderable
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Support

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Order.Group.Cone

/-!
# Levi's Orderability and Partial-Order Extension Theorems for Torsion-Free Abelian Groups

This module proves F. W. Levi's orderability and partial-order extension theorems for torsion-free
commutative groups (in both multiplicative and additive forms), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with infinite-rank
non-vacuity and non-abelian sharpness witnesses:

1. **Additive indicability and local indicability** (`AddGroup.IsIndicable`,
   `AddGroup.IsLocallyIndicable`), linked via `@[to_additive]` to `Group.IsIndicable` and
   `Group.IsLocallyIndicable`, together with additive Burns–Hale left-orderability and Brodskii–Levi
   local indicability.
2. **Levi's orderability theorem (1942)**: for any commutative group `G`, torsion-freeness
   (`IsMulTorsionFree` / `IsAddTorsionFree`), local indicability, left-orderability,
   bi-orderability, and existence of a translation-invariant `LinearOrder` (`IsOrderedMonoid` /
   `IsOrderedAddMonoid`) coincide.
3. **Levi's partial-order extension theorem (1943)**: in any torsion-free commutative group `G`,
   every pointed submonoid extends via Zorn's lemma to a spanning pointed submonoid; consequently
   every translation-invariant partial order on `G` extends to a translation-invariant linear order,
   and every non-identity element can be made strictly positive.
4. **Non-vacuity and sharpness witnesses**: bi-orderability of the infinite-rank free abelian group
   `ℕ →₀ ℤ`, and existence of a nontrivial torsion-free locally indicable group that is not
   bi-orderable.

## Main definitions

* `AddGroup.IsIndicable`: predicate asserting that an additive group `G` admits a surjective
  homomorphism onto `ℤ` (defined via `Group.IsIndicable (Multiplicative G)`).
* `AddGroup.IsLocallyIndicable`: predicate asserting that every finitely generated nontrivial
  additive subgroup of `G` is indicable.

## Main results

* `AddGroup.isIndicable_iff`, `AddGroup.isIndicable_multiplicative_iff`,
  `AddGroup.isLocallyIndicable_multiplicative_iff`, `AddGroup.IsLocallyIndicable.isLeftOrderable`,
  `AddGroup.IsBiOrderable.isLocallyIndicable`: additive characterization, multiplicative bridges,
  and Burns–Hale / Brodskii–Levi transfers.
* `Group.IsLocallyIndicable.of_commGroup_isMulTorsionFree`,
  `Group.IsLeftOrderable.of_commGroup_isMulTorsionFree`,
  `Group.IsBiOrderable.of_isMulTorsionFree`, `Group.isBiOrderable_iff_isMulTorsionFree`,
  `Group.isLeftOrderable_iff_isMulTorsionFree`, `Group.isLocallyIndicable_iff_isMulTorsionFree`,
  `Group.isBiOrderable_iff_exists_linearOrder_isOrderedMonoid`,
  `IsMulTorsionFree.exists_linearOrder_isOrderedMonoid`,
  `isMulTorsionFree_iff_exists_linearOrder_isOrderedMonoid` (together with their `@[to_additive]`
  counterparts): Levi's orderability equivalences for commutative groups.
* `Submonoid.IsMulPointed.exists_le_isMulSpanning`, `IsMulTorsionFree.exists_linearOrder_extending`,
  `IsMulTorsionFree.exists_linearOrder_one_lt` (together with their `@[to_additive]` counterparts):
  Levi's pointed-submonoid and partial-order extension theorems.
* `AddGroup.isBiOrderable_finsupp_nat_int`, `Group.exists_isMulTorsionFree_and_not_isBiOrderable`:
  infinite-rank free abelian non-vacuity and non-abelian sharpness witnesses.

## References

* F. W. Levi, *Ordered groups* (1942), Proceedings of the Indian Academy of Sciences, Section A 16,
  256–263.
* F. W. Levi, *Contributions to the theory of ordered groups* (1943), Proceedings of the Indian
  Academy of Sciences, Section A 17, 199–201.
* R. G. Burns and V. W. D. Hale, *A note on group rings of certain torsion-free groups* (1972),
  Canadian Mathematical Bulletin 15, 441–445.
* [L. Fuchs, *Partially ordered algebraic systems*][fuchs1963] (1963), Pergamon Press, Oxford, Ch.
  II–III, MR171864.

## Tags

ordered group, abelian group, torsion-free, locally indicable, Levi orderability
-/

public section

/-! ### Additive indicability and local indicability -/

namespace AddGroup

/-- An additive group `G` is **indicable** if its multiplicative counterpart `Multiplicative G`
is indicable (`Group.IsIndicable (Multiplicative G)`), equivalently if it admits a surjective
additive group homomorphism onto `ℤ` (see `AddGroup.isIndicable_iff`). -/
abbrev IsIndicable (G : Type*) [AddGroup G] : Prop :=
  Group.IsIndicable (Multiplicative G)

/-- Unfolding characterization of `AddGroup.IsIndicable` via surjective additive homomorphisms
onto `ℤ`. -/
theorem isIndicable_iff {G : Type*} [AddGroup G] :
    IsIndicable G ↔ ∃ f : G →+ ℤ, Function.Surjective f :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨AddMonoidHom.toMultiplicative.symm f, hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨AddMonoidHom.toMultiplicative f, hf⟩⟩

/-- Equality characterization of `AddGroup.IsIndicable` via surjective additive homomorphisms
onto `ℤ`. -/
theorem isIndicable_def (G : Type*) [AddGroup G] :
    IsIndicable G = ∃ f : G →+ ℤ, Function.Surjective f :=
  propext isIndicable_iff

attribute [to_additive existing] Group.IsIndicable

/-- An additive group `G` is **locally indicable** if every finitely generated nontrivial additive
subgroup of `G` is indicable. -/
@[expose]
def IsLocallyIndicable (G : Type*) [AddGroup G] : Prop :=
  ∀ H : AddSubgroup G, H.FG → H ≠ ⊥ → IsIndicable H

/-- Definitional unfolding of `AddGroup.IsLocallyIndicable`. -/
theorem isLocallyIndicable_def (G : Type*) [AddGroup G] :
    IsLocallyIndicable G = ∀ H : AddSubgroup G, H.FG → H ≠ ⊥ → IsIndicable H := rfl

/-- Unfolding characterization of `AddGroup.IsLocallyIndicable`. -/
theorem isLocallyIndicable_iff {G : Type*} [AddGroup G] :
    IsLocallyIndicable G ↔ ∀ H : AddSubgroup G, H.FG → H ≠ ⊥ → IsIndicable H := Iff.rfl

attribute [to_additive existing] Group.IsLocallyIndicable

section MultiplicativeBridge

universe u
variable {G : Type u} [AddGroup G]

/-- Multiplicative–additive bridge for indicability: `Multiplicative G` is indicable if and only
if `G` is indicable. -/
theorem isIndicable_multiplicative_iff :
    Group.IsIndicable (Multiplicative G) ↔ IsIndicable G :=
  Iff.rfl

private def mulEquivAddSubgroup (K : AddSubgroup G) :
    Multiplicative K ≃* AddSubgroup.toSubgroup K where
  toFun x := ⟨Multiplicative.ofAdd (Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2⟩
  invFun y := Multiplicative.ofAdd ⟨Multiplicative.toAdd y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Multiplicative–additive bridge for local indicability: `Multiplicative G` is locally indicable
if and only if `G` is locally indicable. -/
theorem isLocallyIndicable_multiplicative_iff :
    Group.IsLocallyIndicable (Multiplicative G) ↔ IsLocallyIndicable G := by
  refine ⟨fun hLI K hKFG hK_ne ↦ ?_, fun hLI H hHFG hH_ne ↦ ?_⟩
  · let H : Subgroup (Multiplicative G) := AddSubgroup.toSubgroup K
    let e := mulEquivAddSubgroup K
    have hHFG : H.FG := (AddSubgroup.fg_iff_mul_fg K).mp hKFG
    have hH_ne : H ≠ ⊥ := fun hbot ↦ hK_ne (AddSubgroup.toSubgroup.injective (hbot.trans rfl))
    obtain ⟨f, hf⟩ := hLI H hHFG hH_ne
    exact ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩
  · let K : AddSubgroup G := AddSubgroup.toSubgroup.symm H
    let e := (mulEquivAddSubgroup K).symm
    have hKFG : K.FG := (AddSubgroup.fg_iff_mul_fg K).mpr (by simpa [K] using hHFG)
    have hK_ne : K ≠ ⊥ := fun hbot ↦ hH_ne (AddSubgroup.toSubgroup.symm.injective (hbot.trans rfl))
    obtain ⟨f, hf⟩ := hLI K hKFG hK_ne
    exact ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩

private lemma isLeftPositiveCone_preimage_ofAdd {P : Set (Multiplicative G)}
    (hP : Group.IsLeftPositiveCone P) : IsLeftPositiveCone (Multiplicative.ofAdd ⁻¹' P) :=
  ⟨fun _ _ ha hb ↦ hP.mul_mem ha hb, hP.one_notMem, fun g ↦
    (hP.trichotomy (Multiplicative.ofAdd g)).elim3
      (fun h ↦ Or.inl (ofAdd_eq_one.mp h)) (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)⟩

private lemma isLeftPositiveCone_preimage_toAdd {P : Set G} (hP : IsLeftPositiveCone P) :
    Group.IsLeftPositiveCone (Multiplicative.toAdd ⁻¹' P) :=
  ⟨fun _ _ ha hb ↦ hP.add_mem ha hb, hP.zero_notMem, fun g ↦
    (hP.trichotomy (Multiplicative.toAdd g)).elim3
      (fun h ↦ Or.inl (toAdd_eq_zero.mp h)) (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)⟩

private lemma isLeftOrderable_multiplicative_iff :
    Group.IsLeftOrderable (Multiplicative G) ↔ IsLeftOrderable G := by
  rw [Group.isLeftOrderable_iff_exists_leftPositiveCone,
    isLeftOrderable_iff_exists_leftPositiveCone]
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨Multiplicative.ofAdd ⁻¹' P, isLeftPositiveCone_preimage_ofAdd hP⟩,
    fun ⟨P, hP⟩ ↦ ⟨Multiplicative.toAdd ⁻¹' P, isLeftPositiveCone_preimage_toAdd hP⟩⟩

private lemma isBiOrderable_multiplicative_iff :
    Group.IsBiOrderable (Multiplicative G) ↔ IsBiOrderable G := by
  rw [Group.isBiOrderable_iff_exists_biPositiveCone, isBiOrderable_iff_exists_biPositiveCone]
  exact ⟨fun ⟨P, hP⟩ ↦
      ⟨Multiplicative.ofAdd ⁻¹' P, isLeftPositiveCone_preimage_ofAdd hP.1,
        fun g _ ha ↦ hP.2 (Multiplicative.ofAdd g) ha⟩,
    fun ⟨P, hP⟩ ↦
      ⟨Multiplicative.toAdd ⁻¹' P, isLeftPositiveCone_preimage_toAdd hP.1,
        fun g _ ha ↦ hP.2 (Multiplicative.toAdd g) ha⟩⟩

/-- Every locally indicable additive group is left-orderable. -/
theorem IsLocallyIndicable.isLeftOrderable (hLI : IsLocallyIndicable G) : IsLeftOrderable G :=
  isLeftOrderable_multiplicative_iff.mp
    (isLocallyIndicable_multiplicative_iff.mpr hLI).isLeftOrderable

attribute [to_additive existing] Group.IsLocallyIndicable.isLeftOrderable

/-- Every bi-orderable additive group is locally indicable. -/
theorem IsBiOrderable.isLocallyIndicable (hG : IsBiOrderable G) : IsLocallyIndicable G :=
  isLocallyIndicable_multiplicative_iff.mp
    (isBiOrderable_multiplicative_iff.mpr hG).isLocallyIndicable

attribute [to_additive existing] Group.IsBiOrderable.isLocallyIndicable

end MultiplicativeBridge

end AddGroup

/-! ### Levi's orderability equivalences for commutative groups -/

/-- Every torsion-free additive commutative group is locally indicable: each finitely generated
nontrivial additive subgroup is a finitely generated nontrivial torsion-free `ℤ`-module, hence free
of positive finite rank, so projecting onto a basis coordinate surjects onto `ℤ`. -/
theorem AddGroup.IsLocallyIndicable.of_addCommGroup_isAddTorsionFree {G : Type*}
    [AddCommGroup G] [IsAddTorsionFree G] : AddGroup.IsLocallyIndicable G := by
  intro H hHFG hH_ne
  have : HasUniqueDiv G := IsAddTorsionFree.hasUniqueDiv
  have : HasUniqueDiv H := ⟨fun _ hn _ _ hab ↦ H.subtype_injective
    (nsmul_right_injective hn (by simpa using congrArg Subtype.val hab))⟩
  have : AddGroup.FG H := hHFG
  obtain ⟨x, hx⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hH_ne
  have : Nontrivial H := ⟨⟨0, x, hx.symm⟩⟩
  have : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : Module.Free ℤ H := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ H
  obtain ⟨i⟩ := b.index_nonempty
  exact AddGroup.isIndicable_iff.mpr ⟨(b.coord i).toAddMonoidHom, fun k ↦ ⟨k • b i, by simp⟩⟩

namespace Group

section LeviEquivalences

private lemma isLocallyIndicable_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hH : IsLocallyIndicable H) : IsLocallyIndicable G := by
  intro K hKFG hK_ne
  have : IsMulFG K := hKFG
  have hmap_ne : K.map e.toMonoidHom ≠ ⊥ := by
    intro hbot
    apply hK_ne
    rw [eq_bot_iff]
    intro x hx
    have hx' : e x ∈ (K.map e.toMonoidHom : Subgroup H) := Subgroup.mem_map_of_mem _ hx
    rw [hbot, Subgroup.mem_bot] at hx'
    exact Subgroup.mem_bot.mpr (e.injective (hx'.trans e.map_one.symm))
  obtain ⟨f, hf⟩ := hH (K.map e.toMonoidHom) inferInstance hmap_ne
  let r : K ≃* K.map e.toMonoidHom := e.subgroupMap K
  exact ⟨f.comp r.toMonoidHom, hf.comp r.surjective⟩

variable {G : Type*} [CommGroup G]

/-- **Levi's Local Indicability Theorem.** Every torsion-free commutative group is locally
indicable. -/
@[to_additive existing]
theorem IsLocallyIndicable.of_commGroup_isMulTorsionFree [IsMulTorsionFree G] :
    IsLocallyIndicable G :=
  isLocallyIndicable_of_mulEquiv (MulEquiv.multiplicativeAdditive G).symm
    (AddGroup.isLocallyIndicable_multiplicative_iff.mpr
      AddGroup.IsLocallyIndicable.of_addCommGroup_isAddTorsionFree)

/-- Every torsion-free commutative group is left-orderable. -/
@[to_additive /-- Every torsion-free additive commutative group is left-orderable. -/]
theorem IsLeftOrderable.of_commGroup_isMulTorsionFree [IsMulTorsionFree G] :
    IsLeftOrderable G :=
  (IsLocallyIndicable.of_commGroup_isMulTorsionFree (G := G)).isLeftOrderable

/-- **Levi's Orderability Theorem.** Every torsion-free commutative group is bi-orderable. -/
@[to_additive
  /-- **Levi's Orderability Theorem** (additive form). Every torsion-free additive commutative group
  is bi-orderable. -/]
theorem IsBiOrderable.of_isMulTorsionFree [IsMulTorsionFree G] :
    IsBiOrderable G := by
  obtain ⟨l, hL⟩ := IsLeftOrderable.of_commGroup_isMulTorsionFree (G := G)
  refine ⟨l, hL, ?_⟩
  let _ := l; have _ := hL
  exact ⟨fun c a b hab ↦ by
    change a * c < b * c
    rw [mul_comm a c, mul_comm b c]
    exact mul_lt_mul_right hab c⟩

/-- A commutative group is bi-orderable if and only if it is torsion-free. -/
@[to_additive
  /-- An additive commutative group is bi-orderable if and only if it is torsion-free. -/]
theorem isBiOrderable_iff_isMulTorsionFree :
    IsBiOrderable G ↔ IsMulTorsionFree G :=
  ⟨fun h ↦ h.isLeftOrderable.isMulTorsionFree, fun _ ↦ IsBiOrderable.of_isMulTorsionFree⟩

/-- A commutative group is left-orderable if and only if it is torsion-free. -/
@[to_additive
  /-- An additive commutative group is left-orderable if and only if it is torsion-free. -/]
theorem isLeftOrderable_iff_isMulTorsionFree :
    IsLeftOrderable G ↔ IsMulTorsionFree G :=
  ⟨fun h ↦ h.isMulTorsionFree, fun _ ↦ IsLeftOrderable.of_commGroup_isMulTorsionFree⟩

/-- A commutative group is locally indicable if and only if it is torsion-free. -/
@[to_additive
  /-- An additive commutative group is locally indicable if and only if it is torsion-free. -/]
theorem isLocallyIndicable_iff_isMulTorsionFree :
    IsLocallyIndicable G ↔ IsMulTorsionFree G :=
  ⟨fun h ↦ h.isLeftOrderable.isMulTorsionFree,
    fun _ ↦ IsLocallyIndicable.of_commGroup_isMulTorsionFree⟩

/-- A commutative group is bi-orderable if and only if it admits a `LinearOrder` making it an
`IsOrderedMonoid`. -/
@[to_additive
  /-- An additive commutative group is bi-orderable if and only if it admits a `LinearOrder` making
  it an `IsOrderedAddMonoid`. -/]
theorem isBiOrderable_iff_exists_linearOrder_isOrderedMonoid :
    IsBiOrderable G ↔ ∃ l : LinearOrder G, @IsOrderedMonoid G _ l.toPreorder := by
  refine isBiOrderable_iff_exists_mulMono.trans ⟨fun ⟨l, _, hR⟩ ↦ ⟨l, ?_⟩, fun ⟨l, hO⟩ ↦ ?_⟩
  · let _ := l; have _ := hR
    exact { mul_le_mul_left := fun _ _ hab c ↦ mul_le_mul_left hab c }
  · let _ := l; have _ := hO
    exact ⟨l, inferInstance, inferInstance⟩

end LeviEquivalences

end Group

/-- Every torsion-free commutative group admits a `LinearOrder` making it an `IsOrderedMonoid`. -/
@[to_additive
  /-- Every torsion-free additive commutative group admits a `LinearOrder` making it an
  `IsOrderedAddMonoid`. -/]
theorem IsMulTorsionFree.exists_linearOrder_isOrderedMonoid (G : Type*) [CommGroup G]
    [IsMulTorsionFree G] :
    ∃ l : LinearOrder G, @IsOrderedMonoid G _ l.toPreorder :=
  Group.isBiOrderable_iff_exists_linearOrder_isOrderedMonoid.mp
    (Group.IsBiOrderable.of_isMulTorsionFree (G := G))

/-- A commutative group is torsion-free if and only if it admits a `LinearOrder` making it an
`IsOrderedMonoid`. -/
@[to_additive
  /-- An additive commutative group is torsion-free if and only if it admits a `LinearOrder` making
  it an `IsOrderedAddMonoid`. -/]
theorem isMulTorsionFree_iff_exists_linearOrder_isOrderedMonoid {G : Type*} [CommGroup G] :
    IsMulTorsionFree G ↔ ∃ l : LinearOrder G, @IsOrderedMonoid G _ l.toPreorder :=
  Group.isBiOrderable_iff_isMulTorsionFree.symm.trans
    Group.isBiOrderable_iff_exists_linearOrder_isOrderedMonoid

/-! ### Levi's pointed-submonoid and partial-order extension theorem -/

@[to_additive]
private def adjoinPow {G : Type*} [CommGroup G] (N : Submonoid G) (g : G) : Submonoid G where
  carrier := {z : G | ∃ u ∈ N, ∃ k : ℕ, u * g ^ k = z}
  one_mem' := ⟨1, N.one_mem, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u₁, hu₁, k₁, rfl⟩ ⟨u₂, hu₂, k₂, rfl⟩
    exact ⟨u₁ * u₂, N.mul_mem hu₁ hu₂, k₁ + k₂, by rw [pow_add, mul_mul_mul_comm]⟩

@[to_additive]
private lemma exists_pow_mul_eq_one_of_maximal_notMem {G : Type*} [CommGroup G]
    {N : Submonoid G} (hmax : Maximal (fun P : Submonoid G ↦ P.IsMulPointed) N)
    {g : G} (hgN : g ∉ N) :
    ∃ v ∈ N, ∃ m : ℕ, m ≠ 0 ∧ v * g ^ m = 1 := by
  have hNp : N.IsMulPointed := hmax.prop
  have hlt : N < adjoinPow N g := lt_of_le_of_ne (fun u hu ↦ ⟨u, hu, 0, by simp⟩)
    fun heq ↦ hgN (heq ▸ ⟨1, N.one_mem, 1, by simp⟩)
  have hnot_pt : ¬ (adjoinPow N g).IsMulPointed := fun hpt ↦ hmax.not_prop_of_gt hlt hpt
  simp only [Submonoid.IsMulPointed, not_forall] at hnot_pt
  obtain ⟨x, ⟨u₁, hu₁, k₁, rfl⟩, ⟨u₂, hu₂, k₂, hx₂⟩, hx_ne⟩ := hnot_pt
  have hmul : (u₁ * u₂) * g ^ (k₁ + k₂) = 1 := by
    calc (u₁ * u₂) * g ^ (k₁ + k₂)
        = (u₁ * g ^ k₁) * (u₂ * g ^ k₂) := by rw [pow_add, mul_mul_mul_comm]
      _ = (u₁ * g ^ k₁) * (u₁ * g ^ k₁)⁻¹ := by rw [hx₂]
      _ = 1 := mul_inv_cancel _
  refine ⟨u₁ * u₂, N.mul_mem hu₁ hu₂, k₁ + k₂, fun h0 ↦ hx_ne ?_, hmul⟩
  have hk₁ : k₁ = 0 := Nat.eq_zero_of_add_eq_zero_right h0
  have hk₂ : k₂ = 0 := Nat.eq_zero_of_add_eq_zero_left h0
  subst hk₁ hk₂
  simp only [pow_zero, mul_one] at hx₂ ⊢
  exact hNp.eq_one_of_mem_of_inv_mem hu₁ (hx₂ ▸ hu₂)

/-- **Levi's Pointed-Submonoid Extension Theorem.** In a torsion-free commutative group `G`, every
pointed submonoid `M` extends to a pointed spanning submonoid `N ≥ M`. -/
@[to_additive
  /-- **Levi's Pointed-Submonoid Extension Theorem** (additive form). In a torsion-free additive
  commutative group `G`, every pointed additive submonoid `M` extends to a pointed spanning additive
  submonoid `N ≥ M`. -/]
theorem Submonoid.IsMulPointed.exists_le_isMulSpanning {G : Type*} [CommGroup G]
    [IsMulTorsionFree G] {M : Submonoid G} (hM : M.IsMulPointed) :
    ∃ N : Submonoid G, M ≤ N ∧ N.IsMulPointed ∧ N.IsMulSpanning := by
  -- Step 1: Choose a maximal pointed submonoid `N ≥ M` via Zorn's lemma.
  obtain ⟨N, hMN, hmax⟩ := zorn_le_nonempty₀ {P : Submonoid G | P.IsMulPointed}
    (fun c hc hchain y hy ↦ by
      have : Nonempty c := ⟨⟨y, hy⟩⟩
      refine ⟨⨆ P : c, P.1, fun x hx hxinv ↦ ?_, fun z hz ↦ le_iSup (fun P : c ↦ P.1) ⟨z, hz⟩⟩
      obtain ⟨P₁, hP₁⟩ := (Submonoid.mem_iSup_of_directed hchain.directed).mp hx
      obtain ⟨P₂, hP₂⟩ := (Submonoid.mem_iSup_of_directed hchain.directed).mp hxinv
      obtain ⟨P₃, h₁₃, h₂₃⟩ := hchain.directed P₁ P₂
      exact (hc P₃.2).eq_one_of_mem_of_inv_mem (h₁₃ hP₁) (h₂₃ hP₂)) M hM
  have hNp : N.IsMulPointed := hmax.prop
  refine ⟨N, hMN, hNp, fun a ↦ ?_⟩
  by_contra! hnot
  obtain ⟨haN, hainvN⟩ := hnot
  -- Step 2: Obtain positive powers of `a` and `a⁻¹` lying in `N` (modulo `N`).
  obtain ⟨v₁, hv₁, m, hm, eq₁⟩ := exists_pow_mul_eq_one_of_maximal_notMem hmax haN
  obtain ⟨v₂, hv₂, n, hn, eq₂⟩ := exists_pow_mul_eq_one_of_maximal_notMem hmax hainvN
  have ham_inv : (a ^ m)⁻¹ ∈ N := inv_eq_of_mul_eq_one_left eq₁ ▸ hv₁
  have han : a ^ n ∈ N := by
    have h1 : ((a ^ n)⁻¹)⁻¹ = v₂ := inv_eq_of_mul_eq_one_left (inv_pow a n ▸ eq₂)
    rw [inv_inv] at h1
    exact h1.symm ▸ hv₂
  -- Step 3: Both `a ^ (n * m)` and its inverse lie in `N`, forcing `a = 1 ∈ N`.
  have hnm_mem : a ^ (n * m) ∈ N := pow_mul a n m ▸ N.pow_mem han m
  have hnm_inv_mem : (a ^ (n * m))⁻¹ ∈ N := by
    rw [mul_comm n m, pow_mul, ← inv_pow]
    exact N.pow_mem ham_inv n
  have ha1 : a = 1 := eq_of_pow_eq_pow_of_commute (Nat.mul_ne_zero hn hm) (Commute.one_right a)
    ((hNp.eq_one_of_mem_of_inv_mem hnm_mem hnm_inv_mem).trans (one_pow (n * m)).symm)
  exact haN (ha1 ▸ N.one_mem)

/-- **Levi's Partial-Order Extension Theorem.** Every translation-invariant `PartialOrder` on a
torsion-free commutative group `G` extends to a translation-invariant `LinearOrder` on `G`. -/
@[to_additive
  /-- **Levi's Partial-Order Extension Theorem** (additive form). Every translation-invariant
  `PartialOrder` on a torsion-free additive commutative group `G` extends to a translation-invariant
  `LinearOrder` on `G`. -/]
theorem IsMulTorsionFree.exists_linearOrder_extending (G : Type*) [CommGroup G]
    [IsMulTorsionFree G] [p : PartialOrder G] [IsOrderedMonoid G] :
    ∃ l : LinearOrder G, (∀ a b : G, p.le a b → l.le a b) ∧
      @IsOrderedMonoid G _ l.toPreorder := by
  classical
  obtain ⟨N, hMN, hNp, hNs⟩ := (Submonoid.IsMulPointed.oneLE G).exists_le_isMulSpanning
  refine ⟨LinearOrder.ofSubmonoid hNp hNs, fun a b hab ↦ hMN ?_, IsOrderedMonoid.ofSubmonoid hNp⟩
  exact Submonoid.mem_oneLE.mpr (one_le_div'.mpr hab)

/-- In any torsion-free commutative group `G`, every non-identity element `a ≠ 1` is strictly
greater than `1` in some translation-invariant `LinearOrder` on `G`. -/
@[to_additive
  /-- In any torsion-free additive commutative group `G`, every nonzero element `a ≠ 0` is strictly
  positive in some translation-invariant `LinearOrder` on `G`. -/]
theorem IsMulTorsionFree.exists_linearOrder_one_lt {G : Type*} [CommGroup G]
    [IsMulTorsionFree G] {a : G} (ha : a ≠ 1) :
    ∃ l : LinearOrder G, @IsOrderedMonoid G _ l.toPreorder ∧ l.lt 1 a := by
  classical
  have hpt : (Submonoid.powers a).IsMulPointed := by
    intro x hx hxinv
    rw [Submonoid.mem_powers_iff] at hx hxinv
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨k, hk⟩ := hxinv
    have hjk : a ^ (j + k) = 1 := by rw [pow_add, hk, mul_inv_cancel]
    have h0 : j + k = 0 := by
      by_contra hne
      exact ha (eq_of_pow_eq_pow_of_commute hne (Commute.one_right a)
        (hjk.trans (one_pow (j + k)).symm))
    rw [Nat.eq_zero_of_add_eq_zero_right h0, pow_zero]
  obtain ⟨N, hMN, hNp, hNs⟩ := hpt.exists_le_isMulSpanning
  let l : LinearOrder G := LinearOrder.ofSubmonoid hNp hNs
  refine ⟨l, IsOrderedMonoid.ofSubmonoid hNp, ?_⟩
  let _ := l
  have hle : (1 : G) ≤ a := by
    change a / 1 ∈ N
    rw [div_one]
    exact hMN (Submonoid.mem_powers a)
  exact lt_of_le_of_ne hle ha.symm

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: the infinite-rank free abelian group `ℕ →₀ ℤ` is bi-orderable. -/
theorem AddGroup.isBiOrderable_finsupp_nat_int : AddGroup.IsBiOrderable (ℕ →₀ ℤ) :=
  AddGroup.IsBiOrderable.of_isAddTorsionFree

/-- Sharpness witness for commutativity in Levi's orderability theorem: there exists a nontrivial
torsion-free locally indicable group that is not bi-orderable. -/
theorem Group.exists_isMulTorsionFree_and_not_isBiOrderable :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G),
      IsMulTorsionFree G ∧ Group.IsLocallyIndicable G ∧ ¬ Group.IsBiOrderable G := by
  obtain ⟨G, hG, hN, hLI, _, hLO, hnotBi⟩ := Group.exists_isLocallyIndicable_and_not_isBiOrderable
  exact ⟨G, hG, hN, hLO.isMulTorsionFree, hLI, hnotBi⟩
