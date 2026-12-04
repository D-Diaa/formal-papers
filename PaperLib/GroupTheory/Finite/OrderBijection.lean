/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# Order-Dividing Bijections to Cyclic Groups and Ladisch's Theorem

This module develops the theory of *order-dividing bijections* from a group `G` to a cyclic group
of the same cardinality—bijections `f : G ≃ C` satisfying `orderOf a ∣ orderOf (f a)` for every
`a : G`—together with Ladisch's theorem that every finite solvable group admits such a bijection,
the open Kourovka Problem 18.1 conjecture of I. M. Isaacs
(`PaperLib.Group.IsaacsOrderBijectionConjecture`) asserting the property for all finite groups,
universe-polymorphic lifting from `Type 0` to arbitrary universes `Type*`, and non-abelian solvable
witnesses on `Equiv.Perm (Fin 3)` and `alternatingGroup (Fin 4)`.

## Main definitions

- `PaperLib.Group.HasOrderDividingBijection`: canonical predicate asserting an order-dividing
  bijection from `G` onto `Multiplicative (ZMod (Nat.card G))`.
- `PaperLib.Group.IsaacsOrderBijectionConjecture`: Isaacs' open Kourovka Problem 18.1 conjecture
  for finite groups in `Type 0`.

## Main results

- **Identity preservation and cyclic transport**: `PaperLib.Group.map_one_of_forall_orderOf_dvd`,
  `PaperLib.Group.orderOf_eq_one_iff_of_forall_orderOf_dvd`,
  `PaperLib.Group.HasOrderDividingBijection.of_mulEquiv`,
  `PaperLib.Group.HasOrderDividingBijection.congr`,
  `PaperLib.MulEquiv.hasOrderDividingBijection_iff`,
  `PaperLib.Group.HasOrderDividingBijection.exists_equiv_cyclic`,
  `PaperLib.Group.HasOrderDividingBijection.of_equiv_cyclic`,
  `PaperLib.Group.hasOrderDividingBijection_iff_exists_equiv_cyclic`,
  `PaperLib.Group.HasOrderDividingBijection.of_isCyclic`,
  `PaperLib.Group.HasOrderDividingBijection.exists_equiv_zmod_map_one`.
- **Ladisch's theorem for finite solvable groups**:
  `PaperLib.Group.IsSolvable.exists_equiv_cyclic_orderOf_dvd`,
  `PaperLib.Group.IsSolvable.hasOrderDividingBijection`,
  `PaperLib.Group.IsSolvable.exists_equiv_zmod_orderOf_dvd`.
- **Universe polymorphism and non-abelian solvable witnesses**:
  `PaperLib.Group.IsaacsOrderBijectionConjecture.hasOrderDividingBijection`,
  `PaperLib.Group.IsaacsOrderBijectionConjecture.exists_equiv_cyclic`,
  `PaperLib.Group.hasOrderDividingBijection_perm_fin_three`,
  `PaperLib.Group.hasOrderDividingBijection_alternatingGroup_fin_four`.

## References

- I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics, Vol. 92, American
  Mathematical Society, 2008.
- V. D. Mazurov and E. I. Khukhro (eds.), *The Kourovka Notebook: Unsolved Problems in Group
  Theory*, Problem 18.1 (posed by I. M. Isaacs).
- F. Ladisch, order-dividing bijections on finite solvable groups (2012).

## Tags

order-dividing bijection, cyclic group, solvable group, Ladisch theorem, Kourovka Notebook
-/

public section

namespace PaperLib

/-! ### 1. Identity preservation and canonical predicate -/

namespace Group

section IdentityPreservation
variable {G C : Type*} [Group G] [Group C]

/-- Any bijection `f : G ≃ C` between groups such that `orderOf a ∣ orderOf (f a)` for all `a : G`
necessarily maps `1` to `1`. -/
theorem map_one_of_forall_orderOf_dvd (f : G ≃ C) (hf : ∀ a : G, orderOf a ∣ orderOf (f a)) :
    f 1 = 1 := by
  have hdiv : orderOf (f.symm 1) ∣ orderOf (f (f.symm 1)) := hf (f.symm 1)
  rw [f.apply_symm_apply, orderOf_one, Nat.dvd_one, orderOf_eq_one_iff] at hdiv
  simpa [hdiv] using f.apply_symm_apply (1 : C)

/-- Under an order-dividing bijection `f : G ≃ C`, the image `f a` has order `1` if and only if
`a = 1`. -/
theorem orderOf_eq_one_iff_of_forall_orderOf_dvd (f : G ≃ C)
    (hf : ∀ a : G, orderOf a ∣ orderOf (f a)) (a : G) :
    orderOf (f a) = 1 ↔ a = 1 := by
  rw [orderOf_eq_one_iff, ← map_one_of_forall_orderOf_dvd f hf]
  exact f.injective.eq_iff

end IdentityPreservation

section Predicate

private def multiplicativeZModMulEquivCongr {m n : ℕ} (h : m = n) :
    Multiplicative (ZMod m) ≃* Multiplicative (ZMod n) :=
  h ▸ MulEquiv.refl (Multiplicative (ZMod m))

/-- A group `G` admits an *order-dividing bijection* to the cyclic group of cardinality
`Nat.card G` if there exists a bijection `f : G ≃ Multiplicative (ZMod (Nat.card G))` such that
`orderOf a ∣ orderOf (f a)` for every `a : G`. -/
def HasOrderDividingBijection (G : Type*) [Group G] : Prop :=
  ∃ f : G ≃ Multiplicative (ZMod (Nat.card G)), ∀ a : G, orderOf a ∣ orderOf (f a)

/-- Definitional equality unfolding `PaperLib.Group.HasOrderDividingBijection`. -/
theorem hasOrderDividingBijection_def (G : Type*) [Group G] :
    HasOrderDividingBijection G =
      (∃ f : G ≃ Multiplicative (ZMod (Nat.card G)), ∀ a : G, orderOf a ∣ orderOf (f a)) := by
  rfl

/-- Characterization of `PaperLib.Group.HasOrderDividingBijection`. -/
theorem hasOrderDividingBijection_iff {G : Type*} [Group G] :
    HasOrderDividingBijection G ↔
      ∃ f : G ≃ Multiplicative (ZMod (Nat.card G)), ∀ a : G, orderOf a ∣ orderOf (f a) := by
  rfl

/-- Transport `PaperLib.Group.HasOrderDividingBijection` forward along a group isomorphism
`G ≃* H`. -/
theorem HasOrderDividingBijection.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : HasOrderDividingBijection G) (e : G ≃* H) :
    HasOrderDividingBijection H := by
  rcases hG with ⟨f, hf⟩
  have hcard : Nat.card G = Nat.card H := Nat.card_congr e.toEquiv
  let eZ : Multiplicative (ZMod (Nat.card G)) ≃* Multiplicative (ZMod (Nat.card H)) :=
    multiplicativeZModMulEquivCongr hcard
  refine ⟨e.symm.toEquiv.trans (f.trans eZ.toEquiv), fun b ↦ ?_⟩
  have hb : orderOf (e.symm b) ∣ orderOf (f (e.symm b)) := hf (e.symm b)
  rwa [MulEquiv.orderOf_eq e.symm b, ← MulEquiv.orderOf_eq eZ (f (e.symm b))] at hb

/-- Group isomorphisms preserve and reflect `PaperLib.Group.HasOrderDividingBijection`. -/
theorem HasOrderDividingBijection.congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasOrderDividingBijection G ↔ HasOrderDividingBijection H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- If `G` satisfies `PaperLib.Group.HasOrderDividingBijection` and `C` is any cyclic group with
`Nat.card G = Nat.card C`, then there is an order-dividing bijection `f : G ≃ C`. -/
theorem HasOrderDividingBijection.exists_equiv_cyclic {G : Type*} [Group G]
    (hG : HasOrderDividingBijection G) {C : Type*} [Group C] [hC : IsCyclic C]
    (hcard : Nat.card G = Nat.card C) :
    ∃ f : G ≃ C, ∀ a : G, orderOf a ∣ orderOf (f a) := by
  rcases hG with ⟨f₀, hf₀⟩
  let eC : Multiplicative (ZMod (Nat.card G)) ≃* C :=
    (multiplicativeZModMulEquivCongr hcard).trans (zmodCyclicMulEquiv hC)
  refine ⟨f₀.trans eC.toEquiv, fun a ↦ ?_⟩
  simpa [MulEquiv.orderOf_eq eC (f₀ a)] using hf₀ a

/-- Any order-dividing bijection `f : G ≃ C` into a cyclic group `C` witnesses
`PaperLib.Group.HasOrderDividingBijection G`. -/
theorem HasOrderDividingBijection.of_equiv_cyclic {G C : Type*} [Group G] [Group C]
    [hC : IsCyclic C] (f : G ≃ C) (hf : ∀ a : G, orderOf a ∣ orderOf (f a)) :
    HasOrderDividingBijection G := by
  have hcard : Nat.card C = Nat.card G := (Nat.card_congr f).symm
  let eC : C ≃* Multiplicative (ZMod (Nat.card G)) :=
    (zmodCyclicMulEquiv hC).symm.trans (multiplicativeZModMulEquivCongr hcard)
  refine ⟨f.trans eC.toEquiv, fun a ↦ ?_⟩
  simpa [MulEquiv.orderOf_eq eC (f a)] using hf a

/-- For any cyclic group `C` with `Nat.card G = Nat.card C`,
`PaperLib.Group.HasOrderDividingBijection G` holds if and only if there exists an order-dividing
bijection `f : G ≃ C`. -/
theorem hasOrderDividingBijection_iff_exists_equiv_cyclic {G C : Type*} [Group G] [Group C]
    [IsCyclic C] (hcard : Nat.card G = Nat.card C) :
    HasOrderDividingBijection G ↔ ∃ f : G ≃ C, ∀ a : G, orderOf a ∣ orderOf (f a) :=
  ⟨fun hG ↦ hG.exists_equiv_cyclic hcard, fun ⟨f, hf⟩ ↦ .of_equiv_cyclic f hf⟩

/-- Every cyclic group satisfies `PaperLib.Group.HasOrderDividingBijection` via its canonical
isomorphism with `Multiplicative (ZMod (Nat.card G))`. -/
theorem HasOrderDividingBijection.of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    HasOrderDividingBijection G :=
  HasOrderDividingBijection.of_equiv_cyclic (Equiv.refl G) (fun _ ↦ dvd_rfl)

/-- Every witness for `PaperLib.Group.HasOrderDividingBijection G` automatically maps `1` to `1`. -/
theorem HasOrderDividingBijection.exists_equiv_zmod_map_one {G : Type*} [Group G]
    (hG : HasOrderDividingBijection G) :
    ∃ f : G ≃ Multiplicative (ZMod (Nat.card G)),
      f 1 = 1 ∧ ∀ a : G, orderOf a ∣ orderOf (f a) := by
  rcases hG with ⟨f, hf⟩
  exact ⟨f, map_one_of_forall_orderOf_dvd f hf, hf⟩

end Predicate

end Group

namespace MulEquiv

/-- Group isomorphisms preserve and reflect `PaperLib.Group.HasOrderDividingBijection`. -/
theorem hasOrderDividingBijection_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.HasOrderDividingBijection G ↔ Group.HasOrderDividingBijection H :=
  Group.HasOrderDividingBijection.congr e

end MulEquiv

/-! ### 2. Ladisch's theorem for finite solvable groups -/

namespace Group

section Solvable

open scoped commutatorElement

private lemma pow_orderOf_mem_of_mk'_eq {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {g : G} {xbar : G ⧸ N} (hg : QuotientGroup.mk' N g = xbar) :
    g ^ orderOf xbar ∈ N :=
  (QuotientGroup.eq_one_iff (N := N) (g ^ orderOf xbar)).mp <| by
    simpa [QuotientGroup.mk'_apply] using
      show QuotientGroup.mk' N (g ^ orderOf xbar) = 1 by
        rw [map_pow, hg, pow_orderOf_eq_one]

/-- In a nontrivial solvable group `G`, the last nontrivial term of the derived series is a
nontrivial abelian normal subgroup. -/
private lemma exists_nontrivial_normal_commutator_eq_bot (G : Type*) [Group G]
    [_root_.Group.IsSolvable G] [Nontrivial G] :
    ∃ A : Subgroup G, A.Normal ∧ Nontrivial A ∧ ⁅A, A⁆ = ⊥ := by
  obtain ⟨m, hm⟩ := _root_.Group.IsSolvable.solvable (G := G)
  suffices ∀ n : ℕ, Subgroup.derivedSeries G n = ⊥ →
      ∃ A : Subgroup G, A.Normal ∧ Nontrivial A ∧ ⁅A, A⁆ = ⊥ from this m hm
  intro n
  induction n with
  | zero =>
    intro h0
    rw [Subgroup.derivedSeries_zero] at h0
    exact False.elim (top_ne_bot h0)
  | succ n ih =>
    intro hsucc
    by_cases hn : Subgroup.derivedSeries G n = ⊥
    · exact ih hn
    · refine ⟨Subgroup.derivedSeries G n, Subgroup.derivedSeries_normal G n,
        (Subgroup.nontrivial_iff_ne_bot _).mpr hn, ?_⟩
      rwa [← Subgroup.derivedSeries_succ]

/-- Every nontrivial finite solvable group contains a nontrivial normal elementary abelian
$p$-subgroup `N` of order `p ^ k` (`1 ≤ k`) for some prime `p`. -/
private lemma exists_prime_normal_subgroup_pow_eq_one (G : Type*) [Group G] [Finite G]
    [_root_.Group.IsSolvable G] [Nontrivial G] :
    ∃ (p : ℕ) (N : Subgroup G), p.Prime ∧ N.Normal ∧
      (∀ z ∈ N, z ^ p = 1) ∧ ∃ k : ℕ, 1 ≤ k ∧ Nat.card N = p ^ k := by
  obtain ⟨A, hAnorm, hAnt, hAcomm_bot⟩ := exists_nontrivial_normal_commutator_eq_bot G
  have hcomm : ∀ {x y : G}, x ∈ A → y ∈ A → Commute x y := by
    intro x y hx hy
    have hmem : ⁅x, y⁆ ∈ (⊥ : Subgroup G) :=
      hAcomm_bot ▸ Subgroup.commutator_mem_commutator hx hy
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hmem
    exact hmem
  have hcardA : 1 < Nat.card A := Finite.one_lt_card
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hcardA.ne'
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨z₀, hz₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := A) p hp_dvd
  have hg₀_ord : orderOf (z₀ : G) = p := by simpa using hz₀_ord
  have hg₀_pow : (z₀ : G) ^ p = 1 := hg₀_ord ▸ pow_orderOf_eq_one (z₀ : G)
  have hg₀_ne : (z₀ : G) ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hg₀_ord
    exact hp.ne_one hg₀_ord.symm
  let N : Subgroup G :=
    { carrier := { z : G | z ∈ A ∧ z ^ p = 1 }
      one_mem' := ⟨A.one_mem, one_pow p⟩
      mul_mem' := fun hx hy ↦ ⟨A.mul_mem hx.1 hy.1,
        by rw [(hcomm hx.1 hy.1).mul_pow, hx.2, hy.2, one_mul]⟩
      inv_mem' := fun hx ↦ ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hNnorm : N.Normal := by
    refine ⟨fun n hn g ↦ ⟨hAnorm.conj_mem n hn.1 g, ?_⟩⟩
    have hconj : (g * n * g⁻¹) ^ p = g * n ^ p * g⁻¹ := by simp
    rw [hconj, hn.2, mul_one, mul_inv_cancel]
  have _ : Nontrivial N :=
    ⟨⟨1, N.one_mem⟩, ⟨z₀.1, z₀.2, hg₀_pow⟩, fun h ↦ hg₀_ne (Subtype.mk.inj h).symm⟩
  have hP : IsPGroup p N := by
    intro z
    refine ⟨1, ?_⟩
    rw [pow_one]
    ext
    exact z.2.2
  obtain ⟨k, hk_card⟩ := hP.exists_card_eq
  have hcardN : 1 < Nat.card N := Finite.one_lt_card
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk_eq, pow_zero] at hk_card
    exact hcardN.ne' hk_card
  exact ⟨p, N, hp, hNnorm, fun z hz ↦ hz.2, k, hk_pos, hk_card⟩

/-- Left coset fiber of `QuotientGroup.mk' N` over `xbar` is in bijection with `N`. -/
private noncomputable def subgroupEquivQuotientFiber {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (xbar : G ⧸ N) :
    N ≃ { g : G // QuotientGroup.mk' N g = xbar } := by
  let x₀ : G := Classical.choose (QuotientGroup.mk'_surjective N xbar)
  have hx₀ : QuotientGroup.mk' N x₀ = xbar :=
    Classical.choose_spec (QuotientGroup.mk'_surjective N xbar)
  refine
    { toFun := fun n ↦ ⟨x₀ * n.1, ?_⟩
      invFun := fun g ↦ ⟨x₀⁻¹ * g.1, ?_⟩
      left_inv := fun n ↦ by ext; simp
      right_inv := fun g ↦ by ext; simp }
  · have hn : QuotientGroup.mk' N n.1 = 1 :=
      (QuotientGroup.eq_one_iff n.1).mpr n.2
    rw [map_mul, hx₀, hn, mul_one]
  · rw [← QuotientGroup.eq_one_iff (N := N) (x₀⁻¹ * g.1)]
    simpa [QuotientGroup.mk'_apply] using
      show QuotientGroup.mk' N (x₀⁻¹ * g.1) = 1 by rw [map_mul, map_inv, hx₀, g.2, inv_mul_cancel]

/-- Every element of a finite cyclic group generated by `γ` of order `n = Nat.card C` is a natural
power `γ ^ t`. -/
private lemma exists_pow_eq_of_orderOf_eq_natCard {C : Type*} [Group C] [Finite C] {γ : C}
    (hγ : orderOf γ = Nat.card C) (c : C) :
    ∃ t : ℕ, γ ^ t = c := by
  have htop : Subgroup.zpowers γ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hγ])
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top c)
  have hpos : (0 : ℤ) < orderOf γ := Nat.cast_pos.mpr (orderOf_pos γ)
  refine ⟨(z % (orderOf γ : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne'), zpow_mod_orderOf]

/-- Key number-theoretic obstruction in Ladisch's fiber analysis: if `γ` generates a finite cyclic
group `C` of order `m * p ^ k` (`1 ≤ k`), `M = zpowers (γ ^ m)`, and `ybar : C ⧸ M` of order
`dbar` lifts to `c₀ : C` with `c₀ ^ dbar = 1`, then `¬ p ∣ dbar`. -/
private lemma not_prime_dvd_orderOf_quotient_of_lift_pow_eq_one {C : Type*} [Group C] [Finite C]
    {p m k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {γ : C} (hγ_card : orderOf γ = Nat.card C)
    (hγ_ord : orderOf γ = m * p ^ k) {M : Subgroup C} [M.Normal]
    (hM : M = Subgroup.zpowers (γ ^ m)) (hm_card : Nat.card (C ⧸ M) = m)
    {ybar : C ⧸ M} {c₀ : C} (hc₀_mk : QuotientGroup.mk' M c₀ = ybar)
    (hc₀_pow : c₀ ^ orderOf ybar = 1) :
    ¬ p ∣ orderOf ybar := by
  set dbar := orderOf ybar
  have hdbar_pos : 0 < dbar := orderOf_pos ybar
  obtain ⟨s, hm_eq⟩ : dbar ∣ m := hm_card ▸ orderOf_dvd_natCard ybar
  obtain ⟨t, rfl⟩ := exists_pow_eq_of_orderOf_eq_natCard hγ_card c₀
  rintro ⟨d₁, hdbar_eq⟩
  have hd₁_pos : 0 < d₁ := by
    by_contra h0
    have hd₁_zero : d₁ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hd₁_zero, mul_zero] at hdbar_eq
    exact hdbar_pos.ne' hdbar_eq
  have hd₁_lt : d₁ < dbar := by
    rw [hdbar_eq]
    exact lt_mul_of_one_lt_left hd₁_pos hp.one_lt
  have h_pow_one : γ ^ (t * dbar) = 1 := by rwa [pow_mul]
  have hdvd1 : m * p ^ k ∣ t * dbar := hγ_ord ▸ orderOf_dvd_of_pow_eq_one h_pow_one
  have hdvd2 : dbar * (s * p ^ k) ∣ dbar * t := by
    convert hdvd1 using 1
    · rw [hm_eq, mul_assoc]
    · exact mul_comm dbar t
  have hdvd3 : s * p ^ k ∣ t := Nat.dvd_of_mul_dvd_mul_left hdbar_pos hdvd2
  have hp_dvd_pk : p ∣ p ^ k := dvd_pow_self p (Nat.ne_of_gt hk)
  have hdvd4 : s * p ∣ t := (Nat.mul_dvd_mul_left s hp_dvd_pk).trans hdvd3
  have hm_dvd : m ∣ t * d₁ := by
    have := Nat.mul_dvd_mul_right hdvd4 d₁
    convert this using 1
    · rw [hm_eq, hdbar_eq]
      ring
  rcases hm_dvd with ⟨q, htd₁⟩
  have hmemM : (γ ^ t) ^ d₁ ∈ M := by
    rw [← pow_mul, htd₁, pow_mul, hM]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers (γ ^ m)) q
  have hybar_pow : ybar ^ d₁ = 1 := by
    rw [← hc₀_mk, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hmemM
  have hdbar_le : dbar ≤ d₁ := Nat.le_of_dvd hd₁_pos (orderOf_dvd_of_pow_eq_one hybar_pow)
  exact not_lt_of_ge hdbar_le hd₁_lt

/-- Existence of a $p'$-power coset representative in `G`: if `N ◁ G` has exponent dividing a prime
`p`, `xbar : G ⧸ N` has order `r` with `¬ p ∣ r`, then there is a lift `g₀` of `xbar` with
`orderOf g₀ ∣ r`. -/
private lemma exists_lift_orderOf_dvd_of_not_prime_dvd {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (N : Subgroup G) [N.Normal] (hN_exp : ∀ z ∈ N, z ^ p = 1)
    (xbar : G ⧸ N) (hnot_p : ¬ p ∣ orderOf xbar) :
    ∃ g₀ : { g : G // QuotientGroup.mk' N g = xbar }, orderOf g₀.1 ∣ orderOf xbar := by
  set r := orderOf xbar
  have hr_pos : 0 < r := orderOf_pos xbar
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N xbar
  set nx := orderOf x
  have hnx_pos : 0 < nx := orderOf_pos x
  set q := p ^ nx.factorization p
  set m₀ := nx / q
  have hqm₀ : q * m₀ = nx := Nat.ordProj_mul_ordCompl_eq_self nx p
  have hnot_p_m₀ : ¬ p ∣ m₀ := Nat.not_dvd_ordCompl hp hnx_pos.ne'
  have hcop_qr : Nat.Coprime q r := (hp.coprime_iff_not_dvd.mpr hnot_p).pow_left _
  have htot_pos : 1 ≤ r.totient := Nat.totient_pos.mpr hr_pos
  set u := q ^ (r.totient - 1)
  have hqu : q * u = q ^ r.totient := by
    rw [← pow_succ', Nat.sub_add_cancel htot_pos]
  have hmod : (q * u) % r = 1 % r := by
    rw [hqu]
    exact Nat.ModEq.pow_totient hcop_qr
  let g₀_val : G := x ^ (q * u)
  have hg₀_mk : QuotientGroup.mk' N g₀_val = xbar := by
    rw [map_pow, hx, ← pow_mod_orderOf xbar (q * u), hmod, pow_mod_orderOf xbar 1, pow_one]
  refine ⟨⟨g₀_val, hg₀_mk⟩, ?_⟩
  have hdvd_m₀ : orderOf g₀_val ∣ m₀ := by
    apply orderOf_dvd_of_pow_eq_one
    calc
      g₀_val ^ m₀ = x ^ (q * u * m₀) := (pow_mul x (q * u) m₀).symm
      _ = (x ^ (q * m₀)) ^ u := by
        rw [← pow_mul]
        congr 1
        ring
      _ = 1 := by rw [hqm₀, pow_orderOf_eq_one, one_pow]
  have hg₀_r_mem : g₀_val ^ r ∈ N := pow_orderOf_mem_of_mk'_eq N hg₀_mk
  have hdvd_rp : orderOf g₀_val ∣ r * p := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul]
    exact hN_exp (g₀_val ^ r) hg₀_r_mem
  have hcop_m₀_p : Nat.Coprime m₀ p := (hp.coprime_iff_not_dvd.mpr hnot_p_m₀).symm
  have hcop_ord_p : Nat.Coprime (orderOf g₀_val) p := hcop_m₀_p.coprime_dvd_left hdvd_m₀
  exact hcop_ord_p.dvd_of_dvd_mul_right hdvd_rp

/-- Fiber bijection lemma for Ladisch's inductive step: constructs `FG xbar ≃ FC ybar` preserving
order divisibility over a single coset pair `(xbar, ybar)`. -/
private lemma exists_fiber_equiv_orderOf_dvd {G C : Type*} [Group G] [Finite G]
    [Group C] [Finite C] [IsCyclic C]
    {p m k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (N : Subgroup G) [N.Normal] (hN_exp : ∀ z ∈ N, z ^ p = 1) (hN_card : Nat.card N = p ^ k)
    {γ : C} (hγ_card : orderOf γ = Nat.card C) (hγ_ord : orderOf γ = m * p ^ k)
    (M : Subgroup C) [M.Normal] (hM : M = Subgroup.zpowers (γ ^ m))
    (hM_card : Nat.card M = p ^ k) (hm_card : Nat.card (C ⧸ M) = m)
    (xbar : G ⧸ N) (ybar : C ⧸ M) (hr_dvd : orderOf xbar ∣ orderOf ybar) :
    ∃ ef : { g : G // QuotientGroup.mk' N g = xbar } ≃
        { c : C // QuotientGroup.mk' M c = ybar },
      ∀ g : { g : G // QuotientGroup.mk' N g = xbar }, orderOf g.1 ∣ orderOf (ef g).1 := by
  classical
  set r := orderOf xbar
  set dbar := orderOf ybar
  -- Step 1: Equate fiber cardinalities and obtain a baseline bijection `e₀`.
  have hcard_FG : Nat.card { g : G // QuotientGroup.mk' N g = xbar } = p ^ k := by
    rw [← Nat.card_congr (subgroupEquivQuotientFiber N xbar), hN_card]
  have hcard_FC : Nat.card { c : C // QuotientGroup.mk' M c = ybar } = p ^ k := by
    rw [← Nat.card_congr (subgroupEquivQuotientFiber M ybar), hM_card]
  let _ : Fintype { g : G // QuotientGroup.mk' N g = xbar } := Fintype.ofFinite _
  let _ : Fintype { c : C // QuotientGroup.mk' M c = ybar } := Fintype.ofFinite _
  have hft_card : Fintype.card { g : G // QuotientGroup.mk' N g = xbar } =
      Fintype.card { c : C // QuotientGroup.mk' M c = ybar } := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hcard_FG, hcard_FC]
  let e₀ : { g : G // QuotientGroup.mk' N g = xbar } ≃
      { c : C // QuotientGroup.mk' M c = ybar } :=
    Fintype.equivOfCardEq hft_card
  -- Step 2: Bound orders in the source fiber above by `dbar * p` and in the target fiber below.
  have hG_upper : ∀ g : { g : G // QuotientGroup.mk' N g = xbar }, orderOf g.1 ∣ dbar * p := by
    intro g
    have hmem : g.1 ^ r ∈ N := pow_orderOf_mem_of_mk'_eq N g.2
    have hpow : g.1 ^ (r * p) = 1 := by rw [pow_mul]; exact hN_exp (g.1 ^ r) hmem
    exact (orderOf_dvd_of_pow_eq_one hpow).trans (Nat.mul_dvd_mul_right hr_dvd p)
  have hC_dbar : ∀ c : { c : C // QuotientGroup.mk' M c = ybar }, dbar ∣ orderOf c.1 := by
    intro c
    simpa [dbar, c.2] using orderOf_map_dvd (QuotientGroup.mk' M) c.1
  have hC_lower : ∀ c : { c : C // QuotientGroup.mk' M c = ybar },
      c.1 ^ dbar ≠ 1 → dbar * p ∣ orderOf c.1 := by
    intro c hc_ne
    have hc_mem : c.1 ^ dbar ∈ M := pow_orderOf_mem_of_mk'_eq M c.2
    let z : M := ⟨c.1 ^ dbar, hc_mem⟩
    have hz_ne : z ≠ 1 := fun h ↦ hc_ne (congrArg Subtype.val h)
    have hz_ord_gt : 1 < orderOf z :=
      Nat.lt_of_le_of_ne (orderOf_pos z) (Ne.symm (orderOf_eq_one_iff.not.mpr hz_ne))
    have hz_dvd_pk : orderOf z ∣ p ^ k := hM_card ▸ orderOf_dvd_natCard z
    obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hz_dvd_pk
    have hj_ne_zero : j ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hj_eq
      exact hz_ord_gt.ne' hj_eq
    have hp_dvd_z : p ∣ orderOf (c.1 ^ dbar) := by
      have hsub : orderOf (c.1 ^ dbar) = orderOf z := Subgroup.orderOf_coe z
      rw [hsub, hj_eq]
      exact dvd_pow_self p hj_ne_zero
    obtain ⟨q_ord, hq_ord⟩ := hC_dbar c
    have hpow_q : (c.1 ^ dbar) ^ q_ord = 1 := by
      rw [← pow_mul, ← hq_ord, pow_orderOf_eq_one]
    have hp_dvd_q : p ∣ q_ord := hp_dvd_z.trans (orderOf_dvd_of_pow_eq_one hpow_q)
    rw [hq_ord]
    exact Nat.mul_dvd_mul_left dbar hp_dvd_q
  -- Step 3: Split on whether the target fiber contains a lift `c₀` with `c₀ ^ dbar = 1`.
  by_cases hex : ∃ c₀ : { c : C // QuotientGroup.mk' M c = ybar }, c₀.1 ^ dbar = 1
  · rcases hex with ⟨c₀, hc₀⟩
    have hnot_p_dbar : ¬ p ∣ dbar :=
      not_prime_dvd_orderOf_quotient_of_lift_pow_eq_one hp hk hγ_card hγ_ord hM hm_card c₀.2 hc₀
    have hnot_p_r : ¬ p ∣ r := fun hpr ↦ hnot_p_dbar (hpr.trans hr_dvd)
    have hc₀_unique : ∀ c : { c : C // QuotientGroup.mk' M c = ybar },
        c.1 ^ dbar = 1 → c = c₀ := by
      intro c hc
      have hz_mem : c₀.1⁻¹ * c.1 ∈ M :=
        (QuotientGroup.eq_one_iff (N := M) (c₀.1⁻¹ * c.1)).mp
          (by simpa [QuotientGroup.mk'_apply] using
            (by rw [map_mul, map_inv, c₀.2, c.2, inv_mul_cancel] :
              QuotientGroup.mk' M (c₀.1⁻¹ * c.1) = 1))
      let z : M := ⟨c₀.1⁻¹ * c.1, hz_mem⟩
      have hcommC : Commute c₀.1⁻¹ c.1 := (IsCyclic.isMulCommutative.is_comm.comm _ _)
      have hz_pow : (c₀.1⁻¹ * c.1) ^ dbar = 1 := by
        rw [hcommC.mul_pow, inv_pow, hc₀, hc, inv_one, one_mul]
      have hz_dvd1 : orderOf (c₀.1⁻¹ * c.1) ∣ dbar := orderOf_dvd_of_pow_eq_one hz_pow
      have hz_dvd2 : orderOf (c₀.1⁻¹ * c.1) ∣ p ^ k := by
        rw [Subgroup.orderOf_coe z]
        exact hM_card ▸ orderOf_dvd_natCard z
      have hcop : Nat.Coprime dbar (p ^ k) :=
        ((hp.coprime_iff_not_dvd.mpr hnot_p_dbar).pow_left k).symm
      have hz_one : orderOf (c₀.1⁻¹ * c.1) = 1 :=
        Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hz_dvd1 hz_dvd2)
      exact Subtype.ext (inv_mul_eq_one.mp (orderOf_eq_one_iff.mp hz_one)).symm
    obtain ⟨g₀, hg₀_ord⟩ := exists_lift_orderOf_dvd_of_not_prime_dvd hp N hN_exp xbar hnot_p_r
    let ef := e₀.trans (Equiv.swap (e₀ g₀) c₀)
    have hef_g₀ : ef g₀ = c₀ := Equiv.swap_apply_left (e₀ g₀) c₀
    refine ⟨ef, fun g ↦ ?_⟩
    by_cases hg : g = g₀
    · rw [hg, hef_g₀]
      exact hg₀_ord.trans (hr_dvd.trans (hC_dbar c₀))
    · have hef_ne : ef g ≠ c₀ := by
        rw [← hef_g₀]
        exact ef.injective.ne hg
      have hne_one : (ef g).1 ^ dbar ≠ 1 := fun h1 ↦ hef_ne (hc₀_unique (ef g) h1)
      exact (hG_upper g).trans (hC_lower (ef g) hne_one)
  · push Not at hex
    exact ⟨e₀, fun g ↦ (hG_upper g).trans (hC_lower (e₀ g) (hex (e₀ g)))⟩

/-- Strong-induction core for Ladisch's theorem when both `G` and `C` carry `[Finite]`. -/
private theorem exists_equiv_cyclic_orderOf_dvd_aux :
    ∀ n : ℕ, ∀ {G C : Type*} [Group G] [Finite G] [_root_.Group.IsSolvable G]
      [Group C] [Finite C] [IsCyclic C],
      Nat.card G = n → Nat.card G = Nat.card C →
      ∃ f : G ≃ C, ∀ a : G, orderOf a ∣ orderOf (f a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G C _ _ _ _ _ _ hn hcard
    by_cases hle : n ≤ 1
    · -- Step 1: Trivial base case `|G| ≤ 1`.
      have hG_le : Nat.card G ≤ 1 := hn ▸ hle
      have _ : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hG_le
      classical
      let _ : Fintype G := Fintype.ofFinite G
      let _ : Fintype C := Fintype.ofFinite C
      have hft : Fintype.card G = Fintype.card C := by
        rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hcard]
      refine ⟨Fintype.equivOfCardEq hft, fun a ↦ ?_⟩
      rw [Subsingleton.elim a 1, orderOf_one]
      exact one_dvd _
    · -- Step 2: Extract elementary abelian normal `p`-subgroup `N ◁ G` and matching `M ◁ C`.
      have hgt : 1 < Nat.card G := hn ▸ Nat.lt_of_not_ge hle
      have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hgt
      obtain ⟨p, N, hp, hNnorm, hN_exp, k, hk, hN_card⟩ :=
        exists_prime_normal_subgroup_pow_eq_one G
      set m := Nat.card (G ⧸ N)
      have hm_pos : 0 < m := Nat.card_pos
      have hpk_gt : 1 < p ^ k := Nat.one_lt_pow (Nat.ne_of_gt hk) hp.one_lt
      have hpk_pos : 0 < p ^ k := lt_trans Nat.zero_lt_one hpk_gt
      have hcardG_eq : Nat.card G = m * p ^ k := by
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, hN_card]
      have hm_lt : m < n := by
        rw [← hn, hcardG_eq]
        exact lt_mul_of_one_lt_right hm_pos hpk_gt
      have hcardC_eq : Nat.card C = m * p ^ k := hcard.symm.trans hcardG_eq
      obtain ⟨γ, hγ_card⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
      have hγ_ord : orderOf γ = m * p ^ k := hγ_card.trans hcardC_eq
      let M : Subgroup C := Subgroup.zpowers (γ ^ m)
      have _ : M.Normal := inferInstance
      have hM_card : Nat.card M = p ^ k := by
        rw [Nat.card_zpowers, orderOf_pow' γ hm_pos.ne', hγ_ord,
          Nat.gcd_eq_right ⟨p ^ k, rfl⟩, Nat.mul_div_right (p ^ k) hm_pos]
      have hm_card : Nat.card (C ⧸ M) = m := by
        have hlag : Nat.card (C ⧸ M) * p ^ k = m * p ^ k := by
          calc
            Nat.card (C ⧸ M) * p ^ k = Nat.card (C ⧸ M) * Nat.card M := by rw [hM_card]
            _ = Nat.card C := (Subgroup.card_eq_card_quotient_mul_card_subgroup M).symm
            _ = m * p ^ k := hcardC_eq
        exact Nat.mul_right_cancel hpk_pos hlag
      have _ : IsCyclic (C ⧸ M) :=
        isCyclic_of_surjective (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)
      -- Step 3: Apply the induction hypothesis on `G ⧸ N → C ⧸ M` and lift fiberwise.
      obtain ⟨f_bar, hf_bar⟩ :=
        ih m hm_lt (G := G ⧸ N) (C := C ⧸ M) rfl hm_card.symm
      have hfib : ∀ xbar : G ⧸ N,
          ∃ ef : { g : G // QuotientGroup.mk' N g = xbar } ≃
              { c : C // QuotientGroup.mk' M c = f_bar xbar },
            ∀ g : { g : G // QuotientGroup.mk' N g = xbar }, orderOf g.1 ∣ orderOf (ef g).1 :=
        fun xbar ↦ exists_fiber_equiv_orderOf_dvd hp hk N hN_exp hN_card hγ_card hγ_ord
          M rfl hM_card hm_card xbar (f_bar xbar) (hf_bar xbar)
      choose ef hef using hfib
      let f : G ≃ C :=
        (Equiv.sigmaFiberEquiv (QuotientGroup.mk' N)).symm.trans
          ((Equiv.sigmaCongr f_bar ef).trans (Equiv.sigmaFiberEquiv (QuotientGroup.mk' M)))
      refine ⟨f, fun a ↦ ?_⟩
      exact hef (QuotientGroup.mk' N a) ⟨a, rfl⟩

/-- **Ladisch's theorem for finite solvable groups**: for every finite solvable group `G` and every
cyclic group `C` of the same cardinality (`Nat.card G = Nat.card C`), there exists a bijection
`f : G ≃ C` such that `orderOf a ∣ orderOf (f a)` for every `a : G`. -/
theorem IsSolvable.exists_equiv_cyclic_orderOf_dvd {G C : Type*} [Group G] [Finite G]
    [_root_.Group.IsSolvable G] [Group C] [IsCyclic C] (hcard : Nat.card G = Nat.card C) :
    ∃ f : G ≃ C, ∀ a : G, orderOf a ∣ orderOf (f a) := by
  have _ : Finite C := Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  exact exists_equiv_cyclic_orderOf_dvd_aux (Nat.card G) rfl hcard

/-- Every finite solvable group satisfies `PaperLib.Group.HasOrderDividingBijection` (Ladisch's
theorem). -/
theorem IsSolvable.hasOrderDividingBijection (G : Type*) [Group G] [Finite G]
    [_root_.Group.IsSolvable G] :
    HasOrderDividingBijection G := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have _ : NeZero (Nat.card G) := ⟨hpos.ne'⟩
  have hcard : Nat.card G = Nat.card (Multiplicative (ZMod (Nat.card G))) := by
    simp
  exact exists_equiv_cyclic_orderOf_dvd hcard

/-- Explicit `ZMod n` formulation of Ladisch's theorem for a finite solvable group `G` of
cardinality `n`. -/
theorem IsSolvable.exists_equiv_zmod_orderOf_dvd (G : Type*) [Group G] [Finite G]
    [_root_.Group.IsSolvable G] {n : ℕ} (hn : Nat.card G = n) :
    ∃ f : G ≃ Multiplicative (ZMod n), ∀ a : G, orderOf a ∣ orderOf (f a) := by
  subst hn
  exact IsSolvable.hasOrderDividingBijection G

end Solvable

/-! ### 3. Isaacs' Kourovka Problem 18.1 conjecture and non-abelian solvable witnesses -/

section ConjectureAndWitnesses

/-- **Isaacs' order-dividing bijection conjecture** (Problem 18.1 of *The Kourovka Notebook*, posed
by I. M. Isaacs): every finite group `G` admits a bijection onto the cyclic group of order `|G|`
under which the order of every element divides the order of its image. Quantified over `Type 0`,
which is equivalent to quantification over arbitrary universes via
`PaperLib.Group.IsaacsOrderBijectionConjecture.hasOrderDividingBijection`. -/
def IsaacsOrderBijectionConjecture : Prop :=
  ∀ (G : Type) [Group G] [Finite G], HasOrderDividingBijection G

/-- Definitional equality unfolding `PaperLib.Group.IsaacsOrderBijectionConjecture`. -/
theorem isaacsOrderBijectionConjecture_def :
    IsaacsOrderBijectionConjecture =
      (∀ (G : Type) [Group G] [Finite G], HasOrderDividingBijection G) := by
  rfl

/-- Characterization of `PaperLib.Group.IsaacsOrderBijectionConjecture`. -/
theorem isaacsOrderBijectionConjecture_iff :
    IsaacsOrderBijectionConjecture ↔
      ∀ (G : Type) [Group G] [Finite G], HasOrderDividingBijection G := by
  rfl

private theorem hasOrderDividingBijection_of_transfer {α : Type} {G : Type*} [Group G]
    (h : IsaacsOrderBijectionConjecture) [Finite α] (grp : Group α)
    (e : @MulEquiv α G grp.toMul _) :
    HasOrderDividingBijection G :=
  (@HasOrderDividingBijection.congr α G grp _ e).mp (@h α grp inferInstance)

/-- Universe-polymorphic elimination for `PaperLib.Group.IsaacsOrderBijectionConjecture`: if the
conjecture holds for finite groups in `Type 0`, then `PaperLib.Group.HasOrderDividingBijection G`
holds for every finite group `G : Type*` in any universe. -/
theorem IsaacsOrderBijectionConjecture.hasOrderDividingBijection
    (h : IsaacsOrderBijectionConjecture) (G : Type*) [Group G] [Finite G] :
    HasOrderDividingBijection G := by
  let e : Fin (Nat.card G) ≃ G := (Finite.equivFin G).symm
  exact hasOrderDividingBijection_of_transfer h e.group e.mulEquiv

/-- Under `PaperLib.Group.IsaacsOrderBijectionConjecture`, every finite group `G` in any universe
admits an order-dividing bijection onto any cyclic group `C` of the same cardinality. -/
theorem IsaacsOrderBijectionConjecture.exists_equiv_cyclic
    (h : IsaacsOrderBijectionConjecture) {G C : Type*} [Group G] [Finite G] [Group C] [IsCyclic C]
    (hcard : Nat.card G = Nat.card C) :
    ∃ f : G ≃ C, ∀ a : G, orderOf a ∣ orderOf (f a) :=
  (h.hasOrderDividingBijection G).exists_equiv_cyclic hcard

/-- The symmetric group `Equiv.Perm (Fin 3)` (non-abelian of order `6`) is solvable. -/
private lemma isSolvable_perm_fin_three : _root_.Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have hcard3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : IsMulCommutative (alternatingGroup (Fin 3)) :=
    (isCyclic_of_prime_card hcard3).isMulCommutative
  refine _root_.Group.isSolvable_of_ker_le_range
    (alternatingGroup (Fin 3)).subtype Equiv.Perm.sign ?_
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ
  exact ⟨⟨σ, Equiv.Perm.mem_alternatingGroup.mpr hσ⟩, rfl⟩

/-- Non-abelian solvable witness: the symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$ of
order $6$ admits an order-dividing bijection onto the cyclic group of order $6$. -/
theorem hasOrderDividingBijection_perm_fin_three :
    HasOrderDividingBijection (Equiv.Perm (Fin 3)) := by
  have _ : _root_.Group.IsSolvable (Equiv.Perm (Fin 3)) := isSolvable_perm_fin_three
  exact IsSolvable.hasOrderDividingBijection (Equiv.Perm (Fin 3))

/-- The alternating group `alternatingGroup (Fin 4)` (non-abelian of order `12`) is solvable. -/
private lemma isSolvable_alternatingGroup_fin_four :
    _root_.Group.IsSolvable (alternatingGroup (Fin 4)) := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  let V := alternatingGroup.kleinFour (Fin 4)
  have _ : V.Normal := alternatingGroup.normal_kleinFour h4
  have hVK : IsKleinFour V := alternatingGroup.kleinFour_isKleinFour h4
  have _ : IsMulCommutative V := hVK.isMulCommutative
  have hcardQ : Nat.card (alternatingGroup (Fin 4) ⧸ V) = 3 := by
    have hmul : Nat.card (alternatingGroup (Fin 4) ⧸ V) * Nat.card V =
        Nat.card (alternatingGroup (Fin 4)) :=
      (Subgroup.card_eq_card_quotient_mul_card_subgroup V).symm
    rw [alternatingGroup.card_of_card_eq_four h4,
      alternatingGroup.kleinFour_card_of_card_eq_four h4] at hmul
    omega
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : IsMulCommutative (alternatingGroup (Fin 4) ⧸ V) :=
    (isCyclic_of_prime_card hcardQ).isMulCommutative
  exact _root_.Group.isSolvable_of_subgroup_quotient V

/-- Non-abelian solvable witness: the alternating group $A_4$ on `Fin 4` of order $12$ admits an
order-dividing bijection onto the cyclic group of order $12$. -/
theorem hasOrderDividingBijection_alternatingGroup_fin_four :
    HasOrderDividingBijection (alternatingGroup (Fin 4)) := by
  have _ : _root_.Group.IsSolvable (alternatingGroup (Fin 4)) :=
    isSolvable_alternatingGroup_fin_four
  exact IsSolvable.hasOrderDividingBijection (alternatingGroup (Fin 4))

end ConjectureAndWitnesses

end Group

end PaperLib
