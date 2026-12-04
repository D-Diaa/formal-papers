/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.GroupTheory.GroupAction.Burnside
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.RepresentationTheory.CharacterTable.Galois
import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Burnside's theorem on transitive permutation groups of prime degree

This file formalizes Burnside's 1911 theorem: a transitive permutation group `G` of prime
degree `p` is either `2`-transitive or embeds in the affine group `AGL₁(p) = C_p ⋊ C_{p - 1}`
(equivalently, its Sylow `p`-subgroup is normal).

## Main results

* `MulAction.affine_structure_of_prime_degree_of_not_two_pretransitive`: a faithful transitive
  group `G` acting on a set of prime cardinality `p` that is not `2`-transitive has order
  dividing `p * (p - 1)`, and every non-identity element either acts as a `p`-cycle or has
  order `d ≥ 2` dividing `p - 1` with a unique fixed point and all other orbits of size `d`.

## References

* W. Burnside, *Theory of Groups of Finite Order* (2nd ed., 1911), §251.
* I. M. Isaacs, *Character Theory of Finite Groups* (1976), Theorem 11.7.
-/

namespace MulAction

open scoped BigOperators
open TauCeti

section Helpers

private theorem pow_injective_of_lt_orderOf {G : Type*} [Group G] {g : G} {a b : ℕ}
    (ha : a < orderOf g) (hb : b < orderOf g) (h : g ^ a = g ^ b) : a = b := by
  have hmod : a ≡ b [MOD orderOf g] := pow_eq_pow_iff_modEq.mp h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

private theorem zpow_eq_pow_emod {G : Type*} [Group G] {g : G} {k : ℕ} (hk : 0 < k)
    (hgk : g ^ k = 1) (m : ℤ) : g ^ m = g ^ (m % (k : ℤ)).toNat := by
  have hnn : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (by exact_mod_cast hk.ne')
  have hgkz : g ^ (k : ℤ) = 1 := by rw [zpow_natCast, hgk]
  conv_lhs =>
    rw [← Int.mul_ediv_add_emod m (k : ℤ), zpow_add, zpow_mul, hgkz, one_zpow, one_mul,
      ← Int.toNat_of_nonneg hnn, zpow_natCast]

private theorem pow_eq_pow_mod {M : Type*} [Monoid M] {x : M} {k : ℕ} (hxk : x ^ k = 1)
    (a : ℕ) : x ^ a = x ^ (a % k) := by
  conv_lhs => rw [← Nat.div_add_mod a k, pow_add, pow_mul, hxk, one_pow, one_mul]

private theorem card_fixedBy_inv {G α : Type*} [Group G] [MulAction G α] (g : G) :
    Nat.card (fixedBy α g⁻¹) = Nat.card (fixedBy α g) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    rw [mem_fixedBy, mem_fixedBy, inv_smul_eq_iff, eq_comm])

private theorem natCard_empty (α : Type*) : Nat.card (∅ : Set α) = 0 := by
  let _ : Fintype (∅ : Set α) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero

end Helpers

section SylowAndCentralizer

private theorem prime_dvd_card_group {G α : Type*} [Group G] [Fintype α]
    [MulAction G α] [IsPretransitive G α] {p : ℕ} (hp : p.Prime) (hcard : Fintype.card α = p) :
    p ∣ Nat.card G := by
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (hcard.symm ▸ hp.pos)
  have horb : Nat.card (orbit G x₀) = p := by
    rw [orbit_eq_univ, Nat.card_congr (Equiv.Set.univ α), Nat.card_eq_fintype_card, hcard]
  have hdvd := Subgroup.index_dvd_card (stabilizer G x₀)
  have heq : Nat.card (orbit G x₀) = (stabilizer G x₀).index := by
    rw [Nat.card_congr (orbitEquivQuotientStabilizer G x₀), Subgroup.index_eq_card]
  rwa [← heq, horb] at hdvd

private theorem not_prime_sq_dvd_card_group {G α : Type*} [Group G] [Fintype α]
    [MulAction G α] [FaithfulSMul G α] {p : ℕ} (hp : p.Prime) (hcard : Fintype.card α = p) :
    ¬ p ^ 2 ∣ Nat.card G := by
  classical
  have hinj : Function.Injective (toPermHom G α) := fun g₁ g₂ h =>
    eq_of_smul_eq_smul (α := α) fun x => congrArg (fun f : Equiv.Perm α => f x) h
  have hdvd : Nat.card G ∣ p.factorial := by
    have h1 : Nat.card G = Nat.card (toPermHom G α).range :=
      Nat.card_congr (Equiv.ofInjective _ hinj)
    have h2 : Nat.card (toPermHom G α).range ∣ Nat.card (Equiv.Perm α) :=
      Subgroup.card_subgroup_dvd_card _
    rw [Nat.card_eq_fintype_card (α := Equiv.Perm α), Fintype.card_perm, hcard] at h2
    exact h1 ▸ h2
  intro hsq
  have hfac : p ^ 2 ∣ p.factorial := hsq.trans hdvd
  rw [sq, ← Nat.mul_factorial_pred hp.ne_zero] at hfac
  have hnot : ∀ k < p, ¬ p ∣ k.factorial := by
    intro k
    induction k with
    | zero => intro _ h; exact hp.not_dvd_one h
    | succ k ih =>
      intro hk h
      rw [Nat.factorial_succ] at h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos k) h1) (by omega)
      · exact ih (by omega) h2
  exact hnot (p - 1) (Nat.sub_lt hp.pos Nat.one_pos)
    ((mul_dvd_mul_iff_left hp.ne_zero).mp hfac)

variable {G α : Type*} [Group G] [Finite G] [Fintype α] [MulAction G α]
  [FaithfulSMul G α] [IsPretransitive G α] {p : ℕ}

private theorem card_sylow_eq_prime (hp : p.Prime) (hcard : Fintype.card α = p)
    (P : Sylow p G) : Nat.card P = p := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Sylow.card_eq_multiplicity P]
  have hpos : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hge : 1 ≤ (Nat.card G).factorization p :=
    (hp.pow_dvd_iff_le_factorization hpos).mp (by
      rw [pow_one]; exact prime_dvd_card_group (G := G) (α := α) hp hcard)
  have hlt : (Nat.card G).factorization p < 2 := by
    by_contra h
    push Not at h
    exact not_prime_sq_dvd_card_group (G := G) (α := α) hp hcard
      ((hp.pow_dvd_iff_le_factorization hpos).mpr h)
  have h1 : (Nat.card G).factorization p = 1 := by omega
  rw [h1, pow_one]

private theorem orderOf_eq_prime_of_mem_sylow (hp : p.Prime) (hcard : Fintype.card α = p)
    (P : Sylow p G) {g : G} (hgP : g ∈ P) (hg1 : g ≠ 1) : orderOf g = p := by
  have hdvd : orderOf (⟨g, hgP⟩ : P) ∣ Nat.card P := orderOf_dvd_natCard _
  rw [← Subgroup.orderOf_coe, card_sylow_eq_prime (α := α) hp hcard P] at hdvd
  exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h => hg1 (orderOf_eq_one_iff.mp h))

private theorem zpowers_eq_sylow (hp : p.Prime) (hcard : Fintype.card α = p)
    (P : Sylow p G) {g : G} (hgP : g ∈ P) (hg1 : g ≠ 1) :
    Subgroup.zpowers g = P.toSubgroup := by
  have hle : Subgroup.zpowers g ≤ P.toSubgroup := Subgroup.zpowers_le.mpr hgP
  have hcard_eq : Nat.card (Subgroup.zpowers g) = Nat.card P.toSubgroup := by
    rw [Nat.card_zpowers, orderOf_eq_prime_of_mem_sylow hp hcard P hgP hg1]
    exact (card_sylow_eq_prime (α := α) hp hcard P).symm
  exact Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge

private theorem exists_gen_sylow (hp : p.Prime) (hcard : Fintype.card α = p)
    (P : Sylow p G) :
    ∃ σ : G, σ ∈ P ∧ orderOf σ = p ∧ P.toSubgroup = Subgroup.zpowers σ := by
  have hP : Nat.card P = p := card_sylow_eq_prime (α := α) hp hcard P
  have hne : ∃ g : P, g ≠ 1 := by
    by_contra h
    push Not at h
    have : Nat.card P ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr ⟨fun a b =>
      (h a).trans (h b).symm⟩
    have := hp.two_le
    omega
  obtain ⟨g, hg⟩ := hne
  have hg1 : (g : G) ≠ 1 := fun h => hg (Subtype.ext h)
  exact ⟨g, g.2, orderOf_eq_prime_of_mem_sylow hp hcard P g.2 hg1,
    (zpowers_eq_sylow hp hcard P g.2 hg1).symm⟩

private theorem sylow_isPretransitive (hp : p.Prime) (hcard : Fintype.card α = p)
    (P : Sylow p G) : IsPretransitive P α := by
  obtain ⟨σ, hσP, hordσ, -⟩ := exists_gen_sylow (α := α) hp hcard P
  have hσ1 : σ ≠ 1 := fun h => by rw [h, orderOf_one] at hordσ; exact hp.ne_one hordσ.symm
  have hne : ∃ x : α, (⟨σ, hσP⟩ : P) • x ≠ x := by
    by_contra hfix
    push Not at hfix
    exact hσ1 (eq_of_smul_eq_smul (α := α) fun x => by
      have hx : σ • x = x := hfix x
      rw [hx, one_smul])
  obtain ⟨x₀, hx₀⟩ := hne
  have horb_dvd : Nat.card (orbit P x₀) ∣ p := by
    have h1 : Nat.card (orbit P x₀) ∣ Nat.card P := by
      rw [Nat.card_congr (orbitEquivQuotientStabilizer P x₀), ← Subgroup.index_eq_card]
      exact Subgroup.index_dvd_card (stabilizer P x₀)
    rwa [card_sylow_eq_prime (α := α) hp hcard P] at h1
  have horb_gt : 1 < Nat.card (orbit P x₀) := by
    let _ : Fintype (orbit P x₀) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    refine Fintype.one_lt_card_iff.mpr ⟨⟨x₀, mem_orbit_self x₀⟩,
      ⟨(⟨σ, hσP⟩ : P) • x₀, mem_orbit x₀ _⟩,
      fun h => hx₀ (congrArg Subtype.val h).symm⟩
  have horb_eq : Nat.card (orbit P x₀) = p :=
    (hp.eq_one_or_self_of_dvd _ horb_dvd).resolve_left (by omega)
  have huniv : orbit P x₀ = Set.univ := by
    classical
    have hfin : (orbit P x₀).toFinset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, hcard, Set.toFinset_card, ← Nat.card_eq_fintype_card]
      exact horb_eq.ge
    ext y
    simpa [Set.mem_toFinset] using congrArg (y ∈ ·) hfin
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ : x ∈ orbit P x₀ := huniv ▸ Set.mem_univ x
  obtain ⟨b, rfl⟩ : y ∈ orbit P x₀ := huniv ▸ Set.mem_univ y
  exact ⟨b * a⁻¹, by simp [mul_smul]⟩

private theorem sylow_smul_eq_self_iff (hp : p.Prime) (hcard : Fintype.card α = p)
    (P : Sylow p G) {g : P} (x : α) : g • x = x ↔ g = 1 := by
  constructor
  · intro hg
    have _ : IsPretransitive P α := sylow_isPretransitive (α := α) hp hcard P
    have horb : Nat.card (orbit P x) = p := by
      rw [orbit_eq_univ, Nat.card_congr (Equiv.Set.univ α), Nat.card_eq_fintype_card, hcard]
    have hind : (stabilizer P x).index = p := by
      rw [Subgroup.index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer P x), horb]
    have hmul := Subgroup.card_mul_index (stabilizer P x)
    rw [hind, card_sylow_eq_prime (α := α) hp hcard P] at hmul
    have hstab : Nat.card (stabilizer P x) = 1 :=
      Nat.eq_of_mul_eq_mul_right hp.pos (by simpa using hmul)
    have hsub : Subsingleton (stabilizer P x) :=
      Finite.card_le_one_iff_subsingleton.mp hstab.le
    exact congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : stabilizer P x) 1)
  · rintro rfl
    exact one_smul P x

private theorem fixedBy_eq_empty_of_mem_sylow (hp : p.Prime) (hcard : Fintype.card α = p)
    (P : Sylow p G) {g : G} (hg : g ∈ P) (hg1 : g ≠ 1) : fixedBy α g = ∅ := by
  ext x
  simp only [mem_fixedBy, Set.mem_empty_iff_false, iff_false]
  intro hx
  exact hg1 (congrArg Subtype.val ((sylow_smul_eq_self_iff hp hcard P (g := ⟨g, hg⟩) x).mp hx))

private theorem mem_sylow_of_commute (hp : p.Prime) (hcard : Fintype.card α = p)
    (P : Sylow p G) {σ g : G} (hσP : σ ∈ P) (hσ1 : σ ≠ 1) (hcomm : g * σ = σ * g) :
    g ∈ P := by
  have hPeq : P.toSubgroup = Subgroup.zpowers σ := (zpowers_eq_sylow hp hcard P hσP hσ1).symm
  have _ : IsPretransitive P α := sylow_isPretransitive (α := α) hp hcard P
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (hcard.symm ▸ hp.pos)
  obtain ⟨h, hh⟩ := exists_smul_eq P x₀ (g • x₀)
  have hcomm_u : (h.1⁻¹ * g) * σ = σ * (h.1⁻¹ * g) := by
    obtain ⟨k, hk⟩ : h.1 ∈ Subgroup.zpowers σ := hPeq ▸ h.2
    dsimp only at hk
    have hcomm_h : h.1⁻¹ * σ = σ * h.1⁻¹ := by
      rw [← hk, ← zpow_neg, ← zpow_add_one, ← zpow_one_add, add_comm]
    calc
      (h.1⁻¹ * g) * σ = h.1⁻¹ * (g * σ) := mul_assoc _ _ _
      _ = h.1⁻¹ * (σ * g) := by rw [hcomm]
      _ = (h.1⁻¹ * σ) * g := (mul_assoc _ _ _).symm
      _ = (σ * h.1⁻¹) * g := by rw [hcomm_h]
      _ = σ * (h.1⁻¹ * g) := mul_assoc _ _ _
  have hu_fix_x₀ : (h.1⁻¹ * g) • x₀ = x₀ := by
    rw [mul_smul, ← show h.1 • x₀ = g • x₀ from hh, inv_smul_smul]
  have hu_fix_all : ∀ x : α, (h.1⁻¹ * g) • x = x := by
    intro x
    obtain ⟨k, hk⟩ := exists_smul_eq P x₀ x
    obtain ⟨m, hm⟩ : k.1 ∈ Subgroup.zpowers σ := hPeq ▸ k.2
    dsimp only at hm
    have hcomm_pow : (h.1⁻¹ * g) * σ ^ m = σ ^ m * (h.1⁻¹ * g) :=
      Commute.zpow_right hcomm_u m
    calc
      (h.1⁻¹ * g) • x = (h.1⁻¹ * g) • (k.1 • x₀) := by
        rw [← show k.1 • x₀ = x from hk]
      _ = ((h.1⁻¹ * g) * σ ^ m) • x₀ := by rw [← hm, ← mul_smul]
      _ = (σ ^ m * (h.1⁻¹ * g)) • x₀ := by rw [hcomm_pow]
      _ = σ ^ m • ((h.1⁻¹ * g) • x₀) := mul_smul _ _ _
      _ = σ ^ m • x₀ := by rw [hu_fix_x₀]
      _ = x := by rw [hm]; exact hk
  have hu1 : h.1⁻¹ * g = 1 := eq_of_smul_eq_smul (α := α) fun x => by
    simpa using hu_fix_all x
  exact (inv_mul_eq_one.mp hu1).symm ▸ h.2

private theorem orderOf_eq_prime_of_dvd (hp : p.Prime) (hcard : Fintype.card α = p)
    {g : G} (hdvd : p ∣ orderOf g) : orderOf g = p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := hdvd
  have hord_pos : 0 < orderOf g := orderOf_pos g
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    omega
  set σ := g ^ m
  have hordσ : orderOf σ = p := by
    rw [orderOf_pow, hm, Nat.gcd_eq_right (dvd_mul_left m p), Nat.mul_div_cancel _ hm_pos]
  have hpgrp : IsPGroup p (Subgroup.zpowers σ) :=
    IsPGroup.iff_card.mpr ⟨1, by rw [Nat.card_zpowers, hordσ, pow_one]⟩
  obtain ⟨Q, hQ⟩ := hpgrp.exists_le_sylow
  have hσ1 : σ ≠ 1 := fun h => by rw [h, orderOf_one] at hordσ; exact hp.ne_one hordσ.symm
  have hgQ : g ∈ Q := mem_sylow_of_commute hp hcard Q (hQ (Subgroup.mem_zpowers σ)) hσ1
    ((Commute.refl g).pow_right m)
  have hg1 : g ≠ 1 := fun h => by
    rw [h, orderOf_one] at hm
    exact hp.ne_one (Nat.eq_one_of_mul_eq_one_right hm.symm)
  exact orderOf_eq_prime_of_mem_sylow hp hcard Q hgQ hg1

private theorem existsUnique_sylow_of_dvd_orderOf (hp : p.Prime) (hcard : Fintype.card α = p)
    {g : G} (hdvd : p ∣ orderOf g) : ∃! Q : Sylow p G, g ∈ Q := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hord : orderOf g = p := orderOf_eq_prime_of_dvd (α := α) hp hcard hdvd
  have hg1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hord; exact hp.ne_one hord.symm
  have hpgrp : IsPGroup p (Subgroup.zpowers g) :=
    IsPGroup.iff_card.mpr ⟨1, by rw [Nat.card_zpowers, hord, pow_one]⟩
  obtain ⟨Q, hQ⟩ := hpgrp.exists_le_sylow
  have hgQ : g ∈ Q := hQ (Subgroup.mem_zpowers g)
  refine ⟨Q, hgQ, fun Q' hgQ' => Sylow.ext ?_⟩
  rw [← zpowers_eq_sylow hp hcard Q' hgQ' hg1, zpowers_eq_sylow hp hcard Q hgQ hg1]

private theorem fixedBy_eq_empty_of_dvd_orderOf (hp : p.Prime) (hcard : Fintype.card α = p)
    {g : G} (hdvd : p ∣ orderOf g) : fixedBy α g = ∅ := by
  have hord : orderOf g = p := orderOf_eq_prime_of_dvd (α := α) hp hcard hdvd
  have hg1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hord; exact hp.ne_one hord.symm
  obtain ⟨Q, hQ, -⟩ := existsUnique_sylow_of_dvd_orderOf (α := α) hp hcard hdvd
  exact fixedBy_eq_empty_of_mem_sylow hp hcard Q hQ hg1

end SylowAndCentralizer

section ClassFunctionSplit

private theorem sum_classFunction_split {G α k : Type*} [Group G] [Fintype G] [Fintype α]
    [MulAction G α] [FaithfulSMul G α] [IsPretransitive G α] [Field k] {p : ℕ}
    (hp : p.Prime) (hcard : Fintype.card α = p) (P : Sylow p G) [Fintype P]
    (R : Finset G) (hR : ∀ g : G, g ∈ R ↔ ¬ p ∣ orderOf g) (f : ClassFunction k G) :
    ∑ g : G, f.1 g =
      (∑ g ∈ R, f.1 g) + (Nat.card (Sylow p G) : k) * ((∑ x : P, f.1 x.1) - f.1 1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (Sylow p G) := Fintype.ofFinite _
  let S : Finset G := Finset.univ.filter (fun g : G => p ∣ orderOf g)
  have hR_eq : R = Finset.univ.filter (fun g : G => ¬ p ∣ orderOf g) := by
    ext g; simp [hR]
  have hsplit : ∑ g : G, f.1 g = (∑ g ∈ R, f.1 g) + ∑ g ∈ S, f.1 g := by
    rw [hR_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G => ¬ p ∣ orderOf g)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext g; simp [S]
  rw [hsplit]
  congr 1
  have hQ_sum : ∀ Q : Sylow p G,
      ∑ x ∈ Finset.univ.filter (fun g : G => g ∈ Q ∧ g ≠ 1), f.1 x =
        (∑ x : P, f.1 x.1) - f.1 1 := by
    intro Q
    let _ : Fintype Q := Fintype.ofFinite _
    obtain ⟨c, hc⟩ := exists_smul_eq G P Q
    have hconj : ∀ x : G, x ∈ Q ↔ c⁻¹ * x * c ∈ P := by
      intro x
      rw [← hc]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
      · intro hx; exact ⟨c⁻¹ * x * c, hx, by simp [mul_assoc]⟩
    have heqQ : ∑ x : Q, f.1 x.1 = ∑ x : P, f.1 x.1 := by
      let e : Q ≃ P :=
        { toFun := fun x => ⟨c⁻¹ * x.1 * c, (hconj x.1).mp x.2⟩
          invFun := fun y => ⟨c * y.1 * c⁻¹, (hconj _).mpr (by simp [mul_assoc])⟩
          left_inv := fun x => Subtype.ext (by simp [mul_assoc])
          right_inv := fun y => Subtype.ext (by simp [mul_assoc]) }
      refine Fintype.sum_equiv e _ _ fun x => ?_
      have hcf := (ClassFunction.mem_iff.mp f.2) x.1 c⁻¹
      rw [inv_inv] at hcf
      exact hcf.symm
    rw [← heqQ]
    have h1 : ∑ x : Q, f.1 x.1 = ∑ g ∈ Finset.univ.filter (fun g : G => g ∈ Q), f.1 g := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun g : G => g ∈ Q)) (fun g => f.1 g)]
      exact Fintype.sum_equiv
        { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun _ => rfl
    rw [h1]
    have h1mem : (1 : G) ∈ Finset.univ.filter (fun g : G => g ∈ Q) := by simp
    have hsub : ∑ g ∈ Finset.univ.filter (fun g : G => g ∈ Q), f.1 g =
        (∑ x ∈ Finset.univ.filter (fun g : G => g ∈ Q ∧ g ≠ 1), f.1 x) + f.1 1 := by
      rw [← Finset.sum_erase_add _ _ h1mem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext g; simp [Finset.mem_erase, and_comm]
    exact eq_sub_of_add_eq hsub.symm
  have hS_biUnion : S = Finset.univ.biUnion (fun Q : Sylow p G =>
      Finset.univ.filter (fun g : G => g ∈ Q ∧ g ≠ 1)) := by
    ext g
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hdvd
      obtain ⟨Q, hQ, -⟩ := existsUnique_sylow_of_dvd_orderOf (α := α) hp hcard hdvd
      have hord := orderOf_eq_prime_of_dvd (α := α) hp hcard hdvd
      have hg1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hord; exact hp.ne_one hord.symm
      exact ⟨Q, hQ, hg1⟩
    · rintro ⟨Q, hQ, hg1⟩
      rw [orderOf_eq_prime_of_mem_sylow hp hcard Q hQ hg1]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow p G))
      (fun Q : Sylow p G => Finset.univ.filter (fun g : G => g ∈ Q ∧ g ≠ 1)) := by
    intro Q₁ _ Q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    have hg₁' := (Finset.mem_filter.mp hg₁).2
    have hg₂' := (Finset.mem_filter.mp hg₂).2
    have hord := orderOf_eq_prime_of_mem_sylow hp hcard Q₁ hg₁'.1 hg₁'.2
    obtain ⟨Q₀, -, huniq⟩ := existsUnique_sylow_of_dvd_orderOf (α := α) hp hcard
      (show p ∣ orderOf g from by rw [hord])
    exact hne ((huniq Q₁ hg₁'.1).trans (huniq Q₂ hg₂'.1).symm)
  rw [hS_biUnion, Finset.sum_biUnion hdisj]
  calc
    ∑ Q : Sylow p G, ∑ x ∈ Finset.univ.filter (fun g : G => g ∈ Q ∧ g ≠ 1), f.1 x
        = ∑ _Q : Sylow p G, ((∑ x : P, f.1 x.1) - f.1 1) :=
      Finset.sum_congr rfl fun Q _ => hQ_sum Q
    _ = (Nat.card (Sylow p G) : k) * ((∑ x : P, f.1 x.1) - f.1 1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

end ClassFunctionSplit

section NormalSylowAffine

private theorem affine_structure_of_normal_sylow {G α : Type*} [Group G] [Finite G] [Fintype α]
    [MulAction G α] [FaithfulSMul G α] [IsPretransitive G α] {p : ℕ}
    (hp : p.Prime) (hcard : Fintype.card α = p) (P : Sylow p G) (hnorm : P.toSubgroup.Normal) :
    Nat.card G ∣ p * (p - 1) ∧
      ∀ g : G, g ≠ 1 →
        (orderOf g = p ∧ ∀ x : α, Nat.card (orbit (Subgroup.zpowers g) x) = p) ∨
        (2 ≤ orderOf g ∧ orderOf g ∣ p - 1 ∧
          ∃! x₀ : α, g • x₀ = x₀ ∧
          ∀ x : α, x ≠ x₀ →
            Nat.card (orbit (Subgroup.zpowers g) x) = orderOf g) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨σ, hσP, hordσ, hPeq⟩ := exists_gen_sylow (α := α) hp hcard P
  have hσ1 : σ ≠ 1 := fun h => by rw [h, orderOf_one] at hordσ; exact hp.ne_one hordσ.symm
  have hσp : σ ^ p = 1 := hordσ ▸ pow_orderOf_eq_one σ
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (hcard.symm ▸ hp.pos)
  have heFun_inj : Function.Injective (fun z : ZMod p => σ ^ z.val • x₀) := by
    intro z₁ z₂ h
    dsimp only at h
    have hpow_mem : (σ ^ z₁.val)⁻¹ * σ ^ z₂.val ∈ P :=
      P.toSubgroup.mul_mem (P.toSubgroup.inv_mem (P.toSubgroup.pow_mem hσP _))
        (P.toSubgroup.pow_mem hσP _)
    have hfix : (⟨(σ ^ z₁.val)⁻¹ * σ ^ z₂.val, hpow_mem⟩ : P) • x₀ = x₀ := by
      change ((σ ^ z₁.val)⁻¹ * σ ^ z₂.val) • x₀ = x₀
      rw [mul_smul, ← h, inv_smul_smul]
    have heq : σ ^ z₁.val = σ ^ z₂.val :=
      inv_mul_eq_one.mp (congrArg Subtype.val ((sylow_smul_eq_self_iff hp hcard P x₀).mp hfix))
    exact ZMod.val_injective p
      (pow_injective_of_lt_orderOf (hordσ.symm ▸ z₁.val_lt) (hordσ.symm ▸ z₂.val_lt) heq)
  let e : ZMod p ≃ α := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨heFun_inj, by rw [ZMod.card, hcard]⟩)
  have he_nat : ∀ k : ℕ, σ ^ k • x₀ = e (k : ZMod p) := fun k => by
    change σ ^ k • x₀ = σ ^ (k : ZMod p).val • x₀
    rw [ZMod.val_natCast, ← hordσ, pow_mod_orderOf]
  have he_smul_pow : ∀ (k : ℕ) (z : ZMod p),
      σ ^ k • e z = e (z + (k : ZMod p)) := fun k z => by
    change σ ^ k • (σ ^ z.val • x₀) = e (z + (k : ZMod p))
    rw [← mul_smul, ← pow_add, he_nat, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
  have hex_conj : ∀ g : G, ∃ a : (ZMod p)ˣ, g * σ * g⁻¹ = σ ^ (a : ZMod p).val := by
    intro g
    obtain ⟨m, hm⟩ : g * σ * g⁻¹ ∈ Subgroup.zpowers σ :=
      hPeq ▸ hnorm.conj_mem σ hσP g
    dsimp only at hm
    have hpow_eq : g * σ * g⁻¹ = σ ^ (m : ZMod p).val := by
      rw [← hm, zpow_eq_pow_emod hp.pos hσp m]
      congr 1
      have h2 : ((m : ZMod p).val : ℤ) = m % (p : ℤ) := ZMod.val_intCast m
      omega
    have hne0 : (m : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, ZMod.val_zero, pow_zero] at hpow_eq
      exact hσ1 (mul_left_cancel ((mul_inv_eq_one.mp hpow_eq).trans (mul_one g).symm))
    exact ⟨Units.mk0 (m : ZMod p) hne0, hpow_eq⟩
  choose aFun haFun using hex_conj
  have ha_inj_pow : ∀ u v : ZMod p, σ ^ u.val = σ ^ v.val → u = v := fun u v h =>
    ZMod.val_injective p
      (pow_injective_of_lt_orderOf (hordσ.symm ▸ u.val_lt) (hordσ.symm ▸ v.val_lt) h)
  let ψ : G →* (ZMod p)ˣ :=
    { toFun := aFun
      map_one' := Units.ext (ha_inj_pow _ _ (by
        have h1 := haFun 1
        simp only [one_mul, inv_one, mul_one] at h1
        rw [← h1, Units.val_one, ZMod.val_one, pow_one]))
      map_mul' := fun g₁ g₂ => Units.ext (ha_inj_pow _ _ (by
        have hcomp : (g₁ * g₂) * σ * (g₁ * g₂)⁻¹ =
            σ ^ ((aFun g₁ : ZMod p).val * (aFun g₂ : ZMod p).val) := by
          calc
            (g₁ * g₂) * σ * (g₁ * g₂)⁻¹
                = g₁ * (g₂ * σ * g₂⁻¹) * g₁⁻¹ := by group
            _ = g₁ * σ ^ (aFun g₂ : ZMod p).val * g₁⁻¹ := by rw [haFun g₂]
            _ = (g₁ * σ * g₁⁻¹) ^ (aFun g₂ : ZMod p).val := conj_pow.symm
            _ = (σ ^ (aFun g₁ : ZMod p).val) ^ (aFun g₂ : ZMod p).val := by rw [haFun g₁]
            _ = σ ^ ((aFun g₁ : ZMod p).val * (aFun g₂ : ZMod p).val) := (pow_mul _ _ _).symm
        rw [← haFun (g₁ * g₂), hcomp, Units.val_mul, ← pow_mod_orderOf, hordσ,
          ZMod.val_mul])) }
  have hker : ψ.ker = P.toSubgroup := by
    ext g
    simp only [MonoidHom.mem_ker]
    constructor
    · intro hg
      have h1 : g * σ * g⁻¹ = σ ^ (ψ g : ZMod p).val := haFun g
      rw [hg, Units.val_one, ZMod.val_one, pow_one] at h1
      exact mem_sylow_of_commute hp hcard P hσP hσ1 (mul_inv_eq_iff_eq_mul.mp h1)
    · intro hg
      obtain ⟨k, hk⟩ : g ∈ Subgroup.zpowers σ := hPeq ▸ hg
      dsimp only at hk
      have hcomm : g * σ = σ * g := hk ▸ Commute.zpow_left (Commute.refl σ) k
      have h1 : g * σ * g⁻¹ = σ ^ (ψ g : ZMod p).val := haFun g
      rw [hcomm, mul_inv_cancel_right] at h1
      exact Units.ext (ha_inj_pow _ _ (by rw [← h1, Units.val_one, ZMod.val_one, pow_one]))
  have hdvd : Nat.card G ∣ p * (p - 1) := by
    have hcard_mul := Subgroup.card_mul_index ψ.ker
    have hidx : ψ.ker.index = Nat.card ψ.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    rw [hidx, hker, card_sylow_eq_prime (α := α) hp hcard P] at hcard_mul
    have hrange_dvd : Nat.card ψ.range ∣ p - 1 := by
      have h := Subgroup.card_subgroup_dvd_card ψ.range
      rwa [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units_eq_totient,
        Nat.totient_prime hp] at h
    rw [← hcard_mul]
    exact mul_dvd_mul_left p hrange_dvd
  have haction : ∀ (g : G) (z : ZMod p),
      g • e z = e ((ψ g : ZMod p) * z + e.symm (g • x₀)) := by
    intro g z
    have h1 : g • e z = (g * σ ^ z.val * g⁻¹) • (g • x₀) := by
      change g • (σ ^ z.val • x₀) = _; simp [mul_smul]
    have h2 : g * σ ^ z.val * g⁻¹ = σ ^ ((ψ g : ZMod p).val * z.val) := by
      rw [← conj_pow, show g * σ * g⁻¹ = σ ^ (ψ g : ZMod p).val from haFun g, ← pow_mul]
    conv_lhs =>
      rw [h1, h2, ← e.apply_symm_apply (g • x₀), he_smul_pow, Nat.cast_mul,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_comm]
  refine ⟨hdvd, fun g hg1 => ?_⟩
  by_cases hψ : ψ g = 1
  · left
    have hgP : g ∈ P := by
      change g ∈ P.toSubgroup; rw [← hker]; exact MonoidHom.mem_ker.mpr hψ
    have hord : orderOf g = p := orderOf_eq_prime_of_mem_sylow hp hcard P hgP hg1
    refine ⟨hord, fun x => ?_⟩
    have hzeq : Subgroup.zpowers g = P.toSubgroup := zpowers_eq_sylow hp hcard P hgP hg1
    have horb : orbit (Subgroup.zpowers g) x = Set.univ := by
      have _ := sylow_isPretransitive (α := α) hp hcard P
      ext y
      simp only [Set.mem_univ, iff_true]
      obtain ⟨h, hh⟩ := exists_smul_eq P x y
      exact ⟨⟨h.1, hzeq.symm ▸ h.2⟩, hh⟩
    rw [horb, Nat.card_congr (Equiv.Set.univ α), Nat.card_eq_fintype_card, hcard]
  · right
    set a : ZMod p := (ψ g : ZMod p)
    set b : ZMod p := e.symm (g • x₀)
    have ha1 : a ≠ 1 := fun h => hψ (Units.ext h)
    have ha_sub : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
    set z₀ : ZMod p := -b * (a - 1)⁻¹
    have hz₀_fix : a * z₀ + b = z₀ := by
      have h : (a - 1) * z₀ = -b := by
        dsimp [z₀]; rw [mul_comm (-b), ← mul_assoc, mul_inv_cancel₀ ha_sub, one_mul]
      linear_combination h
    have hshift : ∀ z : ZMod p, e.symm (g • e z) - z₀ = a * (z - z₀) := fun z => by
      rw [haction g z, e.symm_apply_apply]; linear_combination hz₀_fix
    have hshift_pow : ∀ (k : ℕ) (z : ZMod p),
        e.symm ((g ^ k) • e z) - z₀ = a ^ k * (z - z₀) := by
      intro k
      induction k with
      | zero => intro z; simp
      | succ k ih =>
        intro z
        rw [pow_succ', mul_smul]
        have hstep := hshift (e.symm ((g ^ k) • e z))
        rw [e.apply_symm_apply] at hstep
        rw [hstep, ih z, pow_succ', mul_assoc]
    have hord_eq : orderOf g = orderOf (ψ g) := orderOf_eq_orderOf_iff.mpr fun k => by
      constructor
      · intro hk
        have h1 := hshift_pow k (z₀ + 1)
        rw [hk, one_smul, e.symm_apply_apply] at h1
        exact Units.ext (by simpa [a] using (show (1 : ZMod p) = a ^ k by simpa using h1).symm)
      · intro hk
        have hak : a ^ k = 1 := by simpa [a] using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hk
        apply eq_of_smul_eq_smul (α := α)
        intro x
        rw [one_smul]
        obtain ⟨z, rfl⟩ := e.surjective x
        have h1 := hshift_pow k z
        rw [hak, one_mul] at h1
        exact e.symm_apply_eq.mp (sub_left_inj.mp h1)
    have hord_ge : 2 ≤ orderOf g := by
      have hpos : 0 < orderOf g := orderOf_pos g
      have hne1 : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
      omega
    have hord_dvd : orderOf g ∣ p - 1 := by
      rw [hord_eq]
      have hd := orderOf_dvd_natCard (ψ g)
      rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hd
    refine ⟨hord_ge, hord_dvd, e z₀, ⟨by rw [haction, hz₀_fix], fun x hx => ?_⟩, ?_⟩
    · obtain ⟨z, rfl⟩ := e.surjective x
      have hz : z ≠ z₀ := fun h => hx (congrArg e h)
      have hstab : stabilizer (Subgroup.zpowers g) (e z) = ⊥ := by
        ext ⟨h, hh⟩
        simp only [mem_stabilizer_iff, Subgroup.mem_bot, Subtype.ext_iff, Subgroup.coe_one]
        constructor
        · intro hfix
          obtain ⟨m, rfl⟩ := hh
          dsimp only at hfix ⊢
          have hpow : g ^ m = g ^ (m % (orderOf g : ℤ)).toNat :=
            zpow_eq_pow_emod (orderOf_pos g) (pow_orderOf_eq_one g) m
          set k := (m % (orderOf g : ℤ)).toNat
          have hs := hshift_pow k z
          rw [show (g ^ k) • e z = e z from hpow ▸ hfix, e.symm_apply_apply] at hs
          have hmul0 : (a ^ k - 1) * (z - z₀) = 0 := by linear_combination -hs
          have hak : a ^ k = 1 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hz))
          have hgk : g ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp
            (hord_eq ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [a] using hak)))
          exact hpow.trans hgk
        · intro h1; change h • e z = e z; rw [h1, one_smul]
      rw [Nat.card_congr (orbitEquivQuotientStabilizer (Subgroup.zpowers g) (e z)),
        ← Subgroup.index_eq_card, hstab, Subgroup.index_bot, Nat.card_zpowers]
    · rintro y ⟨hy_fix, -⟩
      obtain ⟨z, rfl⟩ := e.surjective y
      have hs := hshift z
      rw [hy_fix, e.symm_apply_apply] at hs
      have h0 : (a - 1) * (z - z₀) = 0 := by linear_combination -hs
      rw [sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ha_sub)]

end NormalSylowAffine

section BurnsideCharacterProof

private noncomputable def twistRep {k G : Type*} [Field k] [Group G] {n : ℕ}
    (ρ : Representation k G (Fin n → k)) (τ : k →+* k) :
    Representation k G (Fin n → k) :=
  (Matrix.toLinAlgEquiv' (R := k) (n := Fin n)).toMonoidHom.comp
    (τ.mapMatrix.toMonoidHom.comp
      ((Matrix.toLinAlgEquiv' (R := k) (n := Fin n)).symm.toMonoidHom.comp ρ))

private theorem twistRep_character {k G : Type*} [Field k] [Group G] {n : ℕ}
    (ρ : Representation k G (Fin n → k)) (τ : k →+* k) (g : G) :
    (twistRep ρ τ).character g = τ (ρ.character g) := by
  change LinearMap.trace k (Fin n → k)
      (Matrix.toLin' (τ.mapMatrix (LinearMap.toMatrix' (ρ g)))) =
    τ (LinearMap.trace k (Fin n → k) (ρ g))
  conv_rhs => rw [← Matrix.toLin'_toMatrix' (ρ g)]
  rw [Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq]
  simp only [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum]

private theorem geom_sum_root_eq {k : Type*} [Field k] {p : ℕ} (hp : p.Prime)
    {ω : k} (hω : IsPrimitiveRoot ω p) (t s : Fin p) :
    ∑ m : Fin p, (ω ^ t.val) ^ m.val * ((ω ^ s.val)⁻¹) ^ m.val =
      if t = s then (p : k) else 0 := by
  set x : k := ω ^ t.val * (ω ^ s.val)⁻¹
  have hsum : ∑ m : Fin p, (ω ^ t.val) ^ m.val * ((ω ^ s.val)⁻¹) ^ m.val =
      ∑ m : Fin p, x ^ m.val :=
    Finset.sum_congr rfl fun m _ => (mul_pow _ _ _).symm
  rw [hsum]
  by_cases hts : t = s
  · subst hts
    rw [ite_eq_left rfl]
    have hx1 : x = 1 := mul_inv_cancel₀ (pow_ne_zero _ (hω.ne_zero hp.ne_zero))
    simp [hx1]
  · rw [ite_eq_right hts]
    have hωs : ω ^ s.val ≠ 0 := pow_ne_zero _ (hω.ne_zero hp.ne_zero)
    have hxne : x ≠ 1 := fun h1 => hts (Fin.ext (hω.injOn_pow
      (Finset.mem_range.mpr t.isLt) (Finset.mem_range.mpr s.isLt)
      (by simpa [x, inv_mul_cancel_right₀ hωs] using congrArg (· * ω ^ s.val) h1)))
    have hxp : x ^ p = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, Nat.mul_comm t.val p, pow_mul, hω.pow_eq_one, one_pow,
        ← pow_mul, Nat.mul_comm s.val p, pow_mul, hω.pow_eq_one, one_pow, inv_one, mul_one]
    have hgeom : (x - 1) * ∑ m : Fin p, x ^ m.val = x ^ p - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun m => x ^ m) p, mul_comm, geom_sum_mul]
    rw [hxp, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hxne)

private theorem sum_pow_eq_card_eigenspace {k G V : Type*} [Field k] [IsAlgClosed k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {p : ℕ} (hp_ne : (p : k) ≠ 0) {ω : k} (hω : IsPrimitiveRoot ω p)
    (ρ : Representation k G V) {σ : G} (hσp : σ ^ p = 1) (m : ℕ) :
    ρ.character (σ ^ m) =
      ∑ t : Fin p,
        (Module.finrank k (Module.End.eigenspace (ρ σ) (ω ^ t.val)) : k) * (ω ^ t.val) ^ m := by
  classical
  let _ : NeZero p := ⟨fun h0 => hp_ne (by simp [h0])⟩
  have hf : (ρ σ) ^ p = 1 := by rw [← map_pow, hσp, map_one]
  change LinearMap.trace k V (ρ (σ ^ m)) = _
  rw [map_pow, Module.End.trace_pow_eq_sum_eigenvalue_pow hp_ne hf m]
  have hinj : Function.Injective (fun t : Fin p => ω ^ t.val) := fun t₁ t₂ h =>
    Fin.ext (hω.injOn_pow (Finset.mem_range.mpr t₁.isLt) (Finset.mem_range.mpr t₂.isLt) h)
  have hsub : (Module.End.finite_hasEigenvalue (ρ σ)).toFinset ⊆
      Finset.univ.image (fun t : Fin p => ω ^ t.val) := by
    intro μ hμ
    rw [Set.Finite.mem_toFinset] at hμ
    obtain ⟨t, ht, rfl⟩ :=
      hω.eq_pow_of_pow_eq_one (Module.End.pow_eq_one_of_hasEigenvalue hf hμ)
    exact Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  · intro μ _ hμ_not
    rw [Set.Finite.mem_toFinset] at hμ_not
    have hbot : Module.End.eigenspace (ρ σ) μ = ⊥ := not_ne_iff.mp hμ_not
    rw [hbot, finrank_bot, Nat.cast_zero, zero_mul]

private theorem exists_nat_of_char_mul_add_one {k : Type*} [Field k] [Algebra ℚ k]
    {x : k} {f κ : ℕ} (hκ : 2 ≤ κ) (hEq : (f : k) = 1 + (κ : k) * x)
    (hint : IsIntegral ℤ x) : ∃ w : ℕ, x = (w : k) ∧ f = 1 + κ * w := by
  let _ : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  set qg : ℚ := ((f : ℚ) - 1) / (κ : ℚ)
  have hκk : (κ : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hκq : (κ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval_q : x = algebraMap ℚ k qg := by
    apply mul_left_cancel₀ hκk
    have h1 : (κ : k) * algebraMap ℚ k qg = (f : k) - 1 := by
      rw [← map_natCast (algebraMap ℚ k) κ, ← map_mul,
        show (κ : ℚ) * qg = (f : ℚ) - 1 from mul_div_cancel₀ _ hκq,
        map_sub, map_natCast, map_one]
    rw [h1]
    linear_combination -hEq
  rw [hval_q] at hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (hint.tower_bot (algebraMap ℚ k).injective)
  have hz_eq : qg = (z : ℚ) := by simpa using hz.symm
  have hfix_z : (f : ℤ) = 1 + (κ : ℤ) * z := by
    have hmul : (κ : ℚ) * (z : ℚ) = (f : ℚ) - 1 := hz_eq ▸ mul_div_cancel₀ _ hκq
    have h1 : ((f : ℤ) : ℚ) = ((1 + (κ : ℤ) * z : ℤ) : ℚ) := by
      push_cast
      linear_combination -hmul
    exact Int.cast_injective h1
  have hz_nn : 0 ≤ z := by
    by_contra hlt
    push Not at hlt
    have h1 : (κ : ℤ) * z ≤ (κ : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : (0 : ℤ) ≤ (f : ℤ) := Nat.cast_nonneg _
    omega
  refine ⟨z.toNat, ?_, ?_⟩
  · rw [hval_q, hz_eq, map_intCast]
    conv_lhs => rw [← Int.toNat_of_nonneg hz_nn]
    rw [Int.cast_natCast]
  · exact Nat.cast_injective (R := ℤ) (by
      push_cast; rw [Int.toNat_of_nonneg hz_nn]; exact hfix_z)

private theorem sylow_normal_of_not_two_pretransitive
    {G α : Type*} [Group G] [Finite G] [Fintype α] [MulAction G α]
    [FaithfulSMul G α] [IsPretransitive G α]
    {p : ℕ} (hp : p.Prime) (hcard : Fintype.card α = p)
    (hnot2 : ¬ IsMultiplyPretransitive G α 2) (P : Sylow p G) :
    P.toSubgroup.Normal := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let k := AlgebraicClosure ℚ
  let _ : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  set n : ℕ := Nat.card G
  have hn_pos : 0 < n := Nat.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  let _ : NeZero n := ⟨hn_ne⟩
  let _ : Invertible (n : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr hn_ne)
  have hpk : (p : k) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  -- Factor `|G| = p * r` with `p.Coprime r`.
  have hp_dvd_n : p ∣ n := prime_dvd_card_group (G := G) (α := α) hp hcard
  set r : ℕ := n / p
  have hnr : n = p * r := (Nat.mul_div_cancel' hp_dvd_n).symm
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => hn_ne (by rw [hnr, hr0, mul_zero])
  have hcop_pr : p.Coprime r := (Nat.Prime.coprime_iff_not_dvd hp).mpr fun ⟨t, ht⟩ =>
    not_prime_sq_dvd_card_group (G := G) (α := α) hp hcard
      ⟨t, by change n = p ^ 2 * t; rw [hnr, ht]; ring⟩
  -- Generator `σ` of `P` and primitive roots `ζ` (order `n`) and `ω = ζ ^ r` (order `p`).
  obtain ⟨σ, hσP, hordσ, hPeq⟩ := exists_gen_sylow (α := α) hp hcard P
  have hσp : σ ^ p = 1 := hordσ ▸ pow_orderOf_eq_one σ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  set ω : k := ζ ^ r
  have hω : IsPrimitiveRoot ω p := by
    have h1 := hζ.pow_of_dvd hr_pos.ne' (hnr ▸ dvd_mul_left r p)
    rwa [show n / r = p by rw [hnr, Nat.mul_div_cancel _ hr_pos]] at h1
  -- Set up permutation character `π` and irreducible characters `χ_i`.
  set N : ℕ := Nat.card (ConjClasses G)
  have hN_card : Nat.card (Fin N) = Nat.card (ConjClasses G) := Nat.card_fin N
  let πRep : Representation k G (MonoidAlgebra k α) := Representation.ofMulAction k G α
  let _ : FiniteDimensional k (MonoidAlgebra k α) :=
    Module.Finite.of_basis (MonoidAlgebra.basis α k)
  let π : ClassFunction k G := ClassFunction.ofCharacter πRep
  have hπ_val : ∀ g : G, π.1 g = (Nat.card (fixedBy α g) : k) := fun g => by
    rw [ClassFunction.ofCharacter_apply, TauCeti.char_ofMulAction]; rfl
  let ρ : (i : Fin N) → Representation k G (Fin (TauCeti.characterDegree k i) → k) :=
    fun i => TauCeti.irreducibleRepresentation k i
  let χ : Fin N → ClassFunction k G := fun i => ClassFunction.ofCharacter (ρ i)
  let deg : Fin N → ℕ := fun i => TauCeti.characterDegree k i
  have hdeg_pos : ∀ i, 0 < deg i := fun i => TauCeti.characterDegree_pos k i
  have hχ_one : ∀ i, (χ i).1 1 = (deg i : k) := fun i => by
    rw [ClassFunction.ofCharacter_apply, TauCeti.character_irreducibleRepresentation,
      TauCeti.irreducibleCharacter_one]
  have hχ_orth : ∀ i j, ClassFunction.characterPairing (χ i) (χ j) = if i = j then 1 else 0 :=
    fun i j => TauCeti.characterPairing_ofCharacter_irreducibleRepresentation_orthonormal i j
  -- Trivial character index `i₀`.
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_irreducibleCharacter_eq_one k G
  have hχ_i₀ : ∀ g : G, (χ i₀).1 g = 1 := fun g => by
    rw [ClassFunction.ofCharacter_apply, TauCeti.character_irreducibleRepresentation, hi₀]
  -- Multiplicities `m i` of `χ i` in `π`.
  let m : Fin N → ℕ := fun i =>
    Module.finrank k (Representation.IntertwiningMap πRep (ρ i))
  have hm_pair : ∀ i, ClassFunction.characterPairing (χ i) π = (m i : k) := fun i =>
    ClassFunction.characterPairing_ofCharacter_eq_finrank (ρ i) πRep
  have hπ_expand : ∀ g : G, π.1 g = ∑ i : Fin N, (m i : k) * (χ i).1 g := fun g => by
    rw [ClassFunction.apply_eq_sum_characterPairing_mul_character
      (ρ := ρ) (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation k) hN_card π g]
    exact Finset.sum_congr rfl fun i _ => by rw [hm_pair i, ClassFunction.ofCharacter_apply]
  -- `m i₀ = 1` by transitivity + Burnside.
  have hm_i₀ : m i₀ = 1 := by
    have h1 := hm_pair i₀
    rw [ClassFunction.characterPairing_apply] at h1
    have hsum : ∑ g : G, (χ i₀).1 g * π.1 g⁻¹ = (n : k) := by
      have hconv : ∑ g : G, (χ i₀).1 g * π.1 g⁻¹ =
          ((∑ g : G, Nat.card (fixedBy α g) : ℕ) : k) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hχ_i₀ g, one_mul, hπ_val g⁻¹, card_fixedBy_inv]
      rw [hconv]
      have hburn := sum_card_fixedBy_eq_card_orbits_mul_card_group G α
      have horb1 : Fintype.card (orbitRel.Quotient G α) = 1 := by
        have hsub : Subsingleton (orbitRel.Quotient G α) := ⟨fun a b => by
          obtain ⟨x, rfl⟩ := Quotient.exists_rep a
          obtain ⟨y, rfl⟩ := Quotient.exists_rep b
          obtain ⟨g, rfl⟩ := exists_smul_eq G y x
          exact Quotient.sound ⟨g, rfl⟩⟩
        have hne : Nonempty (orbitRel.Quotient G α) :=
          ⟨Quotient.mk'' (Fintype.card_pos_iff.mp (hcard.symm ▸ hp.pos)).some⟩
        exact Fintype.card_eq_one_iff_nonempty_unique.mpr
          ⟨⟨⟨hne.some⟩, fun x => Subsingleton.elim x hne.some⟩⟩
      rw [horb1, one_mul] at hburn
      have hburn' : ∑ g : G, Nat.card (fixedBy α g) = n := by
        simpa only [n, Nat.card_eq_fintype_card] using hburn
      rw [hburn']
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_ne)] at h1
    exact Nat.cast_injective (R := k) (by simpa using h1.symm)
  -- `3 ≤ ∑ i, m i ^ 2` because `G` is not 2-transitive.
  have hsum_m_sq_ge : 3 ≤ ∑ i : Fin N, m i ^ 2 := by
    have hpair_lhs : ClassFunction.characterPairing π π =
        ((∑ i : Fin N, m i ^ 2 : ℕ) : k) := by
      have hπ_eq : π = ∑ i : Fin N, (m i : k) • χ i := by
        ext g
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        exact hπ_expand g
      conv_lhs => rw [hπ_eq]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [hχ_orth i i, ite_eq_left rfl, mul_one, sq, Nat.cast_mul]
      · intro j _ hji; rw [hχ_orth j i, ite_eq_right hji, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hpair_rhs : ClassFunction.characterPairing π π =
        (Nat.card (orbitRel.Quotient G (α × α)) : k) := by
      rw [ClassFunction.characterPairing_apply]
      have hsum : ∑ g : G, π.1 g * π.1 g⁻¹ =
          ((∑ g : G, Nat.card (fixedBy α g) * Nat.card (fixedBy α g) : ℕ) : k) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hπ_val g, hπ_val g⁻¹, card_fixedBy_inv, Nat.cast_mul]
      rw [hsum, TauCeti.sum_card_fixedBy_mul_card_fixedBy_eq_card_orbits_mul_card_group,
        Nat.cast_mul, mul_comm (Nat.card (orbitRel.Quotient G (α × α)) : k),
        inv_mul_cancel_left₀ (show (Nat.card G : k) ≠ 0 from Nat.cast_ne_zero.mpr hn_ne)]
    rw [show ∑ i : Fin N, m i ^ 2 = Nat.card (orbitRel.Quotient G (α × α)) from
      Nat.cast_injective (hpair_lhs.symm.trans hpair_rhs)]
    rw [is_two_pretransitive_iff] at hnot2
    push Not at hnot2
    obtain ⟨a, b, c, d, hab, hcd, hno⟩ := hnot2
    let q₀ : orbitRel.Quotient G (α × α) := Quotient.mk'' (a, a)
    let q₁ : orbitRel.Quotient G (α × α) := Quotient.mk'' (a, b)
    let q₂ : orbitRel.Quotient G (α × α) := Quotient.mk'' (c, d)
    have h01 : q₀ ≠ q₁ := fun h => by
      obtain ⟨g, hg⟩ := Quotient.exact h
      exact hab (smul_left_cancel g ((congrArg Prod.fst hg).trans (congrArg Prod.snd hg).symm))
    have h02 : q₀ ≠ q₂ := fun h => by
      obtain ⟨g, hg⟩ := Quotient.exact h
      exact hcd (smul_left_cancel g ((congrArg Prod.fst hg).trans (congrArg Prod.snd hg).symm))
    have h12 : q₁ ≠ q₂ := fun h => by
      obtain ⟨g, hg⟩ := Quotient.exact h
      have h1 : g • c = a := congrArg Prod.fst hg
      have h2 : g • d = b := congrArg Prod.snd hg
      exact hno g⁻¹ (by rw [← h1, inv_smul_smul]) (by rw [← h2, inv_smul_smul])
    let _ : Fintype (orbitRel.Quotient G (α × α)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hcard3 : ({q₀, q₁, q₂} : Finset (orbitRel.Quotient G (α × α))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    exact hcard3 ▸ Finset.card_le_card (Finset.subset_univ _)
  -- Eigenvalue multiplicities `c i t` of `ρ i σ` for eigenvalue `ω ^ t.val`.
  let c : Fin N → Fin p → ℕ := fun i t =>
    Module.finrank k (Module.End.eigenspace (ρ i σ) (ω ^ t.val))
  have hχ_pow : ∀ (i : Fin N) (u : ℕ),
      (χ i).1 (σ ^ u) = ∑ t : Fin p, (c i t : k) * (ω ^ t.val) ^ u := fun i u => by
    rw [ClassFunction.ofCharacter_apply]
    exact sum_pow_eq_card_eigenspace hpk hω (ρ i) hσp u
  have hdeg_eq_sum_c : ∀ i : Fin N, deg i = ∑ t : Fin p, c i t := fun i => by
    have h0 := hχ_pow i 0
    simp only [pow_zero, mul_one, hχ_one i, ← Nat.cast_sum] at h0
    exact Nat.cast_injective h0
  have hfourier : ∀ (i : Fin N) (s : Fin p),
      ∑ u : Fin p, (χ i).1 (σ ^ u.val) * ((ω ^ s.val)⁻¹) ^ u.val =
        (c i s : k) * (p : k) := by
    intro i s
    calc
      ∑ u : Fin p, (χ i).1 (σ ^ u.val) * ((ω ^ s.val)⁻¹) ^ u.val
          = ∑ u : Fin p, ∑ t : Fin p,
              (c i t : k) * ((ω ^ t.val) ^ u.val * ((ω ^ s.val)⁻¹) ^ u.val) :=
        Finset.sum_congr rfl fun u _ => by
          rw [hχ_pow i u.val, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : Fin p, (c i t : k) *
            ∑ u : Fin p, (ω ^ t.val) ^ u.val * ((ω ^ s.val)⁻¹) ^ u.val := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ t : Fin p, (c i t : k) * (if t = s then (p : k) else 0) :=
        Finset.sum_congr rfl fun t _ => by rw [geom_sum_root_eq hp hω t s]
      _ = (c i s : k) * (p : k) := by
        rw [Finset.sum_eq_single s (fun t _ hts => by simp [hts])
          (fun hs => absurd (Finset.mem_univ s) hs), ite_eq_left rfl]
  have hπ_pow_zero : ∀ u : Fin p, u ≠ 0 → π.1 (σ ^ u.val) = 0 := by
    intro u hu
    rw [hπ_val]
    have hne1 : σ ^ u.val ≠ 1 := fun h1 => by
      have hdvd : orderOf σ ∣ u.val := orderOf_dvd_of_pow_eq_one h1
      rw [hordσ] at hdvd
      exact hu (Fin.ext (Nat.eq_zero_of_dvd_of_lt hdvd u.isLt))
    rw [fixedBy_eq_empty_of_mem_sylow hp hcard P (P.toSubgroup.pow_mem hσP u.val) hne1,
      natCard_empty, Nat.cast_zero]
  have hsum_mc : ∀ s : Fin p, ∑ i : Fin N, m i * c i s = 1 := by
    intro s
    have hlhs : ∑ u : Fin p, π.1 (σ ^ u.val) * ((ω ^ s.val)⁻¹) ^ u.val = (p : k) := by
      rw [Finset.sum_eq_single (0 : Fin p) (fun u _ hu0 => by rw [hπ_pow_zero u hu0, zero_mul])
        (fun h0 => absurd (Finset.mem_univ _) h0)]
      simp only [Fin.val_zero, pow_zero, mul_one, hπ_val]
      have hfix1 : fixedBy α (1 : G) = Set.univ := by ext x; simp
      rw [hfix1, Nat.card_congr (Equiv.Set.univ α), Nat.card_eq_fintype_card, hcard]
    have hrhs : ∑ u : Fin p, π.1 (σ ^ u.val) * ((ω ^ s.val)⁻¹) ^ u.val =
        ((∑ i : Fin N, m i * c i s : ℕ) : k) * (p : k) := by
      calc
        ∑ u : Fin p, π.1 (σ ^ u.val) * ((ω ^ s.val)⁻¹) ^ u.val
            = ∑ u : Fin p, ∑ i : Fin N,
                (m i : k) * ((χ i).1 (σ ^ u.val) * ((ω ^ s.val)⁻¹) ^ u.val) :=
          Finset.sum_congr rfl fun u _ => by
            rw [hπ_expand (σ ^ u.val), Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin N, (m i : k) *
              ∑ u : Fin p, (χ i).1 (σ ^ u.val) * ((ω ^ s.val)⁻¹) ^ u.val := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin N, (m i : k) * ((c i s : k) * (p : k)) :=
          Finset.sum_congr rfl fun i _ => by rw [hfourier i s]
        _ = ((∑ i : Fin N, m i * c i s : ℕ) : k) * (p : k) := by
          rw [Nat.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_mul, mul_assoc]
    have heq : ((∑ i : Fin N, m i * c i s : ℕ) : k) * (p : k) = 1 * (p : k) := by
      rw [one_mul, ← hrhs, hlhs]
    exact Nat.cast_injective (R := k) (by simpa using mul_right_cancel₀ hpk heq)
  -- Determine `c i₀` explicitly: `c i₀ 0 = 1` and `c i₀ s = 0` for `s ≠ 0`.
  have hc_i₀ : ∀ s : Fin p, c i₀ s = if s = 0 then 1 else 0 := by
    intro s
    have hf := hfourier i₀ s
    have hlhs : ∑ u : Fin p, (χ i₀).1 (σ ^ u.val) * ((ω ^ s.val)⁻¹) ^ u.val =
        if (0 : Fin p) = s then (p : k) else 0 := by
      rw [← geom_sum_root_eq hp hω 0 s]
      exact Finset.sum_congr rfl fun u _ => by rw [hχ_i₀, Fin.val_zero, pow_zero, one_pow]
    rw [hlhs] at hf
    by_cases hs : s = 0
    · subst hs
      rw [ite_eq_left rfl] at hf
      have h1 : (c i₀ 0 : k) = 1 := mul_right_cancel₀ hpk (hf.symm.trans (one_mul _).symm)
      rw [ite_eq_left rfl]
      exact Nat.cast_injective (R := k) (by simpa using h1)
    · rw [ite_eq_right (Ne.symm hs)] at hf
      have h0 : (c i₀ s : k) = 0 := (mul_eq_zero.mp hf.symm).resolve_right hpk
      rw [ite_eq_right hs]
      exact Nat.cast_injective (R := k) (by simpa using h0)
  -- Non-trivial constituents `I` of `π`.
  let I : Finset (Fin N) := Finset.univ.filter (fun i => i ≠ i₀ ∧ 0 < m i)
  have hc_zero_of_mem_I : ∀ i ∈ I, c i 0 = 0 := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have hle : m i₀ * c i₀ 0 + m i * c i 0 ≤ ∑ j : Fin N, m j * c j 0 := by
      have := Finset.sum_le_sum_of_subset (f := fun j => m j * c j 0)
        (Finset.subset_univ ({i₀, i} : Finset (Fin N)))
      rwa [Finset.sum_pair hi'.1.symm] at this
    rw [hm_i₀, hc_i₀ 0, ite_eq_left rfl, one_mul, hsum_mc 0] at hle
    exact (mul_eq_zero.mp (by omega : m i * c i 0 = 0)).resolve_left hi'.2.ne'
  have hm_eq_one_of_mem_I : ∀ i ∈ I, m i = 1 := by
    intro i hi
    have hpos : 0 < ∑ t : Fin p, c i t := hdeg_eq_sum_c i ▸ hdeg_pos i
    obtain ⟨s, -, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hle : m i * c i s ≤ 1 := hsum_mc s ▸
      Finset.single_le_sum (f := fun j => m j * c j s) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hmi_pos : 0 < m i := (Finset.mem_filter.mp hi).2.2
    have hcs_pos : 0 < c i s := Nat.pos_of_ne_zero hcs
    have hmul_le : m i * 1 ≤ m i * c i s := Nat.mul_le_mul_left _ hcs_pos
    omega
  have hc_le_one_of_mem_I : ∀ i ∈ I, ∀ s : Fin p, c i s ≤ 1 := by
    intro i hi s
    have hle : m i * c i s ≤ 1 := hsum_mc s ▸
      Finset.single_le_sum (f := fun j => m j * c j s) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rwa [hm_eq_one_of_mem_I i hi, one_mul] at hle
  have hexistsUnique_I : ∀ s : Fin p, s ≠ 0 → ∃! i ∈ I, c i s = 1 := by
    intro s hs
    have hsumI : ∑ i ∈ I, c i s = 1 := by
      rw [← hsum_mc s]
      have hsub : ∑ i ∈ I, m i * c i s = ∑ i : Fin N, m i * c i s := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        by_cases hi0 : i = i₀
        · subst hi0; rw [hc_i₀ s, ite_eq_right hs, mul_zero]
        · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hi
          rw [Nat.eq_zero_of_le_zero (hi hi0), zero_mul]
      rw [← hsub]
      exact Finset.sum_congr rfl fun i hi => by rw [hm_eq_one_of_mem_I i hi, one_mul]
    obtain ⟨i, hiI, hci_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by omega : ∑ i ∈ I, c i s ≠ 0)
    have hci1 : c i s = 1 := le_antisymm (hc_le_one_of_mem_I i hiI s) (Nat.pos_of_ne_zero hci_ne)
    refine ⟨i, ⟨hiI, hci1⟩, fun j ⟨hjI, hcj1⟩ => ?_⟩
    by_contra hji
    have hle : c i s + c j s ≤ ∑ t ∈ I, c t s := by
      have hsub : ({i, j} : Finset (Fin N)) ⊆ I := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.sum_le_sum_of_subset (f := fun t => c t s) hsub
      rwa [Finset.sum_pair (Ne.symm hji)] at this
    omega
  set κ : ℕ := I.card
  have hκ_ge : 2 ≤ κ := by
    have hsum_eq : ∑ i : Fin N, m i ^ 2 = 1 + κ := by
      have hi₀_not_I : i₀ ∉ I := by simp [I]
      have hsub : ∑ i ∈ insert i₀ I, m i ^ 2 = ∑ i : Fin N, m i ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        simp only [Finset.mem_insert, I, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_and, not_lt] at hi
        rw [Nat.eq_zero_of_le_zero (hi.2 hi.1), zero_pow two_ne_zero]
      rw [← hsub, Finset.sum_insert hi₀_not_I, hm_i₀, one_pow]
      congr 1
      calc
        ∑ i ∈ I, m i ^ 2 = ∑ _i ∈ I, 1 := Finset.sum_congr rfl fun i hi => by
          rw [hm_eq_one_of_mem_I i hi, one_pow]
        _ = κ := by simp [κ]
    omega
  -- Partition `G` via `R = {g | ¬ p ∣ orderOf g}`.
  let R : Finset G := Finset.univ.filter (fun g : G => ¬ p ∣ orderOf g)
  have hR_pow : ∀ g ∈ R, g ^ r = 1 := fun g hg => by
    have hcop : p.Coprime (orderOf g) :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr (Finset.mem_filter.mp hg).2
    exact orderOf_dvd_iff_pow_eq_one.mp
      (hcop.symm.dvd_of_dvd_mul_left (hnr ▸ orderOf_dvd_natCard g))
  -- Galois transitivity on `I` fixing `R` pointwise.
  have hgal_trans : ∀ i₁ ∈ I, ∀ i₂ ∈ I, ∀ g ∈ R, (χ i₁).1 g = (χ i₂).1 g := by
    intro i₁ hi₁ i₂ hi₂
    have hex_s : ∀ i ∈ I, ∃ s : Fin p, s ≠ 0 ∧ c i s = 1 := by
      intro i hi
      have hpos : 0 < ∑ t : Fin p, c i t := hdeg_eq_sum_c i ▸ hdeg_pos i
      obtain ⟨s, -, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      exact ⟨s, fun h => hcs (h ▸ hc_zero_of_mem_I i hi),
        le_antisymm (hc_le_one_of_mem_I i hi s) (Nat.pos_of_ne_zero hcs)⟩
    obtain ⟨s₁, hs₁0, hcs₁⟩ := hex_s i₁ hi₁
    obtain ⟨s₂, hs₂0, hcs₂⟩ := hex_s i₂ hi₂
    have hs_mod : ∀ s : Fin p, s ≠ 0 → (s.val : ZMod p) ≠ 0 := fun s hs h0 =>
      hs (Fin.ext (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff s.val p).mp h0) s.isLt))
    have hs₁_mod := hs_mod s₁ hs₁0
    have hs₂_mod := hs_mod s₂ hs₂0
    set aZ : ZMod p := (s₂.val : ZMod p) * (s₁.val : ZMod p)⁻¹
    have haZ_ne : aZ ≠ 0 := mul_ne_zero hs₂_mod (inv_ne_zero hs₁_mod)
    set a : ℕ := aZ.val
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h => haZ_ne (by
      rw [← ZMod.natCast_zmod_val aZ]; simp [a, h])
    have ha_cop : p.Coprime a :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt ha_pos aZ.val_lt)
    have ha_mul : s₁.val * a ≡ s₂.val [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast
      rw [ZMod.natCast_zmod_val]; dsimp [aZ]
      rw [mul_comm (s₂.val : ZMod p), ← mul_assoc, mul_inv_cancel₀ hs₁_mod, one_mul]
    set crt := Nat.chineseRemainder hcop_pr a 1
    set q : ℕ := crt.1
    have hqp : q ≡ a [MOD p] := crt.2.1
    have hqr : q ≡ 1 [MOD r] := crt.2.2
    have hcop_nq : n.Coprime q := by
      rw [hnr]
      refine Nat.Coprime.mul_left ?_ ?_
      · exact (by rw [Nat.gcd_comm, Nat.gcd_comm p a]; exact hqp.gcd_eq : p.gcd q = p.gcd a).trans
          ha_cop
      · exact (by rw [Nat.gcd_comm, Nat.gcd_comm r 1]; exact hqr.gcd_eq : r.gcd q = r.gcd 1).trans
          (Nat.coprime_one_right r)
    obtain ⟨τ, hτζ⟩ := hζ.exists_algEquiv_apply_eq_pow_of_coprime hcop_nq
      (Polynomial.cyclotomic.irreducible_rat hn_pos)
    have hτ_char : ∀ g : G, τ ((χ i₁).1 g) = (χ i₁).1 (g ^ q) := fun g => by
      have : NeZero n := ⟨hn_ne⟩
      rw [ClassFunction.ofCharacter_apply, ClassFunction.ofCharacter_apply]
      exact Representation.map_character_eq_character_pow_of_isPrimitiveRoot (ρ i₁) hζ
        (pow_card_eq_one' (x := g)) τ.toAlgHom.toRingHom hτζ
    let ρ₁' := twistRep (ρ i₁) τ.toAlgHom.toRingHom
    have hρ₁'_cf : ClassFunction.ofCharacter ρ₁' =
        ClassFunction.map τ.toAlgHom.toRingHom (χ i₁) := by
      ext g; rw [ClassFunction.ofCharacter_apply, ClassFunction.map_apply,
        ClassFunction.ofCharacter_apply]
      exact twistRep_character (ρ i₁) τ.toAlgHom.toRingHom g
    let u : Fin N → ℕ := fun j =>
      Module.finrank k (Representation.IntertwiningMap ρ₁' (ρ j))
    have hu_pair : ∀ j, ClassFunction.characterPairing (χ j) (ClassFunction.ofCharacter ρ₁') =
        (u j : k) := fun j => ClassFunction.characterPairing_ofCharacter_eq_finrank (ρ j) ρ₁'
    have hρ₁'_eq : ClassFunction.ofCharacter ρ₁' = ∑ j : Fin N, (u j : k) • χ j := by
      ext g
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      rw [ClassFunction.apply_eq_sum_characterPairing_mul_character
        (ρ := ρ) (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation k) hN_card
        (ClassFunction.ofCharacter ρ₁') g]
      exact Finset.sum_congr rfl fun j _ => by rw [hu_pair j, ClassFunction.ofCharacter_apply]
    have hsum_u_sq : ∑ j : Fin N, u j ^ 2 = 1 := by
      have hlhs : ClassFunction.characterPairing (ClassFunction.ofCharacter ρ₁')
          (ClassFunction.ofCharacter ρ₁') = ((∑ j : Fin N, u j ^ 2 : ℕ) : k) := by
        conv_lhs => rw [hρ₁'_eq]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · rw [hχ_orth j j, ite_eq_left rfl, mul_one, sq, Nat.cast_mul]
        · intro j' _ hne; rw [hχ_orth j' j, ite_eq_right hne, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hrhs : ClassFunction.characterPairing (ClassFunction.ofCharacter ρ₁')
          (ClassFunction.ofCharacter ρ₁') = 1 := by
        rw [hρ₁'_cf, ClassFunction.characterPairing_map, hχ_orth i₁ i₁, ite_eq_left rfl,
          map_one]
      exact Nat.cast_injective (R := k) (by simpa using hlhs.symm.trans hrhs)
    obtain ⟨j, -, huj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by omega : ∑ j, u j ^ 2 ≠ 0)
    have huj1 : u j = 1 := by
      have hle : u j ^ 2 ≤ 1 := hsum_u_sq ▸
        Finset.single_le_sum (f := fun t => u t ^ 2) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have hpos : 0 < u j := Nat.pos_of_ne_zero (fun h => huj_ne (by simp [h]))
      have hmul_le : u j * 1 ≤ u j * u j := Nat.mul_le_mul_left _ hpos
      rw [sq] at hle
      omega
    have huj_other : ∀ j' : Fin N, j' ≠ j → u j' = 0 := by
      intro j' hj'
      have hle : u j ^ 2 + u j' ^ 2 ≤ ∑ t, u t ^ 2 := by
        have := Finset.sum_le_sum_of_subset (f := fun t => u t ^ 2)
          (Finset.subset_univ ({j, j'} : Finset (Fin N)))
        rwa [Finset.sum_pair hj'.symm] at this
      rw [huj1, one_pow, hsum_u_sq] at hle
      rcases eq_or_ne (u j') 0 with h | h
      · exact h
      · exfalso
        have hpos : 1 ≤ u j' * u j' :=
          Nat.mul_pos (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero h)
        rw [sq] at hle
        omega
    have hmap_eq_χj : ClassFunction.map τ.toAlgHom.toRingHom (χ i₁) = χ j := by
      rw [← hρ₁'_cf, hρ₁'_eq, Finset.sum_eq_single j
        (fun j' _ hj' => by rw [huj_other j' hj', Nat.cast_zero, zero_smul])
        (fun hj => absurd (Finset.mem_univ j) hj), huj1, Nat.cast_one, one_smul]
    have hπ_map : ClassFunction.map τ.toAlgHom.toRingHom π = π := by
      ext g; simp only [ClassFunction.map_apply, hπ_val, map_natCast]
    have hmj : m j = 1 := by
      have h1 : (m j : k) = ClassFunction.characterPairing (χ j) π := (hm_pair j).symm
      rw [← hmap_eq_χj, ← hπ_map, ClassFunction.characterPairing_map, hm_pair i₁,
        hm_eq_one_of_mem_I i₁ hi₁, Nat.cast_one, map_one] at h1
      exact Nat.cast_injective (R := k) (by simpa using h1)
    have hτω : τ ω = ω ^ a := by
      change τ (ζ ^ r) = (ζ ^ r) ^ a
      rw [map_pow, hτζ, ← pow_mul, Nat.mul_comm q r, pow_mul,
        pow_eq_pow_mod hω.pow_eq_one q, pow_eq_pow_mod hω.pow_eq_one a, hqp]
    have hτωs : τ (ω ^ s₁.val) = ω ^ s₂.val := by
      rw [map_pow, hτω, ← pow_mul, Nat.mul_comm a s₁.val,
        pow_eq_pow_mod hω.pow_eq_one (s₁.val * a),
        pow_eq_pow_mod hω.pow_eq_one s₂.val, ha_mul]
    have hcj_s₂ : c j s₂ = 1 := by
      have hf1 := congrArg τ (hfourier i₁ s₁)
      rw [hcs₁, Nat.cast_one, one_mul, map_natCast, map_sum] at hf1
      have hrew : ∑ u : Fin p, τ ((χ i₁).1 (σ ^ u.val) * ((ω ^ s₁.val)⁻¹) ^ u.val) =
          ∑ u : Fin p, (χ j).1 (σ ^ u.val) * ((ω ^ s₂.val)⁻¹) ^ u.val := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [map_mul, map_pow, map_inv₀, hτωs]
        have hχj_val := congrArg (fun f : ClassFunction k G => f.1 (σ ^ u.val)) hmap_eq_χj
        rw [← hχj_val, ClassFunction.map_apply]; rfl
      rw [hrew, hfourier j s₂] at hf1
      have h1 : (c j s₂ : k) = 1 := mul_right_cancel₀ hpk (hf1.trans (one_mul _).symm)
      exact Nat.cast_injective (R := k) (by simpa using h1)
    have hj_ne_i₀ : j ≠ i₀ := fun h => by
      rw [h, hc_i₀ s₂, ite_eq_right hs₂0] at hcj_s₂; omega
    have hj_mem_I : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne_i₀, by omega⟩
    have hj_eq_i₂ : j = i₂ := by
      obtain ⟨i', -, huniq⟩ := hexistsUnique_I s₂ hs₂0
      exact (huniq j ⟨hj_mem_I, hcj_s₂⟩).trans (huniq i₂ ⟨hi₂, hcs₂⟩).symm
    intro g hgR
    have hg_pow_q : g ^ q = g := by
      have hgr := hR_pow g hgR
      rw [pow_eq_pow_mod hgr q, hqr, ← pow_eq_pow_mod hgr 1, pow_one]
    have hval := congrArg (fun f : ClassFunction k G => f.1 g) (hj_eq_i₂ ▸ hmap_eq_χj)
    simp only [ClassFunction.map_apply] at hval
    rw [← hval, show τ.toAlgHom.toRingHom ((χ i₁).1 g) = τ ((χ i₁).1 g) from rfl,
      hτ_char g, hg_pow_q]
  -- Pick a reference `i₁ ∈ I` and let `d₀ = deg i₁`.
  obtain ⟨i₁, hi₁⟩ : I.Nonempty := Finset.card_pos.mp (by omega : 0 < I.card)
  set d₀ : ℕ := deg i₁
  have hd₀_pos : 0 < d₀ := hdeg_pos i₁
  have h1R : (1 : G) ∈ R := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, orderOf_one]
    exact hp.not_dvd_one
  have hdeg_const : ∀ i ∈ I, deg i = d₀ := fun i hi => by
    have h1 := hgal_trans i hi i₁ hi₁ 1 h1R
    rw [hχ_one i, hχ_one i₁] at h1
    exact Nat.cast_injective h1
  have hκd₀ : κ * d₀ = p - 1 := by
    have hsum_deg : ∑ i ∈ I, deg i = p - 1 := by
      calc
        ∑ i ∈ I, deg i = ∑ i ∈ I, ∑ s : Fin p, c i s :=
          Finset.sum_congr rfl fun i _ => hdeg_eq_sum_c i
        _ = ∑ s : Fin p, ∑ i ∈ I, c i s := Finset.sum_comm
        _ = ∑ s ∈ Finset.univ.erase (0 : Fin p), ∑ i ∈ I, c i s := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin p)),
            Finset.sum_eq_zero fun i hi => hc_zero_of_mem_I i hi, zero_add]
        _ = ∑ _s ∈ Finset.univ.erase (0 : Fin p), 1 := by
          refine Finset.sum_congr rfl fun s hs => ?_
          obtain ⟨i, ⟨hiI, hci1⟩, huniq⟩ := hexistsUnique_I s (Finset.mem_erase.mp hs).1
          rw [Finset.sum_eq_single i (fun j hjI hji => by
            by_contra hcj_ne
            exact hji (huniq j ⟨hjI, le_antisymm (hc_le_one_of_mem_I j hjI s)
              (Nat.pos_of_ne_zero hcj_ne)⟩)) (fun hi => absurd hiI hi), hci1]
        _ = p - 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    calc
      κ * d₀ = ∑ _i ∈ I, d₀ := by simp [κ]
      _ = ∑ i ∈ I, deg i := Finset.sum_congr rfl fun i hi => (hdeg_const i hi).symm
      _ = p - 1 := hsum_deg
  -- On `R`, `π(g) = 1 + κ * χ_{i₁}(g)`, so `χ_{i₁}(g) = w g : ℕ` with `w g ≤ d₀ - 1`.
  have hπ_on_R : ∀ g ∈ R, π.1 g = 1 + (κ : k) * (χ i₁).1 g := by
    intro g hgR
    rw [hπ_expand g]
    have hi₀_not_I : i₀ ∉ I := by simp [I]
    have hsub : ∑ i ∈ insert i₀ I, (m i : k) * (χ i).1 g =
        ∑ i : Fin N, (m i : k) * (χ i).1 g := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Finset.mem_insert, I, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_and, not_lt] at hi
      rw [Nat.eq_zero_of_le_zero (hi.2 hi.1), Nat.cast_zero, zero_mul]
    rw [← hsub, Finset.sum_insert hi₀_not_I, hm_i₀, Nat.cast_one, one_mul, hχ_i₀ g]
    congr 1
    calc
      ∑ i ∈ I, (m i : k) * (χ i).1 g = ∑ _i ∈ I, (χ i₁).1 g :=
        Finset.sum_congr rfl fun i hi => by
          rw [hm_eq_one_of_mem_I i hi, Nat.cast_one, one_mul, hgal_trans i hi i₁ hi₁ g hgR]
      _ = (κ : k) * (χ i₁).1 g := by rw [Finset.sum_const, nsmul_eq_mul]
  have hex_nat_R : ∀ g ∈ R, ∃ w : ℕ, (χ i₁).1 g = (w : k) ∧
      Nat.card (fixedBy α g) = 1 + κ * w := fun g hgR =>
    exists_nat_of_char_mul_add_one hκ_ge (hπ_val g ▸ hπ_on_R g hgR) (by
      rw [ClassFunction.ofCharacter_apply]
      exact Representation.isIntegral_char (ρ i₁) hn_ne (pow_card_eq_one' (x := g)))
  let w : G → ℕ := fun g => if h : g ∈ R then (hex_nat_R g h).choose else 0
  have hw_char : ∀ g ∈ R, (χ i₁).1 g = (w g : k) := fun g hg => by
    dsimp [w]; split_ifs; exact (hex_nat_R g hg).choose_spec.1
  have hw_fix : ∀ g ∈ R, Nat.card (fixedBy α g) = 1 + κ * w g := fun g hg => by
    dsimp [w]; split_ifs; exact (hex_nat_R g hg).choose_spec.2
  have hR_inv : ∀ g ∈ R, g⁻¹ ∈ R := fun g hg => by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, orderOf_inv]
    exact (Finset.mem_filter.mp hg).2
  have hw_inv : ∀ g ∈ R, w g⁻¹ = w g := fun g hgR => by
    have h1 := hw_fix g⁻¹ (hR_inv g hgR)
    rw [card_fixedBy_inv, hw_fix g hgR] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < κ) (by omega)
  have hw_le : ∀ g ∈ R, g ≠ 1 → w g ≤ d₀ - 1 := by
    intro g hgR hg1
    have hlt : Nat.card (fixedBy α g) < p := by
      have hne_univ : fixedBy α g ≠ Set.univ := fun huniv => hg1 (eq_of_smul_eq_smul (α := α)
        fun x => by simpa [mem_fixedBy] using (huniv.symm ▸ Set.mem_univ x : x ∈ fixedBy α g))
      have hsub : (fixedBy α g).toFinset ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hne_univ (by
          ext x; simpa [Set.mem_toFinset] using congrArg (x ∈ ·) h)⟩
      have hcard_lt := Finset.card_lt_card hsub
      rwa [Set.toFinset_card, ← Nat.card_eq_fintype_card, Finset.card_univ, hcard] at hcard_lt
    rw [hw_fix g hgR] at hlt
    have hle1 : 1 + κ * w g ≤ p - 1 := by omega
    rw [← hκd₀] at hle1
    have hlt_d₀ : w g < d₀ := Nat.lt_of_mul_lt_mul_left (a := κ) (by omega)
    omega
  -- Compute sums of `χ i₁` and `χ i₁ * invMap χ i₁` on `P`.
  have hP_bij : Function.Bijective
      (fun u : Fin p => (⟨σ ^ u.val, P.toSubgroup.pow_mem hσP u.val⟩ : P)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u v h =>
      Fin.ext (pow_injective_of_lt_orderOf (lt_of_lt_of_eq u.isLt hordσ.symm)
        (lt_of_lt_of_eq v.isLt hordσ.symm) (congrArg Subtype.val h)), by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact (card_sylow_eq_prime (α := α) hp hcard P).symm⟩
  let hP_equiv : Fin p ≃ P := Equiv.ofBijective _ hP_bij
  have hsum_P_χ : ∑ x : P, (χ i₁).1 x.1 = 0 := by
    rw [← Fintype.sum_equiv hP_equiv _ _ (fun _ => rfl)]
    have hf0 := hfourier i₁ 0
    rw [hc_zero_of_mem_I i₁ hi₁, Nat.cast_zero, zero_mul] at hf0
    simpa [hP_equiv] using hf0
  have hsum_P_sq : ∑ x : P, (χ i₁).1 x.1 * (χ i₁).1 x.1⁻¹ = (d₀ : k) * (p : k) := by
    rw [← Fintype.sum_equiv hP_equiv _ _ (fun _ => rfl)]
    have hinv_pow : ∀ u : Fin p, (χ i₁).1 (σ ^ u.val)⁻¹ =
        ∑ t : Fin p, (c i₁ t : k) * ((ω ^ t.val)⁻¹) ^ u.val := by
      intro u
      have h1 : (σ ^ u.val)⁻¹ = σ ^ ((p - u.val) % p) := by
        have hmul : σ ^ u.val * σ ^ (p - u.val) = 1 := by
          rw [← pow_add, Nat.add_sub_of_le u.isLt.le, hσp]
        rw [inv_eq_of_mul_eq_one_right hmul]; exact pow_eq_pow_mod hσp (p - u.val)
      rw [h1, hχ_pow i₁]
      refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
      have htp : (ω ^ t.val) ^ p = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      have hω1 : (ω ^ t.val) ^ u.val * (ω ^ t.val) ^ ((p - u.val) % p) = 1 := by
        rw [← pow_eq_pow_mod htp (p - u.val), ← pow_add, Nat.add_sub_of_le u.isLt.le, htp]
      rw [inv_pow]; exact (inv_eq_of_mul_eq_one_right hω1).symm
    calc
      ∑ u : Fin p, (χ i₁).1 (σ ^ u.val) * (χ i₁).1 (σ ^ u.val)⁻¹
          = ∑ u : Fin p, ∑ t : Fin p, ∑ v : Fin p,
              (c i₁ t : k) * (c i₁ v : k) *
                ((ω ^ t.val) ^ u.val * ((ω ^ v.val)⁻¹) ^ u.val) :=
        Finset.sum_congr rfl fun u _ => by
          rw [hχ_pow i₁ u.val, hinv_pow u, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ t : Fin p, ∑ v : Fin p, (c i₁ t : k) * (c i₁ v : k) *
            ∑ u : Fin p, (ω ^ t.val) ^ u.val * ((ω ^ v.val)⁻¹) ^ u.val := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ t : Fin p, ∑ v : Fin p, (c i₁ t : k) * (c i₁ v : k) *
            (if t = v then (p : k) else 0) :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v _ => by
          rw [geom_sum_root_eq hp hω t v]
      _ = ∑ t : Fin p, (c i₁ t : k) * (c i₁ t : k) * (p : k) :=
        Finset.sum_congr rfl fun t _ => by
          rw [Finset.sum_eq_single t (fun v _ hvt => by simp [Ne.symm hvt])
            (fun ht => absurd (Finset.mem_univ t) ht), ite_eq_left rfl]
      _ = (d₀ : k) * (p : k) := by
        rw [← Finset.sum_mul]; congr 1
        have hsq : ∑ t : Fin p, c i₁ t * c i₁ t = d₀ := by
          rw [show d₀ = ∑ t : Fin p, c i₁ t from hdeg_eq_sum_c i₁]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hle := hc_le_one_of_mem_I i₁ hi₁ t; interval_cases c i₁ t <;> simp
        rw [← hsq, Nat.cast_sum]; exact Finset.sum_congr rfl fun t _ => by rw [Nat.cast_mul]
  let _ : Fintype (Sylow p G) := Fintype.ofFinite _
  set s : ℕ := Nat.card (Sylow p G)
  have hs_pos : 1 ≤ s := by
    rw [show s = Fintype.card (Sylow p G) from Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨P⟩
  let R' : Finset G := R.erase 1
  set A' : ℕ := ∑ g ∈ R', w g
  set B' : ℕ := ∑ g ∈ R', w g ^ 2
  have hR_spec : ∀ g : G, g ∈ R ↔ ¬ p ∣ orderOf g := fun g => by simp [R]
  have hsum_R_w : ∑ g ∈ R, (χ i₁).1 g = ((d₀ + A' : ℕ) : k) := by
    rw [← Finset.add_sum_erase _ _ h1R, hχ_one i₁, Nat.cast_add, Nat.cast_sum]; congr 1
    exact Finset.sum_congr rfl fun g hg => hw_char g (Finset.mem_of_mem_erase hg)
  have hsum_R_wsq :
      ∑ g ∈ R, (χ i₁).1 g * (χ i₁).1 g⁻¹ = ((d₀ ^ 2 + B' : ℕ) : k) := by
    rw [← Finset.add_sum_erase _ _ h1R, inv_one, hχ_one i₁, Nat.cast_add, sq, Nat.cast_mul,
      Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun g hg => ?_
    have hgR : g ∈ R := Finset.mem_of_mem_erase hg
    rw [hw_char g hgR, hw_char g⁻¹ (hR_inv g hgR), hw_inv g hgR, sq, Nat.cast_mul]
  -- Equation 1: `⟨χ i₁, χ i₀⟩ = 0` ⇒ `d₀ + A' = s * d₀`.
  have heq1 : d₀ + A' = s * d₀ := by
    have hpair : ClassFunction.characterPairing (χ i₁) (χ i₀) = 0 := by
      rw [hχ_orth i₁ i₀, ite_eq_right (Finset.mem_filter.mp hi₁).2.1]
    rw [ClassFunction.characterPairing_apply] at hpair
    have hsum0 : ∑ g : G, (χ i₁).1 g = 0 := by
      have := (mul_eq_zero.mp hpair).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hn_ne))
      simpa only [hχ_i₀, mul_one] using this
    have hsp := sum_classFunction_split (α := α) hp hcard P R hR_spec (χ i₁)
    rw [hsum0, hsum_R_w, hsum_P_χ, hχ_one i₁] at hsp
    exact Nat.cast_injective (R := k) (by rw [Nat.cast_mul]; linear_combination -hsp)
  -- Equation 2: `⟨χ i₁, χ i₁⟩ = 1` ⇒ `d₀² + B' + s * (d₀ * p - d₀²) = n`.
  have heq2 : (d₀ ^ 2 + B' : ℤ) +
      (s : ℤ) * ((d₀ : ℤ) * (p : ℤ) - (d₀ : ℤ) ^ 2) = (n : ℤ) := by
    have hpair : ClassFunction.characterPairing (χ i₁) (χ i₁) = 1 := by
      rw [hχ_orth i₁ i₁, ite_eq_left rfl]
    rw [ClassFunction.characterPairing_apply] at hpair
    have hsum_n : ∑ g : G, (χ i₁).1 g * (χ i₁).1 g⁻¹ = (n : k) := by
      have h1 := congrArg ((n : k) * ·) hpair
      rw [mul_one, mul_inv_cancel_left₀ (Nat.cast_ne_zero (R := k).mpr hn_ne)] at h1
      exact h1
    let sqCF : ClassFunction k G :=
      ⟨fun g => (χ i₁).1 g * (χ i₁).1 g⁻¹, ClassFunction.mem_iff.mpr fun g h => by
        have h1 := (ClassFunction.mem_iff.mp (χ i₁).2) g h
        have h2 := (ClassFunction.mem_iff.mp (χ i₁).2) g⁻¹ h
        have hinv : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
        rw [hinv, h1, h2]⟩
    have hsp := sum_classFunction_split (α := α) hp hcard P R hR_spec sqCF
    change ∑ g : G, (χ i₁).1 g * (χ i₁).1 g⁻¹ =
      (∑ g ∈ R, (χ i₁).1 g * (χ i₁).1 g⁻¹) +
        (s : k) * ((∑ x : P, (χ i₁).1 x.1 * (χ i₁).1 x.1⁻¹) -
          (χ i₁).1 1 * (χ i₁).1 1⁻¹) at hsp
    rw [hsum_n, hsum_R_wsq, hsum_P_sq, inv_one, hχ_one i₁] at hsp
    exact Int.cast_injective (α := k) (by push_cast at hsp ⊢; linear_combination -hsp)
  -- Equation 3: `⟨π, χ i₁⟩ = 1` ⇒ `(d₀ + A') + κ * (d₀² + B') = n`.
  have heq3 : (d₀ + A' : ℤ) + (κ : ℤ) * (d₀ ^ 2 + B' : ℤ) = (n : ℤ) := by
    have hpair : ClassFunction.characterPairing π (χ i₁) = 1 := by
      rw [ClassFunction.characterPairing_symm, hm_pair i₁, hm_eq_one_of_mem_I i₁ hi₁,
        Nat.cast_one]
    rw [ClassFunction.characterPairing_apply] at hpair
    have hsum_n : ∑ g : G, π.1 g * (χ i₁).1 g⁻¹ = (n : k) := by
      have h1 := congrArg ((n : k) * ·) hpair
      rw [mul_one, mul_inv_cancel_left₀ (Nat.cast_ne_zero (R := k).mpr hn_ne)] at h1
      exact h1
    have hsum_R_only :
        ∑ g : G, π.1 g * (χ i₁).1 g⁻¹ = ∑ g ∈ R, π.1 g * (χ i₁).1 g⁻¹ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun g _ hgR => ?_).symm
      rw [hπ_val g, fixedBy_eq_empty_of_dvd_orderOf (α := α) hp hcard (by simpa [R] using hgR),
        natCard_empty, Nat.cast_zero, zero_mul]
    rw [hsum_R_only] at hsum_n
    have hcalc : ∑ g ∈ R, π.1 g * (χ i₁).1 g⁻¹ =
        ((d₀ + A' : ℕ) : k) + (κ : k) * ((d₀ ^ 2 + B' : ℕ) : k) := by
      calc
        ∑ g ∈ R, π.1 g * (χ i₁).1 g⁻¹
            = ∑ g ∈ R, ((χ i₁).1 g⁻¹ + (κ : k) * ((χ i₁).1 g * (χ i₁).1 g⁻¹)) :=
          Finset.sum_congr rfl fun g hgR => by rw [hπ_on_R g hgR]; ring
        _ = (∑ g ∈ R, (χ i₁).1 g⁻¹) +
              (κ : k) * ∑ g ∈ R, (χ i₁).1 g * (χ i₁).1 g⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = (∑ g ∈ R, (χ i₁).1 g) +
              (κ : k) * ∑ g ∈ R, (χ i₁).1 g * (χ i₁).1 g⁻¹ := by
          congr 1
          exact Finset.sum_congr rfl fun g hgR => by
            rw [hw_char g⁻¹ (hR_inv g hgR), hw_char g hgR, hw_inv g hgR]
        _ = ((d₀ + A' : ℕ) : k) + (κ : k) * ((d₀ ^ 2 + B' : ℕ) : k) := by
          rw [hsum_R_w, hsum_R_wsq]
    rw [hcalc] at hsum_n
    exact Int.cast_injective (α := k) (by push_cast at hsum_n ⊢; exact hsum_n)
  -- Combine Equations 1–3 to get `B' = (s - 1) * d₀² ≤ (d₀ - 1) * A'`, forcing `s = 1`.
  have hB'_eq : B' = (s - 1) * d₀ ^ 2 := by
    have hp_z : (p : ℤ) = (κ : ℤ) * (d₀ : ℤ) + 1 := by have := hp.two_le; omega
    have heq1_z : (d₀ : ℤ) + (A' : ℤ) = (s : ℤ) * (d₀ : ℤ) := by exact_mod_cast heq1
    have hcomb : ((κ : ℤ) - 1) * ((d₀ : ℤ) ^ 2 + (B' : ℤ)) =
        ((κ : ℤ) - 1) * ((s : ℤ) * (d₀ : ℤ) ^ 2) := by
      linear_combination heq3 - heq2 - heq1_z + (s : ℤ) * (d₀ : ℤ) * hp_z
    have hcancel := mul_left_cancel₀ (by omega : (κ : ℤ) - 1 ≠ 0) hcomb
    have hB_z : (B' : ℤ) = ((s : ℤ) - 1) * (d₀ : ℤ) ^ 2 := by linear_combination hcancel
    have hsub : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
    exact Nat.cast_injective (R := ℤ) (by push_cast; rw [hsub]; exact hB_z)
  have hB'_le : B' ≤ (d₀ - 1) * A' := by
    calc
      B' = ∑ g ∈ R', w g ^ 2 := rfl
      _ ≤ ∑ g ∈ R', (d₀ - 1) * w g := Finset.sum_le_sum fun g hg => by
        have hmem := Finset.mem_erase.mp hg; rw [sq]
        exact Nat.mul_le_mul_right (w g) (hw_le g hmem.2 hmem.1)
      _ = (d₀ - 1) * A' := (Finset.mul_sum R' w (d₀ - 1)).symm
  have hA'_eq : A' = (s - 1) * d₀ := by
    have : d₀ + A' = (s - 1) * d₀ + d₀ := by
      rw [heq1, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hs_pos]
    omega
  rw [hB'_eq, hA'_eq] at hB'_le
  have hs1 : s = 1 := by
    have h2 : (s - 1) * d₀ = 0 := by
      have : (d₀ - 1) * ((s - 1) * d₀) + (s - 1) * d₀ = (s - 1) * d₀ ^ 2 := by
        zify [hs_pos, Nat.succ_le_of_lt hd₀_pos]; ring
      omega
    have := (mul_eq_zero.mp h2).resolve_right hd₀_pos.ne'
    omega
  have hsub : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hs1.le
  exact Sylow.normal_of_subsingleton P

end BurnsideCharacterProof

public section

/-- **Burnside's theorem (1911) on transitive permutation groups of prime degree.**
A faithful transitive permutation group `G` on a set `α` of prime cardinality `p` that is not
`2`-transitive has order dividing `p * (p - 1)` (embedding in `AGL₁(p)`), and every non-identity
element `g ∈ G` either has order `p` with a single orbit of size `p` or has order `d ≥ 2`
dividing `p - 1` with a unique fixed point and every other `⟨g⟩`-orbit of cardinality `d`. -/
theorem affine_structure_of_prime_degree_of_not_two_pretransitive
    {G : Type*} {α : Type*} [Group G] [Finite G] [Fintype α] [MulAction G α]
    [FaithfulSMul G α] [IsPretransitive G α]
    {p : ℕ} (hp : p.Prime) (hcard : Fintype.card α = p)
    (hnot2 : ¬ IsMultiplyPretransitive G α 2) :
    Nat.card G ∣ p * (p - 1) ∧
      ∀ g : G, g ≠ 1 →
        (orderOf g = p ∧ ∀ x : α, Nat.card (orbit (Subgroup.zpowers g) x) = p) ∨
        (2 ≤ orderOf g ∧ orderOf g ∣ p - 1 ∧
          ∃! x₀ : α, g • x₀ = x₀ ∧
          ∀ x : α, x ≠ x₀ →
            Nat.card (orbit (Subgroup.zpowers g) x) = orderOf g) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  exact affine_structure_of_normal_sylow hp hcard P
    (sylow_normal_of_not_two_pretransitive hp hcard hnot2 P)

end

end MulAction
