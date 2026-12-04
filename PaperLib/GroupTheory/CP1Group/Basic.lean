module

public import PaperLib.GroupTheory.Order.Spectrum
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# $\mathrm{CP}_1$-Groups and Nilpotent Classification

A finite group $G$ is a *$\mathrm{CP}_1$-group* (`Group.IsCP1 G`) if every non-trivial element of
$G$ has prime order. This module develops the foundational closure API and proves the nilpotent
case of the $\mathrm{CP}_1$-group classification:

1. **Core definition and closure**: `Group.IsCP1`, isomorphism invariance (`MulEquiv.isCP1_iff`),
   subgroup closure (`Group.IsCP1.subgroup`), and quotient closure (`Group.IsCP1.quotient`).
2. **Nilpotent $\mathrm{CP}_1$-groups** (`Group.IsCP1.isNilpotent_iff`): a $\mathrm{CP}_1$-group
   $G$ is nilpotent if and only if $G$ is a $p$-group of exponent dividing $p$ for some prime $p$
   (and for nontrivial $G$, `Monoid.exponent G = p`).
3. **Concrete witnesses**: $S_3$ and $A_5$ are $\mathrm{CP}_1$-groups, whereas
   $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ and $A_6$ are not.

## Main declarations

- `Group.IsCP1`, `Group.isCP1_def`, `Group.isCP1_iff`, `Group.IsCP1.finite`,
  `Group.IsCP1.prime_orderOf`, `MulEquiv.isCP1_iff`, `Group.IsCP1.subgroup`,
  `Group.IsCP1.quotient`.
- `Group.IsCP1.isNilpotent_iff`, `Group.IsCP1.isNilpotent_iff_exponent_eq_prime`.
- `Group.isCP1_perm_fin_three`, `Group.isCP1_alternatingGroup_fin_five`,
  `Group.not_isCP1_multiplicative_zmod_four`, `Group.not_isCP1_alternatingGroup_fin_six`.
-/

@[expose] public section

namespace Group

section Core

/-- A group $G$ is a *$\mathrm{CP}_1$-group* if it is finite and every non-trivial element of $G$
has prime order. -/
def IsCP1 (G : Type*) [Group G] : Prop :=
  Finite G ∧ ∀ x : G, x ≠ 1 → (orderOf x).Prime

/-- Definitional expansion of `Group.IsCP1`. -/
theorem isCP1_def (G : Type*) [Group G] :
    IsCP1 G = (Finite G ∧ ∀ x : G, x ≠ 1 → (orderOf x).Prime) :=
  rfl

/-- Characterization of `Group.IsCP1`. -/
@[simp, grind =]
theorem isCP1_iff {G : Type*} [Group G] :
    IsCP1 G ↔ Finite G ∧ ∀ x : G, x ≠ 1 → (orderOf x).Prime :=
  Iff.rfl

/-- Every $\mathrm{CP}_1$-group is finite. -/
theorem IsCP1.finite {G : Type*} [Group G] (hG : IsCP1 G) : Finite G :=
  hG.1

/-- In a $\mathrm{CP}_1$-group, every non-trivial element has prime order. -/
theorem IsCP1.prime_orderOf {G : Type*} [Group G] (hG : IsCP1 G) {x : G} (hx : x ≠ 1) :
    (orderOf x).Prime :=
  hG.2 x hx

/-- Transport of `Group.IsCP1` along a group isomorphism. -/
theorem IsCP1.of_mulEquiv {G H : Type*} [Group G] [Group H] (hG : IsCP1 G) (e : G ≃* H) :
    IsCP1 H := by
  have := hG.finite
  refine ⟨Finite.of_equiv G e.toEquiv, fun y hy ↦ ?_⟩
  have hx : e.symm y ≠ 1 := fun h1 ↦ hy (e.symm.injective (by simpa using h1))
  rw [← orderOf_injective e.symm.toMonoidHom e.symm.injective y]
  exact hG.prime_orderOf hx

end Core

end Group

/-- Two isomorphic groups are simultaneously $\mathrm{CP}_1$-groups. -/
theorem MulEquiv.isCP1_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsCP1 G ↔ Group.IsCP1 H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

namespace Group

section SubgroupQuotient

/-- Every subgroup of a $\mathrm{CP}_1$-group is a $\mathrm{CP}_1$-group. -/
theorem IsCP1.subgroup {G : Type*} [Group G] (hG : IsCP1 G) (H : Subgroup G) : IsCP1 H := by
  have := hG.finite
  refine ⟨inferInstance, fun x hx ↦ ?_⟩
  rw [← Subgroup.orderOf_coe]
  exact hG.prime_orderOf fun h1 ↦ hx (Subtype.ext h1)

/-- Every quotient of a $\mathrm{CP}_1$-group by a normal subgroup is a $\mathrm{CP}_1$-group. -/
theorem IsCP1.quotient {G : Type*} [Group G] (hG : IsCP1 G) (N : Subgroup G) [N.Normal] :
    IsCP1 (G ⧸ N) := by
  have := hG.finite
  refine ⟨inferInstance, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
  have hx : x ≠ 1 := fun h1 ↦ hy (by rw [h1, map_one])
  have hpx : (orderOf x).Prime := hG.prime_orderOf hx
  have hdvd : orderOf (QuotientGroup.mk' N x) ∣ orderOf x := orderOf_map_dvd (QuotientGroup.mk' N) x
  have hne1 : orderOf (QuotientGroup.mk' N x) ≠ 1 := fun h1 ↦ hy (orderOf_eq_one_iff.mp h1)
  rcases (Nat.dvd_prime hpx).mp hdvd with h1 | heq
  · exact absurd h1 hne1
  · rwa [heq]

/-- Every subquotient $H / K$ of a $\mathrm{CP}_1$-group is a $\mathrm{CP}_1$-group. -/
theorem IsCP1.subquotient {G : Type*} [Group G] (hG : IsCP1 G) {K H : Subgroup G}
    [hnorm : (K.subgroupOf H).Normal] :
    IsCP1 (↥H ⧸ K.subgroupOf H) :=
  (hG.subgroup H).quotient (K.subgroupOf H)

end SubgroupQuotient

section Nilpotent

/-- A finite $p$-group of exponent dividing a prime $p$ is a $\mathrm{CP}_1$-group. -/
theorem isCP1_of_isPGroup_pow_eq_one {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : G, x ^ p = 1) : IsCP1 G := by
  refine ⟨inferInstance, fun x hx ↦ ?_⟩
  have hdvd : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one (hexp x)
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
  · exact absurd (orderOf_eq_one_iff.mp h1) hx
  · rwa [heq]

/-- **Nilpotent $\mathrm{CP}_1$-group classification**: a $\mathrm{CP}_1$-group $G$ is nilpotent
if and only if $G$ is a $p$-group of exponent dividing $p$ for some prime $p$. -/
theorem IsCP1.isNilpotent_iff {G : Type*} [Group G] (hG : IsCP1 G) :
    Group.IsNilpotent G ↔ ∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧ ∀ x : G, x ^ p = 1 := by
  have := hG.finite
  constructor
  · intro hnil
    by_cases hnt : Nontrivial G
    · have h1lt : 1 < Nat.card G := Finite.one_lt_card
      let p := (Nat.card G).minFac
      have hp : p.Prime := Nat.minFac_prime h1lt.ne'
      have : Fact p.Prime := ⟨hp⟩
      have huniq : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q = p := by
        intro q hq hqdvd
        by_contra hqp
        have : Fact q.Prime := ⟨hq⟩
        obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p (Nat.minFac_dvd (Nat.card G))
        obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q hqdvd
        have hcop : Nat.Coprime (orderOf x) (orderOf y) := by
          rw [hx, hy]
          exact (Nat.coprime_primes hp hq).mpr (Ne.symm hqp)
        have hcomm : Commute x y := Commute.of_coprime_orderOf_of_isNilpotent hcop
        have hord_xy : orderOf (x * y) = p * q := by
          rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx, hy]
        have hne1 : x * y ≠ 1 := fun h1 ↦ by
          rw [h1, orderOf_one] at hord_xy
          have : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
          omega
        have hp_xy : (orderOf (x * y)).Prime := hG.prime_orderOf hne1
        rw [hord_xy] at hp_xy
        exact Nat.not_prime_mul hp.ne_one hq.ne_one hp_xy
      have hexp : ∀ x : G, x ^ p = 1 := fun x ↦ by
        by_cases hx : x = 1
        · rw [hx, one_pow]
        · have hpx : (orderOf x).Prime := hG.prime_orderOf hx
          have heq : orderOf x = p := huniq (orderOf x) hpx (orderOf_dvd_natCard x)
          rw [← heq, pow_orderOf_eq_one]
      exact ⟨p, hp, fun x ↦ ⟨1, by simpa [pow_one] using hexp x⟩, hexp⟩
    · have hsub : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnt
      refine ⟨2, Nat.prime_two, fun x ↦ ⟨0, Subsingleton.elim _ _⟩,
        fun x ↦ Subsingleton.elim _ _⟩
  · rintro ⟨p, hp, hP, _⟩
    have : Fact p.Prime := ⟨hp⟩
    exact hP.isNilpotent

/-- For a nontrivial $\mathrm{CP}_1$-group $G$, nilpotency is equivalent to $G$ being a $p$-group of
exponent $p$ (`Monoid.exponent G = p`). -/
theorem IsCP1.isNilpotent_iff_exponent_eq_prime {G : Type*} [Group G] [Nontrivial G]
    (hG : IsCP1 G) :
    Group.IsNilpotent G ↔ ∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧ Monoid.exponent G = p := by
  rw [hG.isNilpotent_iff]
  refine ⟨fun ⟨p, hp, hP, hexp⟩ ↦ ⟨p, hp, hP, ?_⟩,
    fun ⟨p, hp, hP, hexp⟩ ↦ ⟨p, hp, hP, fun x ↦ ?_⟩⟩
  · have hdvd : Monoid.exponent G ∣ p := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hexp
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    have hne1 : Monoid.exponent G ≠ 1 := fun h1 ↦ hx (by
      simpa [h1] using Monoid.pow_exponent_eq_one x)
    exact (Nat.dvd_prime hp).mp hdvd |>.resolve_left hne1
  · rw [← hexp]; exact Monoid.pow_exponent_eq_one x

end Nilpotent

section Witnesses

/-- Positive non-nilpotent witness: $\mathrm{Sym}(3)$ is a $\mathrm{CP}_1$-group. -/
theorem isCP1_perm_fin_three : IsCP1 (Equiv.Perm (Fin 3)) := by
  refine ⟨inferInstance, fun x hx ↦ ?_⟩
  have h23 : (x ^ 2 = 1 ∨ x ^ 3 = 1) := by revert x; decide
  rcases h23 with h2 | h3
  · rw [orderOf_eq_prime h2 hx]; decide
  · rw [orderOf_eq_prime h3 hx]; decide

private lemma multiset_mem_of_sum_le_five_cp1 {m : Multiset ℕ} (hsum : m.sum ≤ 5)
    (hge : ∀ a ∈ m, 2 ≤ a) :
    m = 0 ∨ m = {2} ∨ m = {3} ∨ m = {4} ∨ m = {5} ∨ m = {2, 2} ∨ m = {2, 3} := by
  induction m using Quotient.inductionOn with
  | h l =>
    match l with
    | [] => exact Or.inl rfl
    | [a] =>
      have ha2 : 2 ≤ a := hge a (by simp)
      have ha5 : a ≤ 5 := by simpa using hsum
      rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with rfl | rfl | rfl | rfl <;> simp
    | [a, b] =>
      have ha2 : 2 ≤ a := hge a (by simp)
      have hb2 : 2 ≤ b := hge b (by simp)
      have hab : a + b ≤ 5 := by simpa using hsum
      rcases (by omega : (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Multiset.pair_comm 3 2))))))
    | a :: b :: c :: t =>
      have ha2 : 2 ≤ a := hge a (by simp)
      have hb2 : 2 ≤ b := hge b (by simp)
      have hc2 : 2 ≤ c := hge c (by simp)
      have h1 : a + (b + (c + t.sum)) ≤ 5 := by simpa using hsum
      omega

/-- Positive non-solvable witness: $A_5$ is a $\mathrm{CP}_1$-group. -/
theorem isCP1_alternatingGroup_fin_five : IsCP1 (alternatingGroup (Fin 5)) := by
  refine ⟨inferInstance, fun g hg ↦ ?_⟩
  have hsum : g.1.cycleType.sum ≤ 5 := by simpa using g.1.sum_cycleType_le
  have hsign : (-1 : ℤˣ) ^ (g.1.cycleType.sum + g.1.cycleType.card) = 1 := by
    rw [← Equiv.Perm.sign_of_cycleType, Equiv.Perm.mem_alternatingGroup.mp g.2]
  have hct : g.1.cycleType = 0 ∨ g.1.cycleType = {2, 2} ∨ g.1.cycleType = {3} ∨
      g.1.cycleType = {5} := by
    rcases multiset_mem_of_sum_le_five_cp1 hsum
      (fun _ ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha) with h | h | h | h | h | h | h <;>
      rw [h] at hsign ⊢ <;> first | (simp; done) | (exfalso; revert hsign; decide)
  rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType]
  rcases hct with h | h | h | h
  · exfalso
    have hg1 : g.1 = 1 := Equiv.Perm.cycleType_eq_zero.mp h
    exact hg (Subtype.ext hg1)
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide

/-- Negative nilpotent witness: $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ is not a
$\mathrm{CP}_1$-group (it has elements of order $4$). -/
theorem not_isCP1_multiplicative_zmod_four : ¬ IsCP1 (Multiplicative (ZMod 4)) := by
  intro h
  have hp : (orderOf (Multiplicative.ofAdd (1 : ZMod 4))).Prime := h.prime_orderOf (by decide)
  have h4 : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  rw [h4] at hp
  exact absurd hp (by decide)

/-- Negative non-solvable witness: $A_6$ is not a $\mathrm{CP}_1$-group (the product of a $4$-cycle
and a disjoint transposition has order $4$). -/
theorem not_isCP1_alternatingGroup_fin_six : ¬ IsCP1 (alternatingGroup (Fin 6)) := by
  intro h
  let τ : Equiv.Perm (Fin 6) :=
    Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 4 5
  have hmem : τ ∈ alternatingGroup (Fin 6) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  let σ : alternatingGroup (Fin 6) := ⟨τ, hmem⟩
  have hne : σ ≠ 1 := fun h1 ↦ by
    have ht1 : τ = 1 := congrArg Subtype.val h1
    revert ht1; decide
  have hp : (orderOf σ).Prime := h.prime_orderOf hne
  have hpow4 : σ ^ 4 = 1 := Subtype.ext (by
    change τ ^ 4 = 1
    decide)
  have hpow2 : σ ^ 2 ≠ 1 := fun h2 ↦ by
    have ht2 : τ ^ 2 = 1 := congrArg Subtype.val h2
    revert ht2; decide
  have hdvd : orderOf σ ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one hpow4
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [hk] at hp; exact absurd hp (by decide)
  · rw [pow_one] at hk; rw [← hk, pow_orderOf_eq_one] at hpow2; exact hpow2 rfl
  · rw [hk] at hp; exact absurd hp (by decide)

end Witnesses

end Group
