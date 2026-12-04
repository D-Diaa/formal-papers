/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Finite.Hall.Basic
public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import PaperLib.GroupTheory.Finite.Hall.Solvable
public import PaperLib.GroupTheory.FiniteSimpleGroup.PraegerSimpleDiagonal
public import Mathlib.GroupTheory.Sylow

/-!
# Elementary Properties of Isolated Involutions for Glauberman's $Z^*$-Theorem

This module develops the elementary finite-group properties of an isolated involution
$t \in P \in \mathrm{Syl}_2(G)$ ($t \ne 1$, $t^2 = 1$, $t^G \cap P = \{t\}$):
1. $t \in Z(P)$, so $P \le C_G(t)$ and $[G : C_G(t)]$ is odd;
2. **Glauberman's odd-order lemma**: for every $g \in G$, $\mathrm{ord}(t \cdot g t g^{-1})$ is odd;
3. **Fusion in $C_G(t)$**: two elements of $C_G(t)$ are $G$-conjugate iff $C_G(t)$-conjugate;
4. **Subgroup heredity** of isolated involutions;
5. **$Z^*$-factorization**: if $[t, H] \le O_{2'}(H)$, then $H = O_{2'}(H) \cdot C_H(t)$.

## Main declarations

- `PraegerSocle.IsIsolatedInvolution`
- `PraegerSocle.IsIsolatedInvolution.odd_orderOf_mul_conj`
- `PraegerSocle.IsIsolatedInvolution.isConj_centralizer_iff`
- `PraegerSocle.IsIsolatedInvolution.subgroup`
- `PraegerSocle.exists_mul_mem_piCore_centralizer`
-/

public section

namespace PraegerSocle

export PaperLib.PraegerSocle (HasIsolatedInvolution)

section IsolatedInvolution

variable {G : Type*} [Group G]

/-- An involution $t$ in a Sylow $2$-subgroup $P$ of $G$ is **isolated** if $t^G \cap P = \{t\}$. -/
@[expose] def IsIsolatedInvolution (P : Sylow 2 G) (t : G) : Prop :=
  t ∈ P ∧ t ≠ 1 ∧ t * t = 1 ∧ ∀ g : G, g * t * g⁻¹ ∈ P → g * t * g⁻¹ = t

/-- `HasIsolatedInvolution G` is equivalent to the existence of `P` and `t` satisfying
`IsIsolatedInvolution P t`. -/
theorem hasIsolatedInvolution_iff :
    HasIsolatedInvolution G ↔ ∃ (P : Sylow 2 G) (t : G), IsIsolatedInvolution P t := Iff.rfl

/-- Dihedral conjugation identity for two involutions $t, u$ ($t^2 = u^2 = 1$):
$(t u)^{-k} u (t u)^k = u (t u)^{2k}$ for every $k : \mathbb{N}$. -/
theorem dihedral_conj_zpow_inv {t u : G} (ht : t * t = 1) (hu : u * u = 1) (k : ℕ) :
    ((t * u) ^ k)⁻¹ * u * (t * u) ^ k = u * (t * u) ^ (2 * k) := by
  have ht_inv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
  have hstep : (t * u)⁻¹ * u * (t * u) = u * (t * u) ^ 2 := by
    rw [mul_inv_rev, ht_inv, hu_inv, sq]
    group
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : (t * u) ^ (k + 1) = (t * u) ^ k * (t * u) := pow_succ (t * u) k
    have hinv : ((t * u) ^ (k + 1))⁻¹ = (t * u)⁻¹ * ((t * u) ^ k)⁻¹ := by
      rw [hpow, mul_inv_rev]
    have hcomm : (t * u) ^ (2 * k) * (t * u) = (t * u) * (t * u) ^ (2 * k) :=
      (Commute.refl (t * u)).pow_left (2 * k)
    calc ((t * u) ^ (k + 1))⁻¹ * u * (t * u) ^ (k + 1)
        = (t * u)⁻¹ * (((t * u) ^ k)⁻¹ * u * (t * u) ^ k) * (t * u) := by
          rw [hinv, hpow]; group
      _ = (t * u)⁻¹ * (u * (t * u) ^ (2 * k)) * (t * u) := by rw [ih]
      _ = (t * u)⁻¹ * u * ((t * u) ^ (2 * k) * (t * u)) := by simp only [mul_assoc]
      _ = (t * u)⁻¹ * u * ((t * u) * (t * u) ^ (2 * k)) := by rw [hcomm]
      _ = ((t * u)⁻¹ * u * (t * u)) * (t * u) ^ (2 * k) := by simp only [mul_assoc]
      _ = u * (t * u) ^ 2 * (t * u) ^ (2 * k) := by rw [hstep]
      _ = u * ((t * u) ^ 2 * (t * u) ^ (2 * k)) := by rw [mul_assoc]
      _ = u * (t * u) ^ (2 * (k + 1)) := by
          rw [← pow_add, show 2 + 2 * k = 2 * (k + 1) by omega]

/-- If $t, u$ are involutions and $(t u)^{2s + 1} = 1$, then $(t u)^{-s} u (t u)^s = t$. -/
theorem dihedral_conj_eq_of_pow_odd {t u : G} (ht : t * t = 1) (hu : u * u = 1) {s : ℕ}
    (hpow : (t * u) ^ (2 * s + 1) = 1) :
    ((t * u) ^ s)⁻¹ * u * (t * u) ^ s = t := by
  rw [dihedral_conj_zpow_inv ht hu s]
  calc u * (t * u) ^ (2 * s) = t * (t * u) * (t * u) ^ (2 * s) := by
        rw [← mul_assoc, ht, one_mul]
    _ = t * ((t * u) * (t * u) ^ (2 * s)) := by rw [mul_assoc]
    _ = t * (t * u) ^ (2 * s + 1) := by rw [pow_succ']
    _ = t := by rw [hpow, mul_one]

/-- An isolated involution $t \in P$ lies in the center of $P$. -/
theorem IsIsolatedInvolution.comm_of_mem_sylow {P : Sylow 2 G} {t : G}
    (ht : IsIsolatedInvolution P t) {p : G} (hp : p ∈ P) : p * t = t * p := by
  have hconj : p * t * p⁻¹ ∈ P := P.mul_mem (P.mul_mem hp ht.1) (P.inv_mem hp)
  have heq : p * t * p⁻¹ = t := ht.2.2.2 p hconj
  calc p * t = (p * t * p⁻¹) * p := by group
    _ = t * p := by rw [heq]

/-- An isolated involution's Sylow $2$-subgroup lies inside $C_G(t)$. -/
theorem IsIsolatedInvolution.sylow_le_centralizer {P : Sylow 2 G} {t : G}
    (ht : IsIsolatedInvolution P t) : (P : Subgroup G) ≤ Subgroup.centralizer {t} := by
  intro p hp
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst y
  exact (ht.comm_of_mem_sylow hp).symm

/-- For an isolated involution $t$, the index $[G : C_G(t)]$ is odd. -/
theorem IsIsolatedInvolution.odd_index_centralizer [Finite G] {P : Sylow 2 G} {t : G}
    (ht : IsIsolatedInvolution P t) : Odd (Subgroup.centralizer {t}).index := by
  have hdvd : (Subgroup.centralizer {t}).index ∣ (P : Subgroup G).index :=
    Subgroup.index_dvd_of_le ht.sylow_le_centralizer
  have hnot : ¬ 2 ∣ (Subgroup.centralizer {t}).index :=
    fun h2 ↦ P.not_dvd_index (dvd_trans h2 hdvd)
  exact Nat.odd_iff.mpr (by omega)

/-- **Glauberman's odd-order lemma**: if $t \in P \in \mathrm{Syl}_2(G)$ is an isolated
involution, then $\mathrm{ord}(t \cdot g t g^{-1})$ is odd for every $g \in G$. -/
theorem IsIsolatedInvolution.odd_orderOf_mul_conj [Finite G] {P : Sylow 2 G} {t : G}
    (ht : IsIsolatedInvolution P t) (g : G) : Odd (orderOf (t * (g * t * g⁻¹))) := by
  set u : G := g * t * g⁻¹
  have hu : u * u = 1 := by
    change (g * t * g⁻¹) * (g * t * g⁻¹) = 1
    calc (g * t * g⁻¹) * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
      _ = 1 := by rw [ht.2.2.1]; group
  have hpos : 0 < orderOf (t * u) := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
  by_contra hnotodd
  have heven : 2 ∣ orderOf (t * u) := by
    rw [Nat.odd_iff] at hnotodd; omega
  set m : ℕ := orderOf (t * u)
  set a : ℕ := m.factorization 2
  set r : ℕ := m / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ m := Nat.ordProj_dvd m 2
  have hm_eq : 2 ^ a * r = m := Nat.mul_div_cancel' h2a_dvd
  have ha_pos : 0 < a :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hpos.ne' heven
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0, mul_zero] at hm_eq; omega
  have hr_odd : Odd r := by
    have hndvd : ¬ 2 ∣ r := by
      intro h2r
      have hpow_dvd : 2 ^ (a + 1) ∣ m := by
        rw [← hm_eq, pow_succ]
        exact mul_dvd_mul_left (2 ^ a) h2r
      have hle : a + 1 ≤ a :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos.ne').mp hpow_dvd
      omega
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨s, hs⟩ := hr_odd
  set x : G := (t * u) ^ r
  have hx_ord : orderOf x = 2 ^ a := by
    dsimp only [x]
    have hr_dvd : r ∣ orderOf (t * u) := by
      change r ∣ m; rw [← hm_eq]; exact dvd_mul_left r (2 ^ a)
    rw [orderOf_pow_of_dvd hr_pos.ne' hr_dvd]
    exact Nat.div_eq_of_eq_mul_left hr_pos hm_eq.symm
  have hx_ne : x ≠ 1 := by
    intro hx1
    rw [hx1, orderOf_one] at hx_ord
    have h2 : 2 ≤ 2 ^ a := Nat.le_self_pow ha_pos.ne' 2
    omega
  have ht_inv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht.2.2.1
  have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
  have htx_inv : t * x * t = x⁻¹ := by
    have h1 : t * (t * u) * t = (t * u)⁻¹ := by
      rw [mul_inv_rev, ht_inv, hu_inv]
      calc t * (t * u) * t = (t * t) * u * t := by simp only [mul_assoc]
        _ = u * t := by rw [ht.2.2.1, one_mul]
    have hpow_conj : ∀ k : ℕ, t * (t * u) ^ k * t = ((t * u)⁻¹) ^ k := fun k ↦ by
      induction k with
      | zero => simpa using ht.2.2.1
      | succ k ih =>
        calc t * (t * u) ^ (k + 1) * t
            = (t * (t * u) ^ k * t) * (t * (t * u) * t) := by
              rw [pow_succ]
              calc t * ((t * u) ^ k * (t * u)) * t
                  = t * (t * u) ^ k * (t * t) * (t * u) * t := by rw [ht.2.2.1]; group
                _ = (t * (t * u) ^ k * t) * (t * (t * u) * t) := by group
          _ = ((t * u)⁻¹) ^ k * (t * u)⁻¹ := by rw [ih, h1]
          _ = ((t * u)⁻¹) ^ (k + 1) := (pow_succ _ _).symm
    dsimp only [x]
    rw [← inv_pow]
    exact hpow_conj r
  -- Construct the 2-subgroup S = ⟨t, x⟩ of order dividing 2^(a+1).
  let X : Subgroup G := Subgroup.zpowers x
  have hX_card : Nat.card X = 2 ^ a := by rw [Nat.card_zpowers, hx_ord]
  have hconj_xk : ∀ k : ℤ, t * x ^ k * t = (x ^ k)⁻¹ := fun k ↦ by
    have hconj_eq : t * x * t = (MulAut.conj t) x := by
      change t * x * t = t * x * t⁻¹; rw [ht_inv]
    have h1 : t * x ^ k * t = (t * x * t) ^ k := by
      calc t * x ^ k * t = t * x ^ k * t⁻¹ := by rw [ht_inv]
        _ = (MulAut.conj t) (x ^ k) := rfl
        _ = ((MulAut.conj t) x) ^ k := map_zpow _ _ _
        _ = (t * x * t) ^ k := by rw [hconj_eq]
    rw [h1, htx_inv, inv_zpow]
  have hconjX : ∀ w ∈ X, t * w * t ∈ X := by
    intro w hw
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    refine ⟨-k, ?_⟩
    dsimp only
    rw [zpow_neg, hconj_xk k]
  let S : Subgroup G := Subgroup.closure {t, x}
  have hS_eq : ∀ y ∈ S, y ∈ X ∨ t * y ∈ X := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · right; rw [ht.2.2.1]; exact X.one_mem
      · left; rw [Set.mem_singleton_iff.mp hz]; exact Subgroup.mem_zpowers x
    | one => left; exact X.one_mem
    | mul z₁ z₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂
      · left; exact X.mul_mem h₁ h₂
      · right
        have h1' := hconjX z₁ h₁
        have hmul : (t * z₁ * t) * (t * z₂) = t * (z₁ * z₂) := by
          calc (t * z₁ * t) * (t * z₂) = t * z₁ * (t * t) * z₂ := by group
            _ = t * (z₁ * z₂) := by rw [ht.2.2.1]; group
        rw [← hmul]; exact X.mul_mem h1' h₂
      · right
        have hmul : (t * z₁) * z₂ = t * (z₁ * z₂) := by group
        rw [← hmul]; exact X.mul_mem h₁ h₂
      · left
        have h1' := hconjX (t * z₁) h₁
        have hmul : (t * (t * z₁) * t) * (t * z₂) = z₁ * z₂ := by
          calc (t * (t * z₁) * t) * (t * z₂) = (t * t) * z₁ * (t * t) * z₂ := by group
            _ = z₁ * z₂ := by rw [ht.2.2.1]; group
        rw [← hmul]; exact X.mul_mem h1' h₂
    | inv z _ ih =>
      rcases ih with h | h
      · left; exact X.inv_mem h
      · right
        have hinv1 : (t * z)⁻¹ ∈ X := X.inv_mem h
        have hinv2 := hconjX (t * z)⁻¹ hinv1
        have heq : t * (t * z)⁻¹ * t = t * z⁻¹ := by
          rw [mul_inv_rev, ht_inv]
          calc t * (z⁻¹ * t) * t = t * z⁻¹ * (t * t) := by group
            _ = t * z⁻¹ := by rw [ht.2.2.1, mul_one]
        rwa [heq] at hinv2
  -- S is a 2-group.
  have hS2 : IsPGroup 2 S := by
    intro ⟨y, hy⟩
    rcases hS_eq y hy with hyX | htyX
    · obtain ⟨k, hk⟩ := (IsPGroup.of_card hX_card) ⟨y, hyX⟩
      exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩
    · refine ⟨1, Subtype.ext ?_⟩
      change y ^ (2 ^ 1) = 1
      rw [pow_one, sq]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp htyX
      have hy_eq : y = t * x ^ k := by
        calc y = t * (t * y) := by rw [← mul_assoc, ht.2.2.1, one_mul]
          _ = t * x ^ k := by rw [hk]
      rw [hy_eq]
      calc (t * x ^ k) * (t * x ^ k) = (t * x ^ k * t) * x ^ k := by group
        _ = (x ^ k)⁻¹ * x ^ k := by rw [hconj_xk k]
        _ = 1 := inv_mul_cancel _
  -- Both t and t * x lie in S, and t * x is conjugate to u = g * t * g⁻¹.
  have htS : t ∈ S := Subgroup.subset_closure (by simp)
  have hxS : x ∈ S := Subgroup.subset_closure (by simp)
  have htxS : t * x ∈ S := S.mul_mem htS hxS
  have htx_conj : (((t * u) ^ s)⁻¹ * g) * t * (((t * u) ^ s)⁻¹ * g)⁻¹ = t * x := by
    have h1 : (((t * u) ^ s)⁻¹ * g) * t * (((t * u) ^ s)⁻¹ * g)⁻¹ =
        ((t * u) ^ s)⁻¹ * u * (t * u) ^ s := by
      dsimp only [u]; group
    rw [h1, dihedral_conj_zpow_inv ht.2.2.1 hu s]
    have htu_eq : t * (t * u) = u := by rw [← mul_assoc, ht.2.2.1, one_mul]
    calc u * (t * u) ^ (2 * s) = t * (t * u) * (t * u) ^ (2 * s) := by rw [htu_eq]
      _ = t * ((t * u) * (t * u) ^ (2 * s)) := by rw [mul_assoc]
      _ = t * (t * u) ^ (2 * s + 1) := by rw [pow_succ']
      _ = t * x := by rw [← hs]
  obtain ⟨P', hSP'⟩ := hS2.exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G P' P
  have hmemP : ∀ y ∈ S, h * y * h⁻¹ ∈ P := by
    intro y hy
    have hy' : y ∈ P' := hSP' hy
    rw [← hh]
    exact ⟨y, hy', rfl⟩
  have h1 : h * t * h⁻¹ = t := ht.2.2.2 h (hmemP t htS)
  have h2 : h * (t * x) * h⁻¹ = t := by
    have hconj_eq : (h * (((t * u) ^ s)⁻¹ * g)) * t * (h * (((t * u) ^ s)⁻¹ * g))⁻¹ =
        h * (t * x) * h⁻¹ := by
      rw [← htx_conj]; group
    rw [← hconj_eq]
    exact ht.2.2.2 _ (hconj_eq ▸ hmemP (t * x) htxS)
  have htx_eq_t : t * x = t := (MulAut.conj h).injective (h2.trans h1.symm)
  exact hx_ne (mul_left_cancel (htx_eq_t.trans (mul_one t).symm))

/-- **Glauberman's $C_G(t)$-fusion lemma**: two elements of $C_G(t)$ are $G$-conjugate if and
only if they are $C_G(t)$-conjugate. -/
theorem IsIsolatedInvolution.isConj_centralizer_iff [Finite G] {P : Sylow 2 G} {t : G}
    (ht : IsIsolatedInvolution P t) (y₁ y₂ : Subgroup.centralizer ({t} : Set G)) :
    IsConj (y₁ : G) (y₂ : G) ↔ IsConj y₁ y₂ := by
  constructor
  · intro hconj
    obtain ⟨h, hh⟩ := isConj_iff.mp hconj
    set u : G := h * t * h⁻¹
    have hu : u * u = 1 := by
      calc (h * t * h⁻¹) * (h * t * h⁻¹) = h * (t * t) * h⁻¹ := by group
        _ = 1 := by rw [ht.2.2.1]; group
    obtain ⟨s, hs⟩ := ht.odd_orderOf_mul_conj h
    set w : G := ((t * u) ^ s)⁻¹
    have hw_conj : w * u * w⁻¹ = t := by
      dsimp only [w]
      rw [inv_inv]
      exact dihedral_conj_eq_of_pow_odd ht.2.2.1 hu (hs ▸ pow_orderOf_eq_one (t * u))
    have hy₂_t : t * (y₂ : G) = (y₂ : G) * t :=
      Subgroup.mem_centralizer_iff.mp y₂.2 t rfl
    have hy₁_t : t * (y₁ : G) = (y₁ : G) * t :=
      Subgroup.mem_centralizer_iff.mp y₁.2 t rfl
    have hy₂_u : u * (y₂ : G) = (y₂ : G) * u := by
      rw [← hh]
      calc (h * t * h⁻¹) * (h * (y₁ : G) * h⁻¹) = h * (t * (y₁ : G)) * h⁻¹ := by group
        _ = h * ((y₁ : G) * t) * h⁻¹ := by rw [hy₁_t]
        _ = (h * (y₁ : G) * h⁻¹) * (h * t * h⁻¹) := by group
    have hy₂_tu : (t * u) * (y₂ : G) = (y₂ : G) * (t * u) := by
      calc (t * u) * (y₂ : G) = t * (u * (y₂ : G)) := mul_assoc _ _ _
        _ = t * ((y₂ : G) * u) := by rw [hy₂_u]
        _ = (t * (y₂ : G)) * u := (mul_assoc _ _ _).symm
        _ = ((y₂ : G) * t) * u := by rw [hy₂_t]
        _ = (y₂ : G) * (t * u) := mul_assoc _ _ _
    have hy₂_w : w * (y₂ : G) = (y₂ : G) * w :=
      (Commute.pow_left hy₂_tu s).inv_left
    have hwh_mem : w * h ∈ Subgroup.centralizer ({t} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz; subst z
      have h1 : (w * h) * t * (w * h)⁻¹ = t := by
        calc (w * h) * t * (w * h)⁻¹ = w * (h * t * h⁻¹) * w⁻¹ := by group
          _ = t := hw_conj
      calc t * (w * h) = ((w * h) * t * (w * h)⁻¹) * (w * h) := by rw [h1]
        _ = (w * h) * t := by group
    refine isConj_iff.mpr ⟨⟨w * h, hwh_mem⟩, Subtype.ext ?_⟩
    change (w * h) * (y₁ : G) * (w * h)⁻¹ = (y₂ : G)
    calc (w * h) * (y₁ : G) * (w * h)⁻¹ = w * (h * (y₁ : G) * h⁻¹) * w⁻¹ := by group
      _ = w * (y₂ : G) * w⁻¹ := by rw [hh]
      _ = (y₂ : G) * w * w⁻¹ := by rw [hy₂_w]
      _ = (y₂ : G) := by group
  · intro hconj
    obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    exact isConj_iff.mpr ⟨c.1, congrArg Subtype.val hc⟩

/-- **Subgroup heredity**: if $t \in P \in \mathrm{Syl}_2(G)$ is isolated and $H \le G$ contains
$t$, then for any Sylow $2$-subgroup $Q$ of $H$ containing $\langle t, ht_H \rangle$, $t$ is an
isolated involution in $Q \le H$. -/
theorem IsIsolatedInvolution.subgroup [Finite G] {P : Sylow 2 G} {t : G}
    (ht : IsIsolatedInvolution P t) (H : Subgroup G) (htH : t ∈ H)
    (Q : Sylow 2 H) (htQ : (⟨t, htH⟩ : H) ∈ Q) :
    IsIsolatedInvolution Q ⟨t, htH⟩ := by
  refine ⟨htQ, fun h1 ↦ ht.2.1 (congrArg Subtype.val h1), Subtype.ext ht.2.2.1, fun g hgQ ↦ ?_⟩
  let Qmap : Subgroup G := (Q : Subgroup H).map H.subtype
  have hQ2 : IsPGroup 2 Qmap := Q.isPGroup.map H.subtype
  obtain ⟨P', hQP'⟩ := hQ2.exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G P' P
  have hmemP : ∀ y : H, y ∈ Q → h * y.1 * h⁻¹ ∈ P := by
    intro y hy
    rw [← hh]
    exact ⟨y.1, hQP' ⟨y, hy, rfl⟩, rfl⟩
  have h1 : h * t * h⁻¹ = t := ht.2.2.2 h (hmemP ⟨t, htH⟩ htQ)
  have h2 : h * (g.1 * t * g.1⁻¹) * h⁻¹ = t := by
    have hconj_eq : (h * g.1) * t * (h * g.1)⁻¹ = h * (g.1 * t * g.1⁻¹) * h⁻¹ := by group
    rw [← hconj_eq]
    exact ht.2.2.2 (h * g.1) (hconj_eq ▸ hmemP (g * ⟨t, htH⟩ * g⁻¹) hgQ)
  apply Subtype.ext
  change g.1 * t * g.1⁻¹ = t
  exact (MulAut.conj h).injective (h2.trans h1.symm)

/-- **$Z^*$-factorization**: if $t \in G$ is an involution such that $t \cdot h t h^{-1} \in
O_{2'}(G)$ for all $h \in G$, then every $h \in G$ factors as $h = n \cdot c$ with
$n \in O_{2'}(G)$ and $c \in C_G(t)$. -/
theorem exists_mul_mem_piCore_centralizer [Finite G] {t : G} (ht : t * t = 1)
    (hZ : ∀ h : G, t * (h * t * h⁻¹) ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G) (h : G) :
    ∃ n ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G, ∃ c ∈ Subgroup.centralizer ({t} : Set G),
      h = n * c := by
  set u : G := h * t * h⁻¹
  have hu : u * u = 1 := by
    calc (h * t * h⁻¹) * (h * t * h⁻¹) = h * (t * t) * h⁻¹ := by group
      _ = 1 := by rw [ht]; group
  have htu_mem : t * u ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G := hZ h
  have hpi := Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) G
  have htu_odd : Odd (orderOf (t * u)) := by
    have hndvd : ¬ 2 ∣ orderOf (t * u) := fun h2 ↦ by
      have hord : orderOf (⟨t * u, htu_mem⟩ : Subgroup.piCore ({2}ᶜ : Set ℕ) G) =
          orderOf (t * u) := (Subgroup.orderOf_coe _).symm
      exact hpi.mem_of_prime_dvd_orderOf Nat.prime_two (hord.symm ▸ h2) rfl
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨s, hs⟩ := htu_odd
  set w : G := ((t * u) ^ s)⁻¹
  have hw_mem : w ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G :=
    (Subgroup.piCore ({2}ᶜ : Set ℕ) G).inv_mem
      ((Subgroup.piCore ({2}ᶜ : Set ℕ) G).pow_mem htu_mem s)
  have hw_conj : w * u * w⁻¹ = t := by
    dsimp only [w]; rw [inv_inv]
    exact dihedral_conj_eq_of_pow_odd ht hu (hs ▸ pow_orderOf_eq_one (t * u))
  refine ⟨w⁻¹, (Subgroup.piCore ({2}ᶜ : Set ℕ) G).inv_mem hw_mem, w * h, ?_, by group⟩
  rw [Subgroup.mem_centralizer_iff]
  intro z hz
  rw [Set.mem_singleton_iff] at hz; subst z
  have h1 : (w * h) * t * (w * h)⁻¹ = t := by
    calc (w * h) * t * (w * h)⁻¹ = w * (h * t * h⁻¹) * w⁻¹ := by group
      _ = t := hw_conj
  calc t * (w * h) = ((w * h) * t * (w * h)⁻¹) * (w * h) := by rw [h1]
    _ = (w * h) * t := by group

end IsolatedInvolution

end PraegerSocle
