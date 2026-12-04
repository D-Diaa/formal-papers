/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import PaperLib.GroupTheory.Order.Spectrum
public import TauCeti.GroupTheory.TrivialIntersection

import TauCeti.GroupTheory.FrobeniusKernel
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Gruenberg–Kegel Prime Graphs and Involution Structure of Frobenius Groups

This module proves the fixed-point-free involution structure theorem for even-order Frobenius
complements, the Gruenberg–Kegel prime-graph disconnection theorem for finite Frobenius groups
and fixed-point-free semidirect products, and the exact involution count ($C_2$-count) of
even-order Frobenius groups by elementary, character-free methods.

For a single fixed-point-free involutory automorphism of a finite group, inversion and
commutativity are imported directly from `Mathlib.GroupTheory.FixedPointFree`
(`MonoidHom.FixedPointFree.coe_eq_inv_of_involutive` and
`MonoidHom.FixedPointFree.commute_all_of_involutive`).

## Main results

* `PaperLib.GroupTheory.OrderOfElement.existsUnique_involution_and_mem_center_of_fixedPointFree`:
  in any fixed-point-free action $\varphi : H \to \mathrm{Aut}(K)$ on a nontrivial finite
  group $K$, an involution $t \in H$ acts by inversion, forces $K$ to be abelian, is the unique
  involution of $H$, and lies in $Z(H)$.
* `PaperLib.GroupTheory.OrderOfElement.frobeniusComplement_involution_structure`: if $H \le G$
  is an even-order Frobenius complement with normal Frobenius kernel $K$ (`K.IsComplement' H`),
  then $K$ is abelian and $H$ contains a unique involution $t$, which lies in $Z(H)$ and acts on
  $K$ by conjugation as inversion.
* `PaperLib.GroupTheory.OrderOfElement.not_adj_primeGraph_of_dvd_index_of_dvd_card`: in a finite
  Frobenius group with complement $H$, no prime dividing $[G : H]$ is adjacent in
  `Monoid.primeGraph G` to any prime dividing $|H|$.
* `PaperLib.GroupTheory.OrderOfElement.gruenbergKegelGraph_frobeniusGroup_disconnected`: for any
  finite Frobenius group with complement $H$ (`TauCeti.IsFrobeniusComplement H`), the prime graph
  `Monoid.primeGraph G` is disconnected.
* `PaperLib.GroupTheory.OrderOfElement.gruenbergKegelGraph_semidirectProduct_disconnected`: for
  any fixed-point-free action $\varphi : H \to \mathrm{Aut}(K)$ between nontrivial finite
  groups $K$ and $H$, the prime graph of $K \rtimes_\varphi H$ is disconnected and $\pi(K)$ is
  disjoint from $\pi(H)$.
* `PaperLib.GroupTheory.OrderOfElement.natCard_involutions_frobeniusGroup_eq_index` and
  `PaperLib.GroupTheory.OrderOfElement.natCard_involutions_frobeniusGroup_eq_card_kernel`: in a
  finite Frobenius group with even-order complement $H$ and normal kernel $K$, the number of
  involutions in $G$ equals $[G : H] = |K|$.
* `PaperLib.GroupTheory.OrderOfElement.natCard_involutions_perm_fin_three`: concrete involution
  count $|\{g \in \mathrm{Sym}(3) : \mathrm{ord}(g) = 2\}| = 3$.

## References

* [D. Gorenstein, *Finite Groups*][Gorenstein1968] (2007), AMS Chelsea Publishing Series 301,
  ISBN 978-0-8218-4342-0.
* I. M. Isaacs, *Finite Group Theory* (2008), Graduate Studies in Mathematics **92**, American
  Mathematical Society, doi:10.1090/gsm/092.
* J. S. Williams, *Prime graph components of finite groups*, Journal of Algebra **69** (1981),
  no. 2, 487–513, doi:10.1016/0021-8693(81)90218-0.
* A. R. Camina, *Some conditions which almost characterize Frobenius groups*, Israel Journal of
  Mathematics **31** (1978), 153–160, doi:10.1007/bf02760546.
* D. Chillag and I. D. Macdonald, *Generalized Frobenius groups*, Israel Journal of Mathematics
  **47** (1984), 111–122, doi:10.1007/bf02760510.
-/

public section

namespace PaperLib.GroupTheory.OrderOfElement

/-! ### Section 1: Involutions in Even-Order Frobenius Complements -/

private lemma involutive_of_orderOf_eq_two {K H : Type*} [Group K] [Group H]
    {φ : H →* MulAut K} {s : H} (hs : orderOf s = 2) :
    Function.Involutive (φ s) := fun k ↦ by
  have hsq : s * s = 1 := by
    have : s ^ 2 = 1 := hs ▸ pow_orderOf_eq_one s
    simpa [sq] using this
  have hmul : φ s (φ s k) = φ (s * s) k := by rw [map_mul]; rfl
  rw [hmul, hsq, map_one]
  rfl

private lemma orderOf_conj_eq {G : Type*} [Group G] (a x : G) :
    orderOf (a * x * a⁻¹) = orderOf x :=
  MulEquiv.orderOf_eq (MulAut.conj a) x

/-- If $H$ acts on a nontrivial finite group $K$ via $\varphi : H \to \mathrm{Aut}(K)$ so that
every $h \neq 1$ acts fixed-point-freely, and $t \in H$ is an involution, then $\varphi(t)$ is
inversion on $K$, $K$ is abelian, $t$ is the unique involution of $H$, and $t \in Z(H)$. -/
theorem existsUnique_involution_and_mem_center_of_fixedPointFree {K H : Type*} [Group K]
    [Finite K] [Nontrivial K] [Group H] {φ : H →* MulAut K}
    (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h))
    {t : H} (ht : orderOf t = 2) :
    (∀ k : K, φ t k = k⁻¹) ∧
      IsMulCommutative K ∧
      (∀ s : H, orderOf s = 2 → s = t) ∧
      t ∈ Subgroup.center H := by
  have ht_ne : t ≠ 1 := fun h ↦ by rw [h, orderOf_one] at ht; omega
  have ht_sq : t * t = 1 := by
    have : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
    simpa [sq] using this
  have hinv_t : Function.Involutive (φ t) := involutive_of_orderOf_eq_two ht
  have hact_t : ∀ k : K, φ t k = k⁻¹ :=
    congrFun ((hfpf t ht_ne).coe_eq_inv_of_involutive hinv_t)
  have hcomm : IsMulCommutative K :=
    ⟨⟨fun x y ↦ (hfpf t ht_ne).commute_all_of_involutive hinv_t x y⟩⟩
  have huniq : ∀ s : H, orderOf s = 2 → s = t := fun s hs ↦ by
    have hs_ne : s ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hs; omega
    have hact_s : ∀ k : K, φ s k = k⁻¹ :=
      congrFun ((hfpf s hs_ne).coe_eq_inv_of_involutive (involutive_of_orderOf_eq_two hs))
    have hst_eq : s * t = 1 := by
      by_contra hne
      obtain ⟨k, hk⟩ := exists_ne (1 : K)
      have hfix : φ (s * t) k = k := by
        rw [map_mul]
        change φ s (φ t k) = k
        rw [hact_t, hact_s, inv_inv]
      exact hk (hfpf (s * t) hne k hfix)
    calc s = s * (t * t) := by rw [ht_sq, mul_one]
      _ = (s * t) * t := (mul_assoc s t t).symm
      _ = t := by rw [hst_eq, one_mul]
  have hcent : t ∈ Subgroup.center H := Subgroup.mem_center_iff.mpr fun g ↦ by
    have hconj_eq : g * t * g⁻¹ = t := huniq (g * t * g⁻¹) (by rw [orderOf_conj_eq, ht])
    calc g * t = (g * t * g⁻¹) * g := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = t * g := by rw [hconj_eq]
  exact ⟨hact_t, hcomm, huniq, hcent⟩

/-- In a fixed-point-free action $\varphi : H \to \mathrm{Aut}(K)$ on a finite group $K$, any
involution $t \in H$ acts on $K$ by inversion. -/
theorem apply_eq_inv_of_fixedPointFree_of_orderOf_eq_two {K H : Type*} [Group K] [Finite K]
    [Group H] {φ : H →* MulAut K} (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h))
    {t : H} (ht : orderOf t = 2) (k : K) :
    φ t k = k⁻¹ := by
  have ht_ne : t ≠ 1 := fun h ↦ by rw [h, orderOf_one] at ht; omega
  exact congrFun ((hfpf t ht_ne).coe_eq_inv_of_involutive (involutive_of_orderOf_eq_two ht)) k

/-- If a finite group $K$ admits a fixed-point-free action by a group $H$ containing an
involution, then $K$ is abelian. -/
theorem isMulCommutative_of_fixedPointFree_of_orderOf_eq_two {K H : Type*} [Group K] [Finite K]
    [Group H] {φ : H →* MulAut K} (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h))
    {t : H} (ht : orderOf t = 2) :
    IsMulCommutative K := by
  have ht_ne : t ≠ 1 := fun h ↦ by rw [h, orderOf_one] at ht; omega
  have hinv_t : Function.Involutive (φ t) := involutive_of_orderOf_eq_two ht
  exact ⟨⟨fun x y ↦ (hfpf t ht_ne).commute_all_of_involutive hinv_t x y⟩⟩

/-- In a fixed-point-free action $\varphi : H \to \mathrm{Aut}(K)$ on a nontrivial finite group
$K$, $H$ contains at most one involution. -/
theorem eq_of_orderOf_eq_two_of_fixedPointFree {K H : Type*} [Group K] [Finite K] [Nontrivial K]
    [Group H] {φ : H →* MulAut K} (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h))
    {t s : H} (ht : orderOf t = 2) (hs : orderOf s = 2) :
    s = t :=
  (existsUnique_involution_and_mem_center_of_fixedPointFree hfpf ht).2.2.1 s hs

/-- In a fixed-point-free action $\varphi : H \to \mathrm{Aut}(K)$ on a nontrivial finite group
$K$, any involution of $H$ lies in the center $Z(H)$. -/
theorem mem_center_of_orderOf_eq_two_of_fixedPointFree {K H : Type*} [Group K] [Finite K]
    [Nontrivial K] [Group H] {φ : H →* MulAut K}
    (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h))
    {t : H} (ht : orderOf t = 2) :
    t ∈ Subgroup.center H :=
  (existsUnique_involution_and_mem_center_of_fixedPointFree hfpf ht).2.2.2

/-- In a finite Frobenius group with Frobenius complement $H$ of even order and normal Frobenius
kernel $K$ (`K.IsComplement' H`), the kernel $K$ is abelian, and $H$ contains a unique
involution $t$, which lies in $Z(H)$ and acts on $K$ by conjugation via $t k t^{-1} = k^{-1}$. -/
theorem frobeniusComplement_involution_structure {G : Type*} [Group G] [Finite G]
    {K H : Subgroup G} [K.Normal] (hKH : K.IsComplement' H)
    (hH : TauCeti.IsFrobeniusComplement H) (heven : 2 ∣ Nat.card H) :
    IsMulCommutative K ∧
      ∃ t : H, orderOf t = 2 ∧ (∀ s : H, orderOf s = 2 → s = t) ∧ t ∈ Subgroup.center H ∧
        ∀ k ∈ K, (t : G) * k * (t : G)⁻¹ = k⁻¹ := by
  have hK_coe : (K : Set G) = TauCeti.frobeniusKernel H :=
    hH.isTISubgroup.coe_eq_frobeniusKernel_of_isComplement' hKH
  have hK_ne : K ≠ ⊥ := fun hbot ↦ by
    have hH_top : H = ⊤ := eq_top_iff.mpr fun g _ ↦ by
      obtain ⟨⟨k, h⟩, hkh⟩ := hKH.2 g
      have hk1 : (k : G) = 1 := Subgroup.mem_bot.mp (hbot ▸ k.2)
      have hge : (h : G) = g := by simpa [hk1] using hkh
      exact hge ▸ h.2
    exact hH.ne_top hH_top
  have : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hK_ne
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype H := Fintype.ofFinite H
  have h2card : 2 ∣ Fintype.card H := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 h2card
  let φ : H →* MulAut K := (MulAut.conjNormal (H := K)).comp H.subtype
  have hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h) := fun h hh k hk ↦ by
    by_contra hk1
    have hconj : (h : G) * (k : G) * (h : G)⁻¹ = (k : G) := by
      simpa [φ, MulAut.conjNormal_apply] using congrArg Subtype.val hk
    have hk_in : (k : G) ∈ TauCeti.frobeniusKernel H := hK_coe ▸ k.2
    exact TauCeti.IsTISubgroup.conj_ne_self_of_mem_frobeniusKernel hH.isTISubgroup
      h.2 (fun h1 ↦ hh (Subtype.ext h1)) hk_in (fun h1 ↦ hk1 (Subtype.ext h1)) hconj
  obtain ⟨hact, hcomm, huniq, hcent⟩ :=
    existsUnique_involution_and_mem_center_of_fixedPointFree hfpf ht
  refine ⟨hcomm, t, ht, huniq, hcent, fun k hk ↦ ?_⟩
  simpa [φ, MulAut.conjNormal_apply] using congrArg Subtype.val (hact ⟨k, hk⟩)

/-- In a finite Frobenius group with even-order Frobenius complement $H$ and normal Frobenius
kernel $K$ (`K.IsComplement' H`), the kernel $K$ is abelian. -/
theorem isMulCommutative_frobeniusKernel_of_even_card {G : Type*} [Group G] [Finite G]
    {K H : Subgroup G} [K.Normal] (hKH : K.IsComplement' H)
    (hH : TauCeti.IsFrobeniusComplement H) (heven : 2 ∣ Nat.card H) :
    IsMulCommutative K :=
  (frobeniusComplement_involution_structure hKH hH heven).1

/-- An even-order Frobenius complement $H$ in a finite Frobenius group with normal Frobenius
kernel $K$ (`K.IsComplement' H`) contains a unique involution. -/
theorem existsUnique_involution_frobeniusComplement {G : Type*} [Group G] [Finite G]
    {K H : Subgroup G} [K.Normal] (hKH : K.IsComplement' H)
    (hH : TauCeti.IsFrobeniusComplement H) (heven : 2 ∣ Nat.card H) :
    ∃! t : H, orderOf t = 2 := by
  obtain ⟨_, t, ht, huniq, _, _⟩ := frobeniusComplement_involution_structure hKH hH heven
  exact ⟨t, ht, huniq⟩

/-! ### Section 2: Gruenberg–Kegel Prime Graph Disconnection for Frobenius Groups -/

private theorem exists_conj_mem_of_prime_dvd_card_of_coprime_index {G : Type*} [Group G]
    [Finite G] {H : Subgroup G} (hcop : Nat.Coprime (Nat.card H) H.index)
    {q : ℕ} (hq : q.Prime) {y : G} (hy : orderOf y = q) :
    q ∣ Nat.card H → ∃ a : G, a * y * a⁻¹ ∈ H := by
  intro hqH
  have : Fact q.Prime := ⟨hq⟩
  have : Fintype G := Fintype.ofFinite G
  have : Fintype H := Fintype.ofFinite H
  have hy_pgrp : IsPGroup q (Subgroup.zpowers y) := by
    rw [IsPGroup.iff_card]
    refine ⟨1, ?_⟩
    rw [Nat.card_zpowers, hy, pow_one]
  obtain ⟨P, hP⟩ := hy_pgrp.exists_le_sylow
  obtain ⟨QH⟩ := (inferInstance : Nonempty (Sylow q H))
  let Q : Subgroup G := QH.toSubgroup.map H.subtype
  have hQ_pgrp : IsPGroup q Q := QH.isPGroup.map H.subtype
  have hQ_card : Nat.card Q = Nat.card QH :=
    Subgroup.card_map_of_injective H.subtype_injective
  have hcard_G : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
  have hfac_G : (Nat.card G).factorization q = (Nat.card H).factorization q := by
    have hH0 : Nat.card H ≠ 0 := Nat.card_pos.ne'
    have hI0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    rw [← hcard_G, Nat.factorization_mul hH0 hI0, Finsupp.add_apply]
    have hnot : ¬ q ∣ H.index := fun hqI ↦
      hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqH hqI)
    rw [Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
  obtain ⟨P', hQP'⟩ := hQ_pgrp.exists_le_sylow
  have hcard_eq : Nat.card Q = Nat.card P' := by
    rw [hQ_card, QH.card_eq_multiplicity, P'.card_eq_multiplicity, hfac_G]
  have hQ_eq : Q = P'.toSubgroup :=
    Subgroup.eq_of_le_of_card_ge hQP' hcard_eq.ge
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G P P'
  refine ⟨a, ?_⟩
  have hyP : y ∈ (P : Subgroup G) := hP (Subgroup.mem_zpowers y)
  have hayP' : a * y * a⁻¹ ∈ (P' : Subgroup G) := by
    rw [← ha]
    exact ⟨y, hyP, rfl⟩
  rw [← hQ_eq] at hayP'
  obtain ⟨x, _, hx⟩ := hayP'
  exact hx ▸ x.2

/-- In a finite Frobenius group with complement $H$, no prime dividing $[G : H]$ is adjacent in
`Monoid.primeGraph G` to any prime dividing $|H|$. -/
theorem not_adj_primeGraph_of_dvd_index_of_dvd_card {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : TauCeti.IsFrobeniusComplement H)
    {u v : Monoid.primeSpectrum G} (hu : (u : ℕ) ∣ H.index) (hv : (v : ℕ) ∣ Nat.card H) :
    ¬ (Monoid.primeGraph G).Adj u v := by
  intro hadj
  have hp : (u : ℕ).Prime := (Monoid.mem_primeSpectrum_iff.mp u.2).2
  have hq : (v : ℕ).Prime := (Monoid.mem_primeSpectrum_iff.mp v.2).2
  have hcop : Nat.Coprime (Nat.card H) H.index := hH.isTISubgroup.coprime_card_index
  obtain ⟨_, g, _, hg⟩ := Monoid.primeGraph_adj_iff.mp hadj
  -- Step 1: Extract commuting elements `x`, `y` of orders `u`, `v` from `g` of order `u * v`.
  set x : G := g ^ (v : ℕ)
  set y : G := g ^ (u : ℕ)
  have hx_ord : orderOf x = (u : ℕ) := by
    rw [orderOf_pow, hg]
    have hgq : Nat.gcd ((u : ℕ) * (v : ℕ)) (v : ℕ) = (v : ℕ) := Nat.gcd_eq_right (dvd_mul_left _ _)
    rw [hgq, Nat.mul_div_cancel _ hq.pos]
  have hy_ord : orderOf y = (v : ℕ) := by
    rw [orderOf_pow, hg]
    have hgp : Nat.gcd ((u : ℕ) * (v : ℕ)) (u : ℕ) = (u : ℕ) := Nat.gcd_eq_right (dvd_mul_right _ _)
    rw [hgp, Nat.mul_div_cancel_left _ hp.pos]
  have hcomm : x * y = y * x := by
    change g ^ (v : ℕ) * g ^ (u : ℕ) = g ^ (u : ℕ) * g ^ (v : ℕ)
    rw [← pow_add, ← pow_add, add_comm]
  -- Step 2: Conjugate `y` into `H` via Sylow theory; TI property forces `a * x * a⁻¹ ∈ H`.
  obtain ⟨a, hay⟩ := exists_conj_mem_of_prime_dvd_card_of_coprime_index hcop hq hy_ord hv
  have hay_ne : a * y * a⁻¹ ≠ 1 := fun h1 ↦ by
    have : y = 1 := by simpa [mul_assoc] using congrArg (fun z ↦ a⁻¹ * z * a) h1
    rw [this, orderOf_one] at hy_ord
    exact hq.ne_one hy_ord.symm
  have hax_cent : a * x * a⁻¹ ∈ Subgroup.centralizer ({a * y * a⁻¹} : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    calc a * y * a⁻¹ * (a * x * a⁻¹) = a * (y * x) * a⁻¹ := by simp [mul_assoc]
      _ = a * (x * y) * a⁻¹ := by rw [hcomm]
      _ = a * x * a⁻¹ * (a * y * a⁻¹) := by simp [mul_assoc]
  have hax_H : a * x * a⁻¹ ∈ H :=
    hH.isTISubgroup.centralizer_singleton_le hay hay_ne hax_cent
  have hax_ord : orderOf (⟨a * x * a⁻¹, hax_H⟩ : H) = (u : ℕ) := by
    rw [Subgroup.orderOf_mk, orderOf_conj_eq, hx_ord]
  have huH : (u : ℕ) ∣ Nat.card H := hax_ord ▸ orderOf_dvd_natCard (⟨a * x * a⁻¹, hax_H⟩ : H)
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd huH hu)

/-- **Gruenberg–Kegel prime-graph disconnection for Frobenius groups**: the Gruenberg–Kegel prime
graph `Monoid.primeGraph G` of every finite Frobenius group is disconnected. -/
theorem gruenbergKegelGraph_frobeniusGroup_disconnected {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : TauCeti.IsFrobeniusComplement H) :
    ¬ (Monoid.primeGraph G).Connected := by
  have hcop : Nat.Coprime (Nat.card H) H.index := hH.isTISubgroup.coprime_card_index
  have hcard : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
  have hH_gt : 1 < Nat.card H := by
    have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hH.ne_bot
    exact Finite.one_lt_card
  have hI_gt : 1 < H.index := by
    have hne1 : H.index ≠ 1 := fun h1 ↦ hH.ne_top (Subgroup.index_eq_one.mp h1)
    have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    omega
  let p : ℕ := H.index.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_I : p ∣ H.index := Nat.minFac_dvd H.index
  have hp_mem : p ∈ Monoid.primeSpectrum G :=
    Group.mem_primeSpectrum_iff_dvd_natCard.mpr
      ⟨hp_prime, hcard ▸ hp_dvd_I.trans (dvd_mul_left _ _)⟩
  let q : ℕ := (Nat.card H).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_H : q ∣ Nat.card H := Nat.minFac_dvd (Nat.card H)
  have hq_mem : q ∈ Monoid.primeSpectrum G :=
    Group.mem_primeSpectrum_iff_dvd_natCard.mpr
      ⟨hq_prime, hcard ▸ hq_dvd_H.trans (dvd_mul_right _ _)⟩
  intro hconn
  obtain ⟨w⟩ := hconn ⟨p, hp_mem⟩ ⟨q, hq_mem⟩
  have hstay : ∀ {a b : Monoid.primeSpectrum G}, (Monoid.primeGraph G).Walk a b →
      (a : ℕ) ∣ H.index → (b : ℕ) ∣ H.index := by
    intro a b walk
    induction walk with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hxI
      have hy_prime : (y : ℕ).Prime := (Monoid.mem_primeSpectrum_iff.mp y.2).2
      have hyG : (y : ℕ) ∣ Nat.card G := (Group.mem_primeSpectrum_iff_dvd_natCard.mp y.2).2
      rcases hy_prime.dvd_mul.mp (hcard.symm ▸ hyG) with hyH | hyI
      · exact (not_adj_primeGraph_of_dvd_index_of_dvd_card hH hxI hyH hxy).elim
      · exact ih hyI
  have hqI : q ∣ H.index := hstay w hp_dvd_I
  exact hq_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hq_dvd_H hqI)

private theorem isComplement'_inl_inr_semidirect {K H : Type*} [Group K] [Group H]
    {φ : H →* MulAut K} :
    (SemidirectProduct.inl : K →* K ⋊[φ] H).range.IsComplement'
      (SemidirectProduct.inr : H →* K ⋊[φ] H).range := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    rintro g ⟨k, rfl⟩ ⟨h, hEq⟩
    have h1 : k = 1 := by simpa using congrArg SemidirectProduct.left hEq.symm
    simp [h1]
  · ext g
    simp only [Set.mem_mul, SetLike.mem_coe, Set.mem_univ, iff_true]
    refine ⟨SemidirectProduct.inl g.left, ⟨g.left, rfl⟩,
      SemidirectProduct.inr g.right, ⟨g.right, rfl⟩, ?_⟩
    ext <;> simp

private theorem isFrobeniusComplement_semidirectProduct_inr {K H : Type*} [Group K] [Group H]
    [Nontrivial K] [Nontrivial H] {φ : H →* MulAut K}
    (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h)) :
    TauCeti.IsFrobeniusComplement (SemidirectProduct.inr : H →* K ⋊[φ] H).range := by
  let N : Subgroup (K ⋊[φ] H) := (SemidirectProduct.inl : K →* K ⋊[φ] H).range
  let R : Subgroup (K ⋊[φ] H) := (SemidirectProduct.inr : H →* K ⋊[φ] H).range
  have : N.Normal := ⟨fun x ⟨k, hk⟩ g ↦ by
    refine ⟨g.left * φ g.right k * g.left⁻¹, ?_⟩
    rw [← hk]
    ext
    · simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, mul_assoc]
    · simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right]⟩
  have hR_ne_bot : R ≠ ⊥ := fun hbot ↦ by
    obtain ⟨h, hh⟩ := exists_ne (1 : H)
    have hmem : SemidirectProduct.inr h ∈ (⊥ : Subgroup (K ⋊[φ] H)) := hbot ▸ ⟨h, rfl⟩
    exact hh (SemidirectProduct.inr_injective (by simpa [Subgroup.mem_bot] using hmem))
  have hR_ne_top : R ≠ ⊤ := fun htop ↦ by
    obtain ⟨k, hk⟩ := exists_ne (1 : K)
    obtain ⟨h, hh⟩ : SemidirectProduct.inl k ∈ R := htop.symm ▸ Subgroup.mem_top _
    exact hk (by simpa using congrArg SemidirectProduct.left hh.symm)
  refine TauCeti.isFrobeniusComplement_of_isComplement'_of_fixedPointFree
    (isComplement'_inl_inr_semidirect (φ := φ)) hR_ne_bot hR_ne_top fun r hr n hn ↦ ?_
  obtain ⟨h, hh⟩ := r.2
  obtain ⟨k, hk⟩ := n.2
  have hh1 : h ≠ 1 := fun h0 ↦ hr (Subtype.ext (by simp [← hh, h0]))
  have hconj_val : (r : K ⋊[φ] H) * (n : K ⋊[φ] H) * (r : K ⋊[φ] H)⁻¹ = (n : K ⋊[φ] H) :=
    congrArg Subtype.val hn
  rw [← hh, ← hk] at hconj_val
  have hleft : φ h k = k := by
    simpa [SemidirectProduct.mul_left, SemidirectProduct.inv_left] using
      congrArg SemidirectProduct.left hconj_val
  exact Subtype.ext (by simp [← hk, hfpf h hh1 k hleft])

/-- For any fixed-point-free action $\varphi : H \to \mathrm{Aut}(K)$ between nontrivial finite
groups $K$ and $H$, the Gruenberg–Kegel prime graph of $K \rtimes_\varphi H$ is disconnected and
the prime spectra $\pi(K)$ and $\pi(H)$ are disjoint. -/
theorem gruenbergKegelGraph_semidirectProduct_disconnected {K H : Type*} [Group K] [Group H]
    [Finite K] [Finite H] [Nontrivial K] [Nontrivial H] {φ : H →* MulAut K}
    (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h)) :
    ¬ (Monoid.primeGraph (K ⋊[φ] H)).Connected ∧
      Disjoint (Monoid.primeSpectrum K) (Monoid.primeSpectrum H) := by
  have : Finite (K ⋊[φ] H) := Finite.of_equiv (K × H) SemidirectProduct.equivProd.symm
  have hH := isFrobeniusComplement_semidirectProduct_inr hfpf
  refine ⟨gruenbergKegelGraph_frobeniusGroup_disconnected hH, ?_⟩
  have hcop := hH.isTISubgroup.coprime_card_index
  have hcard_R : Nat.card (SemidirectProduct.inr : H →* K ⋊[φ] H).range = Nat.card H :=
    Nat.card_range_of_injective SemidirectProduct.inr_injective
  have hcard_prod : Nat.card (K ⋊[φ] H) = Nat.card K * Nat.card H := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
  have hidx_K : (SemidirectProduct.inr : H →* K ⋊[φ] H).range.index = Nat.card K := by
    have hmul := Subgroup.card_mul_index (SemidirectProduct.inr : H →* K ⋊[φ] H).range
    rw [hcard_R, hcard_prod, mul_comm (Nat.card K)] at hmul
    exact mul_left_cancel₀ Nat.card_pos.ne' hmul
  rw [hcard_R, hidx_K] at hcop
  rw [Set.disjoint_left]
  intro p hpK hpH
  rw [Group.mem_primeSpectrum_iff_dvd_natCard] at hpK hpH
  exact hpK.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpH.2 hpK.2)

/-! ### Section 3: Exact Involution Count ($C_2$-Count) in Even-Order Frobenius Groups -/

/-- **Exact involution count ($C_2$-count) in even-order Frobenius groups**: if $G$ is a finite
Frobenius group with even-order Frobenius complement $H$ and normal Frobenius kernel $K$
(`K.IsComplement' H`), then every involution of $G$ is conjugate to the unique involution of $H$
and the number of involutions in $G$ equals the index $[G : H]$. -/
theorem natCard_involutions_frobeniusGroup_eq_index {G : Type*} [Group G] [Finite G]
    {K H : Subgroup G} [K.Normal] (hKH : K.IsComplement' H)
    (hH : TauCeti.IsFrobeniusComplement H) (heven : 2 ∣ Nat.card H) :
    Nat.card {g : G // orderOf g = 2} = H.index := by
  obtain ⟨_, t, ht_ord, ht_uniq, ht_cent, _⟩ :=
    frobeniusComplement_involution_structure hKH hH heven
  have ht_ordG : orderOf (t : G) = 2 := by
    simpa [Subgroup.orderOf_coe] using ht_ord
  have ht_ne : (t : G) ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at ht_ordG; omega
  -- Step 1: Descend `a ↦ a * t * a⁻¹` to a well-defined map `G ⧸ H → {g // orderOf g = 2}`.
  let conjVal : G → {g : G // orderOf g = 2} := fun a ↦
    ⟨a * (t : G) * a⁻¹, by rw [orderOf_conj_eq, ht_ordG]⟩
  have hwd : ∀ a b : G, (QuotientGroup.leftRel H) a b → conjVal a = conjVal b := by
    intro a b hab
    have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have hcomm : (⟨a⁻¹ * b, hmem⟩ : H) * t = t * ⟨a⁻¹ * b, hmem⟩ :=
      (Subgroup.mem_center_iff.mp ht_cent) ⟨a⁻¹ * b, hmem⟩
    have hcommG : (a⁻¹ * b) * (t : G) = (t : G) * (a⁻¹ * b) := congrArg Subtype.val hcomm
    apply Subtype.ext
    change a * (t : G) * a⁻¹ = b * (t : G) * b⁻¹
    have hbt : b * (t : G) = a * (t : G) * (a⁻¹ * b) := by
      calc b * (t : G) = a * ((a⁻¹ * b) * (t : G)) := by simp [mul_assoc]
        _ = a * ((t : G) * (a⁻¹ * b)) := by rw [hcommG]
        _ = a * (t : G) * (a⁻¹ * b) := by simp [mul_assoc]
    calc a * (t : G) * a⁻¹ = a * (t : G) * (a⁻¹ * b) * b⁻¹ := by simp [mul_assoc]
      _ = b * (t : G) * b⁻¹ := by rw [← hbt]
  let f : G ⧸ H → {g : G // orderOf g = 2} := Quotient.lift conjVal hwd
  -- Step 2: Injectivity via the trivial-intersection centralizer property of `H`.
  have hfinj : Function.Injective f := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ ?_) hq
    have hval : a * (t : G) * a⁻¹ = b * (t : G) * b⁻¹ := congrArg Subtype.val hab
    have hcent : a⁻¹ * b ∈ Subgroup.centralizer ({(t : G)} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      have h1 : (t : G) * (a⁻¹ * b) = a⁻¹ * (a * (t : G) * a⁻¹) * b := by simp [mul_assoc]
      rw [h1, hval]
      simp [mul_assoc]
    exact QuotientGroup.eq.mpr (hH.isTISubgroup.centralizer_singleton_le t.2 ht_ne hcent)
  -- Step 3: Surjectivity by conjugating any involution into `H` via Sylow theory.
  have hfsurj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := exists_conj_mem_of_prime_dvd_card_of_coprime_index
      hH.isTISubgroup.coprime_card_index Nat.prime_two hg heven
    let s : H := ⟨a * g * a⁻¹, ha⟩
    have hs_ord : orderOf s = 2 := by
      rw [Subgroup.orderOf_mk, orderOf_conj_eq, hg]
    have hag : a * g * a⁻¹ = (t : G) := congrArg Subtype.val (ht_uniq s hs_ord)
    refine ⟨QuotientGroup.mk a⁻¹, Subtype.ext ?_⟩
    change a⁻¹ * (t : G) * (a⁻¹)⁻¹ = g
    rw [← hag, inv_inv]
    simp [mul_assoc]
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hfinj, hfsurj⟩).symm]
  rfl

/-- In a finite Frobenius group with even-order Frobenius complement $H$ and normal Frobenius
kernel $K$ (`K.IsComplement' H`), the number of involutions in $G$ equals $|K|$. -/
theorem natCard_involutions_frobeniusGroup_eq_card_kernel {G : Type*} [Group G] [Finite G]
    {K H : Subgroup G} [K.Normal] (hKH : K.IsComplement' H)
    (hH : TauCeti.IsFrobeniusComplement H) (heven : 2 ∣ Nat.card H) :
    Nat.card {g : G // orderOf g = 2} = Nat.card K := by
  rw [natCard_involutions_frobeniusGroup_eq_index hKH hH heven]
  have hmul : Nat.card H * Nat.card K = Nat.card G := by
    rw [mul_comm]
    exact hKH.card_mul_card
  exact mul_left_cancel₀ Nat.card_pos.ne' ((Subgroup.card_mul_index H).trans hmul.symm)

/-! ### Section 4: Concrete Application on $\mathrm{Sym}(3)$ -/

example :
    TauCeti.IsFrobeniusComplement (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)) ∧
      Monoid.primeSpectrum (Equiv.Perm (Fin 3)) = {2, 3} ∧
      ¬ (Monoid.primeGraph (Equiv.Perm (Fin 3))).Connected := by
  have hFrob := TauCeti.isFrobeniusComplement_stabilizer_perm_fin_three (0 : Fin 3)
  exact ⟨hFrob, primeSpectrum_perm_fin_three, gruenbergKegelGraph_frobeniusGroup_disconnected hFrob⟩

/-- Concrete involution count on $\mathrm{Sym}(3)$: $\mathrm{Sym}(3)$ has exactly $3$
involutions, matching the index $[S_3 : \mathrm{Stab}_{S_3}(0)] = 3$. -/
theorem natCard_involutions_perm_fin_three :
    Nat.card {g : Equiv.Perm (Fin 3) // orderOf g = 2} = 3 := by
  let H : Subgroup (Equiv.Perm (Fin 3)) := MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
  have hH : TauCeti.IsFrobeniusComplement H :=
    TauCeti.isFrobeniusComplement_stabilizer_perm_fin_three (0 : Fin 3)
  let K : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  have hKH : K.IsComplement' H := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      intro σ hσK hσH
      have h0 : σ 0 = 0 := hσH
      have hsign : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp hσK
      have hdec : ∀ τ : Equiv.Perm (Fin 3), τ 0 = 0 → Equiv.Perm.sign τ = 1 → τ = 1 := by decide
      exact hdec σ h0 hsign
    · ext σ
      simp only [Set.mem_mul, SetLike.mem_coe, Set.mem_univ, iff_true]
      by_cases hs : Equiv.Perm.sign σ = 1
      · exact ⟨σ, Equiv.Perm.mem_alternatingGroup.mpr hs, 1, H.one_mem, mul_one σ⟩
      · let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        have hτH : τ ∈ H := by decide
        have hστ : σ * τ ∈ K := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul]
          have hτs : Equiv.Perm.sign τ = -1 := by decide
          have hσs : Equiv.Perm.sign σ = -1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
            · exact (hs h1).elim
            · exact hm1
          rw [hσs, hτs]
          rfl
        refine ⟨σ * τ, hστ, τ, hτH, ?_⟩
        have hτsq : τ * τ = 1 := by decide
        rw [mul_assoc, hτsq, mul_one]
  have hcardH : Nat.card H = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hidx : H.index = 3 := by
    have hmul := Subgroup.card_mul_index H
    have hG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hcardH, hG] at hmul
    omega
  rw [natCard_involutions_frobeniusGroup_eq_index hKH hH (hcardH ▸ dvd_rfl), hidx]

end PaperLib.GroupTheory.OrderOfElement

end
