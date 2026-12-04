/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.FiniteSimpleGroup.BrauerSuzukiRep
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# The Brauer-Suzuki Theorem for Generalized Quaternion Sylow $2$-Subgroups ($|P| \ge 16$)

This file proves `PraegerSocle.brauer_suzuki_large`: no finite group $G$ with
$\langle t^G \rangle = G$, an isolated involution $t \in P$, and generalized quaternion Sylow
$2$-subgroup $P \cong Q_{2^{m+1}}$ ($m \ge 3$) can exist.

The proof proceeds in three steps:
1. `large_local_surjection`: for an order-$4$ rotation $x \in P$ ($x^2 = t$), $M = C_G(x)$ has
   cyclic Sylow $2$-subgroup $A$ of order $2^m$, hence $M = K \rtimes A$; the index-$2$ normalizer
   $N = N_G(\langle x \rangle) = K \rtimes P$ surjects onto $Q_{2^{m-1}}$ with $M$ mapping onto
   rotations, and $S_4 = \{g \in M \mid 4 \mid \mathrm{ord}(g)\}$ is a TI-set with normalizer $N$.
2. `large_induced_virtual_character`: inflating $\theta = \lambda_0 + \lambda_1 - \psi_2$ from
   $Q_{2^{m-1}}$ to $N$ and inducing to $G$ yields a virtual character $\theta^G$ of norm $3$,
   trivial multiplicity $1$, vanishing on all elements whose order is not divisible by $4$.
3. `large_virtual_character_contradiction`: expanding $\theta^G = 1_G + \varepsilon_1 \chi_1 +
   \varepsilon_2 \chi_2$ and combining $\theta^G(1) = \theta^G(t) = 0$ with the class-sum square
   identity forces $\chi_i(t) = \chi_i(1)$ for a non-trivial irreducible character, contradicting
   $\langle t^G \rangle = G$.
-/

public section

namespace PraegerSocle

open scoped BigOperators Pointwise
open TauCeti

/-! ### 1. Local Subgroup Structure and TI-Set -/

private lemma large_local_surjection {G : Type} [Group G] [Finite G] {P : Sylow 2 G} {t : G}
    (ht : IsIsolatedInvolution P t) {m : ℕ} (hm : 3 ≤ m)
    (e : QuaternionGroup (2 ^ (m - 1)) ≃* P) :
    ∃ (M N : Subgroup G) (π : N →* QuaternionGroup (2 ^ (m - 1))),
      Function.Surjective π ∧
      (∀ y : N, y.1 ∈ M → ∃ i : ZMod (2 * 2 ^ (m - 1)), π y = QuaternionGroup.a i) ∧
      (∀ y : N, y.1 ∉ M → ∃ i : ZMod (2 * 2 ^ (m - 1)), π y = QuaternionGroup.xa i) ∧
      (∀ s w : G, (s ∈ M ∧ 4 ∣ orderOf s) →
        (w⁻¹ * s * w ∈ M ∧ 4 ∣ orderOf (w⁻¹ * s * w)) → w ∈ N) := by
  let _ : Fintype G := Fintype.ofFinite G
  set n : ℕ := 2 ^ (m - 1)
  have hn_ge : 4 ≤ n := by
    have h2 : 2 ≤ m - 1 := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) h2
  have hn_ne : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn_ne⟩
  let _ : NeZero (2 * n) := ⟨by omega⟩
  have hP_card : Nat.card P = 4 * n := by
    rw [← Nat.card_congr e.toEquiv, QuaternionGroup.nat_card]
  have hea_n : (e (QuaternionGroup.a (n : ZMod (2 * n))) : G) = t := by
    have ht_ord : orderOf (⟨t, ht.1⟩ : P) = 2 := by
      rw [← Subgroup.orderOf_coe (⟨t, ht.1⟩ : (P : Subgroup G))]
      exact orderOf_eq_prime (p := 2) (by simpa [sq] using ht.2.2.1) ht.2.1
    have hsym_ord : orderOf (e.symm ⟨t, ht.1⟩) = 2 := by rw [MulEquiv.orderOf_eq, ht_ord]
    have hsym_eq : e.symm ⟨t, ht.1⟩ = QuaternionGroup.a (n : ZMod (2 * n)) :=
      (QuaternionGroup.orderOf_eq_two_iff hn_ne).mp hsym_ord
    have := congrArg (fun p : P ↦ (p : G)) (e.apply_symm_apply ⟨t, ht.1⟩)
    rwa [hsym_eq] at this
  set k4 : ℕ := 2 ^ (m - 2)
  have hk4_mul : 2 * k4 = n := by
    change 2 * 2 ^ (m - 2) = 2 ^ (m - 1)
    rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
  let xQ : QuaternionGroup n := QuaternionGroup.a (k4 : ZMod (2 * n))
  let x : G := (e xQ : G)
  have hx_sq : x * x = t := by
    have hQ : xQ * xQ = QuaternionGroup.a (n : ZMod (2 * n)) := by
      change QuaternionGroup.a (k4 : ZMod (2 * n)) * QuaternionGroup.a (k4 : ZMod (2 * n)) = _
      rw [QuaternionGroup.a_mul_a]
      congr 1
      rw [← Nat.cast_add, show k4 + k4 = n by omega]
    calc x * x = ((e xQ * e xQ : P) : G) := rfl
      _ = (e (xQ * xQ) : G) := by rw [← map_mul]
      _ = t := by rw [hQ, hea_n]
  have hx_ord : orderOf x = 4 := by
    have h4 : x ^ 4 = 1 := by
      calc x ^ 4 = (x * x) * (x * x) := by rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, sq]
        _ = t * t := by rw [hx_sq]
        _ = 1 := ht.2.2.1
    have h2 : x ^ 2 ≠ 1 := by rw [sq, hx_sq]; exact ht.2.1
    have hdvd : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one h4
    have hpos : 0 < orderOf x := orderOf_pos x
    have hne1 : orderOf x ≠ 1 := fun h1 ↦ h2 (by rw [orderOf_eq_one_iff.mp h1, one_pow])
    have hne2 : orderOf x ≠ 2 := fun h1 ↦ h2 (h1 ▸ pow_orderOf_eq_one x)
    have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases h : orderOf x
    · exact absurd rfl hne1
    · exact absurd rfl hne2
    · norm_num at hdvd
    · rfl
  let M : Subgroup G := Subgroup.centralizer ({x} : Set G)
  let N : Subgroup G := Subgroup.normalizer (Subgroup.zpowers x)
  let cG : G := (e (QuaternionGroup.a 1) : G)
  let yG : G := (e (QuaternionGroup.xa 0) : G)
  let A : Subgroup G := Subgroup.zpowers cG
  have hx_pow_c : cG ^ k4 = x := by
    have h1 : (QuaternionGroup.a 1 : QuaternionGroup n) ^ k4 = xQ := by
      rw [QuaternionGroup.a_one_pow]
    calc cG ^ k4 = ((e (QuaternionGroup.a 1) ^ k4 : P) : G) := rfl
      _ = (e ((QuaternionGroup.a 1 : QuaternionGroup n) ^ k4) : G) := by rw [← map_pow]
      _ = x := by rw [h1]
  have hAM : A ≤ M := by
    rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
    intro w hw
    rw [Set.mem_singleton_iff.mp hw, ← hx_pow_c]
    exact (Commute.pow_self cG k4).eq
  have hxA : x ∈ A := by
    rw [← hx_pow_c]
    exact Subgroup.pow_mem A (Subgroup.mem_zpowers cG) k4
  have hxM : x ∈ M := hAM hxA
  have hA_card : Nat.card A = 2 * n := by
    rw [Nat.card_zpowers]
    have hord_c : orderOf cG = 2 * n := by
      have : orderOf (e (QuaternionGroup.a 1)) = 2 * n := by
        rw [MulEquiv.orderOf_eq, QuaternionGroup.orderOf_a_one]
      exact (Subgroup.orderOf_coe (e (QuaternionGroup.a 1))).trans this
    exact hord_c
  let AM : Subgroup M := A.subgroupOf M
  have hAM_card : Nat.card AM = 2 * n := by
    rw [← hA_card]
    refine Nat.card_congr ⟨fun a ↦ ⟨a.1.1, a.2⟩, fun a ↦ ⟨⟨a.1, hAM a.2⟩, a.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hAM_2 : IsPGroup 2 AM :=
    IsPGroup.of_card (n := m) (by
      rw [hAM_card]
      change 2 * 2 ^ (m - 1) = 2 ^ m
      rw [← pow_succ', show m - 1 + 1 = m by omega])
  obtain ⟨QM, hAM_le_QM⟩ := hAM_2.exists_le_sylow
  have hQM_eq : (QM : Subgroup M) = AM := by
    by_contra hne
    have hQM_card_gt : 2 * n < Nat.card QM := by
      have hle : Nat.card AM ≤ Nat.card QM := Subgroup.card_le_of_le hAM_le_QM
      have hne_card : Nat.card AM ≠ Nat.card QM := fun heq ↦
        hne (Subgroup.eq_of_le_of_card_ge hAM_le_QM heq.ge).symm
      omega
    have hQM_map2 : IsPGroup 2 ((QM : Subgroup M).map M.subtype) := QM.isPGroup.map M.subtype
    obtain ⟨P', hle_P'⟩ := hQM_map2.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P' P
    rw [Sylow.smul_def] at hg
    let eP'P : P' ≃* P := MulEquiv.ofBijective
      ({ toFun := fun p ↦ ⟨g * p.1 * g⁻¹, by
          have hmem : g * p.1 * g⁻¹ ∈ (MulAut.conj g • P' : Sylow 2 G) := ⟨p.1, p.2, rfl⟩
          rwa [hg] at hmem⟩
         map_one' := Subtype.ext (by simp)
         map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) } : P' →* P)
      ⟨fun a b h ↦ Subtype.ext <| by
          have h1 := congrArg Subtype.val h
          change g * a.1 * g⁻¹ = g * b.1 * g⁻¹ at h1
          exact mul_left_cancel (mul_right_cancel h1),
        fun p ↦ by
          have hmem : p.1 ∈ (MulAut.conj g • P' : Sylow 2 G) := by rw [hg]; exact p.2
          obtain ⟨q, hq, hqeq⟩ := hmem
          exact ⟨⟨q, hq⟩, Subtype.ext hqeq⟩⟩
    have hP'_card : Nat.card P' = 4 * n := by
      rw [Nat.card_congr eP'P.toEquiv, hP_card]
    have hQM_map_card : Nat.card ((QM : Subgroup M).map M.subtype) = Nat.card QM :=
      (Nat.card_congr (Equiv.ofBijective (fun q : QM ↦
        (⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩ : (QM : Subgroup M).map M.subtype))
        ⟨fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
          fun ⟨_, ⟨y, hy, rfl⟩⟩ ↦ ⟨⟨y, hy⟩, rfl⟩⟩)).symm
    have hQM_dvd : Nat.card QM ∣ 4 * n := by
      rw [← hQM_map_card, ← hP'_card]
      exact Subgroup.card_dvd_of_le hle_P'
    have hQM_card : Nat.card QM = 4 * n := by
      have hle := Nat.le_of_dvd (by omega) hQM_dvd
      have hdvd2 : 2 * n ∣ Nat.card QM := hAM_card ▸ Subgroup.card_dvd_of_le hAM_le_QM
      obtain ⟨q, hq⟩ := hdvd2
      have hq_le : q ≤ 2 := by
        have : 2 * n * q ≤ 2 * n * 2 := by rw [← hq]; omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hq_ge : 2 ≤ q := by
        have : 2 * n * 1 < 2 * n * q := by rw [← hq]; omega
        have := Nat.lt_of_mul_lt_mul_left this
        omega
      have hq2 : q = 2 := by omega
      rw [hq, hq2]; ring
    have hmap_eq : (QM : Subgroup M).map M.subtype = (P' : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge hle_P' (by rw [hQM_map_card, hQM_card, hP'_card])
    let eQP' : QM ≃* P' := MulEquiv.ofBijective
      ({ toFun := fun q ↦ ⟨q.1.1, hmap_eq ▸ ⟨q.1, q.2, rfl⟩⟩
         map_one' := rfl
         map_mul' := fun _ _ ↦ rfl } : QM →* P')
      ⟨fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
        fun p ↦ by
          have hmem : p.1 ∈ (QM : Subgroup M).map M.subtype := by rw [hmap_eq]; exact p.2
          obtain ⟨y, hy, hyeq⟩ := hmem
          exact ⟨⟨y, hy⟩, Subtype.ext hyeq⟩⟩
    let eQ : QM ≃* QuaternionGroup n := (eQP'.trans eP'P).trans e.symm
    have hZcard : Nat.card (Subgroup.center QM) = 2 := by
      let heZ : Subgroup.center QM ≃ Subgroup.center (QuaternionGroup n) :=
        { toFun := fun z ↦ ⟨eQ z.1, Subgroup.mem_center_iff.mpr fun q ↦ by
            rw [← eQ.apply_symm_apply q, ← map_mul, ← map_mul,
              Subgroup.mem_center_iff.mp z.2 (eQ.symm q)]⟩
          invFun := fun z ↦ ⟨eQ.symm z.1, Subgroup.mem_center_iff.mpr fun q ↦ by
            rw [← eQ.symm_apply_apply q, ← map_mul, ← map_mul,
              Subgroup.mem_center_iff.mp z.2 (eQ q)]⟩
          left_inv := fun z ↦ Subtype.ext (eQ.symm_apply_apply z.1)
          right_inv := fun z ↦ Subtype.ext (eQ.apply_symm_apply z.1) }
      rw [Nat.card_congr heZ, QuaternionGroup.natCard_center (by omega)]
    have hxQM : (⟨x, hxM⟩ : M) ∈ QM := hAM_le_QM hxA
    have hxZ : (⟨⟨x, hxM⟩, hxQM⟩ : QM) ∈ Subgroup.center QM :=
      Subgroup.mem_center_iff.mpr fun q ↦ Subtype.ext (Subtype.ext
        ((Subgroup.mem_centralizer_iff.mp q.1.2) x rfl).symm)
    have h4dvd2 : 4 ∣ Nat.card (Subgroup.center QM) := by
      have hordZ : orderOf (⟨⟨⟨x, hxM⟩, hxQM⟩, hxZ⟩ : Subgroup.center QM) = 4 := by
        rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, hx_ord]
      rw [← hordZ]
      exact orderOf_dvd_natCard _
    rw [hZcard] at h4dvd2
    omega
  have hQM_cyc : IsCyclic QM := by
    have hA_cyc : IsCyclic A :=
      ⟨⟨⟨cG, Subgroup.mem_zpowers cG⟩, fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩⟩⟩
    have heA : AM ≃* A := MulEquiv.ofBijective
      ({ toFun := fun a ↦ ⟨a.1.1, a.2⟩
         map_one' := rfl
         map_mul' := fun _ _ ↦ rfl } : AM →* A)
      ⟨fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
        fun a ↦ ⟨⟨⟨a.1, hAM a.2⟩, a.2⟩, rfl⟩⟩
    have hQM_A : QM ≃* A := (MulEquiv.subgroupCongr hQM_eq).trans heA
    exact isCyclic_of_surjective hQM_A.symm hQM_A.symm.surjective
  have hM_nilp : Group.IsPNilpotent 2 M := isPNilpotent_two_of_isCyclic_sylow QM hQM_cyc
  let K : Subgroup M := Subgroup.piCore ({2}ᶜ : Set ℕ) M
  have hK_not2 : ¬ 2 ∣ Nat.card K := fun h2 ↦ by
    let _ : Fintype K := Fintype.ofFinite K
    obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card (G := K) 2 (by rwa [← Nat.card_eq_fintype_card])
    have hd2 : 2 ∣ orderOf k := by rw [hk]
    exact (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) M).mem_of_prime_dvd_orderOf Nat.prime_two
      (g := k) hd2 rfl
  have hQM_card_eq : Nat.card QM = 2 ^ m := by
    rw [Nat.card_congr (MulEquiv.subgroupCongr hQM_eq).toEquiv, hAM_card]
    change 2 * 2 ^ (m - 1) = 2 ^ m
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hK_compl : Subgroup.IsComplement' K (QM : Subgroup M) := by
    have hK_odd : Nat.Coprime (Nat.card K) (Nat.card QM) := by
      rw [hQM_card_eq]
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hK_not2).symm.pow_right m
    have hK_index : K.index = Nat.card QM := by
      have hQ2 := Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hM_nilp
      have hcard_M := Subgroup.card_mul_index K
      obtain ⟨t0, ht0⟩ := isPGroup_iff_card_dvd_pow.mp hQ2
      obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ht0
      have h2r_le : 2 ^ r ≤ 2 ^ m := by
        have hsy := Sylow.card_eq_multiplicity QM
        have hpad : Nat.card M = Nat.card K * 2 ^ r := by rw [← hr]; exact hcard_M.symm
        have hv : (Nat.card M).factorization 2 = r := by
          rw [hpad, Nat.factorization_mul (Nat.card_pos (α := K)).ne'
            (pow_ne_zero r (by norm_num)), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hK_not2, zero_add,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        rw [← hQM_card_eq, hsy, hv]
      have h2m_le : 2 ^ m ≤ 2 ^ r := by
        rw [← hQM_card_eq, ← hr]
        have hdvd : Nat.card QM ∣ K.index :=
          hK_odd.symm.dvd_of_dvd_mul_left (by
            rw [hcard_M]; exact Subgroup.card_subgroup_dvd_card (QM : Subgroup M))
        exact Nat.le_of_dvd (by rw [hr]; positivity) hdvd
      rw [hQM_card_eq]
      change Nat.card (M ⧸ K) = 2 ^ m
      rw [hr]; omega
    exact Subgroup.isComplement'_of_card_mul_and_disjoint
      (by rw [← hK_index, Subgroup.card_mul_index])
      (disjoint_iff.mpr (Subgroup.eq_bot_of_card_eq _ <| by
        exact Nat.eq_one_of_dvd_coprimes hK_odd
          (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)))
  have hMN : M ≤ N := fun g hg ↦ mem_normalizer_zpowers_of_conj (Or.inl <| by
    have h := (Subgroup.mem_centralizer_iff.mp hg) x rfl
    calc g * x * g⁻¹ = (x * g) * g⁻¹ := by rw [← h]
      _ = x := by group)
  have hyx_conj : yG * x * yG⁻¹ = x⁻¹ := by
    have hQ : QuaternionGroup.xa (0 : ZMod (2 * n)) * xQ *
        (QuaternionGroup.xa (0 : ZMod (2 * n)))⁻¹ = xQ⁻¹ := by
      have hxQ_inv : xQ⁻¹ = QuaternionGroup.a (-(k4 : ZMod (2 * n))) :=
        inv_eq_of_mul_eq_one_right (by
          change QuaternionGroup.a (k4 : ZMod (2 * n)) *
            QuaternionGroup.a (-(k4 : ZMod (2 * n))) = 1
          rw [QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero])
      refine mul_inv_eq_of_eq_mul ?_
      rw [hxQ_inv]
      change QuaternionGroup.xa 0 * QuaternionGroup.a (k4 : ZMod (2 * n)) =
        QuaternionGroup.a (-(k4 : ZMod (2 * n))) * QuaternionGroup.xa 0
      rw [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa, zero_add, zero_sub, neg_neg]
    have hP : e (QuaternionGroup.xa 0) * e xQ * (e (QuaternionGroup.xa 0))⁻¹ = (e xQ)⁻¹ := by
      rw [← map_mul, ← map_inv, ← map_mul, ← map_inv, hQ]
    exact congrArg Subtype.val hP
  have hyN : yG ∈ N := mem_normalizer_zpowers_of_conj (Or.inr hyx_conj)
  have hPN : (P : Subgroup G) ≤ N := fun p hp ↦ by
    have hrep := e.apply_symm_apply ⟨p, hp⟩
    cases hq : e.symm ⟨p, hp⟩ with
    | a i =>
      have hp_eq : p = cG ^ i.val := by
        have h1 : QuaternionGroup.a i = (QuaternionGroup.a 1 : QuaternionGroup n) ^ i.val := by
          rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]
        have h2 := congrArg (fun u : P ↦ (u : G)) hrep
        rw [hq, h1, map_pow] at h2
        exact h2.symm
      rw [hp_eq]
      exact hMN (hAM (Subgroup.pow_mem A (Subgroup.mem_zpowers cG) i.val))
    | xa i =>
      have hp_eq : p = yG * cG ^ i.val := by
        have h1 : QuaternionGroup.xa i =
            QuaternionGroup.xa 0 * (QuaternionGroup.a 1 : QuaternionGroup n) ^ i.val := by
          rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val, QuaternionGroup.xa_mul_a, zero_add]
        have h2 := congrArg (fun u : P ↦ (u : G)) hrep
        rw [hq, h1, map_mul, map_pow] at h2
        exact h2.symm
      rw [hp_eq]
      exact N.mul_mem hyN (hMN (hAM (Subgroup.pow_mem A (Subgroup.mem_zpowers cG) i.val)))
  have hN_conj_x : ∀ g : G, g ∈ N → g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹ := fun g hg ↦ by
    have hmem : g * x * g⁻¹ ∈ Subgroup.zpowers x :=
      (Subgroup.mem_normalizer_iff.mp hg x).mp (Subgroup.mem_zpowers x)
    have hord1 : orderOf (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x) = 4 := by
      rw [← Subgroup.orderOf_coe, hx_ord]
    have hord2 : orderOf (⟨g * x * g⁻¹, hmem⟩ : Subgroup.zpowers x) = 4 := by
      rw [← Subgroup.orderOf_coe]
      have : orderOf (g * x * g⁻¹) = orderOf x := by
        simpa [MulAut.conj_apply] using MulEquiv.orderOf_eq (MulAut.conj g) x
      rw [this, hx_ord]
    have hcyc_x : IsCyclic (Subgroup.zpowers x) :=
      ⟨⟨⟨x, Subgroup.mem_zpowers x⟩, fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩⟩⟩
    rcases exists_unique_order_four_subgroup_of_isCyclic hcyc_x hord1 hord2 with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  have hy_notM : yG ∉ M := fun hyM ↦ by
    have hcomm : yG * x * yG⁻¹ = x := by
      have h := (Subgroup.mem_centralizer_iff.mp hyM) x rfl
      calc yG * x * yG⁻¹ = (x * yG) * yG⁻¹ := by rw [← h]
        _ = x := by group
    rw [hyx_conj] at hcomm
    have hxsq1 : x * x = 1 := by
      calc x * x = x * x⁻¹ := by rw [hcomm]
        _ = 1 := mul_inv_cancel x
    exact ht.2.1 (hx_sq.symm.trans hxsq1)
  have hN_or_M : ∀ g : G, g ∈ N → g ∈ M ∨ yG⁻¹ * g ∈ M := fun g hg ↦ by
    rcases hN_conj_x g hg with hpos | hneg
    · left
      rw [Subgroup.mem_centralizer_iff]
      intro w hw; rw [Set.mem_singleton_iff.mp hw]
      calc x * g = (g * x * g⁻¹) * g := by rw [hpos]
        _ = g * x := by group
    · right
      rw [Subgroup.mem_centralizer_iff]
      intro w hw; rw [Set.mem_singleton_iff.mp hw]
      have hgx : g * x = x⁻¹ * g := by
        calc g * x = (g * x * g⁻¹) * g := by group
          _ = x⁻¹ * g := by rw [hneg]
      have hyx : yG * x = x⁻¹ * yG := by
        calc yG * x = (yG * x * yG⁻¹) * yG := by group
          _ = x⁻¹ * yG := by rw [hyx_conj]
      calc x * (yG⁻¹ * g) = yG⁻¹ * ((yG * x) * (yG⁻¹ * g)) := by group
        _ = yG⁻¹ * ((x⁻¹ * yG) * (yG⁻¹ * g)) := by rw [hyx]
        _ = yG⁻¹ * (x⁻¹ * g) := by group
        _ = yG⁻¹ * (g * x) := by rw [hgx]
        _ = yG⁻¹ * g * x := by group
  let MN : Subgroup N := M.subgroupOf N
  have hMN_norm : MN.Normal := ⟨fun m hm g ↦ by
    change (g.1 * m.1 * g.1⁻¹) ∈ M
    rw [Subgroup.mem_centralizer_iff]
    intro w hw; rw [Set.mem_singleton_iff.mp hw]
    have hmx : x * m.1 = m.1 * x := (Subgroup.mem_centralizer_iff.mp hm) x rfl
    rcases hN_conj_x g.1 g.2 with hgx | hgx
    · have h1 : g.1⁻¹ * x * g.1 = x := by
        calc g.1⁻¹ * x * g.1 = g.1⁻¹ * (g.1 * x * g.1⁻¹) * g.1 := by rw [hgx]
          _ = x := by group
      calc x * (g.1 * m.1 * g.1⁻¹) = g.1 * ((g.1⁻¹ * x * g.1) * m.1) * g.1⁻¹ := by group
        _ = g.1 * (x * m.1) * g.1⁻¹ := by rw [h1]
        _ = g.1 * (m.1 * x) * g.1⁻¹ := by rw [hmx]
        _ = (g.1 * m.1 * g.1⁻¹) * (g.1 * x * g.1⁻¹) := by group
        _ = (g.1 * m.1 * g.1⁻¹) * x := by rw [hgx]
    · have h1 : g.1⁻¹ * x * g.1 = x⁻¹ := by
        have ha : g.1 * x⁻¹ * g.1⁻¹ = x := by
          calc g.1 * x⁻¹ * g.1⁻¹ = (g.1 * x * g.1⁻¹)⁻¹ := by group
            _ = x := by rw [hgx, inv_inv]
        calc g.1⁻¹ * x * g.1 = g.1⁻¹ * (g.1 * x⁻¹ * g.1⁻¹) * g.1 := by rw [ha]
          _ = x⁻¹ := by group
      have hmx_inv : x⁻¹ * m.1 = m.1 * x⁻¹ := by
        calc x⁻¹ * m.1 = x⁻¹ * (m.1 * x) * x⁻¹ := by group
          _ = x⁻¹ * (x * m.1) * x⁻¹ := by rw [← hmx]
          _ = m.1 * x⁻¹ := by group
      calc x * (g.1 * m.1 * g.1⁻¹) = g.1 * ((g.1⁻¹ * x * g.1) * m.1) * g.1⁻¹ := by group
        _ = g.1 * (x⁻¹ * m.1) * g.1⁻¹ := by rw [h1]
        _ = g.1 * (m.1 * x⁻¹) * g.1⁻¹ := by rw [hmx_inv]
        _ = (g.1 * m.1 * g.1⁻¹) * (g.1 * x * g.1⁻¹)⁻¹ := by group
        _ = (g.1 * m.1 * g.1⁻¹) * x := by rw [hgx, inv_inv]⟩
  have hMN_index : MN.index = 2 := by
    let yN : N := ⟨yG, hyN⟩
    have hbij : Function.Bijective (fun b : Bool ↦
        if b then (1 : N ⧸ MN) else (QuotientGroup.mk yN : N ⧸ MN)) := by
      constructor
      · intro a b hab
        cases a <;> cases b <;> simp only [ite_true] at hab ⊢
        · exact absurd ((QuotientGroup.eq_one_iff yN).mp hab) hy_notM
        · exact absurd ((QuotientGroup.eq_one_iff yN).mp hab.symm) hy_notM
      · intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        rcases hN_or_M g.1 g.2 with hM | hyM
        · exact ⟨true, by simp only [ite_true]; exact ((QuotientGroup.eq_one_iff g).mpr hM).symm⟩
        · exact ⟨false, by
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact QuotientGroup.eq.mpr hyM⟩
    change Nat.card (N ⧸ MN) = 2
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_bool]
  have hN_card : Nat.card N = 2 * Nat.card M := by
    have h1 := Subgroup.card_mul_index MN
    have h2 : Nat.card MN = Nat.card M :=
      Nat.card_congr ⟨fun a ↦ ⟨a.1.1, a.2⟩, fun a ↦ ⟨⟨a.1, hMN a.2⟩, a.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [h2, hMN_index, mul_comm] at h1
    exact h1.symm
  let KN : Subgroup N := K.map (Subgroup.inclusion hMN)
  let PN : Subgroup N := (P : Subgroup G).subgroupOf N
  have hKN_norm : KN.Normal := ⟨fun k hk g ↦ by
    obtain ⟨m, hmK, rfl⟩ := hk
    let α : M ≃* M := MulEquiv.ofBijective
      ({ toFun := fun z ↦ ⟨g.1 * z.1 * g.1⁻¹, hMN_norm.conj_mem ⟨z.1, hMN z.2⟩ z.2 g⟩
         map_one' := Subtype.ext (by simp)
         map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) } : M →* M)
      ⟨fun a b h ↦ Subtype.ext <| by
          have h1 := congrArg Subtype.val h
          change g.1 * a.1 * g.1⁻¹ = g.1 * b.1 * g.1⁻¹ at h1
          exact mul_left_cancel (mul_right_cancel h1),
        fun z ↦ ⟨⟨g.1⁻¹ * z.1 * g.1, by
            have hinv := hMN_norm.conj_mem ⟨z.1, hMN z.2⟩ z.2 g⁻¹
            change g.1⁻¹ * z.1 * g.1⁻¹⁻¹ ∈ M at hinv
            rwa [inv_inv] at hinv⟩,
          Subtype.ext (by change g.1 * (g.1⁻¹ * z.1 * g.1) * g.1⁻¹ = z.1; group)⟩⟩
    have hK_map : K.map α.toMonoidHom ≤ K := by
      have _ : (K.map α.toMonoidHom).Normal := ⟨fun y hy w ↦ by
        obtain ⟨k, hk', rfl⟩ := hy
        refine ⟨α.symm w * k * (α.symm w)⁻¹,
          (inferInstance : K.Normal).conj_mem k hk' (α.symm w), ?_⟩
        simp [map_mul, map_inv]⟩
      exact Subgroup.le_piCore_of_isPiGroup
        ((Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) M).map α.toMonoidHom)
    exact ⟨α m, hK_map ⟨m, hmK, rfl⟩, Subtype.ext rfl⟩⟩
  have hKN_card : Nat.card KN = Nat.card K :=
    Nat.card_congr (Equiv.ofBijective
      (fun k : K ↦ (⟨Subgroup.inclusion hMN k.1, ⟨k.1, k.2, rfl⟩⟩ : KN))
      ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : KN ↦ u.1.1) h)),
        fun ⟨_, ⟨m, hm, hmy⟩⟩ ↦ ⟨⟨m, hm⟩, Subtype.ext hmy⟩⟩).symm
  have hPN_card : Nat.card PN = 4 * n := by
    have h1 : Nat.card PN = Nat.card P :=
      Nat.card_congr ⟨fun p ↦ ⟨p.1.1, p.2⟩, fun p ↦ ⟨⟨p.1, hPN p.2⟩, p.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [h1, hP_card]
  have hM_card : Nat.card M = Nat.card K * (2 * n) := by
    have h1 := hK_compl.card_mul_card
    have hQM_card : Nat.card QM = 2 * n := by
      rw [← hAM_card]; exact Nat.card_congr (MulEquiv.subgroupCongr hQM_eq).toEquiv
    rw [hQM_card] at h1
    exact h1.symm
  have hcop_KN_PN : Nat.Coprime (Nat.card KN) (Nat.card PN) := by
    rw [hKN_card, hPN_card]
    have h4n : 4 * n = 2 ^ (m + 1) := by
      change 4 * 2 ^ (m - 1) = 2 ^ (m + 1)
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    rw [h4n]
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hK_not2).symm.pow_right (m + 1)
  have hPN_quot_bij : Function.Bijective ((QuotientGroup.mk' KN).comp PN.subtype) := by
    have hinj : Function.Injective ((QuotientGroup.mk' KN).comp PN.subtype) := by
      rw [injective_iff_map_eq_one]
      intro p hp
      have hbot : KN ⊓ PN = ⊥ := Subgroup.eq_bot_of_card_eq _ <|
        Nat.eq_one_of_dvd_coprimes hcop_KN_PN
          (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)
      have hp_mem : p.1 ∈ KN ⊓ PN := ⟨(QuotientGroup.eq_one_iff p.1).mp hp, p.2⟩
      rw [hbot, Subgroup.mem_bot] at hp_mem
      exact Subtype.ext hp_mem
    have hcard_eq : Nat.card PN = Nat.card (N ⧸ KN) := by
      have h1 := Subgroup.card_mul_index KN
      have h2 : Nat.card N = Nat.card KN * Nat.card PN := by
        rw [hN_card, hM_card, hKN_card, hPN_card]; ring
      have hidx : KN.index = Nat.card (N ⧸ KN) := rfl
      rw [hidx] at h1
      exact mul_left_cancel₀ (Nat.card_pos (α := KN)).ne' (h2.symm.trans h1.symm)
    let _ : Fintype PN := Fintype.ofFinite PN
    let _ : Fintype (N ⧸ KN) := Fintype.ofFinite _
    exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]⟩
  let ePN_quot : PN ≃* N ⧸ KN :=
    MulEquiv.ofBijective ((QuotientGroup.mk' KN).comp PN.subtype) hPN_quot_bij
  let ePN_P : PN ≃* P := MulEquiv.ofBijective
    ({ toFun := fun p ↦ ⟨p.1.1, p.2⟩
       map_one' := rfl
       map_mul' := fun _ _ ↦ rfl } : PN →* P)
    ⟨fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
      fun p ↦ ⟨⟨⟨p.1, hPN p.2⟩, p.2⟩, rfl⟩⟩
  let π : N →* QuaternionGroup n :=
    e.symm.toMonoidHom.comp (ePN_P.toMonoidHom.comp
      (ePN_quot.symm.toMonoidHom.comp (QuotientGroup.mk' KN)))
  have hπ_surj : Function.Surjective π :=
    e.symm.surjective.comp (ePN_P.surjective.comp
      (ePN_quot.symm.surjective.comp (QuotientGroup.mk'_surjective KN)))
  have hπ_PN : ∀ p : PN, π p.1 = e.symm (ePN_P p) := fun p ↦ by
    change e.symm (ePN_P (ePN_quot.symm (ePN_quot p))) = e.symm (ePN_P p)
    rw [MulEquiv.symm_apply_apply]
  have hπ_KN : ∀ k : N, k ∈ KN → π k = 1 := fun k hk ↦ by
    change e.symm (ePN_P (ePN_quot.symm (QuotientGroup.mk' KN k))) = 1
    have hq1 : QuotientGroup.mk' KN k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
    rw [hq1, map_one, map_one, map_one]
  have hπ_yG : π ⟨yG, hyN⟩ = QuaternionGroup.xa 0 := by
    let yp : PN := ⟨⟨yG, hyN⟩, (e (QuaternionGroup.xa 0)).2⟩
    calc π ⟨yG, hyN⟩ = e.symm (ePN_P yp) := hπ_PN yp
      _ = e.symm (e (QuaternionGroup.xa 0)) := by congr 1
      _ = QuaternionGroup.xa 0 := e.symm_apply_apply _
  have hπ_cG : π ⟨cG, hMN (hAM (Subgroup.mem_zpowers cG))⟩ = QuaternionGroup.a 1 := by
    let cp : PN := ⟨⟨cG, hMN (hAM (Subgroup.mem_zpowers cG))⟩, (e (QuaternionGroup.a 1)).2⟩
    calc π ⟨cG, hMN (hAM (Subgroup.mem_zpowers cG))⟩ = e.symm (ePN_P cp) := hπ_PN cp
      _ = e.symm (e (QuaternionGroup.a 1)) := by congr 1
      _ = QuaternionGroup.a 1 := e.symm_apply_apply _
  have hπ_M : ∀ y : N, y.1 ∈ M → ∃ i : ZMod (2 * n), π y = QuaternionGroup.a i := by
    intro y hyM
    have hmul : (⟨y.1, hyM⟩ : M) ∈ K ⊔ (QM : Subgroup M) := by
      rw [hK_compl.sup_eq_top]; trivial
    have hmul' : (⟨y.1, hyM⟩ : M) ∈ (K : Set M) * ((QM : Subgroup M) : Set M) := by
      rw [← Subgroup.normal_mul]; exact hmul
    obtain ⟨k, hkK, q, hqQM, hkq⟩ := Set.mem_mul.mp hmul'
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hQM_eq ▸ hqQM : q ∈ AM)
    let kN : N := Subgroup.inclusion hMN k
    let cN : N := ⟨cG, hMN (hAM (Subgroup.mem_zpowers cG))⟩
    have hy_eq : y = kN * cN ^ r := Subtype.ext <| by
      have h1 := congrArg Subtype.val hkq
      change k.1 * q.1 = y.1 at h1
      have hq : q.1 = cG ^ r := hr.symm
      rw [← h1, hq]; rfl
    rw [hy_eq, map_mul, hπ_KN kN ⟨k, hkK, rfl⟩, one_mul, map_zpow, hπ_cG]
    refine ⟨(r : ZMod (2 * n)), ?_⟩
    cases r with
    | ofNat j => simp [QuaternionGroup.a_one_pow]
    | negSucc j =>
      rw [zpow_negSucc, QuaternionGroup.a_one_pow]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [QuaternionGroup.a_mul_a]
      have : ((j + 1 : ℕ) : ZMod (2 * n)) + ((Int.negSucc j : ℤ) : ZMod (2 * n)) = 0 := by
        push_cast; ring
      rw [this, QuaternionGroup.a_zero]
  have hπ_notM : ∀ y : N, y.1 ∉ M → ∃ i : ZMod (2 * n), π y = QuaternionGroup.xa i := by
    intro y hyM
    let z : N := ⟨yG, hyN⟩⁻¹ * y
    obtain ⟨i, hi⟩ := hπ_M z ((hN_or_M y.1 y.2).resolve_left hyM)
    refine ⟨i, ?_⟩
    have hy_eq : y = ⟨yG, hyN⟩ * z := by dsimp only [z]; group
    rw [hy_eq, map_mul, hπ_yG, hi, QuaternionGroup.xa_mul_a, zero_add]
  have hTI : ∀ s w : G, (s ∈ M ∧ 4 ∣ orderOf s) →
      (w⁻¹ * s * w ∈ M ∧ 4 ∣ orderOf (w⁻¹ * s * w)) → w ∈ N := by
    intro s w ⟨hsM, hs4⟩ ⟨hwM, hw4⟩
    have huniq_M : ∀ u : G, u ∈ M → orderOf u = 4 → u = x ∨ u = x⁻¹ := by
      intro u huM hu4
      let uM : M := ⟨u, huM⟩
      have huM_ord : orderOf uM = 4 := by rw [← Subgroup.orderOf_coe, hu4]
      have hu2 : IsPGroup 2 (Subgroup.zpowers uM) :=
        IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, huM_ord]; norm_num)
      obtain ⟨Q', huQ'⟩ := hu2.exists_le_sylow
      obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M Q' QM
      rw [Sylow.smul_def] at hm
      have hx_in_Q' : (⟨x, hxM⟩ : M) ∈ Q' := by
        have hxQM' : (⟨x, hxM⟩ : M) ∈ QM := hAM_le_QM hxA
        have hmem : (⟨x, hxM⟩ : M) ∈ (MulAut.conj m • Q' : Sylow 2 M) := by rw [hm]; exact hxQM'
        obtain ⟨q, hqQ', hqeq⟩ := hmem
        have hq_eq : q = ⟨x, hxM⟩ := by
          have h2 : m.1 * q.1 * m.1⁻¹ = x := congrArg Subtype.val hqeq
          have hm_comm : x * m.1 = m.1 * x := (Subgroup.mem_centralizer_iff.mp m.2) x rfl
          apply Subtype.ext
          calc q.1 = m.1⁻¹ * (m.1 * q.1 * m.1⁻¹) * m.1 := by group
            _ = m.1⁻¹ * (x * m.1) := by rw [h2, mul_assoc]
            _ = m.1⁻¹ * (m.1 * x) := by rw [hm_comm]
            _ = x := by group
        exact hq_eq ▸ hqQ'
      have hQ'_cyc : IsCyclic Q' := by
        let eQ' : Q' ≃* QM := MulEquiv.ofBijective
          ({ toFun := fun q ↦ ⟨m * q.1 * m⁻¹, by
              have hmem : m * q.1 * m⁻¹ ∈ (MulAut.conj m • Q' : Sylow 2 M) := ⟨q.1, q.2, rfl⟩
              rwa [hm] at hmem⟩
             map_one' := Subtype.ext (by simp)
             map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) } :
            Q' →* QM)
          ⟨fun a b h ↦ Subtype.ext <| by
              have h1 := congrArg Subtype.val h
              change m * a.1 * m⁻¹ = m * b.1 * m⁻¹ at h1
              exact mul_left_cancel (mul_right_cancel h1),
            fun p ↦ by
              have hmem : p.1 ∈ (MulAut.conj m • Q' : Sylow 2 M) := by rw [hm]; exact p.2
              obtain ⟨q, hq, hqeq⟩ := hmem
              exact ⟨⟨q, hq⟩, Subtype.ext hqeq⟩⟩
        exact isCyclic_of_surjective eQ'.symm eQ'.symm.surjective
      have hxQ'_ord : orderOf (⟨⟨x, hxM⟩, hx_in_Q'⟩ : Q') = 4 := by
        rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, hx_ord]
      have huQ'_ord : orderOf (⟨uM, huQ' (Subgroup.mem_zpowers uM)⟩ : Q') = 4 := by
        rw [← Subgroup.orderOf_coe, huM_ord]
      rcases exists_unique_order_four_subgroup_of_isCyclic hQ'_cyc hxQ'_ord huQ'_ord with h | h
      · exact Or.inl (congrArg (fun z : Q' ↦ z.1.1) h)
      · exact Or.inr (congrArg (fun z : Q' ↦ z.1.1) h)
    set k := orderOf s / 4
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd (orderOf_pos s) hs4) (by norm_num)
    have h4k : 4 * k = orderOf s := Nat.mul_div_cancel' hs4
    let u : G := s ^ k
    have hu_ord : orderOf u = 4 := by
      rw [orderOf_pow_of_dvd hk_pos.ne' (by rw [← h4k]; exact dvd_mul_left k 4),
        ← h4k, Nat.mul_div_cancel _ hk_pos]
    have hwu_eq : w⁻¹ * u * w = (w⁻¹ * s * w) ^ k := by
      simpa [u, MulAut.conj_apply] using map_pow (MulAut.conj w⁻¹) s k
    have hwu_ord : orderOf (w⁻¹ * u * w) = 4 := by
      have : orderOf (w⁻¹ * u * w) = orderOf u := by
        simpa [MulAut.conj_apply] using MulEquiv.orderOf_eq (MulAut.conj w⁻¹) u
      rw [this, hu_ord]
    have hu_x : u = x ∨ u = x⁻¹ := huniq_M u (M.pow_mem hsM k) hu_ord
    have hwu_x : w⁻¹ * u * w = x ∨ w⁻¹ * u * w = x⁻¹ :=
      huniq_M (w⁻¹ * u * w) (hwu_eq ▸ M.pow_mem hwM k) hwu_ord
    refine mem_normalizer_zpowers_of_conj ?_
    rcases hu_x with hu_eq | hu_eq <;> rcases hwu_x with h | h
    · rw [hu_eq] at h
      left; calc w * x * w⁻¹ = w * (w⁻¹ * x * w) * w⁻¹ := by rw [h]
        _ = x := by group
    · rw [hu_eq] at h
      right
      have h1 : w * x⁻¹ * w⁻¹ = x := by
        calc w * x⁻¹ * w⁻¹ = w * (w⁻¹ * x * w) * w⁻¹ := by rw [h]
          _ = x := by group
      calc w * x * w⁻¹ = (w * x⁻¹ * w⁻¹)⁻¹ := by group
        _ = x⁻¹ := by rw [h1]
    · rw [hu_eq] at h
      right; calc w * x * w⁻¹ = w * (w⁻¹ * x⁻¹ * w) * w⁻¹ := by rw [h]
        _ = x⁻¹ := by group
    · rw [hu_eq] at h
      left
      have h1 : w * x⁻¹ * w⁻¹ = x⁻¹ := by
        calc w * x⁻¹ * w⁻¹ = w * (w⁻¹ * x⁻¹ * w) * w⁻¹ := by rw [h]
          _ = x⁻¹ := by group
      calc w * x * w⁻¹ = (w * x⁻¹ * w⁻¹)⁻¹ := by group
        _ = x := by rw [h1, inv_inv]
  exact ⟨M, N, π, hπ_surj, hπ_M, hπ_notM, hTI⟩

/-! ### 2. Induced Norm-3 Virtual Character -/

private lemma large_induced_virtual_character {G : Type} [Group G] [Fintype G]
    {m : ℕ} (hm : 3 ≤ m) (M N : Subgroup G) (π : N →* QuaternionGroup (2 ^ (m - 1)))
    (hπ_surj : Function.Surjective π)
    (hπ_M : ∀ y : N, y.1 ∈ M → ∃ i : ZMod (2 * 2 ^ (m - 1)), π y = QuaternionGroup.a i)
    (hπ_notM : ∀ y : N, y.1 ∉ M → ∃ i : ZMod (2 * 2 ^ (m - 1)), π y = QuaternionGroup.xa i)
    (hTI : ∀ s w : G, (s ∈ M ∧ 4 ∣ orderOf s) →
      (w⁻¹ * s * w ∈ M ∧ 4 ∣ orderOf (w⁻¹ * s * w)) → w ∈ N) :
    ∃ θG : ClassFunction ZStarField G,
      (θG : G → ZStarField) ∈ TauCeti.virtualCharacters ZStarField G ∧
      (∀ g : G, ¬ 4 ∣ orderOf g → θG.1 g = 0) ∧
      ClassFunction.characterPairing θG θG = 3 ∧
      ClassFunction.characterPairing θG
        (ClassFunction.ofCharacter (Representation.trivial ZStarField G ZStarField)) = 1 := by
  classical
  let n : ℕ := 2 ^ (m - 1)
  have hn_ge : 4 ≤ n := by
    have h2 : 2 ≤ m - 1 := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) h2
  have hn_ne : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn_ne⟩
  let _ : NeZero (2 * n) := ⟨by omega⟩
  let _ : NeZero (n : ZStarField) := ⟨Nat.cast_ne_zero.mpr hn_ne⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ZStarField n
  have hω_ne1 : ω ≠ 1 := fun h1 ↦ by
    have hord := hω.eq_orderOf; rw [h1, orderOf_one] at hord; omega
  have hω2_ne1 : ω ^ 2 ≠ 1 := fun h1 ↦ by
    have hle : n ≤ 2 := Nat.le_of_dvd (by norm_num) (hω.dvd_of_pow_eq_one 2 h1); omega
  have hω_ne0 : ω ≠ 0 := hω.ne_zero hn_ne
  let ρ₀N : Representation ZStarField N ZStarField := Representation.trivial ZStarField N ZStarField
  let ρ₁N : Representation ZStarField N ZStarField := (quatSignRep n).comp π
  let ρ₂N : Representation ZStarField N (Fin 2 → ZStarField) := (quatTwoDimRep hn_ne hω).comp π
  let W₀ : FDRep ZStarField N := FDRep.of ρ₀N
  let W₁ : FDRep ZStarField N := FDRep.of ρ₁N
  let W₂ : FDRep ZStarField N := FDRep.of ρ₂N
  let θ : ClassFunction ZStarField N :=
    ClassFunction.ofFDRep W₀ + ClassFunction.ofFDRep W₁ - ClassFunction.ofFDRep W₂
  let θQ : QuaternionGroup n → ZStarField := fun q ↦
    match q with
    | QuaternionGroup.a i => 2 - (ω ^ i.val + (ω⁻¹) ^ i.val)
    | QuaternionGroup.xa _ => 0
  have hθ_apply : ∀ y : N, θ.1 y = θQ (π y) := fun y ↦ by
    have h0 : (ClassFunction.ofFDRep W₀).1 y = 1 := by
      rw [ClassFunction.ofFDRep_apply]; exact FDRep.character_of_trivial y
    have h1 : (ClassFunction.ofFDRep W₁).1 y = (quatSignRep n).character (π y) := by
      rw [ClassFunction.ofFDRep_apply]; rfl
    have h2 : (ClassFunction.ofFDRep W₂).1 y = (quatTwoDimRep hn_ne hω).character (π y) := by
      rw [ClassFunction.ofFDRep_apply]; rfl
    change (ClassFunction.ofFDRep W₀).1 y + (ClassFunction.ofFDRep W₁).1 y -
      (ClassFunction.ofFDRep W₂).1 y = θQ (π y)
    rw [h0, h1, h2]
    cases hq : π y with
    | a i =>
      rw [quatSignRep_character_a, quatTwoDimRep_character_a]
      change 1 + 1 - (ω ^ i.val + (ω⁻¹) ^ i.val) = 2 - (ω ^ i.val + (ω⁻¹) ^ i.val); ring
    | xa i =>
      rw [quatSignRep_character_xa, quatTwoDimRep_character_xa]
      change 1 + (-1) - 0 = 0; ring
  have hθ_zero : ∀ y : N, ¬ (y.1 ∈ M ∧ 4 ∣ orderOf y.1) → θ.1 y = 0 := by
    intro y hy
    rw [hθ_apply]
    by_cases hyM : y.1 ∈ M
    · have hndvd4 : ¬ 4 ∣ orderOf y.1 := fun h4 ↦ hy ⟨hyM, h4⟩
      obtain ⟨i, hi⟩ := hπ_M y hyM
      rw [hi]
      change 2 - (ω ^ i.val + (ω⁻¹) ^ i.val) = 0
      have hord_dvd : orderOf (QuaternionGroup.a i) ∣ orderOf y.1 := by
        rw [← hi, Subgroup.orderOf_coe y]
        exact orderOf_map_dvd π y
      have hord_pow2 : orderOf (QuaternionGroup.a i) ∣ 2 ^ m := by
        have h1 : (QuaternionGroup.a i : QuaternionGroup n) ^ (2 * n) = 1 := by
          have : QuaternionGroup.a i = (QuaternionGroup.a 1 : QuaternionGroup n) ^ i.val := by
            rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]
          rw [this, ← pow_mul, show i.val * (2 * n) = (2 * n) * i.val from mul_comm _ _,
            pow_mul, QuaternionGroup.a_one_pow_n, one_pow]
        have h2n : 2 * n = 2 ^ m := by
          change 2 * 2 ^ (m - 1) = 2 ^ m
          rw [← pow_succ', show m - 1 + 1 = m by omega]
        rw [← h2n]
        exact orderOf_dvd_of_pow_eq_one h1
      have hord_dvd2 : orderOf (QuaternionGroup.a i) ∣ 2 := by
        obtain ⟨r, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_pow2
        have hr_le : r ≤ 1 := by
          by_contra h
          have h4 : 4 ∣ orderOf (QuaternionGroup.a i) := by
            rw [hr.2]
            exact ⟨2 ^ (r - 2), by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega⟩
          exact hndvd4 (dvd_trans h4 hord_dvd)
        rw [hr.2]
        interval_cases r <;> simp
      have ha2 : (QuaternionGroup.a i : QuaternionGroup n) ^ 2 = 1 := by
        obtain ⟨q, hq⟩ := hord_dvd2
        rw [hq, pow_mul, pow_orderOf_eq_one, one_pow]
      have h2i : i + i = 0 := by
        rw [sq, QuaternionGroup.a_mul_a, QuaternionGroup.one_def] at ha2
        exact QuaternionGroup.a.inj ha2
      have hdvd_n : n ∣ i.val := by
        have hcast : ((2 * i.val : ℕ) : ZMod (2 * n)) = 0 := by
          calc ((2 * i.val : ℕ) : ZMod (2 * n))
              = (i.val : ZMod (2 * n)) + (i.val : ZMod (2 * n)) := by
                rw [two_mul i.val, Nat.cast_add]
            _ = i + i := by rw [ZMod.natCast_zmod_val]
            _ = 0 := h2i
        obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (2 * i.val) (2 * n)).mp hcast
        exact ⟨q, mul_left_cancel₀ (by norm_num : (2 : ℕ) ≠ 0) (by rw [hq, mul_assoc])⟩
      obtain ⟨q, hq⟩ := hdvd_n
      rw [hq, pow_mul, hω.pow_eq_one, one_pow, inv_pow, pow_mul, hω.pow_eq_one, one_pow, inv_one]
      ring
    · obtain ⟨i, hi⟩ := hπ_notM y hyM
      rw [hi]
  have hsum_Q : ∀ f : QuaternionGroup n → ZStarField,
      ∑ q : QuaternionGroup n, f q =
        (∑ i : ZMod (2 * n), f (QuaternionGroup.a i)) +
        (∑ i : ZMod (2 * n), f (QuaternionGroup.xa i)) := by
    intro f
    let eQ : ZMod (2 * n) ⊕ ZMod (2 * n) ≃ QuaternionGroup n :=
      { toFun := Sum.elim QuaternionGroup.a QuaternionGroup.xa
        invFun := fun q ↦ match q with
          | QuaternionGroup.a i => Sum.inl i
          | QuaternionGroup.xa i => Sum.inr i
        left_inv := fun s ↦ by cases s <;> rfl
        right_inv := fun q ↦ by cases q <;> rfl }
    rw [← Fintype.sum_equiv eQ (fun s ↦ f (eQ s)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
    rfl
  have hθQ_inv : ∀ q : QuaternionGroup n, θQ q⁻¹ = θQ q := fun q ↦ by
    cases q with
    | a i =>
      have hinv : (QuaternionGroup.a i : QuaternionGroup n)⁻¹ = QuaternionGroup.a (-i) :=
        inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a, add_neg_cancel,
          QuaternionGroup.a_zero])
      rw [hinv]
      change 2 - (ω ^ (-i).val + (ω⁻¹) ^ (-i).val) = 2 - (ω ^ i.val + (ω⁻¹) ^ i.val)
      have h1 : ω ^ (-i).val = (ω⁻¹) ^ i.val := quat_zmod_pow_neg hn_ne hω.pow_eq_one i
      have h2 : (ω⁻¹) ^ (-i).val = ω ^ i.val := by
        simpa [inv_inv] using
          quat_zmod_pow_neg hn_ne (ω := ω⁻¹) (by rw [inv_pow, hω.pow_eq_one, inv_one]) i
      rw [h1, h2, add_comm]
    | xa i =>
      have hinv : (QuaternionGroup.xa i : QuaternionGroup n)⁻¹ =
          QuaternionGroup.xa ((n : ZMod (2 * n)) + i) :=
        inv_eq_of_mul_eq_one_right (by
          rw [QuaternionGroup.xa_mul_xa,
            show (n : ZMod (2 * n)) + (n + i) - i = ((2 * n : ℕ) : ZMod (2 * n)) by
              push_cast; ring,
            ZMod.natCast_self, QuaternionGroup.a_zero])
      rw [hinv]
  have hω_sum : ∑ i : ZMod (2 * n), ω ^ i.val = 0 :=
    geom_sum_zmod_eq_zero hω_ne1 (by rw [mul_comm, pow_mul, hω.pow_eq_one, one_pow])
  have hωi_sum : ∑ i : ZMod (2 * n), (ω⁻¹) ^ i.val = 0 :=
    geom_sum_zmod_eq_zero (fun h ↦ hω_ne1 (inv_eq_one.mp h))
      (by rw [inv_pow, mul_comm, pow_mul, hω.pow_eq_one, one_pow, inv_one])
  have hω2_sum : ∑ i : ZMod (2 * n), (ω ^ 2) ^ i.val = 0 :=
    geom_sum_zmod_eq_zero hω2_ne1
      (by rw [← pow_mul, show 2 * (2 * n) = n * 4 by ring, pow_mul, hω.pow_eq_one, one_pow])
  have hωi2_sum : ∑ i : ZMod (2 * n), ((ω⁻¹) ^ 2) ^ i.val = 0 :=
    geom_sum_zmod_eq_zero (fun h ↦ hω2_ne1 (inv_eq_one.mp (by rwa [inv_pow] at h)))
      (by rw [inv_pow, inv_pow, ← pow_mul, show 2 * (2 * n) = n * 4 by ring, pow_mul,
        hω.pow_eq_one, one_pow, inv_one])
  have hcardQ : (Nat.card (QuaternionGroup n) : ZStarField) = 4 * (n : ZStarField) := by
    rw [QuaternionGroup.nat_card]; push_cast; rfl
  have h4n_ne : (4 * (n : ZStarField)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn_ne)
  have hθ_norm : ClassFunction.characterPairing θ θ = 3 := by
    rw [ClassFunction.characterPairing_apply]
    have hcongr : ∑ y : N, θ.1 y * θ.1 y⁻¹ = ∑ y : N, (fun q ↦ θQ q * θQ q⁻¹) (π y) :=
      Finset.sum_congr rfl fun y _ ↦ by rw [hθ_apply, hθ_apply, map_inv]
    have havg := sum_comp_surjective_hom π hπ_surj (fun q : QuaternionGroup n ↦ θQ q * θQ q⁻¹)
    rw [hcongr, havg, hcardQ, hsum_Q]
    have hxa0 : ∑ i : ZMod (2 * n), θQ (QuaternionGroup.xa i) *
        θQ (QuaternionGroup.xa i)⁻¹ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hθQ_inv]; change (0 : ZStarField) * 0 = 0; ring
    rw [hxa0, add_zero]
    have ha_sum : ∑ i : ZMod (2 * n), θQ (QuaternionGroup.a i) *
        θQ (QuaternionGroup.a i)⁻¹ = 12 * (n : ZStarField) := by
      have hexp : ∀ i : ZMod (2 * n),
          θQ (QuaternionGroup.a i) * θQ (QuaternionGroup.a i)⁻¹ =
            6 - 4 * ω ^ i.val - 4 * (ω⁻¹) ^ i.val +
              (ω ^ 2) ^ i.val + ((ω⁻¹) ^ 2) ^ i.val := fun i ↦ by
        rw [hθQ_inv]
        change (2 - (ω ^ i.val + (ω⁻¹) ^ i.val)) * (2 - (ω ^ i.val + (ω⁻¹) ^ i.val)) = _
        have hmul : ω ^ i.val * (ω⁻¹) ^ i.val = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hω_ne0, one_pow]
        have hsq1 : (ω ^ i.val) ^ 2 = (ω ^ 2) ^ i.val := by rw [← pow_mul, mul_comm, pow_mul]
        have hsq2 : ((ω⁻¹) ^ i.val) ^ 2 = ((ω⁻¹) ^ 2) ^ i.val := by
          rw [← pow_mul, mul_comm, pow_mul]
        calc (2 - (ω ^ i.val + (ω⁻¹) ^ i.val)) * (2 - (ω ^ i.val + (ω⁻¹) ^ i.val))
            = 4 + 2 * (ω ^ i.val * (ω⁻¹) ^ i.val) - 4 * ω ^ i.val - 4 * (ω⁻¹) ^ i.val +
                (ω ^ i.val) ^ 2 + ((ω⁻¹) ^ i.val) ^ 2 := by ring
          _ = 6 - 4 * ω ^ i.val - 4 * (ω⁻¹) ^ i.val +
                (ω ^ 2) ^ i.val + ((ω⁻¹) ^ 2) ^ i.val := by rw [hmul, hsq1, hsq2]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hω_sum, hωi_sum, hω2_sum, hωi2_sum]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      push_cast; ring
    rw [ha_sum]
    field_simp [h4n_ne]
    ring
  have hθ_triv : ClassFunction.characterPairing θ
      (ClassFunction.ofCharacter (Representation.trivial ZStarField N ZStarField)) = 1 := by
    rw [ClassFunction.characterPairing_apply]
    have hcongr : ∑ y : N, θ.1 y *
        (ClassFunction.ofCharacter (Representation.trivial ZStarField N ZStarField)).1 y⁻¹ =
        ∑ y : N, θQ (π y) :=
      Finset.sum_congr rfl fun y _ ↦ by
        rw [hθ_apply, ClassFunction.ofCharacter_apply]
        have htr : (Representation.trivial ZStarField N ZStarField).character y⁻¹ = 1 :=
          FDRep.character_of_trivial y⁻¹
        rw [htr, mul_one]
    have havg := sum_comp_surjective_hom π hπ_surj θQ
    rw [hcongr, havg, hcardQ, hsum_Q]
    have hxa0 : ∑ i : ZMod (2 * n), θQ (QuaternionGroup.xa i) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ rfl
    rw [hxa0, add_zero]
    have ha_sum : ∑ i : ZMod (2 * n), θQ (QuaternionGroup.a i) = 4 * (n : ZStarField) := by
      have hexp : ∀ i : ZMod (2 * n),
          θQ (QuaternionGroup.a i) = 2 - ω ^ i.val - (ω⁻¹) ^ i.val := fun i ↦ by
        change 2 - (ω ^ i.val + (ω⁻¹) ^ i.val) = _; ring
      simp_rw [hexp, Finset.sum_sub_distrib, hω_sum, hωi_sum]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      push_cast; ring
    rw [ha_sum, inv_mul_cancel₀ h4n_ne]
  let θG : ClassFunction ZStarField G := Subgroup.indClassFunction N θ
  have hθG_virt : (θG : G → ZStarField) ∈ TauCeti.virtualCharacters ZStarField G := by
    have hdef : θG = ClassFunction.ofFDRep (indFDRep (k := ZStarField) (G := G) W₀) +
        ClassFunction.ofFDRep (indFDRep (k := ZStarField) (G := G) W₁) -
        ClassFunction.ofFDRep (indFDRep (k := ZStarField) (G := G) W₂) := by
      change Subgroup.indClassFunction N
        (ClassFunction.ofFDRep W₀ + ClassFunction.ofFDRep W₁ - ClassFunction.ofFDRep W₂) = _
      rw [map_sub, map_add, Subgroup.indClassFunction_ofFDRep, Subgroup.indClassFunction_ofFDRep,
        Subgroup.indClassFunction_ofFDRep]
    have hfun : (θG : G → ZStarField) =
        (indFDRep (k := ZStarField) (G := G) W₀).character +
        (indFDRep (k := ZStarField) (G := G) W₁).character -
        (indFDRep (k := ZStarField) (G := G) W₂).character := by
      funext g; rw [hdef]; simp [ClassFunction.ofFDRep_apply]
    rw [hfun]
    exact sub_mem (add_mem (TauCeti.character_mem_virtualCharacters _)
      (TauCeti.character_mem_virtualCharacters _)) (TauCeti.character_mem_virtualCharacters _)
  have hN_ne0 : (Nat.card N : ZStarField) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := N)).ne'
  have hθG_zero : ∀ g : G, ¬ 4 ∣ orderOf g → θG.1 g = 0 := by
    intro g hg4
    have hmul := Subgroup.natCard_nsmul_indClassFun N (ClassFunction.mem_iff.mp θ.2) g
    rw [nsmul_eq_mul] at hmul
    have hsum0 : (∑ w : G, if h : w⁻¹ * g * w ∈ N then θ.1 ⟨w⁻¹ * g * w, h⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      split_ifs with hmem
      · apply hθ_zero
        rintro ⟨_, h4⟩
        have hord : orderOf (w⁻¹ * g * w) = orderOf g := by
          simpa [MulAut.conj_apply] using MulEquiv.orderOf_eq (MulAut.conj w⁻¹) g
        exact hg4 (hord ▸ h4)
      · rfl
    rw [hsum0] at hmul
    rw [Subgroup.indClassFunction_apply]
    exact (mul_eq_zero.mp hmul).resolve_left hN_ne0
  have hθG_on_S4 : ∀ s : G, (s ∈ M ∧ 4 ∣ orderOf s) → ∀ hsN : s ∈ N,
      θG.1 s = θ.1 ⟨s, hsN⟩ := by
    intro s hs hsN
    have hmul := Subgroup.natCard_nsmul_indClassFun N (ClassFunction.mem_iff.mp θ.2) s
    rw [nsmul_eq_mul] at hmul
    have hsum : (∑ w : G, if h : w⁻¹ * s * w ∈ N then θ.1 ⟨w⁻¹ * s * w, h⟩ else 0) =
        (Nat.card N : ZStarField) * θ.1 ⟨s, hsN⟩ := by
      have hterm : ∀ w : G, (if h : w⁻¹ * s * w ∈ N then θ.1 ⟨w⁻¹ * s * w, h⟩ else 0) =
          if w ∈ N then θ.1 ⟨s, hsN⟩ else 0 := fun w ↦ by
        by_cases hwN : w ∈ N
        · have hconj : w⁻¹ * s * w ∈ N := N.mul_mem (N.mul_mem (N.inv_mem hwN) hsN) hwN
          simp only [hwN, hconj, ↓reduceIte, ↓reduceDIte]
          have hcls := ClassFunction.mem_iff.mp θ.2 ⟨s, hsN⟩ ⟨w⁻¹, N.inv_mem hwN⟩
          have heq : (⟨w⁻¹ * s * w, hconj⟩ : N) =
              ⟨w⁻¹, N.inv_mem hwN⟩ * ⟨s, hsN⟩ * ⟨w⁻¹, N.inv_mem hwN⟩⁻¹ := Subtype.ext (by
            change w⁻¹ * s * w = w⁻¹ * s * w⁻¹⁻¹; rw [inv_inv])
          rw [heq, hcls]
        · simp only [hwN, ↓reduceIte]
          split_ifs with hmem
          · exact hθ_zero _ fun hwS4 ↦ hwN (hTI s w hs hwS4)
          · rfl
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun w : G ↦ w ∈ N)).card = Nat.card N := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      rw [hcard]
    rw [hsum] at hmul
    rw [Subgroup.indClassFunction_apply]
    exact mul_left_cancel₀ hN_ne0 hmul
  have hG_unit : IsUnit (Nat.card G : ZStarField) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hθG_norm : ClassFunction.characterPairing θG θG = 3 := by
    rw [TauCeti.characterPairing_ind hG_unit θ θG, ← hθ_norm,
      ClassFunction.characterPairing_apply, ClassFunction.characterPairing_apply]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y.1 ∈ M ∧ 4 ∣ orderOf y.1
    · have hyinv : y.1⁻¹ ∈ M ∧ 4 ∣ orderOf y.1⁻¹ :=
        ⟨M.inv_mem hy.1, by rw [orderOf_inv]; exact hy.2⟩
      rw [ClassFunction.comap_apply]
      change θ.1 y * θG.1 y.1⁻¹ = θ.1 y * θ.1 y⁻¹
      rw [hθG_on_S4 y.1⁻¹ hyinv (N.inv_mem y.2)]
      rfl
    · rw [hθ_zero y hy, zero_mul, zero_mul]
  have hθG_triv : ClassFunction.characterPairing θG
      (ClassFunction.ofCharacter (Representation.trivial ZStarField G ZStarField)) = 1 := by
    rw [TauCeti.characterPairing_ind hG_unit θ _]
    have hcomap : ClassFunction.comap N.subtype
        (ClassFunction.ofCharacter (Representation.trivial ZStarField G ZStarField)) =
        ClassFunction.ofCharacter (Representation.trivial ZStarField N ZStarField) := by
      refine Subtype.ext (funext fun y ↦ ?_)
      rw [ClassFunction.comap_apply, ClassFunction.ofCharacter_apply,
        ClassFunction.ofCharacter_apply]
      exact (FDRep.character_of_trivial y.1).trans (FDRep.character_of_trivial y).symm
    rw [hcomap, hθ_triv]
  exact ⟨θG, hθG_virt, hθG_zero, hθG_norm, hθG_triv⟩

/-! ### 3. Norm-3 Virtual Character Contradiction and Main Theorem -/

private lemma large_virtual_character_contradiction {G : Type} [Group G] [Fintype G]
    {P : Sylow 2 G} {t : G} (ht : IsIsolatedInvolution P t)
    (hnc : Subgroup.normalClosure ({t} : Set G) = ⊤)
    (θG : ClassFunction ZStarField G)
    (hθG_virt : (θG : G → ZStarField) ∈ TauCeti.virtualCharacters ZStarField G)
    (hθG_zero : ∀ g : G, ¬ 4 ∣ orderOf g → θG.1 g = 0)
    (hθG_norm : ClassFunction.characterPairing θG θG = 3)
    (hθG_triv : ClassFunction.characterPairing θG
      (ClassFunction.ofCharacter (Representation.trivial ZStarField G ZStarField)) = 1) :
    False := by
  let _ : Invertible (Nat.card G : ZStarField) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨c, hc⟩ := TauCeti.mem_virtualCharacters_iff.mp hθG_virt
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_irreducibleCharacter_eq_one (G := G) ZStarField
  have hsum_sq : ∑ i, c i * c i = 3 := by
    have hpair := TauCeti.characterPairing_eq_intCast_sum (f₁ := θG) (f₂ := θG) hc hc
    rw [hθG_norm] at hpair
    exact Int.cast_injective (α := ZStarField) (by rw [← hpair]; norm_num)
  have hci₀ : c i₀ = 1 := by
    let trivG : ClassFunction ZStarField G :=
      ClassFunction.ofCharacter (Representation.trivial ZStarField G ZStarField)
    have htriv_exp : (trivG : G → ZStarField) =
        ∑ i, ((if i = i₀ then (1 : ℤ) else 0 : ℤ) : ZStarField) •
          TauCeti.irreducibleCharacter ZStarField i := by
      funext g
      rw [Finset.sum_apply, Finset.sum_eq_single i₀]
      · simp [trivG, hi₀]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hpair := TauCeti.characterPairing_eq_intCast_sum (f₁ := θG) (f₂ := trivG) hc htriv_exp
    rw [hθG_triv] at hpair
    have hdot : ∑ i, c i * (if i = i₀ then (1 : ℤ) else 0) = 1 :=
      Int.cast_injective (α := ZStarField) (by rw [← hpair]; norm_num)
    simpa [mul_ite] using hdot
  have herase_sum : ∑ i ∈ Finset.univ.erase i₀, c i * c i = 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ c i * c i) (Finset.mem_univ i₀)
    rw [hci₀, mul_one, hsum_sq] at hsplit
    omega
  have hc_le1 : ∀ i ∈ Finset.univ.erase i₀, c i = 0 ∨ c i = 1 ∨ c i = -1 := by
    intro i hi
    have hle : c i * c i ≤ 2 := by
      have hnonneg : ∀ j ∈ Finset.univ.erase i₀, 0 ≤ c j * c j := fun j _ ↦ mul_self_nonneg (c j)
      have := Finset.single_le_sum hnonneg hi
      omega
    have hbound : -1 ≤ c i ∧ c i ≤ 1 := by constructor <;> by_contra h <;> nlinarith
    omega
  let S := (Finset.univ.erase i₀).filter (fun i ↦ c i ≠ 0)
  have hS_card : S.card = 2 := by
    have h1 : ∑ i ∈ Finset.univ.erase i₀, c i * c i = ∑ i ∈ S, (1 : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i₀) (fun i ↦ c i ≠ 0)]
      have hzero : ∑ i ∈ (Finset.univ.erase i₀).filter (fun i ↦ ¬ c i ≠ 0), c i * c i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have : c i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
          rw [this, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne0 : c i ≠ 0 := (Finset.mem_filter.mp hi).2
      rcases hc_le1 i (Finset.mem_filter.mp hi).1 with h0 | h1 | hm1
      · exact absurd h0 hne0
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    rw [herase_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    omega
  obtain ⟨i₁, i₂, hi₁₂, hS_eq⟩ := Finset.card_eq_two.mp hS_card
  have hi₁_mem : i₁ ∈ S := by rw [hS_eq]; simp
  have hi₂_mem : i₂ ∈ S := by rw [hS_eq]; simp
  have hi₁_ne₀ : i₁ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi₁_mem).1).1
  have hi₂_ne₀ : i₂ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi₂_mem).1).1
  have hci₁ : c i₁ = 1 ∨ c i₁ = -1 :=
    (hc_le1 i₁ (Finset.mem_filter.mp hi₁_mem).1).resolve_left (Finset.mem_filter.mp hi₁_mem).2
  have hci₂ : c i₂ = 1 ∨ c i₂ = -1 :=
    (hc_le1 i₂ (Finset.mem_filter.mp hi₂_mem).1).resolve_left (Finset.mem_filter.mp hi₂_mem).2
  have hzero_other : ∀ i : Fin (Nat.card (ConjClasses G)),
      i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → c i = 0 := by
    intro i h0 h1 h2
    by_contra hne0
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h0, Finset.mem_univ i⟩, hne0⟩
    rw [hS_eq] at hiS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiS
    rcases hiS with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  have hsum_three : ∀ f : Fin (Nat.card (ConjClasses G)) → ZStarField,
      ∑ i, (c i : ZStarField) * f i =
        f i₀ + (c i₁ : ZStarField) * f i₁ + (c i₂ : ZStarField) * f i₂ := by
    intro f
    have hsplit : ∑ i, (c i : ZStarField) * f i =
        ∑ i ∈ ({i₀, i₁, i₂} : Finset _), (c i : ZStarField) * f i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hzero_other i hi.1 hi.2.1 hi.2.2, Int.cast_zero, zero_mul]
    rw [hsplit, Finset.sum_insert (by simp [hi₁_ne₀.symm, hi₂_ne₀.symm]),
      Finset.sum_insert (by simp [hi₁₂]), Finset.sum_singleton, hci₀, Int.cast_one, one_mul,
      add_assoc]
  have hθG_eval : ∀ g : G, θG.1 g =
      ∑ i, (c i : ZStarField) * TauCeti.irreducibleCharacter ZStarField i g := fun g ↦ by
    have := congrFun hc g
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have h1_eq : (1 : ZStarField) +
      (c i₁ : ZStarField) * TauCeti.irreducibleCharacter ZStarField i₁ 1 +
      (c i₂ : ZStarField) * TauCeti.irreducibleCharacter ZStarField i₂ 1 = 0 := by
    have h0 : θG.1 1 = 0 := hθG_zero 1 (by rw [orderOf_one]; norm_num)
    rw [hθG_eval, hsum_three, hi₀] at h0
    exact h0
  have ht_eq : (1 : ZStarField) +
      (c i₁ : ZStarField) * TauCeti.irreducibleCharacter ZStarField i₁ t +
      (c i₂ : ZStarField) * TauCeti.irreducibleCharacter ZStarField i₂ t = 0 := by
    have hord_t : orderOf t = 2 :=
      orderOf_eq_prime (p := 2) (by simpa [sq] using ht.2.2.1) ht.2.1
    have h0 : θG.1 t = 0 := hθG_zero t (by rw [hord_t]; norm_num)
    rw [hθG_eval, hsum_three, hi₀] at h0
    exact h0
  have hsq_eq : (1 : ZStarField) +
      (c i₁ : ZStarField) * (TauCeti.irreducibleCharacter ZStarField i₁ t ^ 2 /
        TauCeti.irreducibleCharacter ZStarField i₁ 1) +
      (c i₂ : ZStarField) * (TauCeti.irreducibleCharacter ZStarField i₂ t ^ 2 /
        TauCeti.irreducibleCharacter ZStarField i₂ 1) = 0 := by
    have hodd : ∀ g : G, Odd (orderOf g) →
        ∑ i, (c i : ZStarField) * TauCeti.irreducibleCharacter ZStarField i g = 0 := by
      intro g hg
      rw [← hθG_eval]
      refine hθG_zero g fun h4 ↦ ?_
      obtain ⟨r, hr⟩ := hg
      omega
    have h0 := sum_coeff_character_sq_div_one_eq_zero ht (fun i ↦ (c i : ZStarField)) hodd
    rw [hsum_three, hi₀] at h0
    simpa using h0
  set d₁_nat := TauCeti.characterDegree ZStarField i₁
  set d₂_nat := TauCeti.characterDegree ZStarField i₂
  have hd₁_pos : 0 < d₁_nat := TauCeti.characterDegree_pos ZStarField i₁
  have hd₂_pos : 0 < d₂_nat := TauCeti.characterDegree_pos ZStarField i₂
  set d₁ : ZStarField := TauCeti.irreducibleCharacter ZStarField i₁ 1
  set d₂ : ZStarField := TauCeti.irreducibleCharacter ZStarField i₂ 1
  set b₁ : ZStarField := TauCeti.irreducibleCharacter ZStarField i₁ t
  set b₂ : ZStarField := TauCeti.irreducibleCharacter ZStarField i₂ t
  have hd₁_cast : d₁ = (d₁_nat : ZStarField) := TauCeti.irreducibleCharacter_one ZStarField i₁
  have hd₂_cast : d₂ = (d₂_nat : ZStarField) := TauCeti.irreducibleCharacter_one ZStarField i₂
  have hd₁_ne : d₁ ≠ 0 := by rw [hd₁_cast]; exact Nat.cast_ne_zero.mpr hd₁_pos.ne'
  have hd₂_ne : d₂ ≠ 0 := by rw [hd₂_cast]; exact Nat.cast_ne_zero.mpr hd₂_pos.ne'
  rcases hci₁ with h1 | hm1 <;> rcases hci₂ with h2 | hm2
  · rw [h1, h2] at h1_eq
    have hnat : ((1 + d₁_nat + d₂_nat : ℕ) : ZStarField) = 0 := by
      push_cast; rw [← hd₁_cast, ← hd₂_cast]; simpa using h1_eq
    have := Nat.cast_eq_zero.mp hnat
    omega
  · rw [h1, hm2] at h1_eq ht_eq hsq_eq
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul] at h1_eq ht_eq hsq_eq
    have hd₂_eq : d₂ = d₁ + 1 := by linear_combination -h1_eq
    have hb₂_eq : b₂ = b₁ + 1 := by linear_combination -ht_eq
    have hclear : d₁ * d₂ * (1 + b₁ ^ 2 / d₁ + -(b₂ ^ 2 / d₂)) = 0 := by rw [hsq_eq, mul_zero]
    have hpoly : d₁ * d₂ + b₁ ^ 2 * d₂ - b₂ ^ 2 * d₁ = 0 := by
      have : d₁ * d₂ * (1 + b₁ ^ 2 / d₁ + -(b₂ ^ 2 / d₂)) =
          d₁ * d₂ + b₁ ^ 2 * d₂ - b₂ ^ 2 * d₁ := by field_simp [hd₁_ne, hd₂_ne]; ring
      exact this ▸ hclear
    have hsq0 : (d₁ - b₁) ^ 2 = 0 := by
      rw [hd₂_eq, hb₂_eq] at hpoly
      linear_combination hpoly
    have hbi₁ : b₁ = d₁ := (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0)).symm
    exact irreducibleCharacter_involution_ne_one_of_normalClosure_eq_top ht.2.2.1 hnc
      (fun htriv ↦ hi₁_ne₀
        (TauCeti.irreducibleCharacter_injective ZStarField (htriv.trans hi₀.symm)))
      hbi₁
  · rw [hm1, h2] at h1_eq ht_eq hsq_eq
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul] at h1_eq ht_eq hsq_eq
    have hd₁_eq : d₁ = d₂ + 1 := by linear_combination -h1_eq
    have hb₁_eq : b₁ = b₂ + 1 := by linear_combination -ht_eq
    have hclear : d₁ * d₂ * (1 + -(b₁ ^ 2 / d₁) + b₂ ^ 2 / d₂) = 0 := by rw [hsq_eq, mul_zero]
    have hpoly : d₁ * d₂ - b₁ ^ 2 * d₂ + b₂ ^ 2 * d₁ = 0 := by
      have : d₁ * d₂ * (1 + -(b₁ ^ 2 / d₁) + b₂ ^ 2 / d₂) =
          d₁ * d₂ - b₁ ^ 2 * d₂ + b₂ ^ 2 * d₁ := by field_simp [hd₁_ne, hd₂_ne]; ring
      exact this ▸ hclear
    have hsq0 : (d₂ - b₂) ^ 2 = 0 := by
      rw [hd₁_eq, hb₁_eq] at hpoly
      linear_combination hpoly
    have hbi₂ : b₂ = d₂ := (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0)).symm
    exact irreducibleCharacter_involution_ne_one_of_normalClosure_eq_top ht.2.2.1 hnc
      (fun htriv ↦ hi₂_ne₀
        (TauCeti.irreducibleCharacter_injective ZStarField (htriv.trans hi₀.symm)))
      hbi₂
  · rw [hm1, hm2] at h1_eq
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1_eq
    have hnat : ((d₁_nat + d₂_nat : ℕ) : ZStarField) = (1 : ℕ) := by
      push_cast; rw [← hd₁_cast, ← hd₂_cast]; linear_combination -h1_eq
    have := Nat.cast_injective (R := ZStarField) hnat
    omega

/-- **Brauer-Suzuki theorem for $|P| \ge 16$**: a finite group $G$ with $\langle t^G \rangle = G$,
an isolated involution $t \in P$, and generalized quaternion Sylow $2$-subgroup
$P \cong Q_{2^{m+1}}$ ($m \ge 3$) cannot exist. -/
theorem brauer_suzuki_large {G : Type} [Group G] [Finite G] {P : Sylow 2 G} {t : G}
    (ht : IsIsolatedInvolution P t)
    (hnc : Subgroup.normalClosure ({t} : Set G) = ⊤)
    {m : ℕ} (hm : 3 ≤ m) (e : QuaternionGroup (2 ^ (m - 1)) ≃* P) : False := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨M, N, π, hπ_surj, hπ_M, hπ_notM, hTI⟩ := large_local_surjection ht hm e
  obtain ⟨θG, hvirt, hzero, hnorm, htriv⟩ :=
    large_induced_virtual_character hm M N π hπ_surj hπ_M hπ_notM hTI
  exact large_virtual_character_contradiction ht hnc θG hvirt hzero hnorm htriv

end PraegerSocle
