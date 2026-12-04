module

public import PaperLib.GroupTheory.LatticeNormalReflection.BrandlPGroup
public import PaperLib.GroupTheory.LatticeNormalReflection.NonnormalConjClasses

import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.PGroup

/-!
# Brandl's Classification of Finite Groups with $\gamma(G) = 1$

This module proves **Brandl's Theorem (1995)** classifying all finite groups with a unique
conjugacy class of non-normal subgroups ($\gamma(G) = \mathrm{nonNormalConjClassCount}(G) = 1$).

## Main declarations

- `Group.nonNormalConjClassCount_eq_one_iff`: a finite group $G$ satisfies $\gamma(G) = 1$ if and
  only if either:
  1. $G \simeq* \mathrm{ModularMaximalCyclicGroup}\ p\ k$ for a prime $p$ and $k \in \mathbb{N}$
     with $p \neq 2 \lor 0 < k$ (the nilpotent / $p$-group case, $M(p^{k+3})$); or
  2. $G \simeq* \mathrm{SplitMetacyclicGroup}\ p\ (q^n)\ u\ hu$ for primes $p, q$, integer
     $n \ge 1$, and unit $u \in (\mathbb{Z}/p\mathbb{Z})^\times$ of order $q$ (the non-nilpotent
     case, $\mathbb{Z}_p \rtimes \mathbb{Z}_{q^n}$ with
     $[\mathbb{Z}_p, \Phi(\mathbb{Z}_{q^n})] = 1$).

## Source correspondence

- Brandl (1995), *Groups with few non-normal subgroups*, Comm. Algebra 23 (1995), 2091–2098.
- Lazorec & Tărnăuceanu (2018), *Finite groups with two relative subgroup commutativity degrees*
  (`arXiv:1801.09133`), Theorem 2.1.
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Group

section BrandlClassification

variable {G : Type*} [Group G]

/-- **Non-nilpotent case of Brandl's Theorem**: if `G` is a finite non-nilpotent group with
$\gamma(G) = 1$, then $G \simeq* \mathrm{SplitMetacyclicGroup}\ p\ (q^n)\ u\ hu$ for some primes
$p, q$, integer $n \ge 1$, and unit $u \in (\mathbb{Z}/p\mathbb{Z})^\times$ of order $q$. -/
private lemma brandl_of_not_isNilpotent [Finite G] (hγ : nonNormalConjClassCount G = 1)
    (hnn : ¬ IsNilpotent G) :
    ∃ (p q n : ℕ), p.Prime ∧ q.Prime ∧ 1 ≤ n ∧
      ∃ (u : (ZMod p)ˣ), orderOf u = q ∧ ∃ (hu : u ^ (q ^ n) = 1),
        Nonempty (G ≃* SplitMetacyclicGroup p (q ^ n) u hu) := by
  obtain ⟨H, hH_not_norm, hall⟩ := nonNormalConjClassCount_eq_one_iff_exists_orbit.mp hγ
  obtain ⟨hH_cyc, q, n, hq, hn, hH_card⟩ :=
    isCyclic_and_card_prime_pow_of_orbit_all hH_not_norm hall
  have : Fact q.Prime := ⟨hq⟩
  have hqn_pos : 0 < q ^ n := pow_pos hq.pos n
  have hex_sylow :
      ∃ (r : ℕ) (_ : Fact r.Prime) (P : Sylow r G), ¬ (P : Subgroup G).Normal := by
    by_contra h
    push Not at h
    exact hnn ((isNilpotent_of_finite_tfae (G := G)).out 4 1 rfl rfl |>.mp h)
  obtain ⟨r, hr_fact, P, hP_not_norm⟩ := hex_sylow
  have hP_card : Nat.card (P : Subgroup G) = q ^ n :=
    (natCard_eq_of_mem_orbit (hall P hP_not_norm)).trans hH_card
  have hrq : r = q := by
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    have hqdvd : q ∣ r ^ k := (hk.symm.trans hP_card) ▸ dvd_pow_self q (by omega)
    exact ((Nat.prime_dvd_prime_iff_eq hq hr_fact.out).mp (hq.dvd_of_dvd_pow hqdvd)).symm
  subst hrq
  have hfact_r : (Nat.card G).factorization r = n := by
    have h1 := P.card_eq_multiplicity
    rw [hP_card] at h1
    exact (Nat.pow_right_injective hq.two_le h1).symm
  have hsylow_norm :
      ∀ (s : ℕ) [Fact s.Prime] (R : Sylow s G), s ≠ r → (R : Subgroup G).Normal := by
    intro s hs R hsr
    refine normal_of_card_ne hall fun hEq ↦ ?_
    obtain ⟨k, hk⟩ := R.isPGroup.exists_card_eq
    have hrdvd : r ∣ s ^ k := (hk.symm.trans (hEq.trans hH_card)) ▸ dvd_pow_self r (by omega)
    exact hsr ((Nat.prime_dvd_prime_iff_eq hq hs.out).mp (hq.dvd_of_dvd_pow hrdvd)).symm
  classical
  let _ := Fintype.ofFinite G
  let S : Finset (Subgroup G) :=
    ((Nat.card G).primeFactors.filter (· ≠ r)).biUnion fun s ↦
      if hs : s.Prime then
        have : Fact s.Prime := ⟨hs⟩
        Finset.univ.image fun R : Sylow s G ↦ (R : Subgroup G)
      else ∅
  have hS_prop : ∀ N ∈ S, N.Normal ∧ Nat.Coprime (Nat.card N) r := by
    intro N hN
    simp only [S, Finset.mem_biUnion, Finset.mem_filter] at hN
    rcases hN with ⟨s, ⟨hs_pf, hsr⟩, hN'⟩
    have hsp : s.Prime := Nat.prime_of_mem_primeFactors hs_pf
    have : Fact s.Prime := ⟨hsp⟩
    simp only [hsp, ↓reduceDIte] at hN'
    rcases Finset.mem_image.mp hN' with ⟨R, _, rfl⟩
    refine ⟨hsylow_norm s R hsr, ?_⟩
    obtain ⟨k, hk⟩ := R.isPGroup.exists_card_eq
    rw [hk]
    exact (hsp.coprime_iff_not_dvd.mpr fun h ↦
      hsr ((Nat.prime_dvd_prime_iff_eq hsp hq).mp h)).pow_left k
  let M : Subgroup G := ⨆ N ∈ S, N
  have hcop_join : ∀ T : Finset (Subgroup G),
      (∀ N ∈ T, N.Normal ∧ Nat.Coprime (Nat.card N) r) →
        (⨆ N ∈ T, N).Normal ∧ Nat.Coprime (Nat.card (⨆ N ∈ T, N : Subgroup G)) r := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert A U _ ih =>
      intro hAU
      have hA := hAU A (Finset.mem_insert_self A U)
      have hU := ih fun N hN ↦ hAU N (Finset.mem_insert_of_mem hN)
      have hAn : A.Normal := hA.1
      have hUn : (⨆ N ∈ U, N).Normal := hU.1
      have hsup_eq : (⨆ N ∈ insert A U, N) = A ⊔ (⨆ N ∈ U, N) := by
        simp [iSup_or, iSup_sup_eq]
      rw [hsup_eq]
      refine ⟨Subgroup.sup_normal A _, ?_⟩
      have hdvd : Nat.card (A ⊔ ⨆ N ∈ U, N : Subgroup G) ∣
          Nat.card A * Nat.card (⨆ N ∈ U, N : Subgroup G) :=
        ⟨Nat.card (A ⊓ ⨆ N ∈ U, N : Subgroup G),
          (card_sup_mul_card_inf_of_normal A (⨆ N ∈ U, N)).symm⟩
      exact (hA.2.mul_left hU.2).coprime_dvd_left hdvd
  have hM_norm : M.Normal := (hcop_join S hS_prop).1
  have hM_cop : Nat.Coprime (Nat.card M) r := (hcop_join S hS_prop).2
  have hM_inf_H : M ⊓ H = ⊥ :=
    (Subgroup.eq_bot_iff_card _).mpr <|
      Nat.eq_one_of_dvd_coprimes (hM_cop.pow_right n)
        (Subgroup.card_dvd_of_le inf_le_left) (hH_card ▸ Subgroup.card_dvd_of_le inf_le_right)
  have hMH_card : Nat.card (M ⊔ H : Subgroup G) = Nat.card M * r ^ n := by
    have h1 := card_sup_mul_card_inf_of_normal M H
    rwa [hM_inf_H, Subgroup.card_bot, mul_one, hH_card] at h1
  have hMH_top : M ⊔ H = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ (Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _) ?_)
    rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
    intro s
    by_cases hs_pf : s ∈ (Nat.card G).primeFactors
    · have hsp : s.Prime := Nat.prime_of_mem_primeFactors hs_pf
      have : Fact s.Prime := ⟨hsp⟩
      by_cases hsr : s = r
      · subst hsr
        rw [hfact_r, hMH_card, Nat.factorization_mul Nat.card_pos.ne' hqn_pos.ne',
          Finsupp.add_apply, Nat.Prime.factorization_pow hq, Finsupp.single_eq_same]
        omega
      · obtain R : Sylow s G := Classical.arbitrary ..
        have hR_mem_S : (R : Subgroup G) ∈ S := by
          simp only [S, Finset.mem_biUnion, Finset.mem_filter]
          refine ⟨s, ⟨hs_pf, hsr⟩, ?_⟩
          simp only [hsp, ↓reduceDIte]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ R)
        have hR_le_M : (R : Subgroup G) ≤ M := le_biSup (fun N : Subgroup G ↦ N) hR_mem_S
        have hdvd : Nat.card (R : Subgroup G) ∣ Nat.card (M ⊔ H : Subgroup G) :=
          Subgroup.card_dvd_of_le (hR_le_M.trans le_sup_left)
        rw [R.card_eq_multiplicity] at hdvd
        exact (hsp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
    · have h0 : (Nat.card G).factorization s = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [h0]; exact Nat.zero_le _
  have hG_card : Nat.card G = Nat.card M * r ^ n := by
    rw [← Subgroup.card_top, ← hMH_top, hMH_card]
  have hM_ne_bot : M ≠ ⊥ := fun hbot ↦ by
    rw [hbot, bot_sup_eq] at hMH_top; exact hH_not_norm (hMH_top ▸ Subgroup.normal_top)
  have hsub_M_norm : ∀ K : Subgroup G, K ≤ M → K.Normal := fun K hKM ↦
    normal_of_card_ne hall fun hEq ↦ by
      have hcopK : Nat.Coprime (Nat.card K) r :=
        hM_cop.coprime_dvd_left (Subgroup.card_dvd_of_le hKM)
      rw [hEq, hH_card] at hcopK
      exact hq.not_dvd_one (hcopK.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self r (by omega)) dvd_rfl)
  have hcomm_le_of_lt : ∀ K : Subgroup G, K ≠ ⊥ → K < M → ⁅M, H⁆ ≤ K := by
    intro K hK_ne hK_lt
    have hK_norm : K.Normal := hsub_M_norm K hK_lt.le
    have hKH_gt : H < K ⊔ H := lt_of_le_of_ne le_sup_right fun heq ↦
      hK_ne (eq_bot_iff.mpr (hM_inf_H ▸ le_inf hK_lt.le (le_sup_left.trans heq.symm.le)))
    have hKH_norm : (K ⊔ H).Normal := (normal_of_lt_or_gt hall).2 (K ⊔ H) hKH_gt
    have hcomm_le_inf : ⁅M, H⁆ ≤ M ⊓ (K ⊔ H) := by
      rw [Subgroup.commutator_le]
      intro m hm h hh
      refine ⟨?_, ?_⟩
      · have heq : ⁅m, h⁆ = m * (h * m⁻¹ * h⁻¹) := by rw [commutatorElement_def]; group
        exact heq ▸ mul_mem hm (hM_norm.conj_mem m⁻¹ (inv_mem hm) h)
      · have hh_sup : h ∈ K ⊔ H := le_sup_right (α := Subgroup G) hh
        have heq : ⁅m, h⁆ = (m * h * m⁻¹) * h⁻¹ := by rw [commutatorElement_def]
        exact heq ▸ mul_mem (hKH_norm.conj_mem h hh_sup m) (Subgroup.inv_mem _ hh_sup)
    have hmod : M ⊓ (K ⊔ H) = K := by
      have h1 := Subgroup.inf_sup_assoc_of_le (H := H) (K := M) (N := K)
        (Subgroup.mul_normal H K) hK_lt.le
      rw [sup_comm K H, ← h1, hM_inf_H, bot_sup_eq]
    exact hmod ▸ hcomm_le_inf
  have hcomm_MH_ne : ⁅M, H⁆ ≠ ⊥ := fun hbot ↦ hH_not_norm <| by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hMH_top]
    exact sup_le ((Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot).trans
      (Subgroup.centralizer_le_normalizer _)) Subgroup.le_normalizer
  obtain ⟨b_sub, hb_ord_sub⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  let b : G := b_sub
  have hb_mem : b ∈ H := b_sub.2
  have hb_ord : orderOf b = r ^ n := by rw [Subgroup.orderOf_coe, hb_ord_sub, hH_card]
  have hH_eq_zb : H = Subgroup.zpowers b :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hb_mem)
      (by rw [Nat.card_zpowers, hb_ord, hH_card])).symm
  let H₀ : Subgroup G := Subgroup.zpowers (b ^ r)
  have hH₀_le : H₀ ≤ H := Subgroup.zpowers_le.mpr (pow_mem hb_mem r)
  have hH₀_card : Nat.card H₀ = r ^ (n - 1) := by
    rw [Nat.card_zpowers, orderOf_pow' b hq.ne_zero, hb_ord,
      Nat.gcd_eq_right (dvd_pow_self r (by omega))]
    have hdiv : r ^ n / r = r ^ (n - 1) := by
      calc r ^ n / r = r ^ (n - 1 + 1) / r := by congr 2; omega
        _ = (r ^ (n - 1) * r) / r := by rw [pow_succ]
        _ = r ^ (n - 1) := Nat.mul_div_cancel _ hq.pos
    exact hdiv
  have hH₀_lt : H₀ < H := lt_of_le_of_ne hH₀_le fun heq ↦ by
    have h1 : Nat.card H₀ = Nat.card H := by rw [heq]
    rw [hH₀_card, hH_card] at h1
    have h2 := Nat.pow_right_injective hq.two_le h1
    omega
  have hH₀_norm : H₀.Normal := (normal_of_lt_or_gt hall).1 H₀ hH₀_lt
  have hbr_comm_M : ∀ m ∈ M, Commute (b ^ r) m := fun m hm ↦ by
    have hcomm_mem : ⁅b ^ r, m⁆ ∈ H₀ ⊓ M := by
      refine ⟨?_, ?_⟩
      · have heq : ⁅b ^ r, m⁆ = b ^ r * (m * (b ^ r)⁻¹ * m⁻¹) := by
          rw [commutatorElement_def]; group
        exact heq ▸ mul_mem (Subgroup.mem_zpowers _)
          (hH₀_norm.conj_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) m)
      · have heq : ⁅b ^ r, m⁆ = (b ^ r * m * (b ^ r)⁻¹) * m⁻¹ := by
          rw [commutatorElement_def]
        exact heq ▸ mul_mem (hM_norm.conj_mem m hm _) (Subgroup.inv_mem _ hm)
    have hinf : H₀ ⊓ M = ⊥ :=
      eq_bot_iff.mpr ((inf_le_inf_right M hH₀_le).trans (by rw [inf_comm, hM_inf_H]))
    rwa [hinf, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hcomm_mem
  have hM_gt : 1 < Nat.card M := (Subgroup.one_lt_card_iff_ne_bot M).mpr hM_ne_bot
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hM_gt.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hpr_ne : p ≠ r := fun heq ↦
    hp.not_dvd_one (hM_cop.gcd_eq_one ▸ Nat.dvd_gcd hpdvd (heq ▸ dvd_rfl))
  have hM_card : Nat.card M = p := by
    by_contra hne_p
    obtain ⟨K, hK_card, hK_le⟩ : ∃ K : Subgroup G, Nat.card K = p ∧ K ≤ M := by
      obtain ⟨K₀, hK₀_card⟩ :=
        Sylow.exists_subgroup_card_pow_prime (G := M) p (n := 1) (by rw [pow_one]; exact hpdvd)
      refine ⟨K₀.map M.subtype, ?_, Subgroup.map_subtype_le K₀⟩
      rw [Subgroup.card_map_of_injective M.subtype_injective, hK₀_card, pow_one]
    have hK_ne : K ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot K).mp (hK_card ▸ hp.one_lt)
    have hK_lt : K < M := lt_of_le_of_ne hK_le fun heq ↦ hne_p (by rw [← heq, hK_card])
    have hcomm_le_K : ⁅M, H⁆ ≤ K := hcomm_le_of_lt K hK_ne hK_lt
    have hcomm_eq_K : ⁅M, H⁆ = K := by
      rcases (Nat.dvd_prime hp).mp (hK_card ▸ Subgroup.card_dvd_of_le hcomm_le_K) with h1 | hp_eq
      · exact absurd ((Subgroup.eq_bot_iff_card _).mpr h1) hcomm_MH_ne
      · exact Subgroup.eq_of_le_of_card_ge hcomm_le_K (by rw [hp_eq, hK_card])
    have hK_le_all : ∀ L : Subgroup G, L ≠ ⊥ → L ≤ M → K ≤ L :=
      fun L hL_ne hL_le ↦ by
      rcases eq_or_lt_of_le hL_le with rfl | hL_lt
      · exact hK_le
      · exact hcomm_eq_K ▸ hcomm_le_of_lt L hL_ne hL_lt
    have hex_x : ∃ x ∈ M, x ∉ K := by
      by_contra h; push Not at h; exact hK_lt.ne (le_antisymm hK_le h)
    obtain ⟨x, hxM, hxK⟩ := hex_x
    have hx_ne : x ≠ 1 := fun h1 ↦ hxK (h1 ▸ K.one_mem)
    have hK_le_zx : K ≤ Subgroup.zpowers x :=
      hK_le_all _ (by rw [ne_eq, Subgroup.zpowers_eq_bot]; exact hx_ne)
        (Subgroup.zpowers_le.mpr hxM)
    have hcomm_bx_K : ⁅b, x⁆ ∈ K := by
      have h1 : ⁅x, b⁆ ∈ K := hcomm_eq_K ▸ Subgroup.commutator_mem_commutator hxM hb_mem
      rw [← commutatorElement_inv]; exact inv_mem h1
    let k : G := ⁅b, x⁆
    have hbx : b * x * b⁻¹ = k * x := by dsimp only [k]; rw [commutatorElement_def]; group
    have hk_comm_x : Commute k x := by
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hK_le_zx hcomm_bx_K)
      change Commute ⁅b, x⁆ x
      rw [← hj]; exact Commute.zpow_left (Commute.refl x) j
    have hk_pow_p : k ^ p = 1 := by
      have h1 : (⟨k, hcomm_bx_K⟩ : K) ^ Nat.card K = 1 := by
        let _ := Fintype.ofFinite K; rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      exact congrArg Subtype.val (hK_card ▸ h1)
    have hb_comm_xp : Commute b (x ^ p) := by
      have h1 : b * x ^ p * b⁻¹ = (b * x * b⁻¹) ^ p := by
        simpa only [MulAut.conj_apply] using map_pow (MulAut.conj b) x p
      rw [hbx, hk_comm_x.mul_pow, hk_pow_p, one_mul] at h1
      exact mul_inv_eq_iff_eq_mul.mp h1
    have hxp_ne : x ^ p ≠ 1 := fun hxp1 ↦ by
      rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hxp1) with h1 | hp_eq
      · exact hx_ne (orderOf_eq_one_iff.mp h1)
      · have hzx_eq_K : Subgroup.zpowers x = K :=
          (Subgroup.eq_of_le_of_card_ge hK_le_zx (by rw [hK_card, Nat.card_zpowers, hp_eq])).symm
        exact hxK (hzx_eq_K ▸ Subgroup.mem_zpowers x)
    have hK_le_zxp : K ≤ Subgroup.zpowers (x ^ p) :=
      hK_le_all _ (by rw [ne_eq, Subgroup.zpowers_eq_bot]; exact hxp_ne)
        (Subgroup.zpowers_le.mpr (pow_mem hxM p))
    have hb_comm_K : ∀ z ∈ K, Commute b z := fun z hz ↦ by
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hK_le_zxp hz)
      exact hb_comm_xp.zpow_right j
    have hb_comm_M : ∀ m ∈ M, Commute b m := fun m hm ↦ by
      have hcm_K : ⁅b, m⁆ ∈ K := by
        have h1 : ⁅m, b⁆ ∈ K := hcomm_eq_K ▸ Subgroup.commutator_mem_commutator hm hb_mem
        rw [← commutatorElement_inv]; exact inv_mem h1
      have hbm : b * m * b⁻¹ = ⁅b, m⁆ * m := by rw [commutatorElement_def]; group
      have hcb : Commute b ⁅b, m⁆ := hb_comm_K ⁅b, m⁆ hcm_K
      have hpow_conj : ∀ j : ℕ, b ^ j * m * (b ^ j)⁻¹ = ⁅b, m⁆ ^ j * m := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          calc b ^ (j + 1) * m * (b ^ (j + 1))⁻¹
              = b * (b ^ j * m * (b ^ j)⁻¹) * b⁻¹ := by rw [pow_succ']; group
            _ = (b * ⁅b, m⁆ ^ j) * (m * b⁻¹) := by rw [ih]; group
            _ = (⁅b, m⁆ ^ j * b) * (m * b⁻¹) := by rw [(hcb.pow_right j).eq]
            _ = ⁅b, m⁆ ^ j * (b * m * b⁻¹) := by group
            _ = ⁅b, m⁆ ^ (j + 1) * m := by rw [hbm, ← mul_assoc, ← pow_succ]
      have hqn_eq := hpow_conj (r ^ n)
      have hbrn1 : b ^ (r ^ n) = 1 := hb_ord ▸ pow_orderOf_eq_one b
      rw [hbrn1, one_mul, inv_one, mul_one] at hqn_eq
      have hcm_qn : ⁅b, m⁆ ^ (r ^ n) = 1 :=
        mul_right_cancel (hqn_eq.symm.trans (one_mul m).symm)
      have hcm_p : ⁅b, m⁆ ^ p = 1 := by
        have h1 : (⟨⁅b, m⁆, hcm_K⟩ : K) ^ Nat.card K = 1 := by
          let _ := Fintype.ofFinite K; rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        exact congrArg Subtype.val (hK_card ▸ h1)
      have hcop_prn : Nat.Coprime p (r ^ n) :=
        (hp.coprime_iff_not_dvd.mpr fun h ↦
          hpr_ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)).pow_right n
      exact commutatorElement_eq_one_iff_commute.mp (orderOf_eq_one_iff.mp
        (Nat.eq_one_of_dvd_coprimes hcop_prn
          (orderOf_dvd_of_pow_eq_one hcm_p) (orderOf_dvd_of_pow_eq_one hcm_qn)))
    apply hcomm_MH_ne
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro m hm h hh
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hH_eq_zb ▸ hh)
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
    exact (hb_comm_M m hm).symm.zpow_right j
  have hM_cyc : IsCyclic M := isCyclic_of_prime_card hM_card
  obtain ⟨a_sub, ha_ord_sub⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := M)
  let a : G := a_sub
  have ha_mem : a ∈ M := a_sub.2
  have ha_ord : orderOf a = p := by rw [Subgroup.orderOf_coe, ha_ord_sub, hM_card]
  have hM_eq_za : M = Subgroup.zpowers a :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ha_mem)
      (by rw [Nat.card_zpowers, ha_ord, hM_card])).symm
  obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp
    (show b * a * b⁻¹ ∈ Subgroup.zpowers a from hM_eq_za ▸ hM_norm.conj_mem a ha_mem b)
  have ht_eq : b * a * b⁻¹ = a ^ t := ht.symm
  have ht_ne0 : (t : ZMod p) ≠ 0 := fun h0 ↦ by
    have ha_t : a ^ t = 1 := orderOf_dvd_iff_zpow_eq_one.mp
      (ha_ord.symm ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp h0)
    rw [ha_t] at ht_eq
    have ha1 : a = 1 := by simpa [mul_assoc] using congrArg (fun g ↦ b⁻¹ * g * b) ht_eq
    rw [ha1, orderOf_one] at ha_ord
    exact hp.ne_one ha_ord.symm
  let u : (ZMod p)ˣ := Units.mk0 (t : ZMod p) ht_ne0
  have hzpow_a : ∀ z₁ z₂ : ℤ, (z₁ : ZMod p) = (z₂ : ZMod p) → a ^ z₁ = a ^ z₂ :=
    fun z₁ z₂ h ↦ by
    obtain ⟨c, hc⟩ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (z₁ - z₂) p).mp (by push_cast; rw [h, sub_self])
    rw [show z₁ = z₂ + (p : ℤ) * c by linarith, zpow_add, zpow_mul, zpow_natCast,
      ← ha_ord, pow_orderOf_eq_one, one_zpow, mul_one]
  have hu_conj : b * a * b⁻¹ = a ^ (ZMod.cast (u : ZMod p) : ℤ) :=
    ht_eq.trans (hzpow_a t _ (by simp [u]))
  have hconj_pow : ∀ k : ℕ, b ^ k * a * (b ^ k)⁻¹ =
      a ^ (ZMod.cast ((u ^ k : (ZMod p)ˣ) : ZMod p) : ℤ) := fun k ↦ by
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, inv_one, mul_one, Units.val_one]
      simpa using hzpow_a 1 (ZMod.cast (1 : ZMod p) : ℤ) (by simp)
    | succ k ih =>
      have hre : b ^ (k + 1) * a * (b ^ (k + 1))⁻¹ =
          b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by
        rw [pow_succ']; group
      rw [hre, ih, ← MulAut.conj_apply b, map_zpow, MulAut.conj_apply, hu_conj, ← zpow_mul]
      exact hzpow_a _ _ (by push_cast; simp [pow_succ'])
  have hu_pow_r : u ^ r = 1 := by
    have h1 := hconj_pow r
    rw [mul_inv_eq_iff_eq_mul.mpr (hbr_comm_M a ha_mem).eq] at h1
    have h3 : a ^ ((ZMod.cast ((u ^ r : (ZMod p)ˣ) : ZMod p) : ℤ) - 1) = 1 := by
      rw [zpow_sub, zpow_one, ← h1, mul_inv_cancel]
    have hdvd : (p : ℤ) ∣ (ZMod.cast ((u ^ r : (ZMod p)ˣ) : ZMod p) : ℤ) - 1 := by
      simpa [ha_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h3
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    rw [Int.cast_sub, Int.cast_one, ZMod.intCast_zmod_cast] at hz
    rw [sub_eq_zero] at hz
    exact Units.ext (by simpa using hz)
  have hu_ne_one : u ≠ 1 := fun hu1 ↦ by
    rw [hu1, Units.val_one] at hu_conj
    have hba : b * a * b⁻¹ = a :=
      hu_conj.trans (by simpa using hzpow_a (ZMod.cast (1 : ZMod p) : ℤ) 1 (by simp))
    have hcomm_ab : Commute a b := (mul_inv_eq_iff_eq_mul.mp hba).symm
    apply hcomm_MH_ne
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro m hm h hh
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hM_eq_za ▸ hm)
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hH_eq_zb ▸ hh)
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
    exact (hcomm_ab.zpow_left i).zpow_right j
  have hu_ord : orderOf u = r :=
    ((Nat.dvd_prime hr_fact.out).mp (orderOf_dvd_of_pow_eq_one hu_pow_r)).resolve_left
      fun h1 ↦ hu_ne_one (orderOf_eq_one_iff.mp h1)
  have hu_rn : u ^ (r ^ n) = 1 := by
    rw [show r ^ n = r * r ^ (n - 1) by rw [← pow_succ']; congr 1; omega,
      pow_mul, hu_pow_r, one_pow]
  have hdisj : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
    rw [← hM_eq_za, ← hH_eq_zb]; exact hM_inf_H
  exact ⟨p, r, n, hp, hr_fact.out, hn, u, hu_ord, hu_rn,
    ⟨(SplitMetacyclicGroup.mulEquivOfOrder hp.ne_zero hqn_pos.ne' hu_rn
      ha_ord hb_ord hu_conj hdisj
      (hM_card ▸ hG_card)).symm⟩⟩


/-- **Nilpotent case of Brandl's Theorem**: if `G` is a finite nilpotent group with
$\gamma(G) = 1$, then $G$ is a finite $q$-group for some prime $q$, hence isomorphic to
`ModularMaximalCyclicGroup q k` with $q \neq 2 \lor 0 < k$. -/
private lemma brandl_of_isNilpotent [Finite G] (hγ : nonNormalConjClassCount G = 1)
    (hnil : IsNilpotent G) :
    ∃ (p k : ℕ), p.Prime ∧ (p ≠ 2 ∨ 0 < k) ∧
      Nonempty (G ≃* ModularMaximalCyclicGroup p k) := by
  obtain ⟨H, hH_not_norm, hall⟩ := nonNormalConjClassCount_eq_one_iff_exists_orbit.mp hγ
  obtain ⟨_, q, n, hq, hn, hH_card⟩ :=
    isCyclic_and_card_prime_pow_of_orbit_all hH_not_norm hall
  have : Fact q.Prime := ⟨hq⟩
  have hsylow_norm : ∀ (s : ℕ) [Fact s.Prime] (R : Sylow s G), (R : Subgroup G).Normal :=
    ((isNilpotent_of_finite_tfae (G := G)).out 1 4 rfl rfl).mp hnil
  have hG_p : IsPGroup q G := by
    rw [IsPGroup.iff_card]
    refine ⟨(Nat.card G).factorization q, ?_⟩
    by_contra hne
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hex_r : ∃ r ∈ (Nat.card G).primeFactors, r ≠ q := by
      by_contra hall_q
      push Not at hall_q
      apply hne
      have hprod := Nat.prod_factorization_pow_eq_self hpos.ne'
      rw [Finsupp.prod] at hprod
      have hsupp : (Nat.card G).factorization.support ⊆ {q} := by
        intro r hr
        rw [Nat.support_factorization] at hr
        exact Finset.mem_singleton.mpr (hall_q r hr)
      have hprod2 : ∏ r ∈ (Nat.card G).factorization.support, r ^ (Nat.card G).factorization r =
          q ^ (Nat.card G).factorization q := by
        by_cases hq_mem : q ∈ (Nat.card G).factorization.support
        · have heq : (Nat.card G).factorization.support = {q} :=
            Finset.Subset.antisymm hsupp (Finset.singleton_subset_iff.mpr hq_mem)
          rw [heq, Finset.prod_singleton]
        · have heq : (Nat.card G).factorization.support = ∅ := by
            ext r; simp only [Finset.notMem_empty, iff_false]
            intro hr; exact hq_mem (Finset.mem_singleton.mp (hsupp hr) ▸ hr)
          rw [heq, Finset.prod_empty, Finsupp.notMem_support_iff.mp hq_mem, pow_zero]
      exact hprod.symm.trans hprod2
    obtain ⟨r, hr_pf, hrq⟩ := hex_r
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
    have : Fact r.Prime := ⟨hrp⟩
    obtain ⟨P, hH_le_P⟩ : ∃ P : Sylow q G, H ≤ (P : Subgroup G) :=
      (IsPGroup.iff_card.mpr ⟨n, hH_card⟩).exists_le_sylow
    obtain R : Sylow r G := Classical.arbitrary ..
    have hP_norm : (P : Subgroup G).Normal := hsylow_norm q P
    have hR_norm : (R : Subgroup G).Normal := hsylow_norm r R
    have hR_ne_bot : (R : Subgroup G) ≠ ⊥ := by
      rw [← Subgroup.one_lt_card_iff_ne_bot, R.card_eq_multiplicity]
      have hfac_pos : 0 < (Nat.card G).factorization r :=
        Nat.Prime.factorization_pos_of_dvd hrp hpos.ne' (Nat.dvd_of_mem_primeFactors hr_pf)
      exact one_lt_pow₀ hrp.one_lt hfac_pos.ne'
    have hPR_bot : (P : Subgroup G) ⊓ (R : Subgroup G) = ⊥ := by
      refine (Subgroup.eq_bot_iff_card _).mpr ?_
      obtain ⟨kp, hkp⟩ := P.isPGroup.exists_card_eq
      obtain ⟨kr, hkr⟩ := R.isPGroup.exists_card_eq
      have hcop : Nat.Coprime (Nat.card (P : Subgroup G)) (Nat.card (R : Subgroup G)) := by
        rw [hkp, hkr]
        exact ((hq.coprime_iff_not_dvd.mpr fun h ↦
          hrq ((Nat.prime_dvd_prime_iff_eq hq hrp).mp h).symm).pow_left kp).pow_right kr
      exact Nat.eq_one_of_dvd_coprimes hcop
        (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)
    have hRH_gt : H < (R : Subgroup G) ⊔ H := lt_of_le_of_ne le_sup_right fun heq ↦
      hR_ne_bot (eq_bot_iff.mpr (hPR_bot ▸ le_inf (le_sup_left.trans (heq.symm.le.trans hH_le_P))
        le_rfl))
    have hRH_norm : ((R : Subgroup G) ⊔ H).Normal := (normal_of_lt_or_gt hall).2 _ hRH_gt
    have hmod : (P : Subgroup G) ⊓ ((R : Subgroup G) ⊔ H) = H := by
      have h1 := Subgroup.inf_sup_assoc_of_le (H := (R : Subgroup G)) (K := (P : Subgroup G))
        (N := H) (Subgroup.normal_mul (R : Subgroup G) H) hH_le_P
      rw [← h1, hPR_bot, bot_sup_eq]
    have hH_norm : H.Normal := hmod ▸ Subgroup.normal_inf_normal (P : Subgroup G)
      ((R : Subgroup G) ⊔ H)
    exact hH_not_norm hH_norm
  obtain ⟨k, hcond, he⟩ := brandl_of_isPGroup hq hG_p hγ
  exact ⟨q, k, hq, hcond, he⟩

/-- **Brandl's Theorem (1995)**: a finite group $G$ has exactly one conjugacy class of non-normal
subgroups ($\gamma(G) = 1$) if and only if either:
1. $G \simeq* \mathrm{ModularMaximalCyclicGroup}\ p\ k$ for a prime $p$ and $k \in \mathbb{N}$
   with $p \neq 2 \lor 0 < k$ (the nilpotent / $p$-group family $M(p^{k+3})$); or
2. $G \simeq* \mathrm{SplitMetacyclicGroup}\ p\ (q^n)\ u\ hu$ for primes $p, q$, integer
   $n \ge 1$, and unit $u \in (\mathbb{Z}/p\mathbb{Z})^\times$ of order $q$ (the non-nilpotent
   family $\mathbb{Z}_p \rtimes \mathbb{Z}_{q^n}$). -/
theorem nonNormalConjClassCount_eq_one_iff [Finite G] :
    nonNormalConjClassCount G = 1 ↔
      (∃ (p k : ℕ), p.Prime ∧ (p ≠ 2 ∨ 0 < k) ∧
        Nonempty (G ≃* ModularMaximalCyclicGroup p k)) ∨
      (∃ (p q n : ℕ), p.Prime ∧ q.Prime ∧ 1 ≤ n ∧
        ∃ (u : (ZMod p)ˣ), orderOf u = q ∧ ∃ (hu : u ^ (q ^ n) = 1),
          Nonempty (G ≃* SplitMetacyclicGroup p (q ^ n) u hu)) := by
  constructor
  · intro hγ
    by_cases hnil : IsNilpotent G
    · exact Or.inl (brandl_of_isNilpotent hγ hnil)
    · exact Or.inr (brandl_of_not_isNilpotent hγ hnil)
  · rintro (⟨p, k, hp, hcond, ⟨e⟩⟩ | ⟨p, q, n, hp, hq, hn, u, hu_ord, hu, ⟨e⟩⟩)
    · rw [nonNormalConjClassCount_congr e]
      exact ModularMaximalCyclicGroup.nonNormalConjClassCount_eq_one hp hcond
    · rw [nonNormalConjClassCount_congr e]
      exact SplitMetacyclicGroup.nonNormalConjClassCount_eq_one hp hq hn hu_ord hu

/-- Concrete non-nilpotent witness of Brandl's theorem: $\mathbb{Z}_3 \rtimes \mathbb{Z}_2$
satisfies $\gamma(G) = 1$. -/
theorem nonNormalConjClassCount_splitMetacyclic_three_two :
    nonNormalConjClassCount (SplitMetacyclicGroup 3 (2 ^ 1) (-1 : (ZMod 3)ˣ) (by decide)) = 1 := by
  have : NeZero (2 ^ 1) := ⟨by decide⟩
  have : Finite (SplitMetacyclicGroup 3 (2 ^ 1) (-1 : (ZMod 3)ˣ) (by decide)) :=
    Nat.finite_of_card_ne_zero (by rw [SplitMetacyclicGroup.nat_card]; decide)
  exact nonNormalConjClassCount_eq_one_iff.mpr <|
    Or.inr ⟨3, 2, 1, by decide, Nat.prime_two, le_rfl, (-1 : (ZMod 3)ˣ),
      orderOf_eq_prime (by decide) (by decide), by decide, ⟨MulEquiv.refl _⟩⟩

end BrandlClassification

end Group
