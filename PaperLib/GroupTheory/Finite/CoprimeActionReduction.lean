/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.Tactic.Group

/-!
# Coprime Action Reductions and Small Alternating Recognition

This module collects general commutator, Frattini, trace-splitting, cyclic-base, and
alternating-group recognition lemmas proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Subgroup.commutator_le_of_sup_normal`,
  `PaperLib.Subgroup.commutator_ne_bot_of_not_normal`,
  `PaperLib.Subgroup.lt_sup_of_disjoint_ne_bot`: general commutator containment and join
  strictness lemmas without finiteness assumptions.
- `PaperLib.Subgroup.commutator_eq_bot_of_conj_mem_frattini`: Burnside–Frattini coprime-action
  vanishing for a cyclic $p$-subgroup acting trivially on $M / \Phi(M)$ of a finite normal
  $q$-subgroup $M$ ($p \neq q$).
- `PaperLib.Subgroup.commutator_sup_centralizer_of_elemAbelian`: elementary abelian trace
  splitting $M = [M, P] \vee (M \cap C_G(b))$ with $[M, P] \cap (M \cap C_G(b)) = \bot$
  (without finiteness assumptions).
- `PaperLib.Subgroup.card_eq_prime_of_commutator_le_all`: prime-order reduction for a coprime
  subgroup whose proper nontrivial subgroups all contain $[M, P] \neq \bot$.
- `PaperLib.Subgroup.exists_splitMetacyclic_of_cyclic_base`: explicit isomorphism with
  `SplitMetacyclicGroup m (p ^ n) u hu` from a normal cyclic base of order `m` and a disjoint
  cyclic complement of order `p ^ n`.
- `PaperLib.Group.exists_mulEquiv_alternatingGroup_four`: recognition of
  `alternatingGroup (Fin 4)` from order `12` and a self-normalizing Sylow `3`-subgroup.

## References

- D. Gorenstein, *Finite Groups*, American Mathematical Society, Providence, 2007.
- I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92, American Mathematical
  Society, Providence, 2008.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics
  80, Springer, New York, 1996.
- R. Schmidt, *Subgroup Lattices of Groups*, De Gruyter Expositions in Mathematics 14, Walter de
  Gruyter, Berlin, 1994.
-/

public section

open scoped Pointwise commutatorElement

namespace PaperLib

namespace Subgroup

variable {G : Type*} [Group G]

/-- In any group `G`, if `M ⊴ G` and `P ≤ G` satisfy `M ⊓ P = ⊥` and `K ≤ M` is normal in `G`
with `K ⊔ P ⊴ G`, then `⁅M, P⁆ ≤ K`. -/
theorem commutator_le_of_sup_normal {M P K : _root_.Subgroup G} [hM : M.Normal] [hK : K.Normal]
    (hinf : M ⊓ P = ⊥) (hKM : K ≤ M) (hKP_norm : (K ⊔ P).Normal) : ⁅M, P⁆ ≤ K := by
  have hcomm_le_inf : ⁅M, P⁆ ≤ M ⊓ (K ⊔ P) := by
    rw [_root_.Subgroup.commutator_le]
    intro m hm h hh
    refine ⟨?_, ?_⟩
    · have heq : ⁅m, h⁆ = m * (h * m⁻¹ * h⁻¹) := by rw [commutatorElement_def]; group
      exact heq ▸ mul_mem hm (hM.conj_mem m⁻¹ (inv_mem hm) h)
    · have hh_sup : h ∈ K ⊔ P := le_sup_right (α := _root_.Subgroup G) hh
      have heq : ⁅m, h⁆ = (m * h * m⁻¹) * h⁻¹ := by rw [commutatorElement_def]
      exact heq ▸ mul_mem (hKP_norm.conj_mem h hh_sup m) (_root_.Subgroup.inv_mem _ hh_sup)
  have hmod : M ⊓ (K ⊔ P) = K := by
    have h1 := _root_.Subgroup.inf_sup_assoc_of_le (H := P) (K := M) (N := K)
      (_root_.Subgroup.mul_normal P K) hKM
    rw [sup_comm K P, ← h1, hinf, bot_sup_eq]
  exact hmod ▸ hcomm_le_inf

/-- If `M ⊔ P = ⊤` and `¬ P.Normal`, then `⁅M, P⁆ ≠ ⊥`. -/
theorem commutator_ne_bot_of_not_normal {M P : _root_.Subgroup G}
    (hsup : M ⊔ P = ⊤) (hP : ¬ P.Normal) : ⁅M, P⁆ ≠ ⊥ := fun hbot ↦ hP <| by
  rw [← _root_.Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hsup]
  exact sup_le ((_root_.Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot).trans
    (_root_.Subgroup.centralizer_le_normalizer _)) _root_.Subgroup.le_normalizer

/-- If `M ⊓ P = ⊥` and `⊥ ≠ K ≤ M`, then `P < K ⊔ P`. -/
theorem lt_sup_of_disjoint_ne_bot {M P K : _root_.Subgroup G}
    (hinf : M ⊓ P = ⊥) (hKM : K ≤ M) (hK_ne : K ≠ ⊥) : P < K ⊔ P :=
  lt_of_le_of_ne le_sup_right fun heq ↦
    hK_ne (eq_bot_iff.mpr (hinf ▸ le_inf hKM (le_sup_left.trans heq.symm.le)))

/-- **Burnside–Frattini coprime-action vanishing**: if a finite `q`-group `M ⊴ G` is acted on by
a cyclic `p`-subgroup `P = ⟨b⟩` (`p ≠ q`, `orderOf b = p ^ n`) such that conjugation by `b` acts
trivially on `M / Φ(M)`, then `⁅M, P⁆ = ⊥`. -/
theorem commutator_eq_bot_of_conj_mem_frattini [Finite G] {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {M P : _root_.Subgroup G} [hM_norm : M.Normal] (hM_q : IsPGroup q M)
    {b : G} (hb_ord : orderOf b = p ^ n) (hP_eq : P = _root_.Subgroup.zpowers b)
    (hker : ∀ m : M, (⟨b * (m : G) * b⁻¹, hM_norm.conj_mem _ m.2 b⟩ : M) * m⁻¹ ∈ frattini M) :
    ⁅M, P⁆ = ⊥ := by
  have : Fact q.Prime := ⟨hq⟩
  let α : MulAut M :=
    { toFun := fun z ↦ ⟨b * (z : G) * b⁻¹, hM_norm.conj_mem _ z.2 b⟩
      invFun := fun z ↦ ⟨b⁻¹ * (z : G) * b, hM_norm.conj_mem' _ z.2 b⟩
      left_inv := fun z ↦ Subtype.ext (by group)
      right_inv := fun z ↦ Subtype.ext (by group)
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (by simp [mul_assoc]) }
  have hα_ker : α ∈ (MulAut.mapQuotient (frattini M)).ker := by
    rw [MulAut.mem_ker_mapQuotient_iff]
    intro m
    have h1 : (QuotientGroup.mk (s := frattini M) (α m * m⁻¹)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hker m)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at h1
    exact h1
  have hα_pow : ∀ (k : ℕ) (m : M), ((α ^ k) m : G) = b ^ k * (m : G) * (b ^ k)⁻¹ := fun k m ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (α ^ (k + 1)) m = α ((α ^ k) m) := by rw [pow_succ']; rfl
      rw [hstep]
      change b * (((α ^ k) m) : G) * b⁻¹ = _
      rw [ih, pow_succ']
      group
  have hα_cop : (orderOf α).Coprime q := by
    have hα_pn : α ^ (p ^ n) = 1 := by
      ext m
      change ((α ^ (p ^ n)) m : G) = (m : G)
      rw [hα_pow, ← hb_ord, pow_orderOf_eq_one, one_mul, inv_one, mul_one]
    have hcop_pq : (p ^ n).Coprime q :=
      (hp.coprime_iff_not_dvd.mpr fun h ↦
        hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)).pow_left n
    exact hcop_pq.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hα_pn)
  have hα_one : α = 1 :=
    hM_q.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime hα_ker hα_cop
  rw [eq_bot_iff, _root_.Subgroup.commutator_le]
  intro m hm h hh
  obtain ⟨z, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp (hP_eq ▸ hh)
  rw [_root_.Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
  have hbm : b * m * b⁻¹ = m :=
    congrArg Subtype.val (DFunLike.congr_fun hα_one ⟨m, hm⟩)
  have hcomm_mb : Commute m b := (mul_inv_eq_iff_eq_mul.mp hbm).symm
  exact hcomm_mb.zpow_right z

/-- **Coprime cyclic-base lemma**: if `M` and a cyclic `p`-subgroup `P = ⟨b⟩` of order `p ^ n`
satisfy `Nat.Coprime (Nat.card M) p`, `⁅M, P⁆ ≠ ⊥`, and every proper nontrivial subgroup `K < M`
satisfies `⁅M, P⁆ ≤ K`, then `Nat.card M = q` for a prime `q ≠ p`. -/
theorem card_eq_prime_of_commutator_le_all [Finite G] {p n : ℕ} (hp : p.Prime)
    {M P : _root_.Subgroup G} (hM_cop : Nat.Coprime (Nat.card M) p)
    (hM_ne : M ≠ ⊥) (hcomm_ne : ⁅M, P⁆ ≠ ⊥) {b : G} (hb_mem : b ∈ P)
    (hb_ord : orderOf b = p ^ n) (hP_eq : P = _root_.Subgroup.zpowers b)
    (hcomm_le : ∀ K : _root_.Subgroup G, K ≠ ⊥ → K < M → ⁅M, P⁆ ≤ K) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ Nat.card M = q := by
  have hM_gt : 1 < Nat.card M := (_root_.Subgroup.one_lt_card_iff_ne_bot M).mpr hM_ne
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hM_gt.ne'
  have : Fact q.Prime := ⟨hq⟩
  have hqp_ne : q ≠ p := fun heq ↦
    hq.not_dvd_one (hM_cop.gcd_eq_one ▸ Nat.dvd_gcd hqdvd (heq ▸ dvd_rfl))
  refine ⟨q, hq, hqp_ne, ?_⟩
  by_contra hne_q
  obtain ⟨K, hK_card, hK_le⟩ : ∃ K : _root_.Subgroup G, Nat.card K = q ∧ K ≤ M := by
    obtain ⟨K₀, hK₀_card⟩ :=
      Sylow.exists_subgroup_card_pow_prime (G := M) q (n := 1) (by rw [pow_one]; exact hqdvd)
    refine ⟨K₀.map M.subtype, ?_, _root_.Subgroup.map_subtype_le K₀⟩
    rw [_root_.Subgroup.card_map_of_injective M.subtype_injective, hK₀_card, pow_one]
  have hK_ne : K ≠ ⊥ := (_root_.Subgroup.one_lt_card_iff_ne_bot K).mp (hK_card ▸ hq.one_lt)
  have hK_lt : K < M := lt_of_le_of_ne hK_le fun heq ↦ hne_q (by rw [← heq, hK_card])
  have hcomm_le_K : ⁅M, P⁆ ≤ K := hcomm_le K hK_ne hK_lt
  have hcomm_eq_K : ⁅M, P⁆ = K := by
    rcases (Nat.dvd_prime hq).mp (hK_card ▸ _root_.Subgroup.card_dvd_of_le hcomm_le_K) with
      h1 | hq_eq
    · exact absurd ((_root_.Subgroup.eq_bot_iff_card _).mpr h1) hcomm_ne
    · exact _root_.Subgroup.eq_of_le_of_card_ge hcomm_le_K (by rw [hq_eq, hK_card])
  have hK_le_all : ∀ L : _root_.Subgroup G, L ≠ ⊥ → L ≤ M → K ≤ L := fun L hL_ne hL_le ↦ by
    rcases eq_or_lt_of_le hL_le with rfl | hL_lt
    · exact hK_le
    · exact hcomm_eq_K ▸ hcomm_le L hL_ne hL_lt
  have hex_x : ∃ x ∈ M, x ∉ K := by
    by_contra h; push Not at h; exact hK_lt.ne (le_antisymm hK_le h)
  obtain ⟨x, hxM, hxK⟩ := hex_x
  have hx_ne : x ≠ 1 := fun h1 ↦ hxK (h1 ▸ K.one_mem)
  have hK_le_zx : K ≤ _root_.Subgroup.zpowers x :=
    hK_le_all _ (by rw [ne_eq, _root_.Subgroup.zpowers_eq_bot]; exact hx_ne)
      (_root_.Subgroup.zpowers_le.mpr hxM)
  have hcomm_bx_K : ⁅b, x⁆ ∈ K := by
    have h1 : ⁅x, b⁆ ∈ K := hcomm_eq_K ▸ _root_.Subgroup.commutator_mem_commutator hxM hb_mem
    rw [← commutatorElement_inv]; exact inv_mem h1
  let k : G := ⁅b, x⁆
  have hbx : b * x * b⁻¹ = k * x := by dsimp only [k]; rw [commutatorElement_def]; group
  have hk_comm_x : Commute k x := by
    obtain ⟨j, hj⟩ := _root_.Subgroup.mem_zpowers_iff.mp (hK_le_zx hcomm_bx_K)
    change Commute ⁅b, x⁆ x
    rw [← hj]; exact Commute.zpow_left (Commute.refl x) j
  have hk_pow_q : k ^ q = 1 := by
    have h1 : (⟨k, hcomm_bx_K⟩ : K) ^ Nat.card K = 1 := by
      obtain ⟨c, hc⟩ := orderOf_dvd_natCard (⟨k, hcomm_bx_K⟩ : K)
      rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
    exact congrArg Subtype.val (hK_card ▸ h1)
  have hb_comm_xq : Commute b (x ^ q) := by
    have h1 : b * x ^ q * b⁻¹ = (b * x * b⁻¹) ^ q := by
      simpa only [MulAut.conj_apply] using map_pow (MulAut.conj b) x q
    rw [hbx, hk_comm_x.mul_pow, hk_pow_q, one_mul] at h1
    exact mul_inv_eq_iff_eq_mul.mp h1
  have hxq_ne : x ^ q ≠ 1 := fun hxq1 ↦ by
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hxq1) with h1 | hq_eq
    · exact hx_ne (orderOf_eq_one_iff.mp h1)
    · have hzx_eq_K : _root_.Subgroup.zpowers x = K :=
        (_root_.Subgroup.eq_of_le_of_card_ge hK_le_zx
          (by rw [hK_card, Nat.card_zpowers, hq_eq])).symm
      exact hxK (hzx_eq_K ▸ _root_.Subgroup.mem_zpowers x)
  have hK_le_zxq : K ≤ _root_.Subgroup.zpowers (x ^ q) :=
    hK_le_all _ (by rw [ne_eq, _root_.Subgroup.zpowers_eq_bot]; exact hxq_ne)
      (_root_.Subgroup.zpowers_le.mpr (pow_mem hxM q))
  have hb_comm_K : ∀ z ∈ K, Commute b z := fun z hz ↦ by
    obtain ⟨j, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp (hK_le_zxq hz)
    exact hb_comm_xq.zpow_right j
  have hb_comm_M : ∀ m ∈ M, Commute b m := fun m hm ↦ by
    have hcm_K : ⁅b, m⁆ ∈ K := by
      have h1 : ⁅m, b⁆ ∈ K := hcomm_eq_K ▸ _root_.Subgroup.commutator_mem_commutator hm hb_mem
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
    have hpn_eq := hpow_conj (p ^ n)
    have hbpn1 : b ^ (p ^ n) = 1 := hb_ord ▸ pow_orderOf_eq_one b
    rw [hbpn1, one_mul, inv_one, mul_one] at hpn_eq
    have hcm_pn : ⁅b, m⁆ ^ (p ^ n) = 1 :=
      mul_right_cancel (hpn_eq.symm.trans (one_mul m).symm)
    have hcm_q : ⁅b, m⁆ ^ q = 1 := by
      have h1 : (⟨⁅b, m⁆, hcm_K⟩ : K) ^ Nat.card K = 1 := by
        obtain ⟨c, hc⟩ := orderOf_dvd_natCard (⟨⁅b, m⁆, hcm_K⟩ : K)
        rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
      exact congrArg Subtype.val (hK_card ▸ h1)
    have hcop_qpn : Nat.Coprime q (p ^ n) :=
      (hq.coprime_iff_not_dvd.mpr fun h ↦
        hqp_ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)).pow_right n
    exact commutatorElement_eq_one_iff_commute.mp (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes hcop_qpn
        (orderOf_dvd_of_pow_eq_one hcm_q) (orderOf_dvd_of_pow_eq_one hcm_pn)))
  apply hcomm_ne
  rw [eq_bot_iff, _root_.Subgroup.commutator_le]
  intro m hm h hh
  obtain ⟨j, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp (hP_eq ▸ hh)
  rw [_root_.Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
  exact (hb_comm_M m hm).symm.zpow_right j

/-- Construct a `SplitMetacyclicGroup m (p ^ n) u hu` isomorphism from a normal cyclic base
`M = ⟨a⟩` of order `m` and a cyclic complement `P = ⟨b⟩` of order `p ^ n` with `M ⊓ P = ⊥` and
`Nat.card G = m * p ^ n`, returning the unit `u : (ZMod m)ˣ` realizing conjugation `b a b⁻¹ = a ^ u`
and `u ^ k = 1 ↔ Commute (b ^ k) a`. -/
theorem exists_splitMetacyclic_of_cyclic_base [Finite G] {m p n : ℕ} (hm : 0 < m)
    (hp : p.Prime) {M P : _root_.Subgroup G} [hM_norm : M.Normal]
    (hM_card : Nat.card M = m) (hM_cyc : IsCyclic M)
    {b : G} (hb_ord : orderOf b = p ^ n) (hP_eq : P = _root_.Subgroup.zpowers b)
    (hinf : M ⊓ P = ⊥) (hG_card : Nat.card G = m * p ^ n) :
    ∃ (a : G) (u : (ZMod m)ˣ) (hu : u ^ (p ^ n) = 1),
      a ∈ M ∧ orderOf a = m ∧ M = _root_.Subgroup.zpowers a ∧
      b * a * b⁻¹ = a ^ (ZMod.cast (u : ZMod m) : ℤ) ∧
      (∀ k : ℕ, u ^ k = 1 ↔ Commute (b ^ k) a) ∧
      Nonempty (G ≃* SplitMetacyclicGroup m (p ^ n) u hu) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hpn_pos : 0 < p ^ n := pow_pos hp.pos n
  obtain ⟨a_sub, ha_ord_sub⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := M)
  let a : G := a_sub
  have ha_mem : a ∈ M := a_sub.2
  have ha_ord : orderOf a = m := by rw [_root_.Subgroup.orderOf_coe, ha_ord_sub, hM_card]
  have hM_eq : M = _root_.Subgroup.zpowers a :=
    (_root_.Subgroup.eq_of_le_of_card_ge (_root_.Subgroup.zpowers_le.mpr ha_mem)
      (by rw [Nat.card_zpowers, ha_ord, hM_card])).symm
  obtain ⟨t, ht⟩ := _root_.Subgroup.mem_zpowers_iff.mp
    (show b * a * b⁻¹ ∈ _root_.Subgroup.zpowers a from hM_eq ▸ hM_norm.conj_mem a ha_mem b)
  have ht_eq : b * a * b⁻¹ = a ^ t := ht.symm
  obtain ⟨t', ht'⟩ := _root_.Subgroup.mem_zpowers_iff.mp
    (show b⁻¹ * a * b ∈ _root_.Subgroup.zpowers a from hM_eq ▸ hM_norm.conj_mem' a ha_mem b)
  have ht'_eq : b⁻¹ * a * b = a ^ t' := ht'.symm
  have hmul_tt' : (t : ZMod m) * (t' : ZMod m) = 1 := by
    have h1 : a ^ (t * t') = a := by
      rw [zpow_mul, ← ht_eq, ← MulAut.conj_apply b, ← map_zpow, MulAut.conj_apply, ← ht'_eq]
      group
    have h2 : a ^ (t * t' - 1) = 1 := by rw [zpow_sub, zpow_one, h1, mul_inv_cancel]
    have hdvd : (m : ℤ) ∣ t * t' - 1 := by
      simpa [ha_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h2
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (t * t' - 1) m).mpr hdvd
    push_cast at hz
    exact sub_eq_zero.mp hz
  let u : (ZMod m)ˣ :=
    ⟨(t : ZMod m), (t' : ZMod m), hmul_tt', by rw [mul_comm]; exact hmul_tt'⟩
  have hzpow_a : ∀ z₁ z₂ : ℤ, (z₁ : ZMod m) = (z₂ : ZMod m) → a ^ z₁ = a ^ z₂ :=
    fun z₁ z₂ h ↦ by
    obtain ⟨c, hc⟩ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (z₁ - z₂) m).mp (by push_cast; rw [h, sub_self])
    rw [show z₁ = z₂ + (m : ℤ) * c by linarith, zpow_add, zpow_mul, zpow_natCast,
      ← ha_ord, pow_orderOf_eq_one, one_zpow, mul_one]
  have hu_conj : b * a * b⁻¹ = a ^ (ZMod.cast (u : ZMod m) : ℤ) :=
    ht_eq.trans (hzpow_a t _ (by simp [u]))
  have hconj_pow : ∀ k : ℕ, b ^ k * a * (b ^ k)⁻¹ =
      a ^ (ZMod.cast ((u ^ k : (ZMod m)ˣ) : ZMod m) : ℤ) := fun k ↦ by
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, inv_one, mul_one, Units.val_one]
      simpa using hzpow_a 1 (ZMod.cast (1 : ZMod m) : ℤ) (by simp)
    | succ k ih =>
      have hre : b ^ (k + 1) * a * (b ^ (k + 1))⁻¹ = b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by
        rw [pow_succ']; group
      rw [hre, ih, ← MulAut.conj_apply b, map_zpow, MulAut.conj_apply, hu_conj, ← zpow_mul]
      exact hzpow_a _ _ (by push_cast; simp [pow_succ'])
  have huk_iff : ∀ k : ℕ, u ^ k = 1 ↔ Commute (b ^ k) a := fun k ↦ by
    constructor
    · intro hk1
      have h1 := hconj_pow k
      rw [hk1, Units.val_one] at h1
      have h2 : b ^ k * a * (b ^ k)⁻¹ = a :=
        h1.trans (by simpa using hzpow_a (ZMod.cast (1 : ZMod m) : ℤ) 1 (by simp))
      exact mul_inv_eq_iff_eq_mul.mp h2
    · intro hcomm
      have h1 := hconj_pow k
      rw [mul_inv_eq_iff_eq_mul.mpr hcomm.eq] at h1
      have h3 : a ^ ((ZMod.cast ((u ^ k : (ZMod m)ˣ) : ZMod m) : ℤ) - 1) = 1 := by
        rw [zpow_sub, zpow_one, ← h1, mul_inv_cancel]
      have hdvd : (m : ℤ) ∣ (ZMod.cast ((u ^ k : (ZMod m)ˣ) : ZMod m) : ℤ) - 1 := by
        simpa [ha_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h3
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdvd
      rw [Int.cast_sub, Int.cast_one, ZMod.intCast_zmod_cast] at hz
      rw [sub_eq_zero] at hz
      exact Units.ext (by simpa using hz)
  have hu_pn : u ^ (p ^ n) = 1 :=
    (huk_iff (p ^ n)).mpr (by rw [← hb_ord, pow_orderOf_eq_one]; exact Commute.one_left a)
  have hdisj : _root_.Subgroup.zpowers a ⊓ _root_.Subgroup.zpowers b = ⊥ := by
    rw [← hM_eq, ← hP_eq]; exact hinf
  exact ⟨a, u, hu_pn, ha_mem, ha_ord, hM_eq, hu_conj, huk_iff,
    ⟨(SplitMetacyclicGroup.mulEquivOfOrder hm.ne' hpn_pos.ne' hu_pn
      ha_ord hb_ord hu_conj hdisj hG_card).symm⟩⟩

/-- **Trace splitting** for an abelian normal subgroup `M ⊴ G` of exponent dividing `q` acted upon
by a subgroup `P = ⟨b⟩` (`p ≠ q` primes) whose `p`-th power `b ^ p` centralizes `M`:
`⁅M, P⁆ ⊔ (M ⊓ C_G(b)) = M` and `⁅M, P⁆ ⊓ (M ⊓ C_G(b)) = ⊥`. -/
theorem commutator_sup_centralizer_of_elemAbelian {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {M P : _root_.Subgroup G} [hM_norm : M.Normal] [hM_comm : IsMulCommutative M]
    (hM_exp : ∀ x ∈ M, x ^ q = 1) {b : G} (hb_mem : b ∈ P)
    (hP_eq : P = _root_.Subgroup.zpowers b) (hbp_comm : ∀ x ∈ M, Commute (b ^ p) x) :
    ⁅M, P⁆ ⊔ (M ⊓ _root_.Subgroup.centralizer {b}) = M ∧
      ⁅M, P⁆ ⊓ (M ⊓ _root_.Subgroup.centralizer {b}) = ⊥ := by
  let _ : CommGroup M := { (inferInstance : Group M) with mul_comm := hM_comm.is_comm.comm }
  let φ : MulAut M :=
    { toFun := fun x ↦ ⟨b * (x : G) * b⁻¹, hM_norm.conj_mem _ x.2 b⟩
      invFun := fun x ↦ ⟨b⁻¹ * (x : G) * b, hM_norm.conj_mem' _ x.2 b⟩
      left_inv := fun x ↦ Subtype.ext (by group)
      right_inv := fun x ↦ Subtype.ext (by group)
      map_mul' := fun x y ↦ Subtype.ext (by simp [mul_assoc]) }
  have hφ_pow : ∀ (k : ℕ) (x : M), ((φ ^ k) x : G) = b ^ k * (x : G) * (b ^ k)⁻¹ := fun k x ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (φ ^ (k + 1)) x = φ ((φ ^ k) x) := by rw [pow_succ']; rfl
      rw [hstep]
      change b * (((φ ^ k) x) : G) * b⁻¹ = _
      rw [ih, pow_succ']
      group
  have hφ_p : ∀ x : M, (φ ^ p) x = x := fun x ↦ Subtype.ext <| by
    rw [hφ_pow, (hbp_comm x x.2).eq, mul_inv_cancel_right]
  let tr : M →* M :=
    { toFun := fun x ↦ ∏ i ∈ Finset.range p, (φ ^ i) x
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [map_mul]
        exact Finset.prod_mul_distrib }
  have htr_fix : ∀ x : M, φ (tr x) = tr x := fun x ↦ by
    change φ (∏ i ∈ Finset.range p, (φ ^ i) x) = ∏ i ∈ Finset.range p, (φ ^ i) x
    rw [map_prod]
    have hshift : ∏ i ∈ Finset.range p, φ ((φ ^ i) x) =
        ∏ i ∈ Finset.range p, (φ ^ (i + 1)) x := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change (φ * φ ^ i) x = (φ ^ (i + 1)) x
      rw [← pow_succ']
    rw [hshift]
    have h1 := Finset.prod_range_succ (fun i ↦ (φ ^ i) x) p
    have h2 := Finset.prod_range_succ' (fun i ↦ (φ ^ i) x) p
    rw [hφ_p x] at h1
    rw [pow_zero] at h2
    have h2' : ∏ i ∈ Finset.range (p + 1), (φ ^ i) x =
        (∏ k ∈ Finset.range p, (φ ^ (k + 1)) x) * x := by simpa using h2
    exact (mul_right_cancel (b := x) (by rw [← h2', h1])).symm
  have htr_mem_cent : ∀ x : M, (tr x : G) ∈ _root_.Subgroup.centralizer {b} := fun x ↦ by
    rw [_root_.Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have h1 : y * (tr x : G) * y⁻¹ = (tr x : G) := congrArg Subtype.val (htr_fix x)
    exact mul_inv_eq_iff_eq_mul.mp h1
  have htr_of_comm : ∀ x : M, (x : G) ∈ _root_.Subgroup.centralizer {b} → tr x = x ^ p :=
    fun x hx ↦ by
    have hφx : φ x = x := Subtype.ext <| by
      change b * (x : G) * b⁻¹ = (x : G)
      have hc : b * (x : G) = (x : G) * b := hx b (Set.mem_singleton b)
      rw [hc, mul_inv_cancel_right]
    have hφix : ∀ i : ℕ, (φ ^ i) x = x := fun i ↦ by
      induction i with
      | zero => simp
      | succ i ih =>
        have hstep : (φ ^ (i + 1)) x = φ ((φ ^ i) x) := by rw [pow_succ']; rfl
        rw [hstep, ih, hφx]
    change ∏ i ∈ Finset.range p, (φ ^ i) x = x ^ p
    simp [hφix]
  have htr_comm : ∀ (m : M) (h : G), h ∈ P → tr ⟨⁅(m : G), h⁆, by
      have heq : ⁅(m : G), h⁆ = (m : G) * (h * (m : G)⁻¹ * h⁻¹) := by
        rw [commutatorElement_def]; group
      exact heq ▸ M.mul_mem m.2 (hM_norm.conj_mem _ (M.inv_mem m.2) h)⟩ = 1 := by
    intro m h hh
    obtain ⟨z, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp (hP_eq ▸ hh)
    have htr_φ : ∀ y : M, tr (φ y) = tr y := fun y ↦ by
      have hfix := htr_fix y
      change φ (∏ i ∈ Finset.range p, (φ ^ i) y) = tr y at hfix
      rw [map_prod] at hfix
      refine Eq.trans ?_ hfix
      change ∏ i ∈ Finset.range p, (φ ^ i) (φ y) = _
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change ((φ ^ i) * φ) y = (φ * (φ ^ i)) y
      rw [pow_mul_comm']
    have htr_φpow : ∀ (n : ℕ) (x : M), tr ((φ ^ n) x) = tr x := fun n x ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : (φ ^ (n + 1)) x = φ ((φ ^ n) x) := by rw [pow_succ']; rfl
        rw [hstep, htr_φ, ih]
    have hφ_zpow : ∀ (n : ℕ) (x : M), tr ⟨b ^ n * (x : G) * (b ^ n)⁻¹,
        hM_norm.conj_mem _ x.2 (b ^ n)⟩ = tr x := fun n x ↦ by
      have h1 : (⟨b ^ n * (x : G) * (b ^ n)⁻¹, hM_norm.conj_mem _ x.2 (b ^ n)⟩ : M) =
          (φ ^ n) x := Subtype.ext (hφ_pow n x).symm
      rw [h1]
      exact htr_φpow n x
    have htr_conj_z : ∀ (y : M),
        tr ⟨b ^ z * (y : G) * (b ^ z)⁻¹, hM_norm.conj_mem _ y.2 (b ^ z)⟩ = tr y := fun y ↦ by
      have hpos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
      let r : ℕ := (z % (p : ℤ)).toNat
      have hr_eq : (r : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne')
      have hz_eq : z = (p : ℤ) * (z / (p : ℤ)) + (r : ℤ) := by
        rw [hr_eq]; exact (Int.mul_ediv_add_emod z (p : ℤ)).symm
      have hconj_eq : b ^ z * (y : G) * (b ^ z)⁻¹ = b ^ r * (y : G) * (b ^ r)⁻¹ := by
        rw [hz_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
        calc (b ^ p) ^ (z / (p : ℤ)) * b ^ r * (y : G) * ((b ^ p) ^ (z / (p : ℤ)) * b ^ r)⁻¹
            = (b ^ p) ^ (z / (p : ℤ)) * (b ^ r * (y : G) * (b ^ r)⁻¹) *
                ((b ^ p) ^ (z / (p : ℤ)))⁻¹ := by group
          _ = b ^ r * (y : G) * (b ^ r)⁻¹ := by
              have hcr : Commute ((b ^ p) ^ (z / (p : ℤ))) (b ^ r * (y : G) * (b ^ r)⁻¹) :=
                (hbp_comm _ (hM_norm.conj_mem _ y.2 (b ^ r))).zpow_left _
              rw [hcr.eq, mul_inv_cancel_right]
      have hsub : (⟨b ^ z * (y : G) * (b ^ z)⁻¹, hM_norm.conj_mem _ y.2 (b ^ z)⟩ : M) =
          ⟨b ^ r * (y : G) * (b ^ r)⁻¹, hM_norm.conj_mem _ y.2 (b ^ r)⟩ := Subtype.ext hconj_eq
      rw [hsub]
      exact hφ_zpow r y
    have hsplit : (⟨⁅(m : G), b ^ z⁆, by
        have heq : ⁅(m : G), b ^ z⁆ = (m : G) * (b ^ z * (m : G)⁻¹ * (b ^ z)⁻¹) := by
          rw [commutatorElement_def]; group
        exact heq ▸ M.mul_mem m.2 (hM_norm.conj_mem _ (M.inv_mem m.2) (b ^ z))⟩ : M) =
        m * ⟨b ^ z * (m⁻¹ : M) * (b ^ z)⁻¹, hM_norm.conj_mem _ m⁻¹.2 (b ^ z)⟩ := by
      apply Subtype.ext
      simp only [_root_.Subgroup.coe_mul, _root_.Subgroup.coe_inv, commutatorElement_def]
      group
    rw [hsplit, map_mul, htr_conj_z m⁻¹, map_inv, mul_inv_cancel]
  have hcomm_MP_le_M : ⁅M, P⁆ ≤ M := by
    rw [_root_.Subgroup.commutator_le]
    intro m hm h _
    have heq : ⁅m, h⁆ = m * (h * m⁻¹ * h⁻¹) := by rw [commutatorElement_def]; group
    exact heq ▸ M.mul_mem hm (hM_norm.conj_mem _ (M.inv_mem hm) h)
  have htr_ker : ∀ z (hz : z ∈ ⁅M, P⁆), tr ⟨z, hcomm_MP_le_M hz⟩ = 1 := by
    have hle : ⁅M, P⁆ ≤ tr.ker.map M.subtype := by
      rw [_root_.Subgroup.commutator_le]
      intro m hm h hh
      refine ⟨⟨⁅m, h⁆, hcomm_MP_le_M (_root_.Subgroup.commutator_mem_commutator hm hh)⟩, ?_, rfl⟩
      exact htr_comm ⟨m, hm⟩ h hh
    intro z hz
    rcases hle hz with ⟨y, hy_ker, hyz⟩
    have hy_eq : y = ⟨z, hcomm_MP_le_M hz⟩ := Subtype.ext hyz
    rwa [← hy_eq]
  have hcop_pq : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun hd ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  let u : ℤ := Nat.gcdA p q
  let v : ℤ := Nat.gcdB p q
  have huv : (1 : ℤ) = (p : ℤ) * u + (q : ℤ) * v := by
    have h := Nat.gcd_eq_gcd_ab p q
    rw [hcop_pq.gcd_eq_one, Nat.cast_one] at h
    exact h
  have hpow_u : ∀ x : M, (x ^ p) ^ u = x := fun x ↦ by
    have hx_q : x ^ q = 1 := Subtype.ext (hM_exp x x.2)
    rw [← zpow_natCast x p, ← zpow_mul]
    have hexp : (p : ℤ) * u = 1 - (q : ℤ) * v := by linarith
    rw [hexp, zpow_sub, zpow_one, zpow_mul, zpow_natCast, hx_q, one_zpow, inv_one, mul_one]
  constructor
  · refine le_antisymm (sup_le hcomm_MP_le_M inf_le_left) fun x hx ↦ ?_
    let xm : M := ⟨x, hx⟩
    have hxp_split : xm ^ p * (tr xm)⁻¹ ∈ ⁅M, P⁆.subgroupOf M := by
      have hprod : xm ^ p * (tr xm)⁻¹ = ∏ i ∈ Finset.range p, (xm * ((φ ^ i) xm)⁻¹) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          Finset.prod_inv_distrib]
        rfl
      rw [hprod]
      refine _root_.Subgroup.prod_mem _ fun i _ ↦ ?_
      change (xm : G) * (((φ ^ i) xm) : G)⁻¹ ∈ ⁅M, P⁆
      rw [hφ_pow]
      have heq : (xm : G) * (b ^ i * (xm : G) * (b ^ i)⁻¹)⁻¹ = ⁅(xm : G), b ^ i⁆ := by
        rw [commutatorElement_def]; group
      rw [heq]
      exact _root_.Subgroup.commutator_mem_commutator hx (pow_mem hb_mem i)
    have hxm_eq : xm = (xm ^ p * (tr xm)⁻¹) ^ u * (tr xm) ^ u := by
      rw [mul_zpow, inv_zpow, mul_assoc, inv_mul_cancel, mul_one, hpow_u xm]
    have hx_eq : x = (((xm ^ p * (tr xm)⁻¹) ^ u : M) : G) * (((tr xm) ^ u : M) : G) :=
      congrArg Subtype.val hxm_eq
    rw [hx_eq]
    refine _root_.Subgroup.mul_mem _ (le_sup_left (α := _root_.Subgroup G) ?_)
      (le_sup_right (α := _root_.Subgroup G) ?_)
    · exact zpow_mem hxp_split u
    · exact ⟨((tr xm) ^ u).2, zpow_mem (htr_mem_cent xm) u⟩
  · rw [eq_bot_iff]
    intro x ⟨hx_comm, hxM, hx_cent⟩
    rw [_root_.Subgroup.mem_bot]
    have htr1 : tr ⟨x, hxM⟩ = 1 := htr_ker x hx_comm
    have htrp : tr ⟨x, hxM⟩ = (⟨x, hxM⟩ : M) ^ p := htr_of_comm ⟨x, hxM⟩ hx_cent
    have hxp1 : (⟨x, hxM⟩ : M) ^ p = 1 := htrp.symm.trans htr1
    have hx1 : (⟨x, hxM⟩ : M) = 1 := by
      rw [← hpow_u ⟨x, hxM⟩, hxp1, one_zpow]
    exact congrArg Subtype.val hx1

end Subgroup

namespace Group

/-- Recognition of `A₄`: a finite group `G` of order `12` whose Sylow `3`-subgroup `P` satisfies
`N_G(P) = P` is isomorphic to `alternatingGroup (Fin 4)`. -/
theorem exists_mulEquiv_alternatingGroup_four {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 12) (P : Sylow 3 G)
    (hnormP : _root_.Subgroup.normalizer (P : _root_.Subgroup G) = (P : _root_.Subgroup G)) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hP_card : Nat.card (P : _root_.Subgroup G) = 3 := by
    rw [P.card_eq_multiplicity, hcard]
    have h12 : (12 : ℕ).factorization 3 = 1 := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by decide),
        Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same, zero_add]
    rw [h12, pow_one]
  have hcard_sylow : Nat.card (Sylow 3 G) = 4 := by
    have h1 : Nat.card (Sylow 3 G) = (_root_.Subgroup.normalizer (P : Set G)).index :=
      P.card_eq_index_normalizer
    have hnorm_eq : _root_.Subgroup.normalizer (P : Set G) = (P : _root_.Subgroup G) := by
      rw [← P.coe_coe]; exact hnormP
    rw [hnorm_eq] at h1
    have h2 : (P : _root_.Subgroup G).index * Nat.card (P : _root_.Subgroup G) = Nat.card G :=
      _root_.Subgroup.index_mul_card (P : _root_.Subgroup G)
    rw [hP_card, hcard] at h2
    rw [h1]; omega
  let _ := Fintype.ofFinite (Sylow 3 G)
  let eFin : Sylow 3 G ≃ Fin 4 :=
    Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, hcard_sylow, Fintype.card_fin])
  let φ : G →* Equiv.Perm (Fin 4) :=
    (Equiv.permCongrHom eFin).toMonoidHom.comp (MulAction.toPermHom G (Sylow 3 G))
  have hker_le_P : φ.ker ≤ (P : _root_.Subgroup G) := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    have hfix : g • P = P := by
      have h1 : eFin (g • P) = eFin P := by
        have h2 := Equiv.Perm.ext_iff.mp hg (eFin P)
        simpa [φ] using h2
      exact eFin.injective h1
    have hg_stab : g ∈ _root_.Subgroup.normalizer (P : Set G) :=
      (Sylow.stabilizer_eq_normalizer (P := P) ▸ (hfix : g ∈ MulAction.stabilizer G P))
    rw [← P.coe_coe, hnormP] at hg_stab
    exact hg_stab
  have hker_bot : φ.ker = ⊥ := by
    have hker_dvd : Nat.card φ.ker ∣ 3 := hP_card ▸ _root_.Subgroup.card_dvd_of_le hker_le_P
    rcases (Nat.dvd_prime Nat.prime_three).mp hker_dvd with h1 | h3
    · exact (_root_.Subgroup.eq_bot_iff_card _).mpr h1
    · exfalso
      have hker_eq_P : φ.ker = (P : _root_.Subgroup G) :=
        _root_.Subgroup.eq_of_le_of_card_ge hker_le_P (by rw [h3, hP_card])
      have hP_norm : (P : _root_.Subgroup G).Normal := hker_eq_P ▸ φ.normal_ker
      have hnorm_top : _root_.Subgroup.normalizer ((P : _root_.Subgroup G) : Set G) = ⊤ :=
        _root_.Subgroup.normalizer_eq_top_iff.mpr hP_norm
      rw [hnormP] at hnorm_top
      have h12_eq_3 : Nat.card G = 3 := by rw [← _root_.Subgroup.card_top, ← hnorm_top, hP_card]
      omega
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  have hrange_card : Nat.card φ.range = 12 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm, hcard]
  have hrange_idx : φ.range.index = 2 := by
    have hmul := _root_.Subgroup.index_mul_card φ.range
    have hS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    rw [hrange_card, hS4] at hmul
    omega
  have hrange_eq : φ.range = alternatingGroup (Fin 4) :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two hrange_idx
  exact ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange_eq)⟩

end Group

end PaperLib
