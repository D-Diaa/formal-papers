/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.FiniteSimpleGroup.BrauerSuzukiRep
import Mathlib.GroupTheory.Transfer
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.CharacterTable.Table

/-!
# Brauer-Suzuki Theorem for the Quaternion Group $Q_8$

This module proves the $P \cong Q_8$ (`QuaternionGroup 2`) case of the Brauer-Suzuki theorem:
a finite group $G$ with $\langle t^G \rangle = G$, an isolated involution $t \in P$, and Sylow
$2$-subgroup $P \cong Q_8$ cannot exist.

The proof has five self-contained steps:
1. `no_nontrivial_hom_to_zmod2`: every homomorphism $G \to \mathbb{Z}/2\mathbb{Z}$ is trivial.
2. `q8_all_order_four_conj`: by transfer from $P$ to $\mathbb{Z}/2\mathbb{Z}$, all elements of
   order $4$ in $P$ are conjugate in $G$.
3. `q8_character_restrictions`: pairing each $\chi_r|_P$ with the trivial, sign, and faithful
   $2$-dimensional representations of $Q_8$ expresses $\chi_r(i) = m_0 - m_1 \in \mathbb{Z}$,
   $d_r = m_0 + 3 m_1 + 2 m_2$, and $\chi_r(t) = d_r - 4 m_2$.
4. `q8_centralizer_orthogonality`: $C_G(i)$ is $2$-nilpotent of order $4 |O_{2'}(C_G(i))|$, so
   Corollaries C1–C2 (`NagaoBlock`) and column orthogonality yield
   $\sum_{r \in B_0} \chi_r(i)^2 = 4$ and $\sum_{r \in B_0} \chi_r(i) \chi_r(g) = 0$ for
   $4 \nmid \mathrm{ord}(g)$.
5. `q8_diophantine_contradiction`: the resulting three non-trivial characters in $B_0$ satisfy
   $\sum \varepsilon_s b_s = 0$ and $\sum \varepsilon_s b_s^2 / d_s = 0$, ruled out by elementary
   quadratic and mod-$4$ arithmetic.
-/

public section

namespace PraegerSocle

open scoped BigOperators
open TauCeti

/-! ### 1. Elementary Helpers on $Q_8$ and Transfer Fusion -/

private lemma mult_zmod2_sq_eq_one (z : Multiplicative (ZMod 2)) : z ^ 2 = 1 := by
  change Multiplicative.ofAdd ((2 : ℕ) • Multiplicative.toAdd z) = 1
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, zero_mul]
  rfl

private lemma mult_zmod2_inv_eq_self (z : Multiplicative (ZMod 2)) : z⁻¹ = z :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using mult_zmod2_sq_eq_one z)

private lemma mult_zmod2_pow_odd (z : Multiplicative (ZMod 2)) {m : ℕ} (hm : Odd m) :
    z ^ m = z := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_add, pow_mul, mult_zmod2_sq_eq_one, one_pow, one_mul, pow_one]

private lemma no_nontrivial_hom_to_zmod2 {G : Type} [Group G] [Finite G]
    {P : Sylow 2 G} {t : G} (ht : IsIsolatedInvolution P t)
    (hnc : Subgroup.normalClosure ({t} : Set G) = ⊤)
    (e : QuaternionGroup 2 ≃* P)
    (φ : G →* Multiplicative (ZMod 2)) : φ = 1 := by
  by_contra hne
  have ht_notker : t ∉ φ.ker := fun htker ↦ by
    have hle : Subgroup.normalClosure ({t} : Set G) ≤ φ.ker :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr htker)
    rw [hnc, top_le_iff] at hle
    apply hne
    ext g
    exact (MonoidHom.mem_ker.mp (hle ▸ Subgroup.mem_top g))
  let φP : P →* Multiplicative (ZMod 2) := φ.comp (P : Subgroup G).subtype
  have hφP_surj : Function.Surjective φP := by
    intro y
    have hz_cases : ∀ z : Multiplicative (ZMod 2),
        z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2) := fun z ↦ by
      obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = z := ⟨Multiplicative.toAdd z, rfl⟩
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hz_cases y with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨⟨t, ht.1⟩, ?_⟩
      have hne1 : φP ⟨t, ht.1⟩ ≠ 1 := fun h ↦ ht_notker (MonoidHom.mem_ker.mpr h)
      rcases hz_cases (φP ⟨t, ht.1⟩) with h0 | h1
      · exact absurd h0 hne1
      · exact h1
  have hP_card : Nat.card P = 8 := by
    rw [← Nat.card_congr e.toEquiv, QuaternionGroup.nat_card]
  have hker_card : Nat.card φP.ker = 4 := by
    have h1 := Subgroup.card_mul_index φP.ker
    have h2 : φP.ker.index = Nat.card (P ⧸ φP.ker) := rfl
    have h3 : Nat.card (P ⧸ φP.ker) = Nat.card (Multiplicative (ZMod 2)) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φP hφP_surj).toEquiv
    have h4 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [h2, h3, h4, hP_card] at h1
    omega
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype φP.ker := Fintype.ofFinite φP.ker
  have h2dvd : 2 ∣ Fintype.card φP.ker := by
    rw [← Nat.card_eq_fintype_card, hker_card]; norm_num
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
  have hxP_ord : orderOf x.1 = 2 := by rwa [Subgroup.orderOf_coe]
  have hsym_x : e.symm x.1 = QuaternionGroup.a (2 : ZMod 4) :=
    (QuaternionGroup.orderOf_eq_two_iff (n := 2) (by norm_num)).mp
      (by rw [MulEquiv.orderOf_eq, hxP_ord])
  have ht_ord : orderOf (⟨t, ht.1⟩ : P) = 2 := by
    rw [← Subgroup.orderOf_coe (⟨t, ht.1⟩ : (P : Subgroup G))]
    exact orderOf_eq_prime (p := 2) (by simpa [sq] using ht.2.2.1) ht.2.1
  have hsym_t : e.symm ⟨t, ht.1⟩ = QuaternionGroup.a (2 : ZMod 4) :=
    (QuaternionGroup.orderOf_eq_two_iff (n := 2) (by norm_num)).mp
      (by rw [MulEquiv.orderOf_eq, ht_ord])
  have hxt : x.1 = ⟨t, ht.1⟩ := e.symm.injective (hsym_x.trans hsym_t.symm)
  have htker : t ∈ φ.ker := by
    rw [MonoidHom.mem_ker]
    have hmem : φP x.1 = 1 := MonoidHom.mem_ker.mp x.2
    rwa [hxt] at hmem
  exact ht_notker htker

private noncomputable def q8HomA : QuaternionGroup 2 →* Multiplicative (ZMod 2) :=
  let c : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let x : Multiplicative (ZMod 2) := 1
  have hc : c ^ (2 * 2) = 1 := by
    rw [pow_mul, mult_zmod2_sq_eq_one]
  have hx : x ^ 2 = c ^ 2 := by rw [one_pow, mult_zmod2_sq_eq_one]
  have hconj : x * c * x⁻¹ = c⁻¹ := by
    simp only [x, one_mul, inv_one, mul_one]
    exact (mult_zmod2_inv_eq_self c).symm
  QuaternionGroup.liftHom (n := 2) hc hx hconj

private noncomputable def q8HomX : QuaternionGroup 2 →* Multiplicative (ZMod 2) :=
  let c : Multiplicative (ZMod 2) := 1
  let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hc : c ^ (2 * 2) = 1 := one_pow _
  have hx : x ^ 2 = c ^ 2 := by rw [one_pow, mult_zmod2_sq_eq_one]
  have hconj : x * c * x⁻¹ = c⁻¹ := by simp [c]
  QuaternionGroup.liftHom (n := 2) hc hx hconj

private lemma q8_order_four_of_ne_a0_a2 (q : QuaternionGroup 2)
    (h0 : q ≠ QuaternionGroup.a 0) (h2 : q ≠ QuaternionGroup.a 2) :
    orderOf q = 4 ∧ q ^ 2 = QuaternionGroup.a 2 := by
  have hi4 : ∀ i : ZMod (2 * 2), i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hsq : q ^ 2 = QuaternionGroup.a 2 := by
    cases q with
    | a i =>
      rcases hi4 i with rfl | rfl | rfl | rfl
      · exact absurd rfl h0
      · rw [sq, QuaternionGroup.a_mul_a]; decide
      · exact absurd rfl h2
      · rw [sq, QuaternionGroup.a_mul_a]; decide
    | xa i =>
      rcases hi4 i with rfl | rfl | rfl | rfl <;> (rw [sq, QuaternionGroup.xa_mul_xa]; decide)
  have h4 : q ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, hsq, QuaternionGroup.a_mul_a]
    decide
  have hne1 : q ≠ 1 := h0
  have hsq_ne1 : q ^ 2 ≠ 1 := by
    rw [hsq]
    intro heq
    have : (2 : ZMod 4) = 0 := QuaternionGroup.a.inj heq
    revert this; decide
  have hdvd : orderOf q ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hpos : 0 < orderOf q := orderOf_pos q
  have hle : orderOf q ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have ho1 : orderOf q ≠ 1 := fun h ↦ hne1 (orderOf_eq_one_iff.mp h)
  have ho2 : orderOf q ≠ 2 := fun h ↦ hsq_ne1 (by simpa [h] using pow_orderOf_eq_one q)
  refine ⟨?_, hsq⟩
  interval_cases h : orderOf q
  · exact absurd rfl ho1
  · exact absurd rfl ho2
  · norm_num at hdvd
  · rfl

private lemma q8_transfer_fusion_aux {G : Type} [Group G] [Finite G]
    {P : Sylow 2 G} {t : G} (ht : IsIsolatedInvolution P t)
    (hnc : Subgroup.normalClosure ({t} : Set G) = ⊤)
    (e : QuaternionGroup 2 ≃* P)
    (hea2 : (e (QuaternionGroup.a 2) : G) = t)
    (uQ : QuaternionGroup 2) (hu0 : uQ ≠ QuaternionGroup.a 0) (hu2 : uQ ≠ QuaternionGroup.a 2)
    (ψQ : QuaternionGroup 2 →* Multiplicative (ZMod 2)) (hψu : ψQ uQ ≠ 1) :
    ∃ wQ : QuaternionGroup 2, orderOf wQ = 4 ∧ wQ ≠ uQ ∧ wQ ≠ uQ⁻¹ ∧
      IsConj (e uQ : G) (e wQ : G) := by
  by_contra hno
  push Not at hno
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : (P : Subgroup G).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨huQ_ord, huQ_sq⟩ := q8_order_four_of_ne_a0_a2 uQ hu0 hu2
  let uP : P := e uQ
  let u : G := uP.1
  have hu_sq : u ^ 2 = t := by
    have h1 : uP ^ 2 = e (QuaternionGroup.a 2) := by rw [← map_pow, huQ_sq]
    calc u ^ 2 = ((uP ^ 2 : P) : G) := rfl
      _ = t := by rw [h1, hea2]
  have hu_pow4 : u ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, hu_sq]
    exact ht.2.2.1
  let ϕ : (P : Subgroup G) →* Multiplicative (ZMod 2) := ψQ.comp e.symm.toMonoidHom
  have htriv : MonoidHom.transfer ϕ = 1 := no_nontrivial_hom_to_zmod2 ht hnc e _
  have hTu1 : MonoidHom.transfer ϕ u = 1 := by rw [htriv]; rfl
  let _ : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers u) (G ⧸ (P : Subgroup G)))) :=
    Fintype.ofFinite _
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot] at hTu1
  have hfactor : ∀ q : Quotient (MulAction.orbitRel (Subgroup.zpowers u) (G ⧸ (P : Subgroup G))),
      ϕ ⟨q.out.out⁻¹ * u ^ Function.minimalPeriod (u • ·) q.out * q.out.out,
        QuotientGroup.out_conj_pow_minimalPeriod_mem (P : Subgroup G) u q.out⟩ =
        (ϕ uP) ^ Function.minimalPeriod (u • ·) q.out := by
    intro q
    set d := Function.minimalPeriod (u • ·) q.out
    set g₀ := q.out.out
    have hper_mem : g₀⁻¹ * u ^ d * g₀ ∈ (P : Subgroup G) :=
      QuotientGroup.out_conj_pow_minimalPeriod_mem (P : Subgroup G) u q.out
    have hper4 : Function.IsPeriodicPt (u • ·) 4 q.out := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt]
      have hiter : ∀ k : ℕ, (u • ·)^[k] q.out = (u ^ k) • q.out := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
      rw [hiter, hu_pow4, one_smul]
    have hd_dvd : d ∣ 4 := hper4.minimalPeriod_dvd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by norm_num)
    have hd_le : d ≤ 4 := Nat.le_of_dvd (by norm_num) hd_dvd
    have hgoal_eq : ∀ (k : ℕ) (hk : d = k) (hmem' : g₀⁻¹ * u ^ k * g₀ ∈ (P : Subgroup G)),
        ϕ ⟨g₀⁻¹ * u ^ k * g₀, hmem'⟩ = (ϕ uP) ^ k →
        ϕ ⟨q.out.out⁻¹ * u ^ Function.minimalPeriod (u • ·) q.out * q.out.out,
          QuotientGroup.out_conj_pow_minimalPeriod_mem (P : Subgroup G) u q.out⟩ =
          (ϕ uP) ^ Function.minimalPeriod (u • ·) q.out := by
      intro k hk hmem' h
      have hsub : (⟨q.out.out⁻¹ * u ^ Function.minimalPeriod (u • ·) q.out * q.out.out,
          QuotientGroup.out_conj_pow_minimalPeriod_mem (P : Subgroup G) u q.out⟩ : P) =
          ⟨g₀⁻¹ * u ^ k * g₀, hmem'⟩ := Subtype.ext (by change g₀⁻¹ * u ^ d * g₀ = _; rw [hk])
      rw [hsub, h]; change _ = (ϕ uP) ^ d; rw [hk]
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 4 := by
      rcases hd_dvd with ⟨c, hc⟩
      have hc_le : c ≤ 4 := by nlinarith
      interval_cases c <;> omega
    rcases hd_cases with hd | hd | hd
    · have hper1 : g₀⁻¹ * u ^ 1 * g₀ ∈ (P : Subgroup G) := by simpa [hd] using hper_mem
      refine hgoal_eq 1 hd hper1 ?_
      have hmem : g₀⁻¹ * u * g₀ ∈ (P : Subgroup G) := by simpa [pow_one] using hper1
      let wP : P := ⟨g₀⁻¹ * u * g₀, hmem⟩
      let wQ : QuaternionGroup 2 := e.symm wP
      have hwQ_conj : IsConj (e uQ : G) (e wQ : G) := by
        rw [e.apply_symm_apply]
        exact isConj_iff.mpr ⟨g₀⁻¹, by change g₀⁻¹ * u * (g₀⁻¹)⁻¹ = g₀⁻¹ * u * g₀; rw [inv_inv]⟩
      have hwQ_ord : orderOf wQ = 4 := by
        have hu_ord : orderOf u = 4 := by
          rw [Subgroup.orderOf_coe uP, MulEquiv.orderOf_eq, huQ_ord]
        have hw_ord : orderOf wP.1 = 4 := by
          have : orderOf (g₀⁻¹ * u * g₀) = orderOf u := by
            simpa [MulAut.conj_apply] using MulEquiv.orderOf_eq (MulAut.conj g₀⁻¹) u
          exact this.trans hu_ord
        rw [← MulEquiv.orderOf_eq e wQ, e.apply_symm_apply, ← Subgroup.orderOf_coe wP]
        exact hw_ord
      have hw_or : wQ = uQ ∨ wQ = uQ⁻¹ := by
        by_contra hneither
        push Not at hneither
        exact hno wQ hwQ_ord hneither.1 hneither.2 hwQ_conj
      have hϕ_eq : ϕ ⟨g₀⁻¹ * u ^ 1 * g₀, hper1⟩ = ψQ wQ := by
        change ψQ (e.symm ⟨g₀⁻¹ * u ^ 1 * g₀, hper1⟩) = ψQ (e.symm wP)
        congr 2; ext; simp [wP]
      rw [hϕ_eq, pow_one]
      rcases hw_or with hw_eq | hw_eq
      · rw [hw_eq]; change ψQ uQ = ψQ (e.symm (e uQ)); rw [e.symm_apply_apply]
      · rw [hw_eq, map_inv, mult_zmod2_inv_eq_self]
        change ψQ uQ = ψQ (e.symm (e uQ)); rw [e.symm_apply_apply]
    · have hper2 : g₀⁻¹ * u ^ 2 * g₀ ∈ (P : Subgroup G) := by simpa [hd] using hper_mem
      refine hgoal_eq 2 hd hper2 ?_
      have hmem : g₀⁻¹ * t * g₀ ∈ (P : Subgroup G) := by rwa [hu_sq] at hper2
      have hconj_t : g₀⁻¹ * t * g₀ = t := by
        have h1 : g₀⁻¹ * t * (g₀⁻¹)⁻¹ ∈ (P : Subgroup G) := by rw [inv_inv]; exact hmem
        have h2 := ht.2.2.2 g₀⁻¹ h1
        rwa [inv_inv] at h2
      have hsub : (⟨g₀⁻¹ * u ^ 2 * g₀, hper2⟩ : P) = uP ^ 2 := by
        ext; change g₀⁻¹ * u ^ 2 * g₀ = u ^ 2; rw [hu_sq, hconj_t]
      rw [hsub, map_pow]
    · have hper4' : g₀⁻¹ * u ^ 4 * g₀ ∈ (P : Subgroup G) := by simpa [hd] using hper_mem
      refine hgoal_eq 4 hd hper4' ?_
      have hsub : (⟨g₀⁻¹ * u ^ 4 * g₀, hper4'⟩ : P) = 1 := by
        ext; change g₀⁻¹ * u ^ 4 * g₀ = 1; rw [hu_pow4]; group
      rw [hsub, map_one, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, mult_zmod2_sq_eq_one]
  have hprod : (ϕ uP) ^ (P : Subgroup G).index = 1 := by
    rw [Subgroup.index_eq_sum_minimalPeriod (P : Subgroup G) u, ← Finset.prod_pow_eq_pow_sum]
    simpa [hfactor] using hTu1
  have hidx_odd : Odd (P : Subgroup G).index := by
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hndvd : ¬ 2 ∣ (P : Subgroup G).index := P.not_dvd_index
    exact Nat.not_even_iff_odd.mp fun hev ↦ hndvd (even_iff_two_dvd.mp hev)
  rw [mult_zmod2_pow_odd _ hidx_odd] at hprod
  have hϕu : ϕ uP = ψQ uQ := by change ψQ (e.symm (e uQ)) = ψQ uQ; rw [e.symm_apply_apply]
  rw [hϕu] at hprod
  exact hψu hprod

private lemma q8_all_order_four_conj {G : Type} [Group G] [Finite G]
    {P : Sylow 2 G} {t : G} (ht : IsIsolatedInvolution P t)
    (hnc : Subgroup.normalClosure ({t} : Set G) = ⊤)
    (e : QuaternionGroup 2 ≃* P)
    (hea2 : (e (QuaternionGroup.a 2) : G) = t) :
    IsConj (e (QuaternionGroup.a 1) : G) (e (QuaternionGroup.xa 0) : G) ∧
    IsConj (e (QuaternionGroup.a 1) : G) (e (QuaternionGroup.xa 1) : G) := by
  let i : G := (e (QuaternionGroup.a 1) : G)
  let j : G := (e (QuaternionGroup.xa 0) : G)
  let k : G := (e (QuaternionGroup.xa 1) : G)
  have hinv_a1 : (QuaternionGroup.a 1 : QuaternionGroup 2)⁻¹ = QuaternionGroup.a 3 :=
    inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a]; decide)
  have hinv_xa0 : (QuaternionGroup.xa 0 : QuaternionGroup 2)⁻¹ = QuaternionGroup.xa 2 :=
    inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.xa_mul_xa]; decide)
  have hinv_xa1 : (QuaternionGroup.xa 1 : QuaternionGroup 2)⁻¹ = QuaternionGroup.xa 3 :=
    inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.xa_mul_xa]; decide)
  have hconj_a1_a3 : IsConj i (e (QuaternionGroup.a 3) : G) := by
    have hQ : QuaternionGroup.xa 0 * QuaternionGroup.a 1 *
        (QuaternionGroup.xa 0 : QuaternionGroup 2)⁻¹ = QuaternionGroup.a 3 := by
      rw [hinv_xa0, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]; decide
    refine isConj_iff.mpr ⟨(e (QuaternionGroup.xa 0) : G), ?_⟩
    have hP : e (QuaternionGroup.xa 0) * e (QuaternionGroup.a 1) *
        (e (QuaternionGroup.xa 0))⁻¹ = e (QuaternionGroup.a 3) := by
      rw [← map_mul, ← map_inv, ← map_mul, hQ]
    exact congrArg Subtype.val hP
  have hconj_xa0_xa2 : IsConj j (e (QuaternionGroup.xa 2) : G) := by
    have hQ : QuaternionGroup.a 1 * QuaternionGroup.xa 0 *
        (QuaternionGroup.a 1 : QuaternionGroup 2)⁻¹ = QuaternionGroup.xa 2 := by
      rw [hinv_a1, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]; decide
    refine isConj_iff.mpr ⟨(e (QuaternionGroup.a 1) : G), ?_⟩
    have hP : e (QuaternionGroup.a 1) * e (QuaternionGroup.xa 0) *
        (e (QuaternionGroup.a 1))⁻¹ = e (QuaternionGroup.xa 2) := by
      rw [← map_mul, ← map_inv, ← map_mul, hQ]
    exact congrArg Subtype.val hP
  have hconj_xa1_xa3 : IsConj k (e (QuaternionGroup.xa 3) : G) := by
    have hQ : QuaternionGroup.a 1 * QuaternionGroup.xa 1 *
        (QuaternionGroup.a 1 : QuaternionGroup 2)⁻¹ = QuaternionGroup.xa 3 := by
      rw [hinv_a1, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]; decide
    refine isConj_iff.mpr ⟨(e (QuaternionGroup.a 1) : G), ?_⟩
    have hP : e (QuaternionGroup.a 1) * e (QuaternionGroup.xa 1) *
        (e (QuaternionGroup.a 1))⁻¹ = e (QuaternionGroup.xa 3) := by
      rw [← map_mul, ← map_inv, ← map_mul, hQ]
    exact congrArg Subtype.val hP
  have hqA : q8HomA (QuaternionGroup.a 1) ≠ 1 := by
    unfold q8HomA
    rw [QuaternionGroup.liftHom_a_one]
    decide
  have hqX0 : q8HomX (QuaternionGroup.xa 0) ≠ 1 := by
    unfold q8HomX
    rw [QuaternionGroup.liftHom_xa_zero]
    decide
  have hqX1 : q8HomX (QuaternionGroup.xa 1) ≠ 1 := by
    unfold q8HomX
    rw [QuaternionGroup.liftHom_xa, one_zpow, mul_one]
    decide
  have hr4 : ∀ r : ZMod (2 * 2), r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide
  have ha2_ord : orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 :=
    (QuaternionGroup.orderOf_eq_two_iff (n := 2) (by norm_num)).mpr rfl
  have hi_or : IsConj i j ∨ IsConj i k := by
    obtain ⟨wQ, hord, hne1, hne2, hconj⟩ := q8_transfer_fusion_aux ht hnc e hea2
      (QuaternionGroup.a 1) (by decide) (by decide) q8HomA hqA
    rw [hinv_a1] at hne2
    cases wQ with
    | a r =>
      rcases hr4 r with rfl | rfl | rfl | rfl
      · rw [QuaternionGroup.a_zero, orderOf_one] at hord; omega
      · exact absurd rfl hne1
      · omega
      · exact absurd rfl hne2
    | xa r =>
      rcases hr4 r with rfl | rfl | rfl | rfl
      · exact Or.inl hconj
      · exact Or.inr hconj
      · exact Or.inl (hconj.trans hconj_xa0_xa2.symm)
      · exact Or.inr (hconj.trans hconj_xa1_xa3.symm)
  have hj_or : IsConj j i ∨ IsConj j k := by
    obtain ⟨wQ, hord, hne1, hne2, hconj⟩ := q8_transfer_fusion_aux ht hnc e hea2
      (QuaternionGroup.xa 0) (by decide) (by decide) q8HomX hqX0
    rw [hinv_xa0] at hne2
    cases wQ with
    | a r =>
      rcases hr4 r with rfl | rfl | rfl | rfl
      · rw [QuaternionGroup.a_zero, orderOf_one] at hord; omega
      · exact Or.inl hconj
      · omega
      · exact Or.inl (hconj.trans hconj_a1_a3.symm)
    | xa r =>
      rcases hr4 r with rfl | rfl | rfl | rfl
      · exact absurd rfl hne1
      · exact Or.inr hconj
      · exact absurd rfl hne2
      · exact Or.inr (hconj.trans hconj_xa1_xa3.symm)
  have hk_or : IsConj k i ∨ IsConj k j := by
    obtain ⟨wQ, hord, hne1, hne2, hconj⟩ := q8_transfer_fusion_aux ht hnc e hea2
      (QuaternionGroup.xa 1) (by decide) (by decide) q8HomX hqX1
    rw [hinv_xa1] at hne2
    cases wQ with
    | a r =>
      rcases hr4 r with rfl | rfl | rfl | rfl
      · rw [QuaternionGroup.a_zero, orderOf_one] at hord; omega
      · exact Or.inl hconj
      · omega
      · exact Or.inl (hconj.trans hconj_a1_a3.symm)
    | xa r =>
      rcases hr4 r with rfl | rfl | rfl | rfl
      · exact Or.inr hconj
      · exact absurd rfl hne1
      · exact Or.inr (hconj.trans hconj_xa0_xa2.symm)
      · exact absurd rfl hne2
  rcases hi_or with hij | hik
  · rcases hk_or with hki | hkj
    · exact ⟨hij, hki.symm⟩
    · exact ⟨hij, hij.trans hkj.symm⟩
  · rcases hj_or with hji | hjk
    · exact ⟨hji.symm, hik⟩
    · exact ⟨hik.trans hjk.symm, hik⟩

/-! ### 2. Character Restrictions to $Q_8$ -/

private lemma q8_character_restrictions {G : Type} [Group G] [Finite G]
    {P : Sylow 2 G} {t : G} (e : QuaternionGroup 2 ≃* P)
    (hea2 : (e (QuaternionGroup.a 2) : G) = t)
    (hij : IsConj (e (QuaternionGroup.a 1) : G) (e (QuaternionGroup.xa 0) : G))
    (hik : IsConj (e (QuaternionGroup.a 1) : G) (e (QuaternionGroup.xa 1) : G))
    [Invertible (Nat.card G : ZStarField)] :
    ∀ r : Fin (Nat.card (ConjClasses G)),
      ∃ m₀ m₁ m₂ : ℕ,
        TauCeti.irreducibleCharacter ZStarField r (e (QuaternionGroup.a 1) : G) =
          ((m₀ : ℤ) - (m₁ : ℤ) : ZStarField) ∧
        TauCeti.characterDegree ZStarField r = m₀ + 3 * m₁ + 2 * m₂ ∧
        TauCeti.irreducibleCharacter ZStarField r t =
          (TauCeti.characterDegree ZStarField r : ZStarField) - 4 * (m₂ : ZStarField) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : NeZero ((4 : ℕ) : ZStarField) := ⟨by norm_num⟩
  obtain ⟨ι, hι⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ZStarField 4
  have hι2 : ι ^ 2 = -1 := by
    have h4 : ι ^ 4 = 1 := hι.pow_eq_one
    have hne : ι ^ 2 ≠ 1 := fun h1 ↦ by
      have hdvd : 4 ∣ 2 := hι.dvd_of_pow_eq_one 2 h1
      omega
    have hfac : (ι ^ 2 - 1) * (ι ^ 2 + 1) = 0 := by
      calc (ι ^ 2 - 1) * (ι ^ 2 + 1) = ι ^ 4 - 1 := by ring
        _ = 0 := by rw [h4, sub_self]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))
  have hι_inv : ι⁻¹ = -ι := (eq_inv_of_mul_eq_one_right (by
    calc ι * (-ι) = -(ι ^ 2) := by ring
      _ = 1 := by rw [hι2, neg_neg])).symm
  let _ : Invertible (Nat.card (QuaternionGroup 2) : ZStarField) :=
    invertibleOfNonzero (by rw [QuaternionGroup.nat_card]; norm_num)
  let φQ : QuaternionGroup 2 →* G := (P : Subgroup G).subtype.comp e.toMonoidHom
  let i : G := (e (QuaternionGroup.a 1) : G)
  have hconj_all : ∀ q : QuaternionGroup 2,
      q ≠ QuaternionGroup.a 0 → q ≠ QuaternionGroup.a 2 → IsConj i (φQ q) := by
    intro q h0 h2
    have hinv_a1 : (QuaternionGroup.a 1 : QuaternionGroup 2)⁻¹ = QuaternionGroup.a 3 :=
      inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a]; decide)
    have hinv_xa0 : (QuaternionGroup.xa 0 : QuaternionGroup 2)⁻¹ = QuaternionGroup.xa 2 :=
      inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.xa_mul_xa]; decide)
    have hconj_a3 : IsConj i (φQ (QuaternionGroup.a 3)) := by
      have hQ : QuaternionGroup.xa 0 * QuaternionGroup.a 1 *
          (QuaternionGroup.xa 0 : QuaternionGroup 2)⁻¹ = QuaternionGroup.a 3 := by
        rw [hinv_xa0, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]; decide
      refine isConj_iff.mpr ⟨φQ (QuaternionGroup.xa 0), ?_⟩
      change φQ (QuaternionGroup.xa 0) * φQ (QuaternionGroup.a 1) *
        (φQ (QuaternionGroup.xa 0))⁻¹ = _
      rw [← map_mul, ← map_inv, ← map_mul, hQ]
    have hconj_xa2 : IsConj (φQ (QuaternionGroup.xa 0)) (φQ (QuaternionGroup.xa 2)) := by
      have hQ : QuaternionGroup.a 1 * QuaternionGroup.xa 0 *
          (QuaternionGroup.a 1 : QuaternionGroup 2)⁻¹ = QuaternionGroup.xa 2 := by
        rw [hinv_a1, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]; decide
      refine isConj_iff.mpr ⟨φQ (QuaternionGroup.a 1), ?_⟩
      rw [← map_mul, ← map_inv, ← map_mul, hQ]
    have hconj_xa3 : IsConj (φQ (QuaternionGroup.xa 1)) (φQ (QuaternionGroup.xa 3)) := by
      have hQ : QuaternionGroup.a 1 * QuaternionGroup.xa 1 *
          (QuaternionGroup.a 1 : QuaternionGroup 2)⁻¹ = QuaternionGroup.xa 3 := by
        rw [hinv_a1, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]; decide
      refine isConj_iff.mpr ⟨φQ (QuaternionGroup.a 1), ?_⟩
      rw [← map_mul, ← map_inv, ← map_mul, hQ]
    have hs4 : ∀ s : ZMod (2 * 2), s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
    cases q with
    | a s =>
      rcases hs4 s with rfl | rfl | rfl | rfl
      · exact absurd rfl h0
      · exact IsConj.refl i
      · exact absurd rfl h2
      · exact hconj_a3
    | xa s =>
      rcases hs4 s with rfl | rfl | rfl | rfl
      · exact hij
      · exact hik
      · exact hij.trans hconj_xa2
      · exact hik.trans hconj_xa3
  have hsum_Q8 : ∀ f : QuaternionGroup 2 → ZStarField,
      ∑ q : QuaternionGroup 2, f q =
        f (QuaternionGroup.a 0) + f (QuaternionGroup.a 1) +
        f (QuaternionGroup.a 2) + f (QuaternionGroup.a 3) +
        f (QuaternionGroup.xa 0) + f (QuaternionGroup.xa 1) +
        f (QuaternionGroup.xa 2) + f (QuaternionGroup.xa 3) := by
    intro f
    let eQ : Fin 4 ⊕ Fin 4 ≃ QuaternionGroup 2 :=
      { toFun := Sum.elim (fun s : Fin 4 ↦ QuaternionGroup.a (s.val : ZMod (2 * 2)))
          (fun s : Fin 4 ↦ QuaternionGroup.xa (s.val : ZMod (2 * 2)))
        invFun := fun q ↦ match q with
          | QuaternionGroup.a s => Sum.inl ⟨s.val, s.val_lt⟩
          | QuaternionGroup.xa s => Sum.inr ⟨s.val, s.val_lt⟩
        left_inv := fun s ↦ by
          cases s with
          | inl k => simp [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
          | inr k => simp [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
        right_inv := fun q ↦ by
          cases q with
          | a s => simp
          | xa s => simp }
    rw [← Fintype.sum_equiv eQ (fun s ↦ f (eQ s)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
    change (∑ s : Fin 4, f (QuaternionGroup.a (s.val : ZMod (2 * 2)))) +
      (∑ s : Fin 4, f (QuaternionGroup.xa (s.val : ZMod (2 * 2)))) = _
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    have h0 : ((0 : Fin 4).val : ZMod (2 * 2)) = 0 := by decide
    have h1 : ((1 : Fin 4).val : ZMod (2 * 2)) = 1 := by decide
    have h2 : ((2 : Fin 4).val : ZMod (2 * 2)) = 2 := by decide
    have h3 : ((3 : Fin 4).val : ZMod (2 * 2)) = 3 := by decide
    simp only [Fin.isValue, h0, h1, h2, h3]
    ring
  intro r
  let ρ := TauCeti.irreducibleRepresentation ZStarField r
  let χ := TauCeti.irreducibleCharacter ZStarField r
  have hχ_eq : ∀ g : G, ρ.character g = χ g := fun g ↦
    congrFun (TauCeti.character_irreducibleRepresentation ZStarField r) g
  have hχ_conj : ∀ {a b : G}, IsConj a b → χ a = χ b := fun h ↦ by
    let hf : ClassFunction ZStarField G := ClassFunction.ofCharacter ρ
    have := ClassFunction.eq_of_isConj hf h
    rwa [ClassFunction.ofCharacter_apply, ClassFunction.ofCharacter_apply, hχ_eq, hχ_eq] at this
  let W : FDRep ZStarField (QuaternionGroup 2) := FDRep.of (ρ.comp φQ)
  let T₀ : FDRep ZStarField (QuaternionGroup 2) :=
    FDRep.of (Representation.trivial ZStarField (QuaternionGroup 2) ZStarField)
  let T₁ : FDRep ZStarField (QuaternionGroup 2) := FDRep.of (quatSignRep 2)
  let T₂ : FDRep ZStarField (QuaternionGroup 2) := FDRep.of (quatEightRep hι)
  let m₀ : ℕ := Module.finrank ZStarField (T₀ ⟶ W)
  let m₁ : ℕ := Module.finrank ZStarField (T₁ ⟶ W)
  let m₂ : ℕ := Module.finrank ZStarField (T₂ ⟶ W)
  have hW_char : ∀ q : QuaternionGroup 2, (ClassFunction.ofFDRep W).1 q = χ (φQ q) := fun q ↦ by
    rw [ClassFunction.ofFDRep_apply]; exact hχ_eq (φQ q)
  have hW_a0 : (ClassFunction.ofFDRep W).1 (QuaternionGroup.a 0) = χ 1 := by
    rw [hW_char, QuaternionGroup.a_zero, map_one]
  have hW_a2 : (ClassFunction.ofFDRep W).1 (QuaternionGroup.a 2) = χ t := by
    rw [hW_char]; change χ (e (QuaternionGroup.a 2) : G) = χ t; rw [hea2]
  have hW_ord4 : ∀ q : QuaternionGroup 2,
      q ≠ QuaternionGroup.a 0 → q ≠ QuaternionGroup.a 2 →
        (ClassFunction.ofFDRep W).1 q = χ i := fun q h0 h2 ↦ by
    rw [hW_char, ← hχ_conj (hconj_all q h0 h2)]
  have hcard8 : (Nat.card (QuaternionGroup 2) : ZStarField) = 8 := by
    rw [QuaternionGroup.nat_card]; norm_num
  have hm₀_eq : (8 : ZStarField) * (m₀ : ZStarField) = χ 1 + χ t + 6 * χ i := by
    have hp := ClassFunction.characterPairing_ofFDRep_eq_finrank W T₀
    rw [ClassFunction.characterPairing_apply, hcard8] at hp
    have hT0 : ∀ q : QuaternionGroup 2, (ClassFunction.ofFDRep T₀).1 q = 1 := fun q ↦ by
      rw [ClassFunction.ofFDRep_apply]; exact FDRep.character_of_trivial q
    have hsum : ∑ q : QuaternionGroup 2,
        (ClassFunction.ofFDRep W).1 q * (ClassFunction.ofFDRep T₀).1 q⁻¹ =
        χ 1 + χ t + 6 * χ i := by
      rw [hsum_Q8]
      simp_rw [hT0, mul_one]
      rw [hW_a0, hW_a2, hW_ord4 (QuaternionGroup.a 1) (by decide) (by decide),
        hW_ord4 (QuaternionGroup.a 3) (by decide) (by decide),
        hW_ord4 (QuaternionGroup.xa 0) (by decide) (by decide),
        hW_ord4 (QuaternionGroup.xa 1) (by decide) (by decide),
        hW_ord4 (QuaternionGroup.xa 2) (by decide) (by decide),
        hW_ord4 (QuaternionGroup.xa 3) (by decide) (by decide)]
      ring
    rw [hsum] at hp
    change (8 : ZStarField)⁻¹ * (χ 1 + χ t + 6 * χ i) = (m₀ : ZStarField) at hp
    linear_combination -8 * hp
  have hm₁_eq : (8 : ZStarField) * (m₁ : ZStarField) = χ 1 + χ t - 2 * χ i := by
    have hp := ClassFunction.characterPairing_ofFDRep_eq_finrank W T₁
    rw [ClassFunction.characterPairing_apply, hcard8] at hp
    have hT1_a : ∀ s : ZMod (2 * 2),
        (ClassFunction.ofFDRep T₁).1 (QuaternionGroup.a s)⁻¹ = 1 := fun s ↦ by
      rw [ClassFunction.ofFDRep_apply]
      have hinv : (QuaternionGroup.a s : QuaternionGroup 2)⁻¹ = QuaternionGroup.a (-s) :=
        inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a, add_neg_cancel,
          QuaternionGroup.a_zero])
      rw [hinv]; exact quatSignRep_character_a 2 (-s)
    have hT1_xa : ∀ s : ZMod (2 * 2),
        (ClassFunction.ofFDRep T₁).1 (QuaternionGroup.xa s)⁻¹ = -1 := fun s ↦ by
      rw [ClassFunction.ofFDRep_apply]
      have hinv : (QuaternionGroup.xa s : QuaternionGroup 2)⁻¹ =
          QuaternionGroup.xa ((2 : ZMod (2 * 2)) + s) :=
        inv_eq_of_mul_eq_one_right (by
          rw [QuaternionGroup.xa_mul_xa]
          have : ((2 : ℕ) : ZMod (2 * 2)) + ((2 : ZMod (2 * 2)) + s) - s = 0 := by
            calc ((2 : ℕ) : ZMod (2 * 2)) + ((2 : ZMod (2 * 2)) + s) - s = 4 := by
                  push_cast; ring
              _ = 0 := by decide
          rw [this, QuaternionGroup.a_zero])
      rw [hinv]; exact quatSignRep_character_xa 2 ((2 : ZMod (2 * 2)) + s)
    have hsum : ∑ q : QuaternionGroup 2,
        (ClassFunction.ofFDRep W).1 q * (ClassFunction.ofFDRep T₁).1 q⁻¹ =
        χ 1 + χ t - 2 * χ i := by
      rw [hsum_Q8]
      rw [hT1_a 0, hT1_a 1, hT1_a 2, hT1_a 3, hT1_xa 0, hT1_xa 1, hT1_xa 2, hT1_xa 3,
        hW_a0, hW_a2, hW_ord4 (QuaternionGroup.a 1) (by decide) (by decide),
        hW_ord4 (QuaternionGroup.a 3) (by decide) (by decide),
        hW_ord4 (QuaternionGroup.xa 0) (by decide) (by decide),
        hW_ord4 (QuaternionGroup.xa 1) (by decide) (by decide),
        hW_ord4 (QuaternionGroup.xa 2) (by decide) (by decide),
        hW_ord4 (QuaternionGroup.xa 3) (by decide) (by decide)]
      ring
    rw [hsum] at hp
    change (8 : ZStarField)⁻¹ * (χ 1 + χ t - 2 * χ i) = (m₁ : ZStarField) at hp
    linear_combination -8 * hp
  have hm₂_eq : (4 : ZStarField) * (m₂ : ZStarField) = χ 1 - χ t := by
    have hp := ClassFunction.characterPairing_ofFDRep_eq_finrank W T₂
    rw [ClassFunction.characterPairing_apply, hcard8] at hp
    have hT2_a0 : (ClassFunction.ofFDRep T₂).1 (QuaternionGroup.a 0 : QuaternionGroup 2)⁻¹ = 2 := by
      rw [ClassFunction.ofFDRep_apply, QuaternionGroup.a_zero, inv_one, ← QuaternionGroup.a_zero]
      change (quatEightRep hι).character (QuaternionGroup.a 0) = 2
      rw [quatEightRep_character_a]; norm_num
    have hT2_a2 : (ClassFunction.ofFDRep T₂).1
        (QuaternionGroup.a 2 : QuaternionGroup 2)⁻¹ = -2 := by
      rw [ClassFunction.ofFDRep_apply]
      have hinv : (QuaternionGroup.a 2 : QuaternionGroup 2)⁻¹ = QuaternionGroup.a 2 :=
        inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a]; decide)
      rw [hinv]
      change (quatEightRep hι).character (QuaternionGroup.a 2) = -2
      rw [quatEightRep_character_a]
      change ι ^ 2 + (ι⁻¹) ^ 2 = -2
      rw [hι2, hι_inv, neg_sq, hι2]; ring
    have hT2_a1 : (ClassFunction.ofFDRep T₂).1
        (QuaternionGroup.a 1 : QuaternionGroup 2)⁻¹ = 0 := by
      rw [ClassFunction.ofFDRep_apply]
      have hinv : (QuaternionGroup.a 1 : QuaternionGroup 2)⁻¹ = QuaternionGroup.a 3 :=
        inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a]; decide)
      rw [hinv]
      change (quatEightRep hι).character (QuaternionGroup.a 3) = 0
      rw [quatEightRep_character_a]
      change ι ^ 3 + (ι⁻¹) ^ 3 = 0
      rw [hι_inv]; ring
    have hT2_a3 : (ClassFunction.ofFDRep T₂).1
        (QuaternionGroup.a 3 : QuaternionGroup 2)⁻¹ = 0 := by
      rw [ClassFunction.ofFDRep_apply]
      have hinv : (QuaternionGroup.a 3 : QuaternionGroup 2)⁻¹ = QuaternionGroup.a 1 :=
        inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a]; decide)
      rw [hinv]
      change (quatEightRep hι).character (QuaternionGroup.a 1) = 0
      rw [quatEightRep_character_a]
      change ι ^ 1 + (ι⁻¹) ^ 1 = 0
      rw [pow_one, pow_one, hι_inv]; ring
    have hT2_xa : ∀ s : ZMod (2 * 2),
        (ClassFunction.ofFDRep T₂).1 (QuaternionGroup.xa s)⁻¹ = 0 := fun s ↦ by
      rw [ClassFunction.ofFDRep_apply]
      have hinv : (QuaternionGroup.xa s : QuaternionGroup 2)⁻¹ =
          QuaternionGroup.xa ((2 : ZMod (2 * 2)) + s) :=
        inv_eq_of_mul_eq_one_right (by
          rw [QuaternionGroup.xa_mul_xa]
          have : ((2 : ℕ) : ZMod (2 * 2)) + ((2 : ZMod (2 * 2)) + s) - s = 0 := by
            calc ((2 : ℕ) : ZMod (2 * 2)) + ((2 : ZMod (2 * 2)) + s) - s = 4 := by
                  push_cast; ring
              _ = 0 := by decide
          rw [this, QuaternionGroup.a_zero])
      rw [hinv]; exact quatEightRep_character_xa hι ((2 : ZMod (2 * 2)) + s)
    have hsum : ∑ q : QuaternionGroup 2,
        (ClassFunction.ofFDRep W).1 q * (ClassFunction.ofFDRep T₂).1 q⁻¹ =
        2 * (χ 1 - χ t) := by
      rw [hsum_Q8, hT2_a0, hT2_a1, hT2_a2, hT2_a3,
        hT2_xa 0, hT2_xa 1, hT2_xa 2, hT2_xa 3, hW_a0, hW_a2]
      ring
    rw [hsum] at hp
    change (8 : ZStarField)⁻¹ * (2 * (χ 1 - χ t)) = (m₂ : ZStarField) at hp
    linear_combination -4 * hp
  refine ⟨m₀, m₁, m₂, ?_, ?_, ?_⟩
  · push_cast
    change χ i = (m₀ : ZStarField) - (m₁ : ZStarField)
    linear_combination -(hm₀_eq - hm₁_eq) / 8
  · have hdeg_cast : (TauCeti.characterDegree ZStarField r : ZStarField) =
        ((m₀ + 3 * m₁ + 2 * m₂ : ℕ) : ZStarField) := by
      rw [← TauCeti.irreducibleCharacter_one ZStarField r]
      push_cast
      linear_combination -(hm₀_eq + 3 * hm₁_eq + 4 * hm₂_eq) / 8
    exact Nat.cast_injective (R := ZStarField) hdeg_cast
  · rw [← TauCeti.irreducibleCharacter_one ZStarField r]
    linear_combination hm₂_eq

/-! ### 3. Centralizer Orthogonality in the Principal $2$-Block -/

private lemma q8_centralizer_orthogonality {G : Type} [Group G] [Finite G]
    {P : Sylow 2 G} (e : QuaternionGroup 2 ≃* P)
    [Invertible (Nat.card G : ZStarField)]
    (B₀ : Finset (Fin (Nat.card (ConjClasses G))))
    (hB₀ : ∀ r, r ∈ B₀ ↔ inPrincipalTwoBlock (G := G) r) :
    let i : G := (e (QuaternionGroup.a 1) : G)
    (∑ r ∈ B₀, TauCeti.irreducibleCharacter ZStarField r i ^ 2 = 4) ∧
    (∀ g : G, ¬ 4 ∣ orderOf g →
      ∑ r ∈ B₀, TauCeti.irreducibleCharacter ZStarField r i *
        TauCeti.irreducibleCharacter ZStarField r g = 0) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hB₀_eq : B₀ = Finset.univ.filter (fun r ↦ inPrincipalTwoBlock (G := G) r) := by
    ext r; simp [hB₀]
  rw [hB₀_eq]
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let i : G := (e (QuaternionGroup.a 1) : G)
  have hiQ_ord : orderOf (QuaternionGroup.a 1 : QuaternionGroup 2) = 4 :=
    (q8_order_four_of_ne_a0_a2 (QuaternionGroup.a 1) (by decide) (by decide)).1
  have hi_ord : orderOf i = 4 := by
    rw [Subgroup.orderOf_coe (e (QuaternionGroup.a 1)), MulEquiv.orderOf_eq, hiQ_ord]
  have hi_ne1 : i ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hi_ord; omega
  have hi_2 : IsPGroup 2 (Subgroup.zpowers i) :=
    IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, hi_ord]; norm_num)
  let M : Subgroup G := Subgroup.centralizer ({i} : Set G)
  have hiM : i ∈ M := by
    rw [Subgroup.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]
  have hziM : Subgroup.zpowers i ≤ M := Subgroup.zpowers_le.mpr hiM
  let AM : Subgroup M := (Subgroup.zpowers i).subgroupOf M
  have hAM_card : Nat.card AM = 4 := by
    have h1 : Nat.card AM = Nat.card (Subgroup.zpowers i) :=
      Nat.card_congr ⟨fun a ↦ ⟨a.1.1, a.2⟩, fun a ↦ ⟨⟨a.1, hziM a.2⟩, a.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [h1, Nat.card_zpowers, hi_ord]
  have hAM_2 : IsPGroup 2 AM := IsPGroup.of_card (n := 2) hAM_card
  obtain ⟨QM, hAM_le_QM⟩ := hAM_2.exists_le_sylow
  have hP_card : Nat.card P = 8 := by
    rw [← Nat.card_congr e.toEquiv, QuaternionGroup.nat_card]
  have hQM_eq : (QM : Subgroup M) = AM := by
    by_contra hne
    have hQM_card_gt : 4 < Nat.card QM := by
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
    have hP'_card : Nat.card P' = 8 := by rw [Nat.card_congr eP'P.toEquiv, hP_card]
    have hQM_map_card : Nat.card ((QM : Subgroup M).map M.subtype) = Nat.card QM :=
      (Nat.card_congr (Equiv.ofBijective (fun q : QM ↦
        (⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩ : (QM : Subgroup M).map M.subtype))
        ⟨fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
          fun ⟨_, ⟨y, hy, rfl⟩⟩ ↦ ⟨⟨y, hy⟩, rfl⟩⟩)).symm
    have hQM_dvd : Nat.card QM ∣ 8 := by
      rw [← hQM_map_card, ← hP'_card]; exact Subgroup.card_dvd_of_le hle_P'
    have hQM_card : Nat.card QM = 8 := by
      have hle := Nat.le_of_dvd (by norm_num) hQM_dvd
      have h4dvd : 4 ∣ Nat.card QM := hAM_card ▸ Subgroup.card_dvd_of_le hAM_le_QM
      omega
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
    let eQ : QM ≃* QuaternionGroup 2 := (eQP'.trans eP'P).trans e.symm
    have hZcard : Nat.card (Subgroup.center QM) = 2 := by
      let heZ : Subgroup.center QM ≃ Subgroup.center (QuaternionGroup 2) :=
        { toFun := fun z ↦ ⟨eQ z.1, Subgroup.mem_center_iff.mpr fun q ↦ by
            rw [← eQ.apply_symm_apply q, ← map_mul, ← map_mul,
              Subgroup.mem_center_iff.mp z.2 (eQ.symm q)]⟩
          invFun := fun z ↦ ⟨eQ.symm z.1, Subgroup.mem_center_iff.mpr fun q ↦ by
            rw [← eQ.symm_apply_apply q, ← map_mul, ← map_mul,
              Subgroup.mem_center_iff.mp z.2 (eQ q)]⟩
          left_inv := fun z ↦ Subtype.ext (eQ.symm_apply_apply z.1)
          right_inv := fun z ↦ Subtype.ext (eQ.apply_symm_apply z.1) }
      rw [Nat.card_congr heZ, QuaternionGroup.natCard_center (by norm_num)]
    have hiQM : (⟨i, hiM⟩ : M) ∈ QM := hAM_le_QM (Subgroup.mem_zpowers i)
    have hiZ : (⟨⟨i, hiM⟩, hiQM⟩ : QM) ∈ Subgroup.center QM :=
      Subgroup.mem_center_iff.mpr fun q ↦ Subtype.ext (Subtype.ext
        ((Subgroup.mem_centralizer_iff.mp q.1.2) i rfl).symm)
    have h4dvd2 : 4 ∣ Nat.card (Subgroup.center QM) := by
      have hordZ : orderOf (⟨⟨⟨i, hiM⟩, hiQM⟩, hiZ⟩ : Subgroup.center QM) = 4 := by
        rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, hi_ord]
      rw [← hordZ]
      exact orderOf_dvd_natCard _
    rw [hZcard] at h4dvd2
    omega
  have hQM_cyc : IsCyclic QM := by
    have hA_cyc : IsCyclic (Subgroup.zpowers i) :=
      ⟨⟨⟨i, Subgroup.mem_zpowers i⟩, fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩⟩⟩
    have heA : AM ≃* Subgroup.zpowers i := MulEquiv.ofBijective
      ({ toFun := fun a ↦ ⟨a.1.1, a.2⟩
         map_one' := rfl
         map_mul' := fun _ _ ↦ rfl } : AM →* Subgroup.zpowers i)
      ⟨fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
        fun a ↦ ⟨⟨⟨a.1, hziM a.2⟩, a.2⟩, rfl⟩⟩
    have hQM_A : QM ≃* Subgroup.zpowers i := (MulEquiv.subgroupCongr hQM_eq).trans heA
    exact isCyclic_of_surjective hQM_A.symm hQM_A.symm.surjective
  have hM_nilp : Group.IsPNilpotent 2 M := isPNilpotent_two_of_isCyclic_sylow QM hQM_cyc
  let K : Subgroup M := Subgroup.piCore ({2}ᶜ : Set ℕ) M
  have hK_not2 : ¬ 2 ∣ Nat.card K := fun h2 ↦ by
    let _ : Fintype K := Fintype.ofFinite K
    obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card (G := K) 2 (by rwa [← Nat.card_eq_fintype_card])
    have hd2 : 2 ∣ orderOf k := by rw [hk]
    exact (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) M).mem_of_prime_dvd_orderOf Nat.prime_two
      (g := k) hd2 rfl
  have hQM_card_eq : Nat.card QM = 4 := by
    rw [Nat.card_congr (MulEquiv.subgroupCongr hQM_eq).toEquiv, hAM_card]
  have hM_card : Nat.card M = 4 * Nat.card K := by
    have hQ2 := Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hM_nilp
    have hcard_M := Subgroup.card_mul_index K
    obtain ⟨t0, ht0⟩ := isPGroup_iff_card_dvd_pow.mp hQ2
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ht0
    have hK_odd : Nat.Coprime (Nat.card K) (Nat.card QM) := by
      rw [hQM_card_eq]
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hK_not2).symm.pow_right 2
    have h2r_le : 2 ^ r ≤ 4 := by
      have hsy := Sylow.card_eq_multiplicity QM
      have hpad : Nat.card M = Nat.card K * 2 ^ r := by rw [← hr]; exact hcard_M.symm
      have hv : (Nat.card M).factorization 2 = r := by
        rw [hpad, Nat.factorization_mul (Nat.card_pos (α := K)).ne'
          (pow_ne_zero r (by norm_num)), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hK_not2, zero_add,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      rw [← hQM_card_eq, hsy, hv]
    have h4_le : 4 ≤ 2 ^ r := by
      rw [← hQM_card_eq, ← hr]
      have hdvd : Nat.card QM ∣ K.index :=
        hK_odd.symm.dvd_of_dvd_mul_left (by
          rw [hcard_M]; exact Subgroup.card_subgroup_dvd_card (QM : Subgroup M))
      exact Nat.le_of_dvd (by rw [hr]; positivity) hdvd
    have hidx : K.index = 4 := by change Nat.card (M ⧸ K) = 4; rw [hr]; omega
    rw [hidx, mul_comm] at hcard_M
    exact hcard_M.symm
  have hK_ord : ∀ y : K, orderOf (i * y.1.1) = 4 * orderOf y.1.1 := fun y ↦ by
    have hcomm : Commute i y.1.1 := (Subgroup.mem_centralizer_iff.mp y.1.2) i rfl
    have hy_odd : ¬ 2 ∣ orderOf y.1.1 := fun h2 ↦ by
      have hord : orderOf y = orderOf y.1.1 := by
        rw [← Subgroup.orderOf_coe y, ← Subgroup.orderOf_coe y.1]
      exact (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) M).mem_of_prime_dvd_orderOf Nat.prime_two
        (g := y) (hord.symm ▸ h2) rfl
    have hcop : Nat.Coprime (orderOf i) (orderOf y.1.1) := by
      rw [hi_ord, show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hy_odd).pow_left 2
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hi_ord]
  let B₀' : Finset (Fin (Nat.card (ConjClasses G))) :=
    Finset.univ.filter (fun r ↦ inPrincipalTwoBlock (G := G) r)
  have hK_ne0 : (Nat.card K : ZStarField) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := K)).ne'
  have hdouble : ∀ g : G,
      (Nat.card K : ZStarField) *
        ∑ r ∈ B₀', TauCeti.irreducibleCharacter ZStarField r i *
          TauCeti.irreducibleCharacter ZStarField r g⁻¹ =
      ∑ y : K, if IsConj (i * y.1.1) g then
        (Nat.card G : ZStarField) /
          (Nat.card (ConjClasses.mk (i * y.1.1)).carrier : ZStarField) else 0 := by
    intro g
    have hway1 : ∑ r : Fin (Nat.card (ConjClasses G)),
        ∑ y : K, TauCeti.irreducibleCharacter ZStarField r (i * y.1.1) *
          TauCeti.irreducibleCharacter ZStarField r g⁻¹ =
        (Nat.card K : ZStarField) *
          ∑ r ∈ B₀', TauCeti.irreducibleCharacter ZStarField r i *
            TauCeti.irreducibleCharacter ZStarField r g⁻¹ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r ↦ inPrincipalTwoBlock (G := G) r)]
      have hnot : ∑ r ∈ Finset.univ.filter (fun r ↦ ¬ inPrincipalTwoBlock (G := G) r),
          ∑ y : K, TauCeti.irreducibleCharacter ZStarField r (i * y.1.1) *
            TauCeti.irreducibleCharacter ZStarField r g⁻¹ = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [← Finset.sum_mul]
        have hzero := sum_irreducibleCharacter_mul_of_not_inPrincipalTwoBlock hi_ne1 hi_2 hM_nilp
          (Finset.mem_filter.mp hr).2
        have hsum0 : ∑ y : K, TauCeti.irreducibleCharacter ZStarField r (i * y.1.1) = 0 := by
          convert hzero
        rw [hsum0, zero_mul]
      rw [hnot, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hconst : ∀ y : K,
          TauCeti.irreducibleCharacter ZStarField r (i * y.1.1) *
            TauCeti.irreducibleCharacter ZStarField r g⁻¹ =
          TauCeti.irreducibleCharacter ZStarField r i *
            TauCeti.irreducibleCharacter ZStarField r g⁻¹ := fun y ↦ by
        rw [irreducibleCharacter_mul_of_mem_piCore_centralizer hi_2 y.2
          (Finset.mem_filter.mp hr).2]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
    have hway2 : ∑ r : Fin (Nat.card (ConjClasses G)),
        ∑ y : K, TauCeti.irreducibleCharacter ZStarField r (i * y.1.1) *
          TauCeti.irreducibleCharacter ZStarField r g⁻¹ =
        ∑ y : K, if IsConj (i * y.1.1) g then
          (Nat.card G : ZStarField) /
            (Nat.card (ConjClasses.mk (i * y.1.1)).carrier : ZStarField) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hcol := TauCeti.sum_characterTable_mul_characterTable_inv
        (k := ZStarField) (i * y.1.1) g
      simpa [TauCeti.characterTable_apply] using hcol
    exact hway1.symm.trans hway2
  have hconj_i_inv : IsConj i i⁻¹ := by
    have hinv_a1 : (QuaternionGroup.a 1 : QuaternionGroup 2)⁻¹ = QuaternionGroup.a 3 :=
      inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a]; decide)
    have hinv_xa0 : (QuaternionGroup.xa 0 : QuaternionGroup 2)⁻¹ = QuaternionGroup.xa 2 :=
      inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.xa_mul_xa]; decide)
    have hQ : QuaternionGroup.xa 0 * QuaternionGroup.a 1 *
        (QuaternionGroup.xa 0 : QuaternionGroup 2)⁻¹ = (QuaternionGroup.a 1)⁻¹ := by
      rw [hinv_a1, hinv_xa0, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]; decide
    refine isConj_iff.mpr ⟨(e (QuaternionGroup.xa 0) : G), ?_⟩
    have hP : e (QuaternionGroup.xa 0) * e (QuaternionGroup.a 1) *
        (e (QuaternionGroup.xa 0))⁻¹ = (e (QuaternionGroup.a 1))⁻¹ := by
      rw [← map_mul, ← map_inv, ← map_mul, ← map_inv, hQ]
    exact congrArg Subtype.val hP
  have hclass_card : Nat.card (ConjClasses.mk i).carrier * Nat.card M = Nat.card G := by
    let f : G ⧸ M → (ConjClasses.mk i).carrier :=
      Quotient.lift (fun g : G ↦ ⟨g * i * g⁻¹, ConjClasses.mem_carrier_iff_mk_eq.mpr
        (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩).symm)⟩)
        (fun a b hab ↦ Subtype.ext <| by
          have hmem : a⁻¹ * b ∈ M := QuotientGroup.leftRel_apply.mp hab
          have hcomm : i * (a⁻¹ * b) = (a⁻¹ * b) * i :=
            (Subgroup.mem_centralizer_iff.mp hmem) i rfl
          calc a * i * a⁻¹ = a * (a⁻¹ * b) * i * (a⁻¹ * b)⁻¹ * a⁻¹ := by
                rw [mul_assoc a (a⁻¹ * b) i, ← hcomm]; group
            _ = b * i * b⁻¹ := by group)
    have hbij : Function.Bijective f := by
      constructor
      · intro q₁ q₂ hq
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
        have heq : a * i * a⁻¹ = b * i * b⁻¹ := congrArg Subtype.val hq
        rw [QuotientGroup.eq]
        rw [Subgroup.mem_centralizer_iff]
        intro w hw; rw [Set.mem_singleton_iff.mp hw]
        calc i * (a⁻¹ * b) = a⁻¹ * (a * i * a⁻¹) * b := by group
          _ = a⁻¹ * (b * i * b⁻¹) * b := by rw [heq]
          _ = a⁻¹ * b * i := by group
      · rintro ⟨x, hx⟩
        have hconj : IsConj i x :=
          ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hx).symm
        obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
        exact ⟨QuotientGroup.mk g, rfl⟩
    have h1 := Subgroup.card_mul_index M
    have h2 : M.index = Nat.card (ConjClasses.mk i).carrier :=
      Nat.card_congr (Equiv.ofBijective f hbij)
    rw [h2, mul_comm] at h1
    exact h1
  constructor
  · have h := hdouble i
    have hrhs : (∑ y : K, if IsConj (i * y.1.1) i then
        (Nat.card G : ZStarField) /
          (Nat.card (ConjClasses.mk (i * y.1.1)).carrier : ZStarField) else 0) =
        (Nat.card M : ZStarField) := by
      rw [Finset.sum_eq_single (1 : K)]
      · simp only [OneMemClass.coe_one, mul_one, IsConj.refl, ite_true]
        have _ : Nonempty (ConjClasses.mk i).carrier :=
          ⟨⟨i, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩⟩
        have hC_ne : (Nat.card (ConjClasses.mk i).carrier : ZStarField) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.card_pos (α := (ConjClasses.mk i).carrier)).ne'
        have hcast : (Nat.card G : ZStarField) =
            (Nat.card (ConjClasses.mk i).carrier : ZStarField) * (Nat.card M : ZStarField) := by
          rw [← hclass_card, Nat.cast_mul]
        rw [hcast, mul_div_cancel_left₀ _ hC_ne]
      · intro y _ hy1
        split_ifs with hconj
        · exfalso; apply hy1
          obtain ⟨c, hc⟩ := isConj_iff.mp hconj
          have hord_eq : orderOf (i * y.1.1) = orderOf i := by
            conv_rhs => rw [← hc]
            simpa [MulAut.conj_apply] using
              (MulEquiv.orderOf_eq (MulAut.conj c) (i * y.1.1)).symm
          rw [hK_ord y, hi_ord] at hord_eq
          have hy_ord1 : orderOf y.1.1 = 1 := by omega
          exact Subtype.ext (Subtype.ext (orderOf_eq_one_iff.mp hy_ord1))
        · rfl
      · intro h1; exact absurd (Finset.mem_univ 1) h1
    rw [hrhs, hM_card, Nat.cast_mul, Nat.cast_ofNat] at h
    have hsum_sq : ∑ r ∈ B₀', TauCeti.irreducibleCharacter ZStarField r i *
        TauCeti.irreducibleCharacter ZStarField r i⁻¹ =
        ∑ r ∈ B₀', TauCeti.irreducibleCharacter ZStarField r i ^ 2 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hinv : TauCeti.irreducibleCharacter ZStarField r i⁻¹ =
          TauCeti.irreducibleCharacter ZStarField r i := by
        let f : ClassFunction ZStarField G :=
          ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ZStarField r)
        have h1 := (ClassFunction.eq_of_isConj f hconj_i_inv).symm
        simpa [f, ClassFunction.ofCharacter_apply, TauCeti.character_irreducibleRepresentation]
          using h1
      rw [hinv, sq]
    rw [hsum_sq] at h
    exact mul_left_cancel₀ hK_ne0 (by rw [h, mul_comm])
  · intro g hg4
    have h := hdouble g⁻¹
    rw [inv_inv] at h
    have hrhs : (∑ y : K, if IsConj (i * y.1.1) g⁻¹ then
        (Nat.card G : ZStarField) /
          (Nat.card (ConjClasses.mk (i * y.1.1)).carrier : ZStarField) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs with hconj
      · exfalso; apply hg4
        obtain ⟨c, hc⟩ := isConj_iff.mp hconj
        have hord_eq : orderOf (i * y.1.1) = orderOf g⁻¹ := by
          rw [← hc]
          simpa [MulAut.conj_apply] using
            (MulEquiv.orderOf_eq (MulAut.conj c) (i * y.1.1)).symm
        rw [hK_ord y, orderOf_inv] at hord_eq
        exact ⟨orderOf y.1.1, hord_eq.symm⟩
      · rfl
    rw [hrhs] at h
    exact (mul_eq_zero.mp h).resolve_left hK_ne0

/-! ### 4. Diophantine Contradiction and Main Theorem -/

private lemma no_q8_diophantine_both_three :
    ∀ s : ℕ, ∀ x₂ x₃ d₂ d₃ : ℕ, x₂ + x₃ = s →
      0 < x₂ → 0 < x₃ → d₂ % 4 = 3 → d₃ % 4 = 3 →
      ((x₂ * d₃ : ℤ) - (x₃ * d₂ : ℤ)) ^ 2 ≠ (x₂ ^ 2 * d₃ + x₃ ^ 2 * d₂ : ℤ) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro x₂ x₃ d₂ d₃ hs hx₂ hx₃ hd₂ hd₃ heq
    by_cases heven : x₂ % 2 = 0 ∧ x₃ % 2 = 0
    · obtain ⟨y₂, rfl⟩ : ∃ y₂, x₂ = 2 * y₂ := ⟨x₂ / 2, by omega⟩
      obtain ⟨y₃, rfl⟩ : ∃ y₃, x₃ = 2 * y₃ := ⟨x₃ / 2, by omega⟩
      have heq' : ((y₂ * d₃ : ℤ) - (y₃ * d₂ : ℤ)) ^ 2 = (y₂ ^ 2 * d₃ + y₃ ^ 2 * d₂ : ℤ) := by
        push_cast at heq
        linarith [show (4 : ℤ) * (((y₂ * d₃ : ℤ) - (y₃ * d₂ : ℤ)) ^ 2 -
            (y₂ ^ 2 * d₃ + y₃ ^ 2 * d₂ : ℤ)) = 0 by linear_combination heq]
      exact ih (y₂ + y₃) (by omega) y₂ y₃ d₂ d₃ rfl (by omega) (by omega) hd₂ hd₃ heq'
    · have hmod := congrArg (Int.cast (R := ZMod 4)) heq
      push_cast at hmod
      have h4zero : (4 : ZMod 4) = 0 := by decide
      have hd₂4 : (d₂ : ZMod 4) = 3 := by
        conv_lhs => rw [← Nat.mod_add_div d₂ 4, hd₂]
        push_cast; rw [h4zero, zero_mul, add_zero]
      have hd₃4 : (d₃ : ZMod 4) = 3 := by
        conv_lhs => rw [← Nat.mod_add_div d₃ 4, hd₃]
        push_cast; rw [h4zero, zero_mul, add_zero]
      rw [hd₂4, hd₃4] at hmod
      have hne_both : ¬ ((x₂ : ZMod 4) * 2 = 0 ∧ (x₃ : ZMod 4) * 2 = 0) := by
        rintro ⟨h2, h3⟩
        have h2' : 4 ∣ x₂ * 2 := (ZMod.natCast_eq_zero_iff (x₂ * 2) 4).mp (by push_cast; exact h2)
        have h3' : 4 ∣ x₃ * 2 := (ZMod.natCast_eq_zero_iff (x₃ * 2) 4).mp (by push_cast; exact h3)
        exact heven ⟨by omega, by omega⟩
      generalize (x₂ : ZMod 4) = a at hmod hne_both
      generalize (x₃ : ZMod 4) = b at hmod hne_both
      revert a b hmod hne_both; decide

private lemma no_q8_diophantine_main {b₂ b₃ d₂ d₃ : ℕ}
    (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (hd₂ : d₂ % 4 = (3 + 2 * b₂) % 4) (hd₃ : d₃ % 4 = (3 + 2 * b₃) % 4) :
    ((b₂ * d₃ : ℤ) - (b₃ * d₂ : ℤ)) ^ 2 ≠ (b₂ ^ 2 * d₃ + b₃ ^ 2 * d₂ : ℤ) := by
  by_cases heven : b₂ % 2 = 0 ∧ b₃ % 2 = 0
  · exact no_q8_diophantine_both_three (b₂ + b₃) b₂ b₃ d₂ d₃ rfl hb₂ hb₃
      (by omega) (by omega)
  · intro heq
    have hmod := congrArg (Int.cast (R := ZMod 4)) heq
    push_cast at hmod
    have h4zero : (4 : ZMod 4) = 0 := by decide
    have hmod_cast : ∀ n : ℕ, (n : ZMod 4) = ((n % 4 : ℕ) : ZMod 4) := fun n ↦ by
      conv_lhs => rw [← Nat.mod_add_div n 4]
      push_cast; rw [h4zero, zero_mul, add_zero]
    have hd₂4 : (d₂ : ZMod 4) = 3 + 2 * (b₂ : ZMod 4) := by
      rw [hmod_cast d₂, hd₂, ← hmod_cast (3 + 2 * b₂)]; push_cast; rfl
    have hd₃4 : (d₃ : ZMod 4) = 3 + 2 * (b₃ : ZMod 4) := by
      rw [hmod_cast d₃, hd₃, ← hmod_cast (3 + 2 * b₃)]; push_cast; rfl
    rw [hd₂4, hd₃4] at hmod
    have hne_both : ¬ ((b₂ : ZMod 4) * 2 = 0 ∧ (b₃ : ZMod 4) * 2 = 0) := by
      rintro ⟨h2, h3⟩
      have h2' : 4 ∣ b₂ * 2 := (ZMod.natCast_eq_zero_iff (b₂ * 2) 4).mp (by push_cast; exact h2)
      have h3' : 4 ∣ b₃ * 2 := (ZMod.natCast_eq_zero_iff (b₃ * 2) 4).mp (by push_cast; exact h3)
      exact heven ⟨by omega, by omega⟩
    generalize (b₂ : ZMod 4) = a at hmod hne_both
    generalize (b₃ : ZMod 4) = b at hmod hne_both
    revert a b hmod hne_both; decide

private lemma q8_diophantine_contradiction {G : Type} [Group G] [Finite G]
    {P : Sylow 2 G} {t : G} (ht : IsIsolatedInvolution P t)
    (hnc : Subgroup.normalClosure ({t} : Set G) = ⊤)
    (i : G) [Invertible (Nat.card G : ZStarField)]
    (B₀ : Finset (Fin (Nat.card (ConjClasses G))))
    (hB₀ : ∀ r, r ∈ B₀ ↔ inPrincipalTwoBlock (G := G) r)
    (hrestr : ∀ r : Fin (Nat.card (ConjClasses G)),
      ∃ m₀ m₁ m₂ : ℕ,
        TauCeti.irreducibleCharacter ZStarField r i = ((m₀ : ℤ) - (m₁ : ℤ) : ZStarField) ∧
        TauCeti.characterDegree ZStarField r = m₀ + 3 * m₁ + 2 * m₂ ∧
        TauCeti.irreducibleCharacter ZStarField r t =
          (TauCeti.characterDegree ZStarField r : ZStarField) - 4 * (m₂ : ZStarField))
    (hsum_sq : ∑ r ∈ B₀, TauCeti.irreducibleCharacter ZStarField r i ^ 2 = 4)
    (hsum_zero : ∀ g : G, ¬ 4 ∣ orderOf g →
      ∑ r ∈ B₀, TauCeti.irreducibleCharacter ZStarField r i *
        TauCeti.irreducibleCharacter ZStarField r g = 0) :
    False := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  choose m₀ m₁ m₂ hm_i hm_deg hm_t using hrestr
  let c : Fin (Nat.card (ConjClasses G)) → ℤ := fun r ↦ (m₀ r : ℤ) - (m₁ r : ℤ)
  have hc_cast : ∀ r, TauCeti.irreducibleCharacter ZStarField r i = (c r : ZStarField) := fun r ↦ by
    simpa [c] using hm_i r
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_irreducibleCharacter_eq_one (G := G) ZStarField
  have hi₀_B₀ : i₀ ∈ B₀ :=
    (hB₀ i₀).mpr (inPrincipalTwoBlock_of_irreducibleCharacter_eq_one hi₀)
  have hci₀ : c i₀ = 1 := by
    have h1 : (c i₀ : ZStarField) = ((1 : ℤ) : ZStarField) := by
      rw [← hc_cast i₀, hi₀]; norm_num
    exact Int.cast_injective h1
  have hsum_sq_int : ∑ r ∈ B₀, c r * c r = 4 := by
    have hcast : ((∑ r ∈ B₀, c r * c r : ℤ) : ZStarField) = ((4 : ℤ) : ZStarField) := by
      push_cast
      have hcongr : ∑ r ∈ B₀, (c r : ZStarField) * (c r : ZStarField) =
          ∑ r ∈ B₀, TauCeti.irreducibleCharacter ZStarField r i ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hc_cast r, sq]
      rw [hcongr, hsum_sq]
    exact Int.cast_injective hcast
  have herase_sum : ∑ r ∈ B₀.erase i₀, c r * c r = 3 := by
    have hsplit := Finset.add_sum_erase B₀ (fun r ↦ c r * c r) hi₀_B₀
    rw [hci₀, mul_one, hsum_sq_int] at hsplit
    omega
  have hc_le1 : ∀ r ∈ B₀.erase i₀, c r = 0 ∨ c r = 1 ∨ c r = -1 := by
    intro r hr
    have hle : c r * c r ≤ 3 := by
      have hnonneg : ∀ j ∈ B₀.erase i₀, 0 ≤ c j * c j := fun j _ ↦ mul_self_nonneg (c j)
      have := Finset.single_le_sum hnonneg hr
      omega
    have hbound : -1 ≤ c r ∧ c r ≤ 1 := by constructor <;> by_contra h <;> nlinarith
    omega
  let S := (B₀.erase i₀).filter (fun r ↦ c r ≠ 0)
  have hS_card : S.card = 3 := by
    have h1 : ∑ r ∈ B₀.erase i₀, c r * c r = ∑ _r ∈ S, (1 : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (B₀.erase i₀) (fun r ↦ c r ≠ 0)]
      have hzero : ∑ r ∈ (B₀.erase i₀).filter (fun r ↦ ¬ c r ≠ 0), c r * c r = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have : c r = 0 := not_not.mp (Finset.mem_filter.mp hr).2
          rw [this, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hne0 : c r ≠ 0 := (Finset.mem_filter.mp hr).2
      rcases hc_le1 r (Finset.mem_filter.mp hr).1 with h0 | h1 | hm1
      · exact absurd h0 hne0
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    rw [herase_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    omega
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, hS_eq⟩ := Finset.card_eq_three.mp hS_card
  have hr₁_S : r₁ ∈ S := by rw [hS_eq]; simp
  have hr₂_S : r₂ ∈ S := by rw [hS_eq]; simp
  have hr₃_S : r₃ ∈ S := by rw [hS_eq]; simp
  have hr₁_ne0 : r₁ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₁_S).1).1
  have hr₂_ne0 : r₂ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₂_S).1).1
  have hr₃_ne0 : r₃ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₃_S).1).1
  have hr₁_B₀ : r₁ ∈ B₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₁_S).1).2
  have hr₂_B₀ : r₂ ∈ B₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₂_S).1).2
  have hr₃_B₀ : r₃ ∈ B₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₃_S).1).2
  have hcr₁ : c r₁ = 1 ∨ c r₁ = -1 :=
    (hc_le1 r₁ (Finset.mem_filter.mp hr₁_S).1).resolve_left (Finset.mem_filter.mp hr₁_S).2
  have hcr₂ : c r₂ = 1 ∨ c r₂ = -1 :=
    (hc_le1 r₂ (Finset.mem_filter.mp hr₂_S).1).resolve_left (Finset.mem_filter.mp hr₂_S).2
  have hcr₃ : c r₃ = 1 ∨ c r₃ = -1 :=
    (hc_le1 r₃ (Finset.mem_filter.mp hr₃_S).1).resolve_left (Finset.mem_filter.mp hr₃_S).2
  have hzero_other : ∀ r ∈ B₀, r ≠ i₀ → r ≠ r₁ → r ≠ r₂ → r ≠ r₃ → c r = 0 := by
    intro r hrB h0 h1 h2 h3
    by_contra hne
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h0, hrB⟩, hne⟩
    rw [hS_eq] at hrS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrS
    rcases hrS with rfl | rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl
  have hsum_four : ∀ f : Fin (Nat.card (ConjClasses G)) → ZStarField,
      ∑ r ∈ B₀, (c r : ZStarField) * f r =
        f i₀ + (c r₁ : ZStarField) * f r₁ + (c r₂ : ZStarField) * f r₂ +
          (c r₃ : ZStarField) * f r₃ := by
    intro f
    have hsub : ({i₀, r₁, r₂, r₃} : Finset _) ⊆ B₀ := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    have hsplit : ∑ r ∈ B₀, (c r : ZStarField) * f r =
        ∑ r ∈ ({i₀, r₁, r₂, r₃} : Finset _), (c r : ZStarField) * f r := by
      refine (Finset.sum_subset hsub fun r hrB hr ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [hzero_other r hrB hr.1 hr.2.1 hr.2.2.1 hr.2.2.2, Int.cast_zero, zero_mul]
    rw [hsplit, Finset.sum_insert (by simp [hr₁_ne0.symm, hr₂_ne0.symm, hr₃_ne0.symm]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton, hci₀, Int.cast_one, one_mul]
    ring
  have hE1 : (1 : ZStarField) +
      (c r₁ : ZStarField) * (TauCeti.characterDegree ZStarField r₁ : ZStarField) +
      (c r₂ : ZStarField) * (TauCeti.characterDegree ZStarField r₂ : ZStarField) +
      (c r₃ : ZStarField) * (TauCeti.characterDegree ZStarField r₃ : ZStarField) = 0 := by
    have h0 := hsum_zero 1 (by rw [orderOf_one]; norm_num)
    have hcongr : ∑ r ∈ B₀, TauCeti.irreducibleCharacter ZStarField r i *
        TauCeti.irreducibleCharacter ZStarField r 1 =
        ∑ r ∈ B₀, (c r : ZStarField) * TauCeti.irreducibleCharacter ZStarField r 1 :=
      Finset.sum_congr rfl fun r _ ↦ by rw [hc_cast r]
    rw [hcongr, hsum_four, hi₀, TauCeti.irreducibleCharacter_one,
      TauCeti.irreducibleCharacter_one, TauCeti.irreducibleCharacter_one] at h0
    exact h0
  have hEt : (1 : ZStarField) +
      (c r₁ : ZStarField) * TauCeti.irreducibleCharacter ZStarField r₁ t +
      (c r₂ : ZStarField) * TauCeti.irreducibleCharacter ZStarField r₂ t +
      (c r₃ : ZStarField) * TauCeti.irreducibleCharacter ZStarField r₃ t = 0 := by
    have hord_t : orderOf t = 2 :=
      orderOf_eq_prime (p := 2) (by simpa [sq] using ht.2.2.1) ht.2.1
    have h0 := hsum_zero t (by rw [hord_t]; norm_num)
    have hcongr : ∑ r ∈ B₀, TauCeti.irreducibleCharacter ZStarField r i *
        TauCeti.irreducibleCharacter ZStarField r t =
        ∑ r ∈ B₀, (c r : ZStarField) * TauCeti.irreducibleCharacter ZStarField r t :=
      Finset.sum_congr rfl fun r _ ↦ by rw [hc_cast r]
    rw [hcongr, hsum_four, hi₀] at h0
    exact h0
  have hEsq : (1 : ZStarField) +
      (c r₁ : ZStarField) * (TauCeti.irreducibleCharacter ZStarField r₁ t ^ 2 /
        (TauCeti.characterDegree ZStarField r₁ : ZStarField)) +
      (c r₂ : ZStarField) * (TauCeti.irreducibleCharacter ZStarField r₂ t ^ 2 /
        (TauCeti.characterDegree ZStarField r₂ : ZStarField)) +
      (c r₃ : ZStarField) * (TauCeti.irreducibleCharacter ZStarField r₃ t ^ 2 /
        (TauCeti.characterDegree ZStarField r₃ : ZStarField)) = 0 := by
    let a : Fin (Nat.card (ConjClasses G)) → ZStarField := fun r ↦
      if r ∈ B₀ then (c r : ZStarField) else 0
    have hodd : ∀ g : G, Odd (orderOf g) →
        ∑ r, a r * TauCeti.irreducibleCharacter ZStarField r g = 0 := by
      intro g hg
      have hsplit : ∑ r, a r * TauCeti.irreducibleCharacter ZStarField r g =
          ∑ r ∈ B₀, TauCeti.irreducibleCharacter ZStarField r i *
            TauCeti.irreducibleCharacter ZStarField r g := by
        rw [← Finset.sum_subset (Finset.subset_univ B₀) (fun r _ hr ↦ by simp [a, hr])]
        refine Finset.sum_congr rfl fun r hr ↦ by simp [a, hr, hc_cast r]
      rw [hsplit]
      refine hsum_zero g fun h4 ↦ ?_
      obtain ⟨k, hk⟩ := hg
      omega
    have h0 := sum_coeff_character_sq_div_one_eq_zero ht a hodd
    have hsplit : ∑ r, a r * (TauCeti.irreducibleCharacter ZStarField r t ^ 2 /
          TauCeti.irreducibleCharacter ZStarField r 1) =
        ∑ r ∈ B₀, (c r : ZStarField) * (TauCeti.irreducibleCharacter ZStarField r t ^ 2 /
          TauCeti.irreducibleCharacter ZStarField r 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ B₀) (fun r _ hr ↦ by simp [a, hr])]
      refine Finset.sum_congr rfl fun r hr ↦ by simp [a, hr]
    rw [hsplit, hsum_four, hi₀, TauCeti.irreducibleCharacter_one,
      TauCeti.irreducibleCharacter_one, TauCeti.irreducibleCharacter_one] at h0
    simpa using h0
  have hb_pos : ∀ r, r ≠ i₀ → 0 < m₂ r := fun r hne ↦ by
    by_contra h0
    have hm2_zero : m₂ r = 0 := by omega
    have hteq : TauCeti.irreducibleCharacter ZStarField r t =
        TauCeti.irreducibleCharacter ZStarField r 1 := by
      rw [hm_t r, hm2_zero, TauCeti.irreducibleCharacter_one]; simp
    exact irreducibleCharacter_involution_ne_one_of_normalClosure_eq_top ht.2.2.1 hnc
      (fun htriv ↦ hne
        (TauCeti.irreducibleCharacter_injective ZStarField (htriv.trans hi₀.symm)))
      hteq
  have hmod_neg : ∀ r, c r = -1 →
      TauCeti.characterDegree ZStarField r % 4 = (3 + 2 * m₂ r) % 4 := fun r hcr ↦ by
    have hdeg := hm_deg r
    have hdiff : (m₀ r : ℤ) - (m₁ r : ℤ) = -1 := hcr
    omega
  set d₁ := TauCeti.characterDegree ZStarField r₁
  set d₂ := TauCeti.characterDegree ZStarField r₂
  set d₃ := TauCeti.characterDegree ZStarField r₃
  set b₁ := m₂ r₁
  set b₂ := m₂ r₂
  set b₃ := m₂ r₃
  have hd₁_pos : 0 < d₁ := TauCeti.characterDegree_pos ZStarField r₁
  have hd₂_pos : 0 < d₂ := TauCeti.characterDegree_pos ZStarField r₂
  have hd₃_pos : 0 < d₃ := TauCeti.characterDegree_pos ZStarField r₃
  have hb₁_pos : 0 < b₁ := hb_pos r₁ hr₁_ne0
  have hb₂_pos : 0 < b₂ := hb_pos r₂ hr₂_ne0
  have hb₃_pos : 0 < b₃ := hb_pos r₃ hr₃_ne0
  have hE1_int : (1 : ℤ) + c r₁ * (d₁ : ℤ) + c r₂ * (d₂ : ℤ) + c r₃ * (d₃ : ℤ) = 0 :=
    Int.cast_injective (show (((1 : ℤ) + c r₁ * (d₁ : ℤ) + c r₂ * (d₂ : ℤ) +
      c r₃ * (d₃ : ℤ) : ℤ) : ZStarField) = ((0 : ℤ) : ZStarField) by push_cast; exact hE1)
  have hEb_int : c r₁ * (b₁ : ℤ) + c r₂ * (b₂ : ℤ) + c r₃ * (b₃ : ℤ) = 0 := by
    rw [hm_t r₁, hm_t r₂, hm_t r₃] at hEt
    have h4b : (4 : ZStarField) * ((c r₁ : ZStarField) * (b₁ : ZStarField) +
        (c r₂ : ZStarField) * (b₂ : ZStarField) +
        (c r₃ : ZStarField) * (b₃ : ZStarField)) = 0 := by
      linear_combination hE1 - hEt
    have h0 := (mul_eq_zero.mp h4b).resolve_left (by norm_num)
    exact Int.cast_injective (show ((c r₁ * (b₁ : ℤ) + c r₂ * (b₂ : ℤ) +
      c r₃ * (b₃ : ℤ) : ℤ) : ZStarField) = ((0 : ℤ) : ZStarField) by push_cast; exact h0)
  have hEfrac : (c r₁ : ZStarField) * ((b₁ : ZStarField) ^ 2 / (d₁ : ZStarField)) +
      (c r₂ : ZStarField) * ((b₂ : ZStarField) ^ 2 / (d₂ : ZStarField)) +
      (c r₃ : ZStarField) * ((b₃ : ZStarField) ^ 2 / (d₃ : ZStarField)) = 0 := by
    rw [hm_t r₁, hm_t r₂, hm_t r₃] at hEsq
    have hd₁_ne : (d₁ : ZStarField) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
    have hd₂_ne : (d₂ : ZStarField) ≠ 0 := Nat.cast_ne_zero.mpr hd₂_pos.ne'
    have hd₃_ne : (d₃ : ZStarField) ≠ 0 := Nat.cast_ne_zero.mpr hd₃_pos.ne'
    have hexp : ∀ (d b : ZStarField), d ≠ 0 →
        (d - 4 * b) ^ 2 / d = d - 8 * b + 16 * (b ^ 2 / d) := fun d b hd ↦ by
      field_simp [hd]; ring
    rw [hexp _ _ hd₁_ne, hexp _ _ hd₂_ne, hexp _ _ hd₃_ne] at hEsq
    have hEb_F : (c r₁ : ZStarField) * (b₁ : ZStarField) +
        (c r₂ : ZStarField) * (b₂ : ZStarField) +
        (c r₃ : ZStarField) * (b₃ : ZStarField) = 0 := by
      have := congrArg (Int.cast (R := ZStarField)) hEb_int
      push_cast at this
      exact this
    have h16 : (16 : ZStarField) *
        ((c r₁ : ZStarField) * ((b₁ : ZStarField) ^ 2 / (d₁ : ZStarField)) +
          (c r₂ : ZStarField) * ((b₂ : ZStarField) ^ 2 / (d₂ : ZStarField)) +
          (c r₃ : ZStarField) * ((b₃ : ZStarField) ^ 2 / (d₃ : ZStarField))) = 0 := by
      linear_combination hEsq - hE1 + 8 * hEb_F
    exact (mul_eq_zero.mp h16).resolve_left (by norm_num)
  have hEpoly : c r₁ * (b₁ : ℤ) ^ 2 * (d₂ : ℤ) * (d₃ : ℤ) +
      c r₂ * (b₂ : ℤ) ^ 2 * (d₁ : ℤ) * (d₃ : ℤ) +
      c r₃ * (b₃ : ℤ) ^ 2 * (d₁ : ℤ) * (d₂ : ℤ) = 0 := by
    have hd₁_ne : (d₁ : ZStarField) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
    have hd₂_ne : (d₂ : ZStarField) ≠ 0 := Nat.cast_ne_zero.mpr hd₂_pos.ne'
    have hd₃_ne : (d₃ : ZStarField) ≠ 0 := Nat.cast_ne_zero.mpr hd₃_pos.ne'
    have hmul : (d₁ : ZStarField) * (d₂ : ZStarField) * (d₃ : ZStarField) *
        ((c r₁ : ZStarField) * ((b₁ : ZStarField) ^ 2 / (d₁ : ZStarField)) +
          (c r₂ : ZStarField) * ((b₂ : ZStarField) ^ 2 / (d₂ : ZStarField)) +
          (c r₃ : ZStarField) * ((b₃ : ZStarField) ^ 2 / (d₃ : ZStarField))) = 0 := by
      rw [hEfrac, mul_zero]
    have hcast : ((c r₁ * (b₁ : ℤ) ^ 2 * (d₂ : ℤ) * (d₃ : ℤ) +
        c r₂ * (b₂ : ℤ) ^ 2 * (d₁ : ℤ) * (d₃ : ℤ) +
        c r₃ * (b₃ : ℤ) ^ 2 * (d₁ : ℤ) * (d₂ : ℤ) : ℤ) : ZStarField) =
        ((0 : ℤ) : ZStarField) := by
      push_cast
      have : (d₁ : ZStarField) * (d₂ : ZStarField) * (d₃ : ZStarField) *
          ((c r₁ : ZStarField) * ((b₁ : ZStarField) ^ 2 / (d₁ : ZStarField)) +
            (c r₂ : ZStarField) * ((b₂ : ZStarField) ^ 2 / (d₂ : ZStarField)) +
            (c r₃ : ZStarField) * ((b₃ : ZStarField) ^ 2 / (d₃ : ZStarField))) =
          (c r₁ : ZStarField) * (b₁ : ZStarField) ^ 2 *
            (d₂ : ZStarField) * (d₃ : ZStarField) +
          (c r₂ : ZStarField) * (b₂ : ZStarField) ^ 2 *
            (d₁ : ZStarField) * (d₃ : ZStarField) +
          (c r₃ : ZStarField) * (b₃ : ZStarField) ^ 2 *
            (d₁ : ZStarField) * (d₂ : ZStarField) := by
        field_simp [hd₁_ne, hd₂_ne, hd₃_ne]
      exact this ▸ hmul
    exact Int.cast_injective hcast
  have htwo_pos : ∀ (x y z u v w : ℕ), 0 < y → 0 < z → 0 < v → 0 < w →
      (x : ℤ) = (y : ℤ) + (z : ℤ) + 1 → (u : ℤ) = (v : ℤ) + (w : ℤ) →
      -(u : ℤ) ^ 2 * (y : ℤ) * (z : ℤ) + (v : ℤ) ^ 2 * (x : ℤ) * (z : ℤ) +
        (w : ℤ) ^ 2 * (x : ℤ) * (y : ℤ) = 0 → False :=
    fun x y z u v w hy hz hv hw hx hu hp ↦ by
      have hid : ((v : ℤ) * (z : ℤ) - (w : ℤ) * (y : ℤ)) ^ 2 +
          (v : ℤ) ^ 2 * (z : ℤ) + (w : ℤ) ^ 2 * (y : ℤ) = 0 := by
        rw [hx, hu] at hp; linear_combination hp
      have hsq : 0 ≤ ((v : ℤ) * (z : ℤ) - (w : ℤ) * (y : ℤ)) ^ 2 := sq_nonneg _
      have hp1 : (0 : ℤ) < (v : ℤ) ^ 2 * (z : ℤ) := by positivity
      have hp2 : (0 : ℤ) < (w : ℤ) ^ 2 * (y : ℤ) := by positivity
      linarith
  have hone_pos : ∀ (x y z u v w : ℕ), 0 < v → 0 < w →
      y % 4 = (3 + 2 * v) % 4 → z % 4 = (3 + 2 * w) % 4 →
      (x : ℤ) = (y : ℤ) + (z : ℤ) - 1 → (u : ℤ) = (v : ℤ) + (w : ℤ) →
      (u : ℤ) ^ 2 * (y : ℤ) * (z : ℤ) - (v : ℤ) ^ 2 * (x : ℤ) * (z : ℤ) -
        (w : ℤ) ^ 2 * (x : ℤ) * (y : ℤ) = 0 → False :=
    fun x y z u v w hv hw hmy hmz hx hu hp ↦ by
      have hid : ((v : ℤ) * (z : ℤ) - (w : ℤ) * (y : ℤ)) ^ 2 =
          (v : ℤ) ^ 2 * (z : ℤ) + (w : ℤ) ^ 2 * (y : ℤ) := by
        rw [hx, hu] at hp; linear_combination -hp
      exact no_q8_diophantine_main hv hw hmy hmz hid
  rcases hcr₁ with h1 | hm1 <;> rcases hcr₂ with h2 | hm2 <;> rcases hcr₃ with h3 | hm3
  · rw [h1, h2, h3] at hE1_int; omega
  · rw [h1, h2, hm3] at hE1_int hEb_int hEpoly
    exact htwo_pos d₃ d₁ d₂ b₃ b₁ b₂ hd₁_pos hd₂_pos hb₁_pos hb₂_pos (by omega) (by omega)
      (by linear_combination hEpoly)
  · rw [h1, hm2, h3] at hE1_int hEb_int hEpoly
    exact htwo_pos d₂ d₁ d₃ b₂ b₁ b₃ hd₁_pos hd₃_pos hb₁_pos hb₃_pos (by omega) (by omega)
      (by linear_combination hEpoly)
  · rw [h1, hm2, hm3] at hE1_int hEb_int hEpoly
    exact hone_pos d₁ d₂ d₃ b₁ b₂ b₃ hb₂_pos hb₃_pos (hmod_neg r₂ hm2) (hmod_neg r₃ hm3)
      (by omega) (by omega) (by linear_combination hEpoly)
  · rw [hm1, h2, h3] at hE1_int hEb_int hEpoly
    exact htwo_pos d₁ d₂ d₃ b₁ b₂ b₃ hd₂_pos hd₃_pos hb₂_pos hb₃_pos (by omega) (by omega)
      (by linear_combination hEpoly)
  · rw [hm1, h2, hm3] at hE1_int hEb_int hEpoly
    exact hone_pos d₂ d₁ d₃ b₂ b₁ b₃ hb₁_pos hb₃_pos (hmod_neg r₁ hm1) (hmod_neg r₃ hm3)
      (by omega) (by omega) (by linear_combination hEpoly)
  · rw [hm1, hm2, h3] at hE1_int hEb_int hEpoly
    exact hone_pos d₃ d₁ d₂ b₃ b₁ b₂ hb₁_pos hb₂_pos (hmod_neg r₁ hm1) (hmod_neg r₂ hm2)
      (by omega) (by omega) (by linear_combination hEpoly)
  · rw [hm1, hm2, hm3] at hEb_int; omega

/-- **Brauer-Suzuki theorem for $P \cong Q_8$**: a finite group $G$ with $\langle t^G \rangle = G$,
an isolated involution $t \in P$, and Sylow $2$-subgroup $P \cong Q_8$ cannot exist. -/
theorem brauer_suzuki_small {G : Type} [Group G] [Finite G] {P : Sylow 2 G} {t : G}
    (ht : IsIsolatedInvolution P t)
    (hnc : Subgroup.normalClosure ({t} : Set G) = ⊤)
    (e : QuaternionGroup 2 ≃* P) : False := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ZStarField) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hea2 : (e (QuaternionGroup.a 2) : G) = t := by
    have ht_ord : orderOf (⟨t, ht.1⟩ : P) = 2 := by
      rw [← Subgroup.orderOf_coe (⟨t, ht.1⟩ : (P : Subgroup G))]
      exact orderOf_eq_prime (p := 2) (by simpa [sq] using ht.2.2.1) ht.2.1
    have hsym_eq : e.symm ⟨t, ht.1⟩ = QuaternionGroup.a 2 :=
      (QuaternionGroup.orderOf_eq_two_iff (n := 2) (by norm_num)).mp
        (by rw [MulEquiv.orderOf_eq, ht_ord])
    have := congrArg (fun p : P ↦ (p : G)) (e.apply_symm_apply ⟨t, ht.1⟩)
    rwa [hsym_eq] at this
  let B₀ : Finset (Fin (Nat.card (ConjClasses G))) :=
    Finset.univ.filter (fun r ↦ inPrincipalTwoBlock (G := G) r)
  have hB₀ : ∀ r, r ∈ B₀ ↔ inPrincipalTwoBlock (G := G) r := fun r ↦ by simp [B₀]
  obtain ⟨hij, hik⟩ := q8_all_order_four_conj ht hnc e hea2
  have hrestr := q8_character_restrictions e hea2 hij hik
  obtain ⟨hsum_sq, hsum_zero⟩ := q8_centralizer_orthogonality e B₀ hB₀
  exact q8_diophantine_contradiction ht hnc (e (QuaternionGroup.a 1) : G) B₀ hB₀
    hrestr hsum_sq hsum_zero

end PraegerSocle
