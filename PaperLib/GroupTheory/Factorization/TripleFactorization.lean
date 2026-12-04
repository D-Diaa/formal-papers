module

public import PaperLib.GroupTheory.Factorization.Ito
public import Mathlib.GroupTheory.Nilpotent

import Mathlib.GroupTheory.SemidirectProduct

/-!
# Nilpotency of Finite Triple-Factorized Groups by Abelian Subgroups

This module proves the triple-factorization nilpotency theorem of Kegel and Amberg, Franciosi, and
de Giovanni (*Products of Groups*, 1992): every finite group `G` admitting a triple factorization
`G = A B = A N = B N` by three abelian subgroups `A, B, N ≤ G` with `N ◁ G` is nilpotent
(`Group.IsNilpotent G`), together with its local subgroup form, Wielandt factorizer
specializations (in particular nilpotency of the commutator factorizer
`factorizer A B (_root_.commutator G)` via Itô's theorem), a non-abelian finite example on
`DihedralGroup 4`, and an explicit infinite centerless counterexample showing that the finiteness
hypothesis is necessary.

## Main declarations

- **Global and local triple-factorization nilpotency**:
  `Subgroup.IsFactorization.isNilpotent_of_normal_of_isMulCommutative`,
  `Subgroup.IsLocalFactorization.isNilpotent_of_normal_subgroupOf_of_isMulCommutative`,
  `Subgroup.IsLocalFactorization.isNilpotent_of_normal_of_isMulCommutative`.
- **Wielandt factorizer specializations**:
  `Subgroup.IsFactorization.isNilpotent_factorizer_of_isMulCommutative`,
  `Subgroup.IsFactorization.isNilpotent_factorizer_commutator`.
- **Examples and sharpness of finiteness**:
  `Subgroup.dihedralGroup_four_tripleFactorization_abelian_not_isMulCommutative`,
  `Subgroup.exists_infinite_tripleFactorization_abelian_not_isNilpotent`.
-/

public section

open scoped Pointwise commutatorElement

namespace Subgroup

/-! ### 1. Primary and Coprime Torsion Subgroups of an Abelian Normal Subgroup -/

section TorsionSubgroups

variable {G : Type*} [Group G]

/-- The `p`-primary torsion subgroup `{x ∈ N | ∃ k, x ^ (p ^ k) = 1}` of an abelian normal subgroup
`N ◁ G`, viewed directly as a subgroup of `G`. -/
private def primaryTorsionOfNormal (N : Subgroup G) [IsMulCommutative N] (p : ℕ) : Subgroup G where
  carrier := {x : G | x ∈ N ∧ ∃ k : ℕ, x ^ (p ^ k) = 1}
  one_mem' := ⟨N.one_mem, 0, one_pow 1⟩
  mul_mem' := by
    rintro x y ⟨hxN, j, hxj⟩ ⟨hyN, k, hyk⟩
    refine ⟨N.mul_mem hxN hyN, j + k, ?_⟩
    have hcomm : Commute x y := setLike_mul_comm hxN hyN
    rw [hcomm.mul_pow, pow_add, pow_mul, hxj, one_pow, one_mul, mul_comm (p ^ j), pow_mul, hyk,
      one_pow]
  inv_mem' := by
    rintro x ⟨hxN, k, hxk⟩
    exact ⟨N.inv_mem hxN, k, by rw [inv_pow, hxk, inv_one]⟩

private instance normal_primaryTorsionOfNormal (N : Subgroup G) [hN : N.Normal]
    [IsMulCommutative N] (p : ℕ) : (primaryTorsionOfNormal N p).Normal where
  conj_mem := by
    rintro x ⟨hxN, k, hxk⟩ g
    refine ⟨hN.conj_mem x hxN g, k, ?_⟩
    rw [conj_pow, hxk, mul_one, mul_inv_cancel]

/-- The `p'`-torsion subgroup `{x ∈ N | ∃ d, d.Coprime p ∧ x ^ d = 1}` of an abelian normal
subgroup `N ◁ G`, viewed directly as a subgroup of `G`. -/
private def coprimeTorsionOfNormal (N : Subgroup G) [IsMulCommutative N] (p : ℕ) : Subgroup G where
  carrier := {x : G | x ∈ N ∧ ∃ d : ℕ, d.Coprime p ∧ x ^ d = 1}
  one_mem' := ⟨N.one_mem, 1, Nat.coprime_one_left p, pow_one 1⟩
  mul_mem' := by
    rintro x y ⟨hxN, d₁, hc₁, hx₁⟩ ⟨hyN, d₂, hc₂, hy₂⟩
    refine ⟨N.mul_mem hxN hyN, d₁ * d₂, hc₁.mul_left hc₂, ?_⟩
    have hcomm : Commute x y := setLike_mul_comm hxN hyN
    rw [hcomm.mul_pow, pow_mul, hx₁, one_pow, one_mul, mul_comm d₁ d₂, pow_mul, hy₂, one_pow]
  inv_mem' := by
    rintro x ⟨hxN, d, hc, hxd⟩
    exact ⟨N.inv_mem hxN, d, hc, by rw [inv_pow, hxd, inv_one]⟩

private instance normal_coprimeTorsionOfNormal (N : Subgroup G) [hN : N.Normal]
    [IsMulCommutative N] (p : ℕ) : (coprimeTorsionOfNormal N p).Normal where
  conj_mem := by
    rintro x ⟨hxN, d, hc, hxd⟩ g
    refine ⟨hN.conj_mem x hxN g, d, hc, ?_⟩
    rw [conj_pow, hxd, mul_one, mul_inv_cancel]

private lemma primaryTorsionOfNormal_inf_coprimeTorsionOfNormal_eq_bot
    (N : Subgroup G) [IsMulCommutative N] (p : ℕ) :
    primaryTorsionOfNormal N p ⊓ coprimeTorsionOfNormal N p = ⊥ := by
  refine eq_bot_iff.mpr fun x ⟨⟨_, k, hxk⟩, ⟨_, d, hcd, hxd⟩⟩ ↦ mem_bot.mpr ?_
  have hcop : (p ^ k).Coprime d := hcd.symm.pow_left k
  exact orderOf_eq_one_iff.mp <|
    Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hxk)
      (orderOf_dvd_of_pow_eq_one hxd)

private lemma primaryTorsionOfNormal_ne_bot_of_dvd_card [Finite G] (N : Subgroup G)
    [IsMulCommutative N] {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card N) :
    primaryTorsionOfNormal N p ≠ ⊥ := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hfin : Fintype N := Fintype.ofFinite N
  have hdvd' : p ∣ Fintype.card N := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hdvd'
  intro hbot
  have hxmem : (x : G) ∈ primaryTorsionOfNormal N p := by
    refine ⟨x.2, 1, ?_⟩
    have h1 : x ^ p = 1 := hx ▸ pow_orderOf_eq_one x
    simpa only [pow_one, Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val h1
  have hx1 : (x : G) = 1 := mem_bot.mp (hbot ▸ hxmem)
  have hx1' : x = 1 := Subtype.ext hx1
  rw [hx1', orderOf_one] at hx
  exact hp.ne_one hx.symm

private lemma isPGroup_of_coprimeTorsionOfNormal_eq_bot [Finite G] (N : Subgroup G)
    [IsMulCommutative N] {p : ℕ} (hp : p.Prime) (hQ : coprimeTorsionOfNormal N p = ⊥) :
    IsPGroup p N := by
  intro x
  have hord_pos : 0 < orderOf (x : G) := orderOf_pos (x : G)
  obtain ⟨k, d, hndvd, hmul⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hord_pos.ne' p hp.ne_one
  have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hmemQ : (x : G) ^ (p ^ k) ∈ coprimeTorsionOfNormal N p := by
    refine ⟨N.pow_mem x.2 (p ^ k), d, hcop, ?_⟩
    rw [← pow_mul, ← hmul, pow_orderOf_eq_one]
  have hpow1 : (x : G) ^ (p ^ k) = 1 := mem_bot.mp (hQ ▸ hmemQ)
  exact ⟨k, Subtype.ext (by simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using hpow1)⟩

private lemma isNilpotent_of_quotient_inf_eq_bot {P Q : Subgroup G} [P.Normal] [Q.Normal]
    (hPQ : P ⊓ Q = ⊥) [Group.IsNilpotent (G ⧸ P)] [Group.IsNilpotent (G ⧸ Q)] :
    Group.IsNilpotent G := by
  let φ : G →* (G ⧸ P) × (G ⧸ Q) := (QuotientGroup.mk' P).prod (QuotientGroup.mk' Q)
  have hker : φ.ker = ⊥ := by
    rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk', hPQ]
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker
  exact (Group.isNilpotent_congr (MonoidHom.ofInjective hinj)).mpr inferInstance

end TorsionSubgroups

/-! ### 2. Global and Local Triple-Factorization Nilpotency -/

section TripleNilpotent

private lemma isNilpotent_tripleFactorization_aux.{u} (n : ℕ) :
    ∀ {G : Type u} [Group G] [Finite G], Nat.card G = n →
      ∀ {A B N : Subgroup G} [N.Normal],
        A.IsFactorization B → A.IsFactorization N → B.IsFactorization N →
        ∀ [IsMulCommutative A] [IsMulCommutative B] [IsMulCommutative N],
        Group.IsNilpotent G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard A B N _ hAB hAN hBN _ _ _
    by_cases hn1 : n ≤ 1
    · have hsub : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (hcard ▸ hn1)
      exact Group.isNilpotent_of_subsingleton
    · push Not at hn1
      have hcard_gt : 1 < Nat.card G := hcard ▸ hn1
      by_cases hZ : center G = ⊥
      · have hAB_bot : A ⊓ B = ⊥ := le_bot_iff.mp (hZ ▸ hAB.inf_le_center)
        have hAN_bot : A ⊓ N = ⊥ := le_bot_iff.mp (hZ ▸ hAN.inf_le_center)
        have hBN_bot : B ⊓ N = ⊥ := le_bot_iff.mp (hZ ▸ hBN.inf_le_center)
        have hcAB : Nat.card G = Nat.card A * Nat.card B := by
          simpa [hAB_bot] using hAB.card_mul_card_inf
        have hcAN : Nat.card G = Nat.card A * Nat.card N := by
          simpa [hAN_bot] using hAN.card_mul_card_inf
        have hcBN : Nat.card G = Nat.card B * Nat.card N := by
          simpa [hBN_bot] using hBN.card_mul_card_inf
        have hA_pos : 0 < Nat.card A := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, zero_mul] at hcAB
          omega
        have hN_pos : 0 < Nat.card N := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at hcAN
          omega
        have hBN_eq : Nat.card B = Nat.card N :=
          Nat.mul_left_cancel hA_pos (hcAB.symm.trans hcAN)
        have hG_sq : Nat.card G = Nat.card N * Nat.card N := by
          rw [hcBN, hBN_eq]
        have hN_gt : 1 < Nat.card N := by
          by_contra! hle
          have hN_eq1 : Nat.card N = 1 := by omega
          rw [hN_eq1, mul_one] at hG_sq
          omega
        let p : ℕ := (Nat.card N).minFac
        have hp : p.Prime := Nat.minFac_prime hN_gt.ne'
        have hp_dvd : p ∣ Nat.card N := Nat.minFac_dvd (Nat.card N)
        have hp_fact : Fact p.Prime := ⟨hp⟩
        let P : Subgroup G := primaryTorsionOfNormal N p
        let Q : Subgroup G := coprimeTorsionOfNormal N p
        have hP_ne : P ≠ ⊥ := primaryTorsionOfNormal_ne_bot_of_dvd_card N hp hp_dvd
        have hPQ_bot : P ⊓ Q = ⊥ := primaryTorsionOfNormal_inf_coprimeTorsionOfNormal_eq_bot N p
        by_cases hQ : Q = ⊥
        · have hNp : IsPGroup p N := isPGroup_of_coprimeTorsionOfNormal_eq_bot N hp hQ
          obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hNp
          have hGp_card : Nat.card G = p ^ (r + r) := by
            rw [hG_sq, hr, pow_add]
          exact (IsPGroup.of_card hGp_card).isNilpotent
        · have hP_lt : Nat.card (G ⧸ P) < n := by
            rw [← hcard, P.card_eq_card_quotient_mul_card_subgroup]
            exact lt_mul_of_one_lt_right Nat.card_pos ((P.one_lt_card_iff_ne_bot).mpr hP_ne)
          have hQ_lt : Nat.card (G ⧸ Q) < n := by
            rw [← hcard, Q.card_eq_card_quotient_mul_card_subgroup]
            exact lt_mul_of_one_lt_right Nat.card_pos ((Q.one_lt_card_iff_ne_bot).mpr hQ)
          let πP := QuotientGroup.mk' P
          let πQ := QuotientGroup.mk' Q
          have hNP : (N.map πP).Normal := Subgroup.Normal.map inferInstance πP
            (QuotientGroup.mk'_surjective P)
          have hNQ : (N.map πQ).Normal := Subgroup.Normal.map inferInstance πQ
            (QuotientGroup.mk'_surjective Q)
          have hnilP : Group.IsNilpotent (G ⧸ P) :=
            ih (Nat.card (G ⧸ P)) hP_lt rfl (hAB.quotient P) (hAN.quotient P) (hBN.quotient P)
          have hnilQ : Group.IsNilpotent (G ⧸ Q) :=
            ih (Nat.card (G ⧸ Q)) hQ_lt rfl (hAB.quotient Q) (hAN.quotient Q) (hBN.quotient Q)
          exact isNilpotent_of_quotient_inf_eq_bot hPQ_bot
      · have hZ_lt : Nat.card (G ⧸ center G) < n := by
          rw [← hcard, (center G).card_eq_card_quotient_mul_card_subgroup]
          exact lt_mul_of_one_lt_right Nat.card_pos (((center G).one_lt_card_iff_ne_bot).mpr hZ)
        let πZ := QuotientGroup.mk' (center G)
        have hNZ : (N.map πZ).Normal := Subgroup.Normal.map inferInstance πZ
          (QuotientGroup.mk'_surjective (center G))
        have hnilZ : Group.IsNilpotent (G ⧸ center G) :=
          ih (Nat.card (G ⧸ center G)) hZ_lt rfl
            (hAB.quotient (center G)) (hAN.quotient (center G)) (hBN.quotient (center G))
        exact Group.of_quotient_center_nilpotent hnilZ

/-- **Amberg–Franciosi–de Giovanni triple-factorization theorem** (*Products of Groups*, 1992): if
a finite group `G` admits a triple factorization `G = A B = A N = B N` by three abelian subgroups
`A, B, N ≤ G` with `N` normal in `G`, then `G` is nilpotent. -/
theorem IsFactorization.isNilpotent_of_normal_of_isMulCommutative
    {G : Type*} [Group G] [Finite G] {A B N : Subgroup G} [N.Normal]
    (hAB : A.IsFactorization B) (hAN : A.IsFactorization N) (hBN : B.IsFactorization N)
    [IsMulCommutative A] [IsMulCommutative B] [IsMulCommutative N] :
    Group.IsNilpotent G :=
  isNilpotent_tripleFactorization_aux (Nat.card G) rfl hAB hAN hBN

/-- **Local triple-factorization nilpotency (normal in `H`)**: if a finite subgroup `H ≤ G` admits
local factorizations `H = A B = A N = B N` by three abelian subgroups `A, B, N ≤ G` with
`N.subgroupOf H` normal in `H`, then `H` is nilpotent. -/
theorem IsLocalFactorization.isNilpotent_of_normal_subgroupOf_of_isMulCommutative
    {G : Type*} [Group G] {A B N H : Subgroup G} [Finite H] [(N.subgroupOf H).Normal]
    (hAB : A.IsLocalFactorization B H) (hAN : A.IsLocalFactorization N H)
    (hBN : B.IsLocalFactorization N H)
    [IsMulCommutative A] [IsMulCommutative B] [IsMulCommutative N] :
    Group.IsNilpotent H :=
  hAB.isFactorization_subgroupOf.isNilpotent_of_normal_of_isMulCommutative
    hAN.isFactorization_subgroupOf hBN.isFactorization_subgroupOf

/-- **Local triple-factorization nilpotency (ambient normal factor)**: if a finite subgroup `H ≤ G`
admits local factorizations `H = A B = A N = B N` by three abelian subgroups `A, B, N ≤ G` with
`N ◁ G`, then `H` is nilpotent. -/
theorem IsLocalFactorization.isNilpotent_of_normal_of_isMulCommutative
    {G : Type*} [Group G] {A B N H : Subgroup G} [Finite H] [N.Normal]
    (hAB : A.IsLocalFactorization B H) (hAN : A.IsLocalFactorization N H)
    (hBN : B.IsLocalFactorization N H)
    [IsMulCommutative A] [IsMulCommutative B] [IsMulCommutative N] :
    Group.IsNilpotent H :=
  hAB.isNilpotent_of_normal_subgroupOf_of_isMulCommutative hAN hBN

end TripleNilpotent

/-! ### 3. Wielandt Factorizer Specializations -/

section FactorizerNilpotent

private lemma isMulCommutative_of_le {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K)
    [IsMulCommutative K] : IsMulCommutative H :=
  ⟨⟨fun x y ↦ Subtype.ext <| setLike_mul_comm (h x.2) (h y.2)⟩⟩

/-- In any finite group `G = A B` factorized by two abelian subgroups `A` and `B`, Wielandt's
factorizer `factorizer A B N` of any abelian normal subgroup `N ◁ G` is nilpotent. -/
theorem IsFactorization.isNilpotent_factorizer_of_isMulCommutative
    {G : Type*} [Group G] [Finite G] {A B N : Subgroup G} [N.Normal]
    (hAB : A.IsFactorization B)
    [IsMulCommutative A] [IsMulCommutative B] [IsMulCommutative N] :
    Group.IsNilpotent (factorizer A B N) := by
  have hAstar : IsMulCommutative (leftFactorizerFactor A B N) :=
    isMulCommutative_of_le (leftFactorizerFactor_le_left A B N)
  have hBstar : IsMulCommutative (rightFactorizerFactor A B N) :=
    isMulCommutative_of_le (rightFactorizerFactor_le_right A B N)
  exact hAB.isLocalFactorization_factorizer.isNilpotent_of_normal_of_isMulCommutative
    (isLocalFactorization_leftFactorizerFactor_normal A B N)
    (isLocalFactorization_rightFactorizerFactor_normal A B N)

/-- **Nilpotency of the commutator factorizer**: in any finite group `G = A B` factorized by two
abelian subgroups `A` and `B`, Wielandt's factorizer `factorizer A B (_root_.commutator G)` of the
derived subgroup is nilpotent (combining Itô's theorem that `_root_.commutator G` is abelian with
Wielandt's triple factorization). -/
theorem IsFactorization.isNilpotent_factorizer_commutator
    {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hAB : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B] :
    Group.IsNilpotent (factorizer A B (_root_.commutator G)) := by
  have hcomm : IsMulCommutative (_root_.commutator G) := hAB.isMulCommutative_commutator
  exact hAB.isNilpotent_factorizer_of_isMulCommutative

end FactorizerNilpotent

/-! ### 4. Non-Abelian Finite Example and Infinite Counterexample -/

section Examples

private def d4KleinZero : Subgroup (DihedralGroup 4) where
  carrier := {g | g = 1 ∨ g = DihedralGroup.r 2 ∨ g = DihedralGroup.sr 0 ∨ g = DihedralGroup.sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  inv_mem' := by rintro _ (rfl | rfl | rfl | rfl) <;> decide

private def d4KleinOne : Subgroup (DihedralGroup 4) where
  carrier := {g | g = 1 ∨ g = DihedralGroup.r 2 ∨ g = DihedralGroup.sr 1 ∨ g = DihedralGroup.sr 3}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  inv_mem' := by rintro _ (rfl | rfl | rfl | rfl) <;> decide

private lemma closure_sr0_r2_eq_d4KleinZero :
    closure ({DihedralGroup.sr 0, DihedralGroup.r 2} : Set (DihedralGroup 4)) = d4KleinZero := by
  refine le_antisymm ?_ ?_
  · rw [closure_le]
    rintro g (rfl | rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
  · rintro g (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact subset_closure (Or.inr rfl)
    · exact subset_closure (Or.inl rfl)
    · have heq : (DihedralGroup.sr 0 : DihedralGroup 4) * DihedralGroup.r 2 =
          DihedralGroup.sr 2 := by decide
      exact heq ▸ mul_mem (subset_closure (Or.inl rfl)) (subset_closure (Or.inr rfl))

private lemma closure_sr1_r2_eq_d4KleinOne :
    closure ({DihedralGroup.sr 1, DihedralGroup.r 2} : Set (DihedralGroup 4)) = d4KleinOne := by
  refine le_antisymm ?_ ?_
  · rw [closure_le]
    rintro g (rfl | rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
  · rintro g (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact subset_closure (Or.inr rfl)
    · exact subset_closure (Or.inl rfl)
    · have heq : (DihedralGroup.sr 1 : DihedralGroup 4) * DihedralGroup.r 2 =
          DihedralGroup.sr 3 := by decide
      exact heq ▸ mul_mem (subset_closure (Or.inl rfl)) (subset_closure (Or.inr rfl))

/-- Non-abelian finite nilpotent example on `DihedralGroup 4` ($D_4$ of order $8$): the cyclic
rotation subgroup $N = \langle r_1 \rangle \trianglelefteq D_4$ and the two Klein-four reflection
subgroups $A = \langle sr_0, r_2 \rangle$ and $B = \langle sr_1, r_2 \rangle$ are all abelian and
form a triple factorization $D_4 = A B = A N = B N$, with `Group.IsNilpotent (DihedralGroup 4)`
and `¬ IsMulCommutative (DihedralGroup 4)`. -/
theorem dihedralGroup_four_tripleFactorization_abelian_not_isMulCommutative :
    Nontrivial (DihedralGroup 4) ∧
      (zpowers (DihedralGroup.r 1 : DihedralGroup 4)).Normal ∧
      (closure ({DihedralGroup.sr 0, DihedralGroup.r 2} : Set (DihedralGroup 4))).IsFactorization
        (closure ({DihedralGroup.sr 1, DihedralGroup.r 2} : Set (DihedralGroup 4))) ∧
      (closure ({DihedralGroup.sr 0, DihedralGroup.r 2} : Set (DihedralGroup 4))).IsFactorization
        (zpowers (DihedralGroup.r 1 : DihedralGroup 4)) ∧
      (closure ({DihedralGroup.sr 1, DihedralGroup.r 2} : Set (DihedralGroup 4))).IsFactorization
        (zpowers (DihedralGroup.r 1 : DihedralGroup 4)) ∧
      IsMulCommutative
        (closure ({DihedralGroup.sr 0, DihedralGroup.r 2} : Set (DihedralGroup 4))) ∧
      IsMulCommutative
        (closure ({DihedralGroup.sr 1, DihedralGroup.r 2} : Set (DihedralGroup 4))) ∧
      IsMulCommutative (zpowers (DihedralGroup.r 1 : DihedralGroup 4)) ∧
      Group.IsNilpotent (DihedralGroup 4) ∧
      ¬ IsMulCommutative (DihedralGroup 4) := by
  let A : Subgroup (DihedralGroup 4) := closure {DihedralGroup.sr 0, DihedralGroup.r 2}
  let B : Subgroup (DihedralGroup 4) := closure {DihedralGroup.sr 1, DihedralGroup.r 2}
  let N : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 1)
  have hmemN : ∀ i : ZMod 4, DihedralGroup.r i ∈ N := fun i ↦ by
    have hi : DihedralGroup.r i = (DihedralGroup.r 1 : DihedralGroup 4) ^ i.val := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    exact hi ▸ npow_mem_zpowers (DihedralGroup.r 1) i.val
  have hN_norm : N.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    rcases Subgroup.mem_zpowers_iff.mp hn with ⟨k, rfl⟩
    rw [DihedralGroup.r_one_zpow]
    rcases g with j | j
    · simpa using hmemN (k : ZMod 4)
    · simpa using hmemN (-(k : ZMod 4))
  have hcommA : IsMulCommutative A := by
    refine isMulCommutative_closure ?_
    rintro x (rfl | rfl) y (rfl | rfl) _ <;> rw [commute_iff_eq] <;> decide
  have hcommB : IsMulCommutative B := by
    refine isMulCommutative_closure ?_
    rintro x (rfl | rfl) y (rfl | rfl) _ <;> rw [commute_iff_eq] <;> decide
  have hAB : A.IsFactorization B := by
    have hAB' : d4KleinZero.IsFactorization d4KleinOne := by
      refine isFactorization_iff_exists_mul_eq.mpr fun g ↦ ?_
      have hex : ∀ x : DihedralGroup 4, ∃ a : DihedralGroup 4,
          (a = 1 ∨ a = DihedralGroup.r 2 ∨ a = DihedralGroup.sr 0 ∨ a = DihedralGroup.sr 2) ∧
          ∃ b : DihedralGroup 4,
            (b = 1 ∨ b = DihedralGroup.r 2 ∨ b = DihedralGroup.sr 1 ∨ b = DihedralGroup.sr 3) ∧
            a * b = x := by decide
      exact hex g
    simpa only [A, B, closure_sr0_r2_eq_d4KleinZero, closure_sr1_r2_eq_d4KleinOne] using hAB'
  have hAN : A.IsFactorization N := by
    refine (isFactorization_iff_exists_mul_eq.mpr fun g ↦ ?_).symm
    rcases g with i | i
    · exact ⟨DihedralGroup.r i, hmemN i, 1, A.one_mem, mul_one _⟩
    · exact ⟨DihedralGroup.r (-i), hmemN (-i), DihedralGroup.sr 0,
        subset_closure (Or.inl rfl), by simp⟩
  have hBN : B.IsFactorization N := by
    refine (isFactorization_iff_exists_mul_eq.mpr fun g ↦ ?_).symm
    rcases g with i | i
    · exact ⟨DihedralGroup.r i, hmemN i, 1, B.one_mem, mul_one _⟩
    · refine ⟨DihedralGroup.r (1 - i), hmemN (1 - i), DihedralGroup.sr 1,
        subset_closure (Or.inl rfl), ?_⟩
      simp [sub_eq_add_neg]
  have hnil : Group.IsNilpotent (DihedralGroup 4) :=
    hAB.isNilpotent_of_normal_of_isMulCommutative hAN hBN
  have hnotcomm : ¬ IsMulCommutative (DihedralGroup 4) :=
    DihedralGroup.not_commutative (by decide) (by decide)
  exact ⟨inferInstance, hN_norm, hAB, hAN, hBN, hcommA, hcommB, inferInstance, hnil, hnotcomm⟩

/-- The additive subgroup $2\mathbb{Z}_{(2)} = \{2a / b \in \mathbb{Q} \mid b \text{ odd}\}$ of
$\mathbb{Q}$. -/
private def twoLocTwoAdd : AddSubgroup ℚ where
  carrier := {x : ℚ | ∃ (a : ℤ) (b : ℕ), Odd b ∧ x = (2 * a : ℚ) / b}
  zero_mem' := ⟨0, 1, odd_one, by norm_num⟩
  add_mem' := by
    rintro x y ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
    have hb₁0 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.pos.ne'
    have hb₂0 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.pos.ne'
    refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul hb₂, ?_⟩
    push_cast
    field_simp
  neg_mem' := by
    rintro x ⟨a, b, hb, rfl⟩
    refine ⟨-a, b, hb, ?_⟩
    push_cast
    ring

/-- The multiplicative subgroup $1 + 2\mathbb{Z}_{(2)} \le \mathbb{Q}^\times$ of rational units
congruent to $1 \pmod{2\mathbb{Z}_{(2)}}$. -/
private def oneAddTwoLocTwoUnits : Subgroup ℚˣ where
  carrier := {u : ℚˣ | ((u : ℚ) - 1) ∈ twoLocTwoAdd}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv
    rcases hu with ⟨a₁, b₁, hb₁, hu_eq⟩
    rcases hv with ⟨a₂, b₂, hb₂, hv_eq⟩
    have hb₁0 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.pos.ne'
    have hb₂0 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.pos.ne'
    change ((u * v : ℚˣ) : ℚ) - 1 ∈ twoLocTwoAdd
    have huv : ((u * v : ℚˣ) : ℚ) - 1 =
        ((u : ℚ) - 1) + ((v : ℚ) - 1) + ((u : ℚ) - 1) * ((v : ℚ) - 1) := by
      push_cast
      ring
    rw [huv]
    refine twoLocTwoAdd.add_mem (twoLocTwoAdd.add_mem ⟨a₁, b₁, hb₁, hu_eq⟩ ⟨a₂, b₂, hb₂, hv_eq⟩) ?_
    refine ⟨2 * a₁ * a₂, b₁ * b₂, hb₁.mul hb₂, ?_⟩
    rw [hu_eq, hv_eq]
    push_cast
    field_simp
  inv_mem' := by
    intro u hu
    rcases hu with ⟨a, b, hb, hu_eq⟩
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.pos.ne'
    let m : ℤ := (b : ℤ) + 2 * a
    have hm_odd : Odd m := by
      rcases hb with ⟨k, hk⟩
      exact ⟨(k : ℤ) + a, by omega⟩
    have hm_nat_odd : Odd m.natAbs := Int.natAbs_odd.mpr hm_odd
    have hm0 : (m : ℚ) ≠ 0 := by
      intro h0
      have hm_z : m = 0 := Int.cast_eq_zero.mp h0
      rcases hm_odd with ⟨t, ht⟩
      omega
    have hu_val : (u : ℚ) = (m : ℚ) / b := by
      have h1 : (u : ℚ) = 1 + (2 * a : ℚ) / b := eq_add_of_sub_eq' hu_eq
      rw [h1]
      field_simp
      simp only [m]
      push_cast
      ring
    change ((u⁻¹ : ℚˣ) : ℚ) - 1 ∈ twoLocTwoAdd
    have hinv_sub : ((u⁻¹ : ℚˣ) : ℚ) - 1 = (-2 * a : ℚ) / m := by
      rw [Units.val_inv_eq_inv_val, hu_val, inv_div, div_sub_one hm0]
      congr 1
      simp only [m]
      push_cast
      ring
    by_cases hm_pos : 0 ≤ m
    · refine ⟨-a, m.natAbs, hm_nat_odd, ?_⟩
      have habs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos
      have hcast : (m.natAbs : ℚ) = (m : ℚ) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℚ)) habs
      rw [hinv_sub, hcast]
      push_cast
      ring
    · refine ⟨a, m.natAbs, hm_nat_odd, ?_⟩
      have habs : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_lt (not_le.mp hm_pos))
      have hcast : (m.natAbs : ℚ) = -(m : ℚ) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast (R := ℚ)) habs
      rw [hinv_sub, hcast]
      field_simp

private lemma mul_mem_twoLocTwoAdd_of_mem_units (u : oneAddTwoLocTwoUnits) {x : ℚ}
    (hx : x ∈ twoLocTwoAdd) : ((u.1 : ℚˣ) : ℚ) * x ∈ twoLocTwoAdd := by
  have hu : ((u.1 : ℚˣ) : ℚ) - 1 ∈ twoLocTwoAdd := u.2
  rcases hu with ⟨a₁, b₁, hb₁, hu_eq⟩
  rcases hx with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.pos.ne'
  have hb₂0 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.pos.ne'
  have hprod : ((u.1 : ℚˣ) : ℚ) * ((2 * a₂ : ℚ) / b₂) =
      (2 * a₂ : ℚ) / b₂ + (((u.1 : ℚˣ) : ℚ) - 1) * ((2 * a₂ : ℚ) / b₂) := by ring
  rw [hprod]
  refine twoLocTwoAdd.add_mem ⟨a₂, b₂, hb₂, rfl⟩ ?_
  refine ⟨2 * a₁ * a₂, b₁ * b₂, hb₁.mul hb₂, ?_⟩
  rw [hu_eq]
  push_cast
  field_simp

/-- Action of $U = 1 + 2\mathbb{Z}_{(2)}$ by rational multiplication on
$\mathrm{Multiplicative}(2\mathbb{Z}_{(2)})$. -/
private def twoLocTwoMulAut : oneAddTwoLocTwoUnits →* MulAut (Multiplicative twoLocTwoAdd) where
  toFun u :=
    { toFun := fun x ↦ Multiplicative.ofAdd
        ⟨((u.1 : ℚˣ) : ℚ) * (Multiplicative.toAdd x).1,
          mul_mem_twoLocTwoAdd_of_mem_units u (Multiplicative.toAdd x).2⟩
      invFun := fun x ↦ Multiplicative.ofAdd
        ⟨(((u⁻¹).1 : ℚˣ) : ℚ) * (Multiplicative.toAdd x).1,
          mul_mem_twoLocTwoAdd_of_mem_units u⁻¹ (Multiplicative.toAdd x).2⟩
      left_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        simp
      right_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        simp
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        simp [mul_add] }
  map_one' := by
    ext x
    change ((1 : ℚ) * (Multiplicative.toAdd x).1) = (Multiplicative.toAdd x).1
    exact one_mul _
  map_mul' u v := by
    ext x
    change (((u * v).1 : ℚˣ) : ℚ) * (Multiplicative.toAdd x).1 =
      ((u.1 : ℚˣ) : ℚ) * (((v.1 : ℚˣ) : ℚ) * (Multiplicative.toAdd x).1)
    push_cast
    exact mul_assoc _ _ _

private abbrev twoLocTwoSemidirect : Type :=
  Multiplicative twoLocTwoAdd ⋊[twoLocTwoMulAut] oneAddTwoLocTwoUnits

/-- Diagonal homomorphism $u \mapsto (u - 1, u)$ from $1 + 2\mathbb{Z}_{(2)}$ into
$2\mathbb{Z}_{(2)} \rtimes (1 + 2\mathbb{Z}_{(2)})$. -/
private def twoLocTwoDiagHom : oneAddTwoLocTwoUnits →* twoLocTwoSemidirect where
  toFun u := ⟨Multiplicative.ofAdd ⟨((u.1 : ℚˣ) : ℚ) - 1, u.2⟩, u⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ rfl
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simp
  map_mul' u v := by
    refine SemidirectProduct.ext ?_ rfl
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change ((u.1 * v.1 : ℚˣ) : ℚ) - 1 =
      (((u.1 : ℚˣ) : ℚ) - 1) + ((u.1 : ℚˣ) : ℚ) * (((v.1 : ℚˣ) : ℚ) - 1)
    push_cast
    ring

/-- **Sharpness of finiteness in triple-factorization nilpotency** (cf. Amberg–Franciosi–de
Giovanni, *Products of Groups*, 1992): there exists an infinite group `G` (concretely, the affine
semidirect product $2\mathbb{Z}_{(2)} \rtimes (1 + 2\mathbb{Z}_{(2)})$) with an abelian normal
subgroup `N ◁ G` and abelian subgroups `A, B ≤ G` satisfying `A.IsFactorization B`,
`A.IsFactorization N`, and `B.IsFactorization N`, such that `G` is not nilpotent
(`¬ Group.IsNilpotent G`, and in fact `center G = ⊥`). -/
theorem exists_infinite_tripleFactorization_abelian_not_isNilpotent :
    ∃ (G : Type) (_ : Group G), Infinite G ∧
      ∃ (A B N : Subgroup G), N.Normal ∧
        A.IsFactorization B ∧ A.IsFactorization N ∧ B.IsFactorization N ∧
        IsMulCommutative A ∧ IsMulCommutative B ∧ IsMulCommutative N ∧
        center G = ⊥ ∧ ¬ Group.IsNilpotent G := by
  let G := twoLocTwoSemidirect
  let N : Subgroup G := (SemidirectProduct.inl : Multiplicative twoLocTwoAdd →* G).range
  let B : Subgroup G := (SemidirectProduct.inr : oneAddTwoLocTwoUnits →* G).range
  let A : Subgroup G := twoLocTwoDiagHom.range
  have hN_norm : N.Normal := by
    change (SemidirectProduct.inl : Multiplicative twoLocTwoAdd →* G).range.Normal
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hcommA : IsMulCommutative A := Subgroup.range_isMulCommutative twoLocTwoDiagHom
  have hcommB : IsMulCommutative B := Subgroup.range_isMulCommutative SemidirectProduct.inr
  have hcommN : IsMulCommutative N := Subgroup.range_isMulCommutative SemidirectProduct.inl
  have hBN : B.IsFactorization N := by
    refine (isFactorization_iff_exists_mul_eq.mpr fun g ↦ ?_).symm
    exact ⟨SemidirectProduct.inl g.left, ⟨g.left, rfl⟩,
      SemidirectProduct.inr g.right, ⟨g.right, rfl⟩, SemidirectProduct.inl_left_mul_inr_right g⟩
  have hAN : A.IsFactorization N := by
    refine (isFactorization_iff_exists_mul_eq.mpr fun g ↦ ?_).symm
    let a : G := twoLocTwoDiagHom g.right
    let n : Multiplicative twoLocTwoAdd := g.left * a.left⁻¹
    refine ⟨SemidirectProduct.inl n, ⟨n, rfl⟩, a, ⟨g.right, rfl⟩, ?_⟩
    refine SemidirectProduct.ext ?_ ?_
    · change n * (twoLocTwoMulAut 1) a.left = g.left
      rw [map_one, MulAut.one_apply]
      exact inv_mul_cancel_right g.left a.left
    · change (1 : oneAddTwoLocTwoUnits) * g.right = g.right
      exact one_mul g.right
  have hAB : A.IsFactorization B := by
    refine isFactorization_iff_exists_mul_eq.mpr fun g ↦ ?_
    have hg1 : ((Multiplicative.toAdd g.left : twoLocTwoAdd) : ℚ) ∈ twoLocTwoAdd :=
      (Multiplicative.toAdd g.left).2
    rcases hg1 with ⟨c, d, hd, hgeq⟩
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
    let m : ℤ := (d : ℤ) + 2 * c
    have hm_odd : Odd m := by
      rcases hd with ⟨k, hk⟩
      exact ⟨(k : ℤ) + c, by omega⟩
    have hm0 : (m : ℚ) ≠ 0 := by
      intro h0
      have hm_z : m = 0 := Int.cast_eq_zero.mp h0
      rcases hm_odd with ⟨t, ht⟩
      omega
    have h1x_eq : 1 + ((Multiplicative.toAdd g.left : twoLocTwoAdd) : ℚ) = (m : ℚ) / d := by
      rw [hgeq]
      field_simp
      simp only [m]
      push_cast
      ring
    have h1x_ne : 1 + ((Multiplicative.toAdd g.left : twoLocTwoAdd) : ℚ) ≠ 0 := by
      rw [h1x_eq]
      exact div_ne_zero hm0 hd0
    let u₀ : ℚˣ := Units.mk0 (1 + ((Multiplicative.toAdd g.left : twoLocTwoAdd) : ℚ)) h1x_ne
    have hu₀_mem : u₀ ∈ oneAddTwoLocTwoUnits := by
      change (u₀ : ℚ) - 1 ∈ twoLocTwoAdd
      simp [u₀]
    let u : oneAddTwoLocTwoUnits := ⟨u₀, hu₀_mem⟩
    let b : oneAddTwoLocTwoUnits := u⁻¹ * g.right
    refine ⟨twoLocTwoDiagHom u, ⟨u, rfl⟩, SemidirectProduct.inr b, ⟨b, rfl⟩, ?_⟩
    refine SemidirectProduct.ext ?_ ?_
    · apply Multiplicative.toAdd.injective
      apply Subtype.ext
      change (((u.1 : ℚˣ) : ℚ) - 1) + ((u.1 : ℚˣ) : ℚ) * (0 : ℚ) =
        ((Multiplicative.toAdd g.left : twoLocTwoAdd) : ℚ)
      simp [u, u₀]
    · change u * (u⁻¹ * g.right) = g.right
      exact mul_inv_cancel_left u g.right
  have hinf : Infinite G := by
    refine Infinite.of_injective (fun k : ℤ ↦
      SemidirectProduct.inl (Multiplicative.ofAdd ⟨(2 * k : ℚ), ⟨k, 1, odd_one, by simp⟩⟩)) ?_
    intro k₁ k₂ hk
    have h1 := SemidirectProduct.inl_injective hk
    have h2 : ((2 * k₁ : ℚ)) = (2 * k₂ : ℚ) :=
      congrArg Subtype.val (congrArg Multiplicative.toAdd h1)
    have h3 : (k₁ : ℚ) = (k₂ : ℚ) := by linarith
    exact Int.cast_injective h3
  let u₃ : ℚˣ := Units.mk0 3 (by norm_num)
  have hu₃_mem : u₃ ∈ oneAddTwoLocTwoUnits := ⟨1, 1, odd_one, by norm_num [u₃]⟩
  let g₃ : twoLocTwoSemidirect := ⟨1, ⟨u₃, hu₃_mem⟩⟩
  let x₂ : twoLocTwoSemidirect :=
    ⟨Multiplicative.ofAdd ⟨2, ⟨1, 1, odd_one, by norm_num⟩⟩, 1⟩
  have hcenter : center G = ⊥ := by
    refine eq_bot_iff.mpr fun (z : twoLocTwoSemidirect) hz ↦ mem_bot.mpr ?_
    have hz1 := mem_center_iff.mp hz x₂
    have hz2 := mem_center_iff.mp hz g₃
    have hx₂z_l : ((Multiplicative.toAdd (x₂ * z).left : twoLocTwoAdd) : ℚ) =
        2 + (Multiplicative.toAdd z.left : twoLocTwoAdd).1 := by
      rw [SemidirectProduct.mul_left]
      simp [x₂]
    have hzx₂_l : ((Multiplicative.toAdd (z * x₂).left : twoLocTwoAdd) : ℚ) =
        (Multiplicative.toAdd z.left : twoLocTwoAdd).1 + ((z.right.1 : ℚˣ) : ℚ) * 2 := by
      rw [SemidirectProduct.mul_left]
      simp [x₂, twoLocTwoMulAut]
    have hleft1 : ((Multiplicative.toAdd (x₂ * z).left : twoLocTwoAdd) : ℚ) =
        ((Multiplicative.toAdd (z * x₂).left : twoLocTwoAdd) : ℚ) :=
      congrArg Subtype.val (congrArg Multiplicative.toAdd (congrArg SemidirectProduct.left hz1))
    rw [hx₂z_l, hzx₂_l] at hleft1
    have hzr : ((z.right.1 : ℚˣ) : ℚ) = 1 := by linarith
    have hzr_eq : z.right = 1 := Subtype.ext (Units.ext hzr)
    have hg₃z_l : ((Multiplicative.toAdd (g₃ * z).left : twoLocTwoAdd) : ℚ) =
        3 * (Multiplicative.toAdd z.left : twoLocTwoAdd).1 := by
      rw [SemidirectProduct.mul_left]
      simp [g₃, u₃, twoLocTwoMulAut]
    have hzg₃_l : ((Multiplicative.toAdd (z * g₃).left : twoLocTwoAdd) : ℚ) =
        (Multiplicative.toAdd z.left : twoLocTwoAdd).1 := by
      rw [SemidirectProduct.mul_left]
      simp [g₃]
    have hleft2 : ((Multiplicative.toAdd (g₃ * z).left : twoLocTwoAdd) : ℚ) =
        ((Multiplicative.toAdd (z * g₃).left : twoLocTwoAdd) : ℚ) :=
      congrArg Subtype.val (congrArg Multiplicative.toAdd (congrArg SemidirectProduct.left hz2))
    rw [hg₃z_l, hzg₃_l] at hleft2
    have hzl : ((Multiplicative.toAdd z.left : twoLocTwoAdd) : ℚ) = 0 := by linarith
    have hzl_eq : z.left = 1 := Multiplicative.toAdd.injective (Subtype.ext hzl)
    exact SemidirectProduct.ext hzl_eq hzr_eq
  have hnt : Nontrivial G := inferInstance
  have hnotnil : ¬ Group.IsNilpotent G := fun hnil ↦
    Group.IsNilpotent.center_ne_bot G hcenter
  exact ⟨G, inferInstance, hinf, A, B, N, hN_norm, hAB, hAN, hBN, hcommA, hcommB, hcommN,
    hcenter, hnotnil⟩

end Examples

end Subgroup
