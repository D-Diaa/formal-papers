module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CubicKummerExtensions
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.TwoThreeQuotients
public import Mathlib.Algebra.Group.Shrink

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.GroupTheory.Frattini

/-!
# Classification of Finite Solvable Sylow-Metacyclic $\{2, 3\}$-Groups

This module establishes the complete structural classification `two_three_sylowMetacyclic_cases`
of finite solvable groups $G$ with metacyclic Sylow subgroups whose prime divisors lie in
$\{2, 3\}$, driving the `{2, 3}`-group step of J. Sonn's rational admissibility theorem
(*$\mathbb{Q}$-admissibility of solvable groups*, Journal of Algebra **84** (1983), 411–419).

Specifically, every finite solvable Sylow-metacyclic $\{2, 3\}$-group $G$ satisfies one of five
mutually exhaustive structural cases:
1. $G$ is a $2$-group (`IsPGroup 2 G`);
2. $G$ has a normal Sylow $3$-subgroup and splits as $P_3 \rtimes_\varphi P_2$ with $P_3$ a
   metacyclic $3$-group and $P_2$ a metacyclic $2$-group;
3. $G \cong (\mathbb{Z} / 2^k \mathbb{Z})^2 \rtimes_\varphi P_3$ ($k \ge 1$) with $P_3$ a
   metacyclic $3$-group acting nontrivially;
4. $G$ embeds as a fiber product of $Q = G / N_3$ (a central Frattini $C_2$-cover of $A_4$ whose
   Sylow $2$-subgroups are isomorphic to $Q_8$) and $R = G / M_2$ (a metacyclic $3$-group) over
   $C_3$; or
5. $G$ embeds as a fiber product of $Q = G / N_3$ and $R = G / M_2$ over $S_3$, where $|R| < |G|$,
   $3 \nmid |R / O_3(R)|$, $R$ surjects onto $S_3$ with $3$-group kernel, and either $Q \cong S_4$
   via `TauCeti.symmetricGroupFourMatchingHom` or $Q$ is a central Frattini $C_2$-cover of $S_4$
   whose preimage of $V_4$ is isomorphic to $Q_8$.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.two_three_sylowMetacyclic_cases`
-/

public section

open scoped commutatorElement Pointwise

namespace TauCeti.Algebra.SchacherSonnProof

private lemma isPGroup_two_of_pCore_two_mul_index {Q : Type*} [Group Q] [Finite Q]
    (P : Subgroup Q) (_hP_2 : IsPGroup 2 P) (Z : Subgroup Q) (hZ_card : Nat.card Z = 2)
    (hZ_le_P : Z ≤ P) (hP_card : Nat.card P = 8) (hQ_card : Nat.card Q = 48)
    (eP : P ≃* QuaternionGroup 2) (hO3Q_eq : Subgroup.pCore 3 Q = ⊥)
    (hQ_23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card Q → p = 2 ∨ p = 3)
    (hP_eq : P = Subgroup.pCore 2 Q) (hZ_def : Z = (Subgroup.center P).map P.subtype)
    [P.Normal] [Z.Normal] [Group.IsSolvable Q] :
    ∃ α : Q →* Equiv.Perm (Fin 4), Function.Surjective α ∧ Nat.card α.ker = 2 ∧
      α.ker ≤ Subgroup.center Q ∧ (∀ H : Subgroup Q, H.map α = ⊤ → H = ⊤) ∧
      P = TauCeti.symmetricGroupFourMatchingHom.ker.comap α := by
  have hZ_cent : Z ≤ Subgroup.center Q := fun z hz ↦ Subgroup.mem_center_iff.mpr fun q ↦ by
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have _ : IsCyclic Z := isCyclic_of_prime_card hZ_card
    have hAut1 : Nat.card (MulAut Z) = 1 := by rw [IsCyclic.card_mulAut, hZ_card]; decide
    have _ : Subsingleton (MulAut Z) := (Nat.card_eq_one_iff_unique.mp hAut1).1
    have hconj : q * z * q⁻¹ = z :=
      congrArg Subtype.val (MulEquiv.congr_fun
        (Subsingleton.elim (MulAut.conjNormal (H := Z) q) 1) ⟨z, hz⟩)
    exact mul_inv_eq_iff_eq_mul.mp hconj
  have hPZ_card : Nat.card (P.map (QuotientGroup.mk' Z)) = 4 :=
    card_quotient_pCore_two_of_q8 P Z hP_card hZ_card hZ_le_P
  have hQZ_card : Nat.card (Q ⧸ Z) = 24 := by
    have hm := Z.card_mul_index
    rw [hZ_card, Subgroup.index_eq_card, hQ_card] at hm; omega
  have hO3_QZ : Subgroup.pCore 3 (Q ⧸ Z) = ⊥ := by
    let O3 := Subgroup.pCore 3 (Q ⧸ Z)
    have hO3_3 : IsPGroup 3 O3 := Subgroup.isPGroup_pCore 3 (Q ⧸ Z)
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hO3_3
    have hdvd24 : 3 ^ m ∣ 24 := hm ▸ (hQZ_card ▸ O3.card_subgroup_dvd_card)
    rcases m with _ | _ | m
    · exact Subgroup.eq_bot_of_card_eq _ (by rw [hm, pow_zero])
    · exfalso
      have hO3_card : Nat.card O3 = 3 := by rw [hm, pow_one]
      let K := O3.comap (QuotientGroup.mk' Z)
      have _ : K.Normal := inferInstance
      have hZ_le_K : Z ≤ K := fun z hz ↦ by
        change (z : Q ⧸ Z) ∈ O3
        rw [(QuotientGroup.eq_one_iff z).mpr hz]; exact O3.one_mem
      have hK_card : Nat.card K = 6 := by
        let fK : K →* O3 := ((QuotientGroup.mk' Z).comp K.subtype).codRestrict O3 fun x ↦ x.2
        have hfK_surj : Function.Surjective fK := fun ⟨y, hy⟩ ↦ by
          obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective Z y; exact ⟨⟨q, hy⟩, rfl⟩
        have hfK_ker : fK.ker = Z.subgroupOf K := by
          ext x; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
          exact QuotientGroup.eq_one_iff x.1
        have hmK := fK.ker.card_mul_index
        have hqK : Nat.card (K ⧸ fK.ker) = Nat.card O3 :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fK hfK_surj).toEquiv
        rw [Subgroup.index_eq_card, hqK, hO3_card, hfK_ker,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_K).toEquiv, hZ_card] at hmK
        omega
      obtain ⟨S₃K⟩ : Nonempty (Sylow 3 K) := inferInstance
      have hS₃K_card : Nat.card S₃K = 3 := by
        have hmS := S₃K.card_eq_multiplicity
        have hnd : ¬ 3 ∣ 2 ^ 1 := by decide
        rw [hK_card, show (6 : ℕ) = 3 ^ 1 * 2 ^ 1 by decide,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide : Nat.Prime 3), Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnd, add_zero, pow_one] at hmS
        exact hmS
      have hS₃K_char : S₃K.toSubgroup.Characteristic := by
        have hS₃K_norm : S₃K.toSubgroup.Normal := by
          have hidx2 : S₃K.toSubgroup.index = 2 := by
            have hm := S₃K.toSubgroup.card_mul_index; rw [hS₃K_card, hK_card] at hm; omega
          exact Subgroup.normal_of_index_eq_two hidx2
        exact S₃K.characteristic_of_normal hS₃K_norm
      let S₃_G : Subgroup Q := S₃K.toSubgroup.map K.subtype
      have _ : S₃_G.Normal := ConjAct.normal_of_characteristic_of_normal
      have hS₃_G_3 : IsPGroup 3 S₃_G := S₃K.isPGroup.map K.subtype
      have hS₃_G_le : S₃_G ≤ Subgroup.pCore 3 Q := Subgroup.le_pCore_iff_of_normal.mpr hS₃_G_3
      rw [hO3Q_eq] at hS₃_G_le
      have h1 : Nat.card S₃_G = 1 := Subgroup.card_eq_one.mpr (le_bot_iff.mp hS₃_G_le)
      rw [Nat.card_congr (S₃K.toSubgroup.equivMapOfInjective K.subtype
        K.subtype_injective).symm.toEquiv, hS₃K_card] at h1
      omega
    · exfalso
      have h9 : 9 ∣ 3 ^ (m + 2) := ⟨3 ^ m, by rw [pow_add]; ring⟩
      exact absurd (h9.trans hdvd24) (by decide)
  have hO2_QZ : P.map (QuotientGroup.mk' Z) = Subgroup.pCore 2 (Q ⧸ Z) :=
    pCore_two_quotient_center_eq P Z hP_eq hP_card hZ_card hZ_le_P hQZ_card
  have hcent_PZ : Subgroup.centralizer (P.map (QuotientGroup.mk' Z) : Set (Q ⧸ Z)) ≤
      P.map (QuotientGroup.mk' Z) := by
    have hQZ_23 := two_three_of_quotient hQ_23 Z
    have _ : Group.IsSolvable (Q ⧸ Z) :=
      Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective Z)
    simpa only [hO2_QZ] using centralizer_pCore_two_le_of_pCore_three_eq_bot hQZ_23 hO3_QZ
  obtain ⟨eS₄⟩ := mulEquiv_perm_fin_four_of_card_twenty_four hQZ_card hO3_QZ
    (P.map (QuotientGroup.mk' Z)) hPZ_card hcent_PZ
  let α : Q →* Equiv.Perm (Fin 4) := eS₄.toMonoidHom.comp (QuotientGroup.mk' Z)
  have hα_surj : Function.Surjective α := eS₄.surjective.comp (QuotientGroup.mk'_surjective Z)
  have hα_ker : α.ker = Z := by
    ext x; simp only [α, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      EmbeddingLike.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hα_frat : ∀ H : Subgroup Q, H.map α = ⊤ → H = ⊤ := fun H hH ↦
    pCore_two_frattini_cover_of_q8_gen P eP Z hZ_def hZ_card hZ_le_P α hα_ker H hH
  have hP_pre : P = TauCeti.symmetricGroupFourMatchingHom.ker.comap α := by
    have hmap := pCore_two_mulEquiv_perm_finFour (P.map (QuotientGroup.mk' Z)) hO2_QZ eS₄
    ext q; constructor
    · intro hq
      have hmem : eS₄ (q : Q ⧸ Z) ∈ TauCeti.symmetricGroupFourMatchingHom.ker :=
        hmap ▸ ⟨(q : Q ⧸ Z), ⟨q, hq, rfl⟩, rfl⟩
      exact hmem
    · intro hq
      have hmem : (q : Q ⧸ Z) ∈ P.map (QuotientGroup.mk' Z) := by
        have : eS₄ (q : Q ⧸ Z) ∈ (P.map (QuotientGroup.mk' Z)).map eS₄.toMonoidHom :=
          hmap.symm ▸ hq
        obtain ⟨y, hy, hyq⟩ := Subgroup.mem_map.mp this
        rwa [← eS₄.injective hyq]
      obtain ⟨p, hp, hpq⟩ := Subgroup.mem_map.mp hmem
      have hdiff : q * p⁻¹ ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
        change (QuotientGroup.mk' Z) (q * p⁻¹) = 1
        rw [map_mul, map_inv, QuotientGroup.mk'_apply, hpq, mul_inv_cancel])
      rw [show q = (q * p⁻¹) * p by group]; exact mul_mem (hZ_le_P hdiff) hp
  exact ⟨α, hα_surj, hα_ker ▸ hZ_card, hα_ker ▸ hZ_cent, hα_frat, hP_pre⟩

/-- **Classification of finite solvable Sylow-metacyclic `{2, 3}`-groups**:
every finite solvable group `G` with metacyclic Sylow subgroups whose prime order divisors lie in
`{2, 3}` falls into one of five exhaustive structural cases:
1. `G` is a `2`-group;
2. `G ≃* P₃ ⋊[φ] P₂` for a metacyclic `3`-group `P₃` and a metacyclic `2`-group `P₂`;
3. `G ≃* (Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k))) ⋊[φ] P₃` (`1 ≤ k`) for a metacyclic
   `3`-group `P₃`;
4. `G` is a fiber product over `Multiplicative (ZMod 3)` of a central Frattini `C₂`-cover `E`
   of `alternatingGroup (Fin 4)` with `Q₈` Sylow `2`-subgroups and a metacyclic `3`-group `R`; or
5. `G` is a fiber product over `Equiv.Perm (Fin 3)` of `Q` (either `Equiv.Perm (Fin 4)` or a
   central Frattini `C₂`-cover of `Equiv.Perm (Fin 4)` whose `V₄`-preimage is `Q₈`) and a smaller
   solvable Sylow-metacyclic group `R` (`Nat.card R < Nat.card G`) with normal Sylow `3`-subgroup
   surjecting onto `Equiv.Perm (Fin 3)` with `3`-group kernel. -/
theorem two_three_sylowMetacyclic_cases (G : Type) [Group G] [Finite G]
    [Group.IsSolvable G] [Group.HasMetacyclicSylowSubgroups G]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3) :
    IsPGroup 2 G ∨
      (∃ (P₃ P₂ : Type) (_ : Group P₃) (_ : Finite P₃) (_ : Group.IsMetacyclic P₃)
        (_ : Group P₂) (_ : Finite P₂) (_ : Group.IsMetacyclic P₂)
        (φ : P₂ →* MulAut P₃), IsPGroup 3 P₃ ∧ IsPGroup 2 P₂ ∧ Nonempty (G ≃* P₃ ⋊[φ] P₂)) ∨
      (∃ (k : ℕ) (P₃ : Type) (_ : Group P₃) (_ : Finite P₃) (_ : Group.IsMetacyclic P₃)
        (φ : P₃ →* MulAut (Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k)))),
        1 ≤ k ∧ IsPGroup 3 P₃ ∧
        Nonempty (G ≃* Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k)) ⋊[φ] P₃)) ∨
      (∃ (E R : Type) (_ : Group E) (_ : Finite E) (_ : Group R) (_ : Finite R)
        (_ : Group.IsMetacyclic R)
        (α : E →* alternatingGroup (Fin 4)) (π_R : R →* Multiplicative (ZMod 3)),
        Function.Surjective α ∧ Nat.card α.ker = 2 ∧ α.ker ≤ Subgroup.center E ∧
        (∀ H : Subgroup E, H.map α = ⊤ → H = ⊤) ∧
        (∀ S₂ : Sylow 2 E, Nonempty (S₂ ≃* QuaternionGroup 2)) ∧
        IsPGroup 3 R ∧ Function.Surjective π_R ∧
        Nonempty (G ≃*
          ((TauCeti.alternatingGroupFourZModThreeHom.comp α).comp (MonoidHom.fst E R)).eqLocus
            (π_R.comp (MonoidHom.snd E R)))) ∨
      (∃ (Q R : Type) (_ : Group Q) (_ : Finite Q) (_ : Group R) (_ : Finite R)
        (_ : Group.IsSolvable R) (_ : Group.HasMetacyclicSylowSubgroups R)
        (π_Q : Q →* Equiv.Perm (Fin 3)) (π_R : R →* Equiv.Perm (Fin 3)),
        Nat.card R < Nat.card G ∧
        ¬ 3 ∣ Nat.card (R ⧸ Subgroup.pCore 3 R) ∧
        Function.Surjective π_R ∧ IsPGroup 3 π_R.ker ∧
        ((∃ eQ : Q ≃* Equiv.Perm (Fin 4),
            π_Q = TauCeti.symmetricGroupFourMatchingHom.comp eQ.toMonoidHom) ∨
          (∃ α : Q →* Equiv.Perm (Fin 4), Function.Surjective α ∧ Nat.card α.ker = 2 ∧
            α.ker ≤ Subgroup.center Q ∧ (∀ H : Subgroup Q, H.map α = ⊤ → H = ⊤) ∧
            Nonempty ((TauCeti.symmetricGroupFourMatchingHom.ker.comap α) ≃* QuaternionGroup 2) ∧
            π_Q = TauCeti.symmetricGroupFourMatchingHom.comp α)) ∧
        Nonempty (G ≃*
          (π_Q.comp (MonoidHom.fst Q R)).eqLocus (π_R.comp (MonoidHom.snd Q R)))) := by
  by_cases h3G : ¬ 3 ∣ Nat.card G
  · left
    exact isPGroup_of_prime_dvd_eq Nat.prime_two fun q hq hdvd ↦
      (h23 q hq hdvd).resolve_right (fun h ↦ h3G (h ▸ hdvd))
  push Not at h3G
  let N₃ := Subgroup.pCore 3 G
  let Q := G ⧸ N₃
  let π := QuotientGroup.mk' N₃
  have _ : Group.IsSolvable Q := Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective N₃)
  have _ : Group.HasMetacyclicSylowSubgroups Q := hasMetacyclicSylowSubgroups_quotient N₃
  have hQ_23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card Q → p = 2 ∨ p = 3 := two_three_of_quotient h23 N₃
  by_cases h3Q : ¬ 3 ∣ Nat.card Q
  · right; left
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hQ_2 : IsPGroup 2 Q := isPGroup_of_prime_dvd_eq Nat.prime_two fun q hq hdvd ↦
      (hQ_23 q hq hdvd).resolve_right (fun h ↦ h3Q (h ▸ hdvd))
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hQ_2
    have hN₃_sylow : Nat.card N₃ = 3 ^ (Nat.card G).factorization 3 := by
      have hm := N₃.card_mul_index
      rw [Subgroup.index_eq_card, hb] at hm
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (Subgroup.isPGroup_pCore 3 G)
      have hnd : ¬ 3 ∣ 2 ^ b := fun h ↦ absurd (Nat.Prime.dvd_of_dvd_pow (by decide) h) (by decide)
      rw [← hm, ha, Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
        Finsupp.add_apply, Nat.Prime.factorization_pow (by decide : Nat.Prime 3),
        Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    let P₃ : Sylow 3 G := Sylow.ofCard N₃ hN₃_sylow
    have hP₃_norm : P₃.toSubgroup.Normal := inferInstanceAs N₃.Normal
    exact exists_normal_sylow_three_semidirect h23 P₃ hP₃_norm
  push Not at h3Q
  have hO3Q_eq : Subgroup.pCore 3 Q = ⊥ := by
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact pCore_quotient_pCore_eq_bot 3
  obtain ⟨M₂, hM₂_norm, hM₂_inf, hM₂_map, _⟩ :=
    normal_twoCore_preimage_complement h23 hO3Q_eq h3Q
  let P := Subgroup.pCore 2 Q
  have hP_2 : IsPGroup 2 P := Subgroup.isPGroup_pCore 2 Q
  have _ : Group.IsMetacyclic P :=
    (Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup hP_2).mp inferInstance
  have hcent_P : Subgroup.centralizer (P : Set Q) ≤ P :=
    centralizer_pCore_two_le_of_pCore_three_eq_bot hQ_23 hO3Q_eq
  obtain ⟨S₃Q⟩ : Nonempty (Sylow 3 Q) := inferInstance
  have hS₃Q_ne : (S₃Q : Subgroup Q) ≠ ⊥ := by
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    intro hbot
    have hcard1 : Nat.card S₃Q = 1 := by rw [hbot, Subgroup.card_bot]
    have hm := (S₃Q : Subgroup Q).card_mul_index
    rw [hcard1, one_mul] at hm
    exact S₃Q.not_dvd_index (hm.symm ▸ h3Q)
  let φP : S₃Q →* MulAut P := MulAut.conjNormal.comp S₃Q.toSubgroup.subtype
  have hφP_nt : ∃ s₃ : S₃Q, φP s₃ ≠ 1 := by
    by_contra! hall
    obtain ⟨c, hcS, hc_ne1⟩ : ∃ c ∈ (S₃Q : Subgroup Q), c ≠ 1 := by
      by_contra! hall_c; exact hS₃Q_ne ((Subgroup.eq_bot_iff_forall _).mpr hall_c)
    have hc_cent : c ∈ Subgroup.centralizer (P : Set Q) :=
      Subgroup.mem_centralizer_iff.mpr fun p hp ↦
        (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val
          (MulEquiv.congr_fun (hall ⟨c, hcS⟩) ⟨p, hp⟩))).symm
    obtain ⟨a, ha⟩ := hP_2 ⟨c, hcent_P hc_cent⟩; obtain ⟨b, hb⟩ := S₃Q.isPGroup ⟨c, hcS⟩
    have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
      (Nat.coprime_primes Nat.prime_two (by decide)).mpr (by decide) |>.pow a b
    exact hc_ne1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
      (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val ha))
      (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hb))))
  have hcop_S₃Q : Nat.Coprime (Nat.card S₃Q) 2 := by
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp S₃Q.isPGroup
    rw [hr]; exact (Nat.coprime_primes (by decide) Nat.prime_two).mpr (by decide) |>.pow_left r
  have hP_cases := two_metacyclic_nontrivial_coprime_cases hP_2 φP hcop_S₃Q hφP_nt
  have hPrank : Group.rank P = 2 := rank_two_of_zmod_sq_or_quaternion hP_2 hP_cases
  let U := Q ⧸ P
  have _ : Group.IsSolvable U := Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective P)
  have _ : Group.HasMetacyclicSylowSubgroups U := hasMetacyclicSylowSubgroups_quotient P
  have hU_23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card U → p = 2 ∨ p = 3 := two_three_of_quotient hQ_23 P
  have hO2_U : Subgroup.pCore 2 U = ⊥ := by
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact pCore_quotient_pCore_eq_bot 2
  have h3U : 3 ∣ Nat.card U := by
    have hm := P.card_mul_index
    rw [Subgroup.index_eq_card] at hm
    have hcop : Nat.Coprime 3 (Nat.card P) := by
      obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hP_2
      rw [hr]; exact (Nat.coprime_primes (by decide) Nat.prime_two).mpr (by decide) |>.pow_right r
    exact hcop.dvd_of_dvd_mul_left (hm.symm ▸ h3Q)
  have hU_S3_le : ∀ S₃ : Sylow 3 U, Nat.card S₃ ≤ 3 := fun S₃U ↦ by
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let ψU : Q →* MulAut (P ⧸ frattini P) :=
      (MulAut.mapQuotient (frattini P)).comp (MulAut.conjNormal (H := P))
    have hP_le_kerU : P ≤ ψU.ker := fun p hp ↦ MonoidHom.mem_ker.mpr (MulEquiv.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) q
      change MulAut.mapQuotient (frattini P) (MulAut.conjNormal p) (x : P ⧸ frattini P) = _
      rw [MulAut.mapQuotient_mk]
      have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hcomm : (MulAut.conjNormal (H := P) p x)⁻¹ * x ∈ commutator P := by
        have h1 : (MulAut.conjNormal (H := P) p x)⁻¹ * x = ⁅(⟨p, hp⟩ : P), x⁻¹⁆ := by
          ext; change (p * x.1 * p⁻¹)⁻¹ * x.1 = p * x.1⁻¹ * p⁻¹ * (x.1⁻¹)⁻¹; group
        rw [h1, _root_.commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      exact QuotientGroup.eq.mpr (hP_2.commutator_le_frattini hcomm))
    let ψ_bar : U →* MulAut (P ⧸ frattini P) := QuotientGroup.lift P ψU hP_le_kerU
    have hψ_ker : ψ_bar.ker = ⊥ := by
      have hker_2 : IsPGroup 2 ψ_bar.ker := fun ⟨u, hu⟩ ↦ by
        obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective P u
        have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have h_ker_P : IsPGroup 2 (MulAut.mapQuotient (frattini P)).ker :=
          hP_2.isPGroup_ker_mapQuotient_frattini
        obtain ⟨k, hk⟩ := h_ker_P
          ⟨MulAut.conjNormal q, MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hu)⟩
        have hk' : (MulAut.conjNormal (H := P) q) ^ (2 ^ k) = 1 := congrArg Subtype.val hk
        have hpow_cent : q ^ (2 ^ k) ∈ Subgroup.centralizer (P : Set Q) :=
          Subgroup.mem_centralizer_iff.mpr fun p hp ↦ by
            have h1 : (MulAut.conjNormal (H := P) q ^ (2 ^ k)) ⟨p, hp⟩ = ⟨p, hp⟩ := by
              rw [hk', MulAut.one_apply]
            have h2 : q ^ (2 ^ k) * p * (q ^ (2 ^ k))⁻¹ = p := by
              have h3 : ((MulAut.conjNormal (H := P) q ^ (2 ^ k)) ⟨p, hp⟩ : Q) = p :=
                congrArg (fun x : P ↦ x.1) h1
              rw [← map_pow] at h3
              exact h3
            exact (mul_inv_eq_iff_eq_mul.mp h2).symm
        have hpow_P : q ^ (2 ^ k) ∈ P := hcent_P hpow_cent
        exact ⟨k, Subtype.ext (by
          change (q : U) ^ (2 ^ k) = 1
          rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hpow_P)⟩
      have _ : ψ_bar.ker.Normal := inferInstance
      exact le_bot_iff.mp (hO2_U ▸ Subgroup.le_pCore_iff_of_normal.mpr hker_2)
    have hinj : Function.Injective (ψ_bar.comp S₃U.toSubgroup.subtype) :=
      ((MonoidHom.ker_eq_bot_iff ψ_bar).mp hψ_ker).comp S₃U.toSubgroup.subtype_injective
    have hGL2_card : Nat.card (MulAut (P ⧸ frattini P)) = 6 := by
      have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [hP_2.natCard_mulAut_quotient_frattini, hPrank, Matrix.card_GL_field]; decide
    have hdvd6 : Nat.card S₃U ∣ 6 := by
      let fS := ψ_bar.comp S₃U.toSubgroup.subtype
      have hd := fS.range.card_subgroup_dvd_card
      have hker_fS : fS.ker = ⊥ := (MonoidHom.ker_eq_bot_iff fS).mpr hinj
      have hcard_fS : Nat.card S₃U = Nat.card fS.range :=
        Nat.card_congr ((QuotientGroup.quotientBot (G := S₃U)).symm.trans
          (QuotientGroup.quotientMulEquivOfEq hker_fS.symm) |>.trans
          (QuotientGroup.quotientKerEquivRange fS)).toEquiv
      rw [hGL2_card, ← hcard_fS] at hd; exact hd
    obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp S₃U.isPGroup
    rw [hr] at hdvd6 ⊢
    rcases r with _ | _ | r
    · decide
    · decide
    · exfalso
      have h9 : 9 ∣ 3 ^ (r + 2) := ⟨3 ^ r, by rw [pow_add]; ring⟩
      exact absurd (h9.trans hdvd6) (by decide)
  have hU_card : Nat.card U = 3 ∨ Nat.card U = 6 :=
    card_quotient_three_or_six_of_pCore_two_eq_bot hU_23 hO2_U h3U hU_S3_le
  have hM₂_card : Nat.card M₂ = Nat.card P := by
    let fM : M₂ →* P := (π.comp M₂.subtype).codRestrict P fun ⟨m, hm⟩ ↦ by
      have hmem : π m ∈ M₂.map π := Subgroup.mem_map_of_mem π hm
      rwa [hM₂_map] at hmem
    have hfM_inj : Function.Injective fM :=
      (MonoidHom.ker_eq_bot_iff fM).mp (eq_bot_iff.mpr fun ⟨m, hm⟩ hk ↦ by
        have hmN : m ∈ N₃ := (QuotientGroup.eq_one_iff m).mp (congrArg Subtype.val hk)
        have hbot : m ∈ M₂ ⊓ N₃ := ⟨hm, hmN⟩
        rw [hM₂_inf, Subgroup.mem_bot] at hbot
        exact Subgroup.mem_bot.mpr (Subtype.ext hbot))
    have hfM_surj : Function.Surjective fM := fun ⟨p, hp⟩ ↦ by
      have hp' : p ∈ M₂.map π := by rwa [hM₂_map]
      obtain ⟨m, hm, hmp⟩ := Subgroup.mem_map.mp hp'
      exact ⟨⟨m, hm⟩, Subtype.ext hmp⟩
    exact Nat.card_congr (MulEquiv.ofBijective fM ⟨hfM_inj, hfM_surj⟩).toEquiv
  have hM₂_2 : IsPGroup 2 M₂ := IsPGroup.iff_card.mpr (by
    rw [hM₂_card]; exact IsPGroup.iff_card.mp hP_2)
  rcases hU_card with hU3 | hU6
  · rcases hP_cases with ⟨k, hk1, ⟨eP⟩⟩ | ⟨⟨eP⟩⟩
    · right; right; left
      have hcop_M₂ : Nat.Coprime (Nat.card M₂) M₂.index := by
        have hQ_card : Nat.card Q = Nat.card P * 3 := by
          have hm := P.card_mul_index; rw [Subgroup.index_eq_card, hU3] at hm; exact hm.symm
        have hG_card : Nat.card G = Nat.card N₃ * (Nat.card P * 3) := by
          have hm := N₃.card_mul_index; rw [Subgroup.index_eq_card, hQ_card] at hm; exact hm.symm
        have hM₂_idx : M₂.index = Nat.card N₃ * 3 := by
          have hm := M₂.card_mul_index; rw [hM₂_card] at hm
          have hpos : 0 < Nat.card P := Nat.card_pos; nlinarith
        rw [hM₂_idx]
        have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
        obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hM₂_2
        obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (Subgroup.isPGroup_pCore 3 G)
        rw [ha, hb, ← pow_succ]
        exact (Nat.coprime_primes Nat.prime_two (by decide)).mpr (by decide) |>.pow a (b + 1)
      obtain ⟨K₃, hK₃⟩ := Subgroup.exists_right_complement'_of_coprime hcop_M₂
      have hK₃_3 : IsPGroup 3 K₃ := isPGroup_of_prime_dvd_eq (by decide) fun q hq hdvd ↦ by
        rcases h23 q hq (hdvd.trans K₃.card_subgroup_dvd_card) with rfl | rfl
        · exfalso
          rw [← hK₃.symm.index_eq_card] at hdvd
          have hd_M2 : 2 ∣ Nat.card M₂ := by
            have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
            obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hM₂_2
            have ha0 : a ≠ 0 := fun h0 ↦ by
              have hP1 : Nat.card P = 1 := by rw [← hM₂_card, ha, h0, pow_zero]
              rw [Nat.card_congr eP.toEquiv, Nat.card_congr Multiplicative.toAdd,
                Nat.card_prod, Nat.card_zmod] at hP1
              have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
              nlinarith
            rw [ha]; exact dvd_pow_self 2 ha0
          have hgd : 2 ∣ Nat.gcd (Nat.card M₂) M₂.index := Nat.dvd_gcd hd_M2 hdvd
          rw [hcop_M₂] at hgd; exact Nat.Prime.not_dvd_one Nat.prime_two hgd
        · rfl
      have _ : Group.IsMetacyclic K₃ :=
        (Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup hK₃_3).mp inferInstance
      let eM₂P : M₂ ≃* P := by
        let fM : M₂ →* P := (π.comp M₂.subtype).codRestrict P fun ⟨m, hm⟩ ↦ by
          have hmem : π m ∈ M₂.map π := Subgroup.mem_map_of_mem π hm
          rwa [hM₂_map] at hmem
        have hfM_inj : Function.Injective fM :=
          (MonoidHom.ker_eq_bot_iff fM).mp (eq_bot_iff.mpr fun ⟨m, hm⟩ hk ↦ by
            have hmN : m ∈ N₃ := (QuotientGroup.eq_one_iff m).mp (congrArg Subtype.val hk)
            have hbot : m ∈ M₂ ⊓ N₃ := ⟨hm, hmN⟩
            rw [hM₂_inf, Subgroup.mem_bot] at hbot
            exact Subgroup.mem_bot.mpr (Subtype.ext hbot))
        let _ := Fintype.ofFinite M₂; let _ := Fintype.ofFinite P
        have hfM_surj : Function.Surjective fM :=
          (Fintype.bijective_iff_injective_and_card fM).mpr
            ⟨hfM_inj, by simpa only [Nat.card_eq_fintype_card] using hM₂_card⟩ |>.2
        exact MulEquiv.ofBijective fM ⟨hfM_inj, hfM_surj⟩
      let eM₂ : M₂ ≃* Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k)) := eM₂P.trans eP
      exact ⟨k, K₃, inferInstance, inferInstance, inferInstance, _, hk1, hK₃_3,
        ⟨(semidirectEquivOfNormalComplement hK₃).trans
          (semidirectCongr eM₂ (MulEquiv.refl K₃))⟩⟩
    · right; right; right; left
      have hP_card : Nat.card P = 8 := by
        rw [Nat.card_congr eP.toEquiv, QuaternionGroup.nat_card]
      have hQ_card : Nat.card Q = 24 := by
        have hm := P.card_mul_index
        rw [Subgroup.index_eq_card, hU3, hP_card] at hm; exact hm.symm
      let ZP : Subgroup P := Subgroup.center P
      have hZP_card : Nat.card ZP = 2 := by
        have h_card_q8 : Nat.card (Subgroup.center (QuaternionGroup 2)) = 2 := by
          rw [QuaternionGroup.center_eq_zpowers_a (by decide : 2 ≤ 2)]
          exact (QuaternionGroup.natCard_subgroup_eq_two_iff (by decide : 2 ≠ 0)).mpr rfl
        have hmap_Z : (Subgroup.center P).map eP.toMonoidHom =
            Subgroup.center (QuaternionGroup 2) := by
          ext x; simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
          constructor
          · rintro ⟨a, ha, rfl⟩ y
            obtain ⟨b, rfl⟩ := eP.surjective y
            change eP b * eP a = eP a * eP b
            rw [← map_mul, ← map_mul, ha b]
          · intro hx
            obtain ⟨a, rfl⟩ := eP.surjective x
            exact ⟨a, fun b ↦ eP.injective (by rw [map_mul, map_mul]; exact hx (eP b)), rfl⟩
        rw [Nat.card_congr (ZP.equivMapOfInjective eP.toMonoidHom eP.injective).toEquiv,
          show ZP.map eP.toMonoidHom = Subgroup.center (QuaternionGroup 2) from hmap_Z,
          h_card_q8]
      let Z : Subgroup Q := ZP.map P.subtype
      have _ : ZP.Characteristic := Subgroup.centerCharacteristic
      have _ : Z.Normal := ConjAct.normal_of_characteristic_of_normal
      have hZ_card : Nat.card Z = 2 := by
        rw [Nat.card_congr (ZP.equivMapOfInjective P.subtype P.subtype_injective).symm.toEquiv,
          hZP_card]
      have hZ_cent : Z ≤ Subgroup.center Q := fun z hz ↦ Subgroup.mem_center_iff.mpr fun q ↦ by
        have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have _ : IsCyclic Z := isCyclic_of_prime_card hZ_card
        have hAut1 : Nat.card (MulAut Z) = 1 := by rw [IsCyclic.card_mulAut, hZ_card]; decide
        have _ : Subsingleton (MulAut Z) := (Nat.card_eq_one_iff_unique.mp hAut1).1
        have hconj : q * z * q⁻¹ = z :=
          congrArg Subtype.val (MulEquiv.congr_fun
            (Subsingleton.elim (MulAut.conjNormal (H := Z) q) 1) ⟨z, hz⟩)
        exact mul_inv_eq_iff_eq_mul.mp hconj
      have hZ_le_P : Z ≤ P := fun z ⟨a, _, ha⟩ ↦ ha ▸ a.2
      have hPZ_card : Nat.card (P.map (QuotientGroup.mk' Z)) = 4 :=
        card_quotient_pCore_two_of_q8 P Z hP_card hZ_card hZ_le_P
      have hQZ_card : Nat.card (Q ⧸ Z) = 12 := by
        have hm := Z.card_mul_index
        rw [hZ_card, Subgroup.index_eq_card, hQ_card] at hm; omega
      have hPZ_noncent : ∃ g : Q ⧸ Z, ∃ n ∈ P.map (QuotientGroup.mk' Z), g * n * g⁻¹ ≠ n := by
        by_contra! hall
        have h3_div : 3 ∣ Nat.card (Q ⧸ Z) := by rw [hQZ_card]; decide
        obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (p := 3) h3_div
        obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective Z x
        have hq3 : orderOf (q : Q ⧸ Z) = 3 := hx_ord
        have hfrat_P : frattini P = ZP := by
          have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          have hmap_frat := hP_2.map_frattini_eq_of_surjective (f := eP.toMonoidHom) eP.surjective
          have heq : (frattini P).map eP.toMonoidHom = ZP.map eP.toMonoidHom := by
            have hcenter_q8 : Subgroup.zpowers (QuaternionGroup.a (n := 2) 2) =
                Subgroup.center (QuaternionGroup 2) :=
              (QuaternionGroup.center_eq_zpowers_a (n := 2) (by decide)).symm
            rw [hmap_frat, frattini_quaternionGroup_two, hcenter_q8]
            ext y; simp only [Subgroup.mem_map]
            constructor
            · intro hy
              obtain ⟨a, rfl⟩ := eP.surjective y
              refine ⟨a, Subgroup.mem_center_iff.mpr fun b ↦ eP.injective ?_, rfl⟩
              rw [map_mul, map_mul]
              exact Subgroup.mem_center_iff.mp hy (eP b)
            · rintro ⟨a, ha, rfl⟩
              rw [Subgroup.mem_center_iff]
              intro b
              obtain ⟨c, rfl⟩ := eP.surjective b
              change eP c * eP a = eP a * eP c
              rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp ha c]
          ext y
          have hy := SetLike.ext_iff.mp heq (eP y)
          simpa [Subgroup.mem_map, eP.injective.eq_iff] using hy
        have hq_cent_P : ∀ p : P, (MulAut.conjNormal (H := P) q p : P ⧸ frattini P) =
            (p : P ⧸ frattini P) := fun p ↦ by
          have hcomm : (q : Q ⧸ Z) * (p.1 : Q ⧸ Z) * (q : Q ⧸ Z)⁻¹ = (p.1 : Q ⧸ Z) :=
            hall (q : Q ⧸ Z) (p.1 : Q ⧸ Z) ⟨p.1, p.2, rfl⟩
          have hz : (q * p.1 * q⁻¹) * p.1⁻¹ ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
            change QuotientGroup.mk' Z ((q * p.1 * q⁻¹) * p.1⁻¹) = 1
            have hm_q : (QuotientGroup.mk' Z) (q * p.1 * q⁻¹) = (p.1 : Q ⧸ Z) := by
              rw [map_mul, map_mul, map_inv, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply]
              exact hcomm
            rw [map_mul, map_inv, hm_q, QuotientGroup.mk'_apply, mul_inv_cancel])
          obtain ⟨⟨zp, hzp⟩, hzp_Z, hzp_eq⟩ := hz
          have hzp_frat : (⟨zp, hzp⟩ : P) ∈ frattini P := hfrat_P ▸ hzp_Z
          have hmul_sub : MulAut.conjNormal (H := P) q p * p⁻¹ = ⟨zp, hzp⟩ :=
            Subtype.ext (by change q * p.1 * q⁻¹ * p.1⁻¹ = zp; exact hzp_eq.symm)
          exact QuotientGroup.eq.mpr (by
            have hinv' : (MulAut.conjNormal (H := P) q p)⁻¹ * p = ⟨zp, hzp⟩⁻¹ := by
              have hc : (⟨zp, hzp⟩ : P) ∈ Subgroup.center P := hzp_Z
              have h1 : MulAut.conjNormal (H := P) q p = ⟨zp, hzp⟩ * p := by
                rw [← hmul_sub, mul_assoc, inv_mul_cancel, mul_one]
              have h2 : (⟨zp, hzp⟩ : P)⁻¹ * p⁻¹ = p⁻¹ * (⟨zp, hzp⟩ : P)⁻¹ :=
                (Subgroup.mem_center_iff.mp (inv_mem hc) p⁻¹).symm
              calc (MulAut.conjNormal (H := P) q p)⁻¹ * p
                  = (⟨zp, hzp⟩ * p)⁻¹ * p := by rw [h1]
                _ = p⁻¹ * (⟨zp, hzp⟩ : P)⁻¹ * p := by rw [mul_inv_rev]
                _ = (⟨zp, hzp⟩ : P)⁻¹ * p⁻¹ * p := by rw [← h2]
                _ = ⟨zp, hzp⟩⁻¹ := by rw [mul_assoc, inv_mul_cancel, mul_one]
            rw [hinv']; exact inv_mem hzp_frat)
        have hq_act1 : (MulAut.mapQuotient (frattini P)) (MulAut.conjNormal (H := P) q) = 1 :=
          MulEquiv.ext fun r ↦ by
            obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) r
            change MulAut.mapQuotient (frattini P) (MulAut.conjNormal q) (p : P ⧸ frattini P) = _
            rw [MulAut.mapQuotient_mk, hq_cent_P p]; rfl
        have hq_pow_ne1 : q ^ 3 ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
          have hpow : (q : Q ⧸ Z) ^ 3 = 1 := by
            have h3 := pow_orderOf_eq_one (q : Q ⧸ Z); rwa [hq3] at h3
          rw [← QuotientGroup.mk_pow] at hpow; exact hpow)
        have hq6 : q ^ 6 = 1 := by
          have hq3_sq : (q ^ 3) ^ 2 = 1 := by
            have := orderOf_dvd_natCard (⟨q ^ 3, hq_pow_ne1⟩ : Z)
            rw [hZ_card] at this
            exact congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp this)
          calc q ^ 6 = q ^ (3 * 2) := by norm_num
            _ = (q ^ 3) ^ 2 := pow_mul q 3 2
            _ = 1 := hq3_sq
        have hq2_ord : orderOf (q ^ 2) = 3 := by
          have hq2_3 : (q ^ 2) ^ 3 = 1 := by rw [← pow_mul, hq6]
          have hq2_ne1 : q ^ 2 ≠ 1 := fun h ↦ by
            have hmk2 : (q : Q ⧸ Z) ^ 2 = 1 := by
              rw [← QuotientGroup.mk_pow, h, QuotientGroup.mk_one]
            have hd2 : 3 ∣ 2 := hq3 ▸ orderOf_dvd_of_pow_eq_one hmk2
            exact absurd hd2 (by decide)
          exact orderOf_eq_prime hq2_3 hq2_ne1
        have hconj_q2 : MulAut.conjNormal (H := P) (q ^ 2) = 1 := by
          have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          have hmem_ker : MulAut.conjNormal (H := P) (q ^ 2) ∈
              (MulAut.mapQuotient (frattini P)).ker := by
            rw [MonoidHom.mem_ker, map_pow, map_pow, hq_act1, one_pow]
          have hcop : (orderOf (MulAut.conjNormal (H := P) (q ^ 2))).Coprime 2 := by
            have hd3 : orderOf (MulAut.conjNormal (H := P) (q ^ 2)) ∣ 3 := by
              have hord := orderOf_map_dvd (MulAut.conjNormal (H := P)) (q ^ 2)
              rwa [hq2_ord] at hord
            exact ((Nat.coprime_primes (by decide) Nat.prime_two).mpr
              (by decide)).coprime_dvd_left hd3
          exact hP_2.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime hmem_ker hcop
        have hq2_cent : q ^ 2 ∈ Subgroup.centralizer (P : Set Q) :=
          Subgroup.mem_centralizer_iff.mpr fun p hp ↦ (mul_inv_eq_iff_eq_mul.mp
            (congrArg Subtype.val (MulEquiv.congr_fun hconj_q2 ⟨p, hp⟩))).symm
        have hq2_P : q ^ 2 ∈ P := hcent_P hq2_cent
        have hdvd := orderOf_dvd_natCard (⟨q ^ 2, hq2_P⟩ : P)
        rw [← Subgroup.orderOf_coe, hq2_ord, hP_card] at hdvd
        exact absurd hdvd (by decide)
      obtain ⟨eA₄⟩ := mulEquiv_alternatingGroup_finFour_of_card_twelve hQZ_card
        (P.map (QuotientGroup.mk' Z)) hPZ_card hPZ_noncent
      let α : Q →* alternatingGroup (Fin 4) := eA₄.toMonoidHom.comp (QuotientGroup.mk' Z)
      have hα_surj : Function.Surjective α := eA₄.surjective.comp (QuotientGroup.mk'_surjective Z)
      have hα_ker : α.ker = Z := by
        ext x; simp only [α, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          EmbeddingLike.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      have hα_frat : ∀ H : Subgroup Q, H.map α = ⊤ → H = ⊤ := fun H hH ↦
        pCore_two_frattini_cover_of_q8_gen P eP Z rfl hZ_card hZ_le_P α hα_ker H hH
      have hQ_syl2 : ∀ S₂ : Sylow 2 Q, Nonempty (S₂ ≃* QuaternionGroup 2) := fun S₂ ↦ by
        have hS₂_card : Nat.card S₂ = 8 := by
          have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          have hm := S₂.card_eq_multiplicity
          have hnd : ¬ 2 ∣ 3 ^ 1 := by decide
          rw [hQ_card, show (24 : ℕ) = 3 ^ 1 * 2 ^ 3 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnd,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, zero_add] at hm
          exact hm
        have hP_le_S₂ : P ≤ S₂.toSubgroup := by
          have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          exact hP_2.le_sylow_of_normal S₂
        have heq : P = S₂.toSubgroup :=
          Subgroup.eq_of_le_of_card_ge hP_le_S₂ (by rw [hS₂_card, hP_card])
        exact ⟨(MulEquiv.subgroupCongr heq.symm).trans eP⟩
      let R := G ⧸ M₂
      have hP_eq_ker : (TauCeti.alternatingGroupFourZModThreeHom.comp α).ker = P := by
        have hcard_f : Nat.card (TauCeti.alternatingGroupFourZModThreeHom.comp α).ker = 8 := by
          have hm := (TauCeti.alternatingGroupFourZModThreeHom.comp α).ker.card_mul_index
          have hsurj : Function.Surjective (TauCeti.alternatingGroupFourZModThreeHom.comp α) :=
            TauCeti.alternatingGroupFourZModThreeHom_surjective.comp hα_surj
          have hC3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by
            rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
          rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
            hC3, hQ_card] at hm
          omega
        have hP_le_ker : P ≤ (TauCeti.alternatingGroupFourZModThreeHom.comp α).ker := fun p hp ↦ by
          change TauCeti.alternatingGroupFourZModThreeHom (α p) = 1
          rw [← MonoidHom.mem_ker, TauCeti.ker_alternatingGroupFourZModThreeHom]
          have hP_A4 : (P.map (QuotientGroup.mk' Z)).map eA₄.toMonoidHom ≤
              alternatingGroup.kleinFour (Fin 4) := by
            have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
            have hcard_map : Nat.card ((P.map (QuotientGroup.mk' Z)).map eA₄.toMonoidHom) = 4 := by
              rw [Nat.card_congr ((P.map (QuotientGroup.mk' Z)).equivMapOfInjective
                eA₄.toMonoidHom eA₄.injective).symm.toEquiv, hPZ_card]
            have hA4_card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
              rw [Nat.card_congr eA₄.symm.toEquiv, hQZ_card]
            have h12_fac : (12 : ℕ).factorization 2 = 2 := by
              rw [show (12 : ℕ) = 3 ^ 1 * 2 ^ 2 by decide,
                Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
                Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3 ^ 1),
                Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, zero_add]
            let S₂_A4 : Sylow 2 (alternatingGroup (Fin 4)) := Sylow.ofCard
              ((P.map (QuotientGroup.mk' Z)).map eA₄.toMonoidHom) (by
                rw [hcard_map, hA4_card, h12_fac]; decide)
            have heq_k4 : S₂_A4.toSubgroup = alternatingGroup.kleinFour (Fin 4) :=
              alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four
                (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]) S₂_A4
            exact heq_k4.le
          exact hP_A4 ⟨(p : Q ⧸ Z), ⟨p, hp, rfl⟩, rfl⟩
        exact (Subgroup.eq_of_le_of_card_ge hP_le_ker (by rw [hcard_f, hP_card])).symm
      let fG : G →* Multiplicative (ZMod 3) :=
        (TauCeti.alternatingGroupFourZModThreeHom.comp α).comp π
      have hM₂_le_ker : M₂ ≤ fG.ker := fun m hm ↦ by
        change (π m) ∈ (TauCeti.alternatingGroupFourZModThreeHom.comp α).ker
        rw [hP_eq_ker]
        have hmem : π m ∈ M₂.map π := Subgroup.mem_map_of_mem π hm
        rwa [hM₂_map] at hmem
      let π_R : R →* Multiplicative (ZMod 3) := QuotientGroup.lift M₂ fG hM₂_le_ker
      have hπ_R_surj : Function.Surjective π_R := by
        intro r
        obtain ⟨g, hg⟩ := ((TauCeti.alternatingGroupFourZModThreeHom_surjective.comp hα_surj).comp
          (QuotientGroup.mk'_surjective N₃)) r
        exact ⟨(g : R), hg⟩
      have hR_3 : IsPGroup 3 R := by
        have hR_card : Nat.card R = Nat.card N₃ * 3 := by
          have hmN := N₃.card_mul_index
          rw [Subgroup.index_eq_card, hQ_card] at hmN
          have hmM := M₂.card_mul_index
          rw [Subgroup.index_eq_card, hM₂_card, hP_card] at hmM
          have hpos : 0 < 8 := by decide
          nlinarith
        have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
        obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (Subgroup.isPGroup_pCore 3 G)
        exact IsPGroup.of_card (n := a + 1) (by rw [hR_card, ha, pow_succ])
      have _ : Group.IsMetacyclic R :=
        (Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup hR_3).mp
          (hasMetacyclicSylowSubgroups_quotient M₂)
      have hfG_ker : fG.ker = π.ker ⊔ (QuotientGroup.mk' M₂).ker := by
        rw [QuotientGroup.ker_mk', QuotientGroup.ker_mk']
        apply le_antisymm
        · intro g hg
          have hgp : π g ∈ P := hP_eq_ker ▸ hg
          have hgp' : π g ∈ M₂.map π := by rwa [hM₂_map]
          obtain ⟨m, hm, hmp⟩ := Subgroup.mem_map.mp hgp'
          have hgm : g * m⁻¹ ∈ N₃ := (QuotientGroup.eq_one_iff _).mp (by
            rw [← QuotientGroup.mk'_apply, map_mul, map_inv, hmp, mul_inv_cancel])
          rw [show g = (g * m⁻¹) * m by group]
          exact Subgroup.mul_mem_sup hgm hm
        · refine sup_le (fun n hn ↦ ?_) hM₂_le_ker
          change (TauCeti.alternatingGroupFourZModThreeHom.comp α) (π n) = 1
          rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).mpr hn, map_one]
      have hinf_ker : π.ker ⊓ (QuotientGroup.mk' M₂).ker = ⊥ := by
        rw [QuotientGroup.ker_mk', QuotientGroup.ker_mk', inf_comm]; exact hM₂_inf
      have hfp := fiber_product_equiv π (QuotientGroup.mk' M₂) (QuotientGroup.mk'_surjective N₃)
        (QuotientGroup.mk'_surjective M₂) hinf_ker
        (TauCeti.alternatingGroupFourZModThreeHom.comp α) π_R (fun _ ↦ rfl) hfG_ker
      exact ⟨Q, R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        α, π_R, hα_surj, hα_ker ▸ hZ_card, hα_ker ▸ hZ_cent, hα_frat, hQ_syl2,
        hR_3, hπ_R_surj, hfp⟩
  · right; right; right; right
    have hP_cases' : (∃ eQ : Q ≃* Equiv.Perm (Fin 4),
          P.map eQ.toMonoidHom = TauCeti.symmetricGroupFourMatchingHom.ker) ∨
        (∃ α : Q →* Equiv.Perm (Fin 4), Function.Surjective α ∧ Nat.card α.ker = 2 ∧
          α.ker ≤ Subgroup.center Q ∧ (∀ H : Subgroup Q, H.map α = ⊤ → H = ⊤) ∧
          P = TauCeti.symmetricGroupFourMatchingHom.ker.comap α ∧
          Nonempty (P ≃* QuaternionGroup 2)) := by
      rcases hP_cases with ⟨k, hk1, ⟨eP⟩⟩ | ⟨⟨eP⟩⟩
      · left
        have hk_eq1 : k = 1 := by
          by_contra hk_ne
          have hk2 : 2 ≤ k := by omega
          obtain ⟨S₂Q⟩ : Nonempty (Sylow 2 Q) := inferInstance
          have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          have hP_card : Nat.card P = 2 ^ (2 * k) := by
            rw [Nat.card_congr eP.toEquiv, Nat.card_congr Multiplicative.toAdd,
              Nat.card_prod, Nat.card_zmod, ← pow_add, two_mul]
          have hQ_card : Nat.card Q = Nat.card P * 6 := by
            have hm := P.card_mul_index; rw [Subgroup.index_eq_card, hU6] at hm; exact hm.symm
          have hS₂_card : Nat.card S₂Q = 2 ^ (2 * k + 1) := by
            have hm := S₂Q.card_eq_multiplicity
            have hnd : ¬ 2 ∣ 3 ^ 1 := by decide
            rw [hQ_card, hP_card, show 2 ^ (2 * k) * 6 = 3 ^ 1 * 2 ^ (2 * k + 1) by ring,
              Nat.factorization_mul (by decide) (pow_ne_zero _ (by decide)), Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hnd,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, zero_add] at hm
            exact hm
          have hP_le_S₂ : P ≤ S₂Q.toSubgroup := hP_2.le_sylow_of_normal S₂Q
          let P_S₂ : Subgroup S₂Q := P.subgroupOf S₂Q.toSubgroup
          have _ : P_S₂.Normal := Subgroup.normal_subgroupOf
          have _ : IsMulCommutative P_S₂ := ⟨⟨fun a b ↦ Subtype.ext (Subtype.ext (by
            have hc : (⟨a.1.1, a.2⟩ : P) * ⟨b.1.1, b.2⟩ = ⟨b.1.1, b.2⟩ * ⟨a.1.1, a.2⟩ :=
              eP.injective (by rw [map_mul, map_mul, mul_comm' (eP _) (eP _)])
            exact congrArg (fun p : P ↦ p.1) hc))⟩⟩
          have hPS₂_card : Nat.card P_S₂ = 2 ^ (2 * k) := by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_S₂).toEquiv, hP_card]
          have hPS₂_idx : P_S₂.index = 2 := by
            have hm := P_S₂.card_mul_index; rw [hPS₂_card, hS₂_card, pow_succ] at hm
            exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hm
          have hPS₂_exp : ∀ a : P_S₂, a ^ (2 ^ k) = 1 := fun ⟨a, ha⟩ ↦ Subtype.ext (Subtype.ext (by
            have hx_pow : (⟨a.1, ha⟩ : P) ^ (2 ^ k) = 1 := eP.injective (by
              rw [map_pow, map_one]; apply Multiplicative.toAdd.injective; ext
              · change (2 ^ k : ℕ) • (Multiplicative.toAdd (eP ⟨a.1, ha⟩)).1 = 0
                rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff (ZMod (2 ^ k)) (2 ^ k) _).mpr dvd_rfl,
                  zero_mul]
              · change (2 ^ k : ℕ) • (Multiplicative.toAdd (eP ⟨a.1, ha⟩)).2 = 0
                rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff (ZMod (2 ^ k)) (2 ^ k) _).mpr dvd_rfl,
                  zero_mul])
            exact congrArg (fun p : P ↦ p.1) hx_pow))
          have _ : Group.IsMetacyclic S₂Q :=
            (Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup S₂Q.isPGroup).mp inferInstance
          have htriv := triv_frattini_action_of_metacyclic_index_two S₂Q.isPGroup P_S₂ hk2
            hPS₂_idx hPS₂_card hPS₂_exp
          have hS₂_not_le : ¬ S₂Q.toSubgroup ≤ P := fun hle ↦ by
            have hle_card := Subgroup.card_le_of_le hle
            rw [hS₂_card, hP_card, pow_succ] at hle_card
            have hpos : 0 < 2 ^ (2 * k) := pow_pos (by decide) (2 * k)
            omega
          obtain ⟨s, hsS, hs_nP⟩ : ∃ s ∈ S₂Q.toSubgroup, s ∉ P := by
            by_contra! hall; exact hS₂_not_le hall
          have hconj_eq : (MulAut.mapQuotient (frattini P)) (MulAut.conjNormal (H := P) s) = 1 := by
            have hs_act := DFunLike.congr_fun htriv ⟨s, hsS⟩
            let ePS := Subgroup.subgroupOfEquivOfLe hP_le_S₂
            have hfrat_eq : (frattini P_S₂).map ePS.toMonoidHom = frattini P :=
              (hP_2.of_surjective ePS.symm.toMonoidHom
                ePS.symm.surjective).map_frattini_eq_of_surjective ePS.surjective
            refine MulEquiv.ext fun q ↦ ?_
            obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) q
            let p' : P_S₂ := ePS.symm p
            have hmk_eq : (MulAut.mapQuotient (frattini P_S₂)
                (MulAut.conjNormal (H := P_S₂) ⟨s, hsS⟩)) (p' : P_S₂ ⧸ frattini P_S₂) =
                (p' : P_S₂ ⧸ frattini P_S₂) := by
              have h1 := MulEquiv.congr_fun hs_act (p' : P_S₂ ⧸ frattini P_S₂)
              simpa [MonoidHom.comp_apply] using h1
            rw [MulAut.mapQuotient_mk] at hmk_eq
            change ((MulAut.mapQuotient (frattini P)) (MulAut.conjNormal (H := P) s))
              (p : P ⧸ frattini P) = (p : P ⧸ frattini P)
            rw [MulAut.mapQuotient_mk]
            have hd : (MulAut.conjNormal (H := P_S₂) ⟨s, hsS⟩ p')⁻¹ * p' ∈ frattini P_S₂ :=
              QuotientGroup.eq.mp hmk_eq
            have hd' : (ePS ((MulAut.conjNormal (H := P_S₂) ⟨s, hsS⟩ p')⁻¹ * p')) ∈ frattini P := by
              rw [← hfrat_eq]
              exact Subgroup.mem_map.mpr ⟨_, hd, rfl⟩
            have heq_mul : ePS ((MulAut.conjNormal (H := P_S₂) ⟨s, hsS⟩ p')⁻¹ * p') =
                (MulAut.conjNormal (H := P) s p)⁻¹ * p := by
              rw [map_mul, map_inv, ePS.apply_symm_apply]; apply Subtype.ext; rfl
            rw [heq_mul] at hd'
            exact QuotientGroup.eq.mpr hd'
          let ψU : Q →* MulAut (P ⧸ frattini P) :=
            (MulAut.mapQuotient (frattini P)).comp (MulAut.conjNormal (H := P))
          have hP_le_kerU : P ≤ ψU.ker := fun p hp ↦ MonoidHom.mem_ker.mpr (MulEquiv.ext fun q ↦ by
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) q
            change MulAut.mapQuotient (frattini P) (MulAut.conjNormal p) (x : P ⧸ frattini P) = _
            rw [MulAut.mapQuotient_mk]
            have h1 : (MulAut.conjNormal (H := P) p x)⁻¹ * x ∈ commutator P := by
              have hc : (MulAut.conjNormal (H := P) p x)⁻¹ * x = ⁅(⟨p, hp⟩ : P), x⁻¹⁆ := by
                ext; change (p * x.1 * p⁻¹)⁻¹ * x.1 = p * x.1⁻¹ * p⁻¹ * (x.1⁻¹)⁻¹; group
              rw [hc, _root_.commutator_def]
              exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
            exact QuotientGroup.eq.mpr (hP_2.commutator_le_frattini h1))
          let ψ_bar : U →* MulAut (P ⧸ frattini P) := QuotientGroup.lift P ψU hP_le_kerU
          have hψ_ker : ψ_bar.ker = ⊥ := by
            have hker_2 : IsPGroup 2 ψ_bar.ker := fun ⟨u, hu⟩ ↦ by
              obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective P u
              have h_ker_P : IsPGroup 2 (MulAut.mapQuotient (frattini P)).ker :=
                hP_2.isPGroup_ker_mapQuotient_frattini
              obtain ⟨m, hm⟩ := h_ker_P
                ⟨MulAut.conjNormal q, MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hu)⟩
              have hm' : (MulAut.conjNormal (H := P) q) ^ (2 ^ m) = 1 := congrArg Subtype.val hm
              have hpow_P : q ^ (2 ^ m) ∈ P :=
                hcent_P (Subgroup.mem_centralizer_iff.mpr fun p hp ↦ by
                  have h1 : (MulAut.conjNormal (H := P) q ^ (2 ^ m)) ⟨p, hp⟩ = ⟨p, hp⟩ := by
                    rw [hm', MulAut.one_apply]
                  have h2 : q ^ (2 ^ m) * p * (q ^ (2 ^ m))⁻¹ = p := by
                    have h3 : ((MulAut.conjNormal (H := P) q ^ (2 ^ m)) ⟨p, hp⟩ : Q) = p :=
                      congrArg (fun x : P ↦ x.1) h1
                    rw [← map_pow] at h3
                    exact h3
                  exact (mul_inv_eq_iff_eq_mul.mp h2).symm)
              exact ⟨m, Subtype.ext (by
                change (q : U) ^ (2 ^ m) = 1
                rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hpow_P)⟩
            have _ : ψ_bar.ker.Normal := inferInstance
            exact le_bot_iff.mp (hO2_U ▸ Subgroup.le_pCore_iff_of_normal.mpr hker_2)
          have hsU_ker : (s : U) ∈ ψ_bar.ker := hconj_eq
          rw [hψ_ker, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hsU_ker
          exact hs_nP hsU_ker
        have hP_card : Nat.card P = 4 := by
          rw [Nat.card_congr eP.toEquiv, Nat.card_congr Multiplicative.toAdd,
            Nat.card_prod, Nat.card_zmod, hk_eq1, pow_one]
        have hQ_card : Nat.card Q = 24 := by
          have hm := P.card_mul_index
          rw [Subgroup.index_eq_card, hU6, hP_card] at hm; exact hm.symm
        obtain ⟨eQ⟩ := mulEquiv_perm_fin_four_of_card_twenty_four hQ_card hO3Q_eq P hP_card hcent_P
        exact ⟨eQ, pCore_two_mulEquiv_perm_finFour P rfl eQ⟩
      · right
        have hP_card : Nat.card P = 8 := by
          rw [Nat.card_congr eP.toEquiv, QuaternionGroup.nat_card]
        have hQ_card : Nat.card Q = 48 := by
          have hm := P.card_mul_index
          rw [Subgroup.index_eq_card, hU6, hP_card] at hm; exact hm.symm
        let ZP : Subgroup P := Subgroup.center P
        have hZP_card : Nat.card ZP = 2 := by
          have h_card_q8 : Nat.card (Subgroup.center (QuaternionGroup 2)) = 2 := by
            rw [QuaternionGroup.center_eq_zpowers_a (by decide : 2 ≤ 2)]
            exact (QuaternionGroup.natCard_subgroup_eq_two_iff (by decide : 2 ≠ 0)).mpr rfl
          have hmap_Z : (Subgroup.center P).map eP.toMonoidHom =
              Subgroup.center (QuaternionGroup 2) := by
            ext x; simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
            constructor
            · rintro ⟨a, ha, rfl⟩ y
              obtain ⟨b, rfl⟩ := eP.surjective y
              change eP b * eP a = eP a * eP b
              rw [← map_mul, ← map_mul, ha b]
            · intro hx
              obtain ⟨a, rfl⟩ := eP.surjective x
              exact ⟨a, fun b ↦ eP.injective (by rw [map_mul, map_mul]; exact hx (eP b)), rfl⟩
          rw [Nat.card_congr (ZP.equivMapOfInjective eP.toMonoidHom eP.injective).toEquiv,
            show ZP.map eP.toMonoidHom = Subgroup.center (QuaternionGroup 2) from hmap_Z,
            h_card_q8]
        let Z : Subgroup Q := ZP.map P.subtype
        have _ : ZP.Characteristic := Subgroup.centerCharacteristic
        have _ : Z.Normal := ConjAct.normal_of_characteristic_of_normal
        have hZ_card : Nat.card Z = 2 := by
          rw [Nat.card_congr (ZP.equivMapOfInjective P.subtype P.subtype_injective).symm.toEquiv,
            hZP_card]
        have hZ_le_P : Z ≤ P := fun z ⟨a, _, ha⟩ ↦ ha ▸ a.2
        obtain ⟨α, hα_surj, hα_card, hα_cent, hα_frat, hP_pre⟩ :=
          isPGroup_two_of_pCore_two_mul_index P hP_2 Z hZ_card hZ_le_P hP_card hQ_card eP
            hO3Q_eq hQ_23 rfl rfl
        exact ⟨α, hα_surj, hα_card, hα_cent, hα_frat, hP_pre, ⟨eP⟩⟩
    rcases hP_cases' with ⟨eQ, hPQ_map⟩ | ⟨α, hα_surj, hα_card, hα_cent, hα_frat, hP_pre, ⟨eP⟩⟩
    · let α : Q →* Equiv.Perm (Fin 4) := eQ.toMonoidHom
      have hM₂_pre : M₂.map π = TauCeti.symmetricGroupFourMatchingHom.ker.comap α := by
        rw [hM₂_map]
        ext x; constructor
        · intro hx
          change eQ x ∈ TauCeti.symmetricGroupFourMatchingHom.ker
          rw [← hPQ_map]
          exact ⟨x, hx, rfl⟩
        · intro hx
          change eQ x ∈ TauCeti.symmetricGroupFourMatchingHom.ker at hx
          rw [← hPQ_map, Subgroup.mem_map] at hx
          obtain ⟨y, hy, hyx⟩ := hx
          rwa [← eQ.injective hyx]
      obtain ⟨⟨P₃R, hP₃R_norm⟩, π_R, hπ_R_surj, hπ_R_3, hcompat⟩ :=
        exists_s3_quotient_of_surjective_perm_fin_four M₂ N₃ hM₂_inf
          (Subgroup.isPGroup_pCore 3 G) α eQ.surjective hM₂_pre
      let R := G ⧸ M₂
      have _ : Group.IsSolvable R :=
        Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective M₂)
      have _ : Group.HasMetacyclicSylowSubgroups R := hasMetacyclicSylowSubgroups_quotient M₂
      have hR_lt : Nat.card R < Nat.card G := by
        have hm := M₂.card_mul_index
        rw [Subgroup.index_eq_card] at hm
        have hM₂_gt1 : 1 < Nat.card M₂ := by
          have : Nat.card P = 4 := by
            have hm := TauCeti.symmetricGroupFourMatchingHom.ker.card_mul_index
            have hS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
              rw [Nat.card_eq_fintype_card]; decide
            have hS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
              rw [Nat.card_eq_fintype_card]; decide
            rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr
              TauCeti.symmetricGroupFourMatchingHom_surjective, Subgroup.card_top, hS3, hS4] at hm
            rw [← Nat.card_congr (P.equivMapOfInjective eQ.toMonoidHom eQ.injective).symm.toEquiv,
              hPQ_map]
            omega
          rw [hM₂_card, this]; omega
        nlinarith [Nat.card_pos (α := R)]
      have hR_ndvd3 : ¬ 3 ∣ Nat.card (R ⧸ Subgroup.pCore 3 R) := by
        have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
        have hle : P₃R.toSubgroup ≤ Subgroup.pCore 3 R :=
          Subgroup.le_pCore_iff_of_normal.mpr P₃R.isPGroup
        intro hd3
        have h3_idx : 3 ∣ P₃R.toSubgroup.index := by
          have hdiv := Subgroup.index_dvd_of_le hle
          rw [Subgroup.index_eq_card] at hdiv
          exact hd3.trans hdiv
        exact P₃R.not_dvd_index h3_idx
      have hfG_ker : ((TauCeti.symmetricGroupFourMatchingHom.comp α).comp π).ker =
          π.ker ⊔ (QuotientGroup.mk' M₂).ker := by
        rw [QuotientGroup.ker_mk', QuotientGroup.ker_mk']
        apply le_antisymm
        · intro g hg
          have hgp : π g ∈ P := by
            have hmem : α (π g) ∈ TauCeti.symmetricGroupFourMatchingHom.ker := hg
            rw [← hPQ_map, Subgroup.mem_map] at hmem
            obtain ⟨y, hy, hyq⟩ := hmem
            rwa [← eQ.injective hyq]
          have hgp' : π g ∈ M₂.map π := by rwa [hM₂_map]
          obtain ⟨m, hm, hmp⟩ := Subgroup.mem_map.mp hgp'
          have hgm : g * m⁻¹ ∈ N₃ := (QuotientGroup.eq_one_iff _).mp (by
            rw [← QuotientGroup.mk'_apply, map_mul, map_inv, hmp, mul_inv_cancel])
          rw [show g = (g * m⁻¹) * m by group]
          exact Subgroup.mul_mem_sup hgm hm
        · refine sup_le (fun n hn ↦ ?_) (fun m hm ↦ ?_)
          · change (TauCeti.symmetricGroupFourMatchingHom.comp α) (π n) = 1
            rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).mpr hn, map_one]
          · change α (π m) ∈ TauCeti.symmetricGroupFourMatchingHom.ker
            rw [← hPQ_map]
            have hmem : π m ∈ M₂.map π := Subgroup.mem_map_of_mem π hm
            rw [hM₂_map] at hmem
            exact ⟨π m, hmem, rfl⟩
      have hinf_ker : π.ker ⊓ (QuotientGroup.mk' M₂).ker = ⊥ := by
        rw [QuotientGroup.ker_mk', QuotientGroup.ker_mk', inf_comm]; exact hM₂_inf
      have hfp := fiber_product_equiv π (QuotientGroup.mk' M₂) (QuotientGroup.mk'_surjective N₃)
        (QuotientGroup.mk'_surjective M₂) hinf_ker
        (TauCeti.symmetricGroupFourMatchingHom.comp α) π_R hcompat hfG_ker
      exact ⟨Q, R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, TauCeti.symmetricGroupFourMatchingHom.comp α, π_R, hR_lt, hR_ndvd3,
        hπ_R_surj, hπ_R_3, Or.inl ⟨eQ, rfl⟩, hfp⟩
    · have hM₂_pre : M₂.map π = TauCeti.symmetricGroupFourMatchingHom.ker.comap α :=
        hM₂_map.trans hP_pre
      obtain ⟨⟨P₃R, hP₃R_norm⟩, π_R, hπ_R_surj, hπ_R_3, hcompat⟩ :=
        exists_s3_quotient_of_surjective_perm_fin_four M₂ N₃ hM₂_inf
          (Subgroup.isPGroup_pCore 3 G) α hα_surj hM₂_pre
      let R := G ⧸ M₂
      have _ : Group.IsSolvable R :=
        Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective M₂)
      have _ : Group.HasMetacyclicSylowSubgroups R := hasMetacyclicSylowSubgroups_quotient M₂
      have hR_lt : Nat.card R < Nat.card G := by
        have hm := M₂.card_mul_index
        rw [Subgroup.index_eq_card] at hm
        have hM₂_card8 : Nat.card M₂ = 8 := by
          rw [hM₂_card, Nat.card_congr eP.toEquiv, QuaternionGroup.nat_card]
        nlinarith [Nat.card_pos (α := R)]
      have hR_ndvd3 : ¬ 3 ∣ Nat.card (R ⧸ Subgroup.pCore 3 R) := by
        have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
        have hle : P₃R.toSubgroup ≤ Subgroup.pCore 3 R :=
          Subgroup.le_pCore_iff_of_normal.mpr P₃R.isPGroup
        intro hd3
        have h3_idx : 3 ∣ P₃R.toSubgroup.index := by
          have hdiv := Subgroup.index_dvd_of_le hle
          rw [Subgroup.index_eq_card] at hdiv
          exact hd3.trans hdiv
        exact P₃R.not_dvd_index h3_idx
      have hfG_ker : ((TauCeti.symmetricGroupFourMatchingHom.comp α).comp π).ker =
          π.ker ⊔ (QuotientGroup.mk' M₂).ker := by
        rw [QuotientGroup.ker_mk', QuotientGroup.ker_mk']
        apply le_antisymm
        · intro g hg
          have hgp : π g ∈ P := by rw [hP_pre]; exact hg
          have hgp' : π g ∈ M₂.map π := by rwa [hM₂_map]
          obtain ⟨m, hm, hmp⟩ := Subgroup.mem_map.mp hgp'
          have hgm : g * m⁻¹ ∈ N₃ := (QuotientGroup.eq_one_iff _).mp (by
            rw [← QuotientGroup.mk'_apply, map_mul, map_inv, hmp, mul_inv_cancel])
          rw [show g = (g * m⁻¹) * m by group]
          exact Subgroup.mul_mem_sup hgm hm
        · refine sup_le (fun n hn ↦ ?_) (fun m hm ↦ ?_)
          · change (TauCeti.symmetricGroupFourMatchingHom.comp α) (π n) = 1
            rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).mpr hn, map_one]
          · change α (π m) ∈ TauCeti.symmetricGroupFourMatchingHom.ker
            rw [← Subgroup.mem_comap, ← hP_pre]
            have hmem : π m ∈ M₂.map π := Subgroup.mem_map_of_mem π hm
            rwa [hM₂_map] at hmem
      have hinf_ker : π.ker ⊓ (QuotientGroup.mk' M₂).ker = ⊥ := by
        rw [QuotientGroup.ker_mk', QuotientGroup.ker_mk', inf_comm]; exact hM₂_inf
      have hfp := fiber_product_equiv π (QuotientGroup.mk' M₂) (QuotientGroup.mk'_surjective N₃)
        (QuotientGroup.mk'_surjective M₂) hinf_ker
        (TauCeti.symmetricGroupFourMatchingHom.comp α) π_R hcompat hfG_ker
      exact ⟨Q, R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, TauCeti.symmetricGroupFourMatchingHom.comp α, π_R, hR_lt, hR_ndvd3,
        hπ_R_surj, hπ_R_3, Or.inr ⟨α, hα_surj, hα_card, hα_cent, hα_frat,
          ⟨(MulEquiv.subgroupCongr hP_pre.symm).trans eP⟩, rfl⟩, hfp⟩

end TauCeti.Algebra.SchacherSonnProof
