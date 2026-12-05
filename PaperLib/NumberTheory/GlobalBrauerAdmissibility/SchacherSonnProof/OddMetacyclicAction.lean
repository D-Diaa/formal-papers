module

public import PaperLib.GroupTheory.PGroup.Frattini
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CoprimeActions

import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.Extraspecial
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Coprime Operator Actions on Metacyclic Odd $p$-Groups

This module establishes:
1. `odd_metacyclic_coprime_cases`, classifying coprime operator actions on finite metacyclic odd
   $p$-groups ($p \ge 3$), complementing `two_metacyclic_nontrivial_coprime_cases` in
   `CoprimeActions.lean`.
2. Coprime Frattini-quotient automorphism lemmas for metacyclic $3$-groups
   (`mulAut_frattini_quotient_neg_one_inv`, `mulAut_frattini_quotient_order_three_prod_eq_one`,
   `inv_of_involution_inverting_frattini_quotient`, and
   `isMulCommutative_of_involution_inverting_frattini_quotient`), used to decouple normal $2$- and
   $3$-cores in `{2, 3}`-groups.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.odd_metacyclic_coprime_cases`
- `TauCeti.Algebra.SchacherSonnProof.mulAut_frattini_quotient_neg_one_inv`
- `TauCeti.Algebra.SchacherSonnProof.mulAut_frattini_quotient_order_three_prod_eq_one`
- `TauCeti.Algebra.SchacherSonnProof.inv_of_involution_inverting_frattini_quotient`
- `TauCeti.Algebra.SchacherSonnProof.isMulCommutative_of_involution_inverting_frattini_quotient`
-/

public section

open scoped commutatorElement Pointwise

namespace TauCeti.Algebra.SchacherSonnProof

private lemma dvd_choose_two_of_odd {p : ℕ} (hp : Odd p) : p ∣ p.choose 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_assoc _ (Nat.Odd.sub_odd hp odd_one).two_dvd]
  exact dvd_mul_right p _

private lemma commutatorElement_zpow_left_of_commutator_le_center {G : Type*} [Group G]
    (hc : commutator G ≤ Subgroup.center G) (a b : G) (k : ℤ) :
    ⁅a ^ k, b⁆ = ⁅a, b⁆ ^ k := by
  let φ_b : G →* Subgroup.center G :=
    { toFun := fun x ↦ ⟨⁅x, b⁆, hc (_root_.commutator_def G ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top b))⟩
      map_one' := Subtype.ext (commutatorElement_one_left b)
      map_mul' := fun x₁ x₂ ↦
        Subtype.ext (commutatorElement_mul_left_of_commutator_le_center hc x₁ x₂ b) }
  exact congrArg Subtype.val (map_zpow φ_b a k)

private lemma commutatorElement_zpow_right_of_commutator_le_center {G : Type*} [Group G]
    (hc : commutator G ≤ Subgroup.center G) (a b : G) (k : ℤ) :
    ⁅a, b ^ k⁆ = ⁅a, b⁆ ^ k := by
  let φ_a : G →* Subgroup.center G :=
    { toFun := fun y ↦ ⟨⁅a, y⁆, hc (_root_.commutator_def G ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top y))⟩
      map_one' := Subtype.ext (commutatorElement_one_right a)
      map_mul' := fun y₁ y₂ ↦
        Subtype.ext (commutatorElement_mul_right_of_commutator_le_center hc a y₁ y₂) }
  exact congrArg Subtype.val (map_zpow φ_a b k)

/-- **Coprime automorphism classification for metacyclic odd $p$-groups ($p \ge 3$)**:
for any odd prime $p \ge 3$ and any coprime operator action $\varphi : \Gamma \to \mathrm{Aut}(P)$
on a finite metacyclic $p$-group $P$, either:
- $P$ is cyclic;
- $P$ is commutative and homocyclic `Multiplicative (ZMod (p ^ k) × ZMod (p ^ k))` ($k \ge 1$);
- $P$ is commutative and splits as an internal direct product of two $\Gamma$-invariant cyclic
  subgroups; or
- $P$ is non-abelian and admits a cyclic-by-cyclic semidirect cover
  `Multiplicative (ZMod (p ^ m)) ⋊[ψ] (Multiplicative (ZMod (p ^ (m + n))) × Γ)`
  `→* P ⋊[φ] Γ` compatible with projection onto $\Gamma$. -/
theorem odd_metacyclic_coprime_cases {P Γ : Type*} [Group P] [Group Γ]
    [Finite P] [Finite Γ] {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hP : IsPGroup p P) [Group.IsMetacyclic P]
    (φ : Γ →* MulAut P) (hcop : Nat.Coprime (Nat.card Γ) p) :
    IsCyclic P ∨
      (IsMulCommutative P ∧
        ∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))) ∨
      (IsMulCommutative P ∧
        ∃ A B : Subgroup P, IsCyclic A ∧ IsCyclic B ∧
          (∀ γ : Γ, A.map (φ γ).toMonoidHom = A) ∧
          (∀ γ : Γ, B.map (φ γ).toMonoidHom = B) ∧ A ⊓ B = ⊥ ∧ A ⊔ B = ⊤) ∨
      (∃ (m n : ℕ)
        (ψ : (Multiplicative (ZMod (p ^ (m + n))) × Γ) →*
          MulAut (Multiplicative (ZMod (p ^ m))))
        (π : Multiplicative (ZMod (p ^ m)) ⋊[ψ] (Multiplicative (ZMod (p ^ (m + n))) × Γ) →*
          P ⋊[φ] Γ),
        Function.Surjective π ∧
          SemidirectProduct.rightHom.comp π =
            (MonoidHom.snd (Multiplicative (ZMod (p ^ (m + n)))) Γ).comp
              SemidirectProduct.rightHom) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  by_cases hcomm : IsMulCommutative P
  · rcases coprime_abelian_metacyclic_cases hp hP φ hcop with
      hcyc | hk_homo | ⟨_, _, _, _, _, A, B, _, _, _, _, _, hA_cyc, hB_cyc, hA_inv, hB_inv,
        hinf, hsup⟩
    · exact Or.inl hcyc
    · exact Or.inr (Or.inl ⟨hcomm, hk_homo⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hcomm, A, B, hA_cyc, hB_cyc, hA_inv, hB_inv, hinf, hsup⟩))
  · right; right; right
    let D : Subgroup P := commutator P
    have _ : IsCyclic D := Group.IsMetacyclic.isCyclic_commutator P
    have hD_inv : ∀ γ : Γ, D.map (φ γ).toMonoidHom = D :=
      fun γ ↦ characteristic_map_eq D (φ γ)
    let φAb : Γ →* MulAut (P ⧸ D) := invariantQuotientAut φ D hD_inv
    have _ : IsMulCommutative (P ⧸ D) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
    have _ : Group.IsMetacyclic (P ⧸ D) :=
      Group.IsMetacyclic.of_surjective (QuotientGroup.mk' D) (QuotientGroup.mk'_surjective D)
    have hAb_not_cyc : ¬ IsCyclic (P ⧸ D) := fun _ ↦ by
      let πΦ : (P ⧸ D) →* (P ⧸ frattini P) :=
        QuotientGroup.map D (frattini P) (MonoidHom.id P) (by simpa using hP.commutator_le_frattini)
      have hπΦ_surj : Function.Surjective πΦ := fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) q
        exact ⟨QuotientGroup.mk' D x, rfl⟩
      have _ : IsCyclic (P ⧸ frattini P) := isCyclic_of_surjective πΦ hπΦ_surj
      have hrank1 : Group.rank (P ⧸ frattini P) ≤ 1 :=
        Group.isCyclic_iff_rank_le_one.mp inferInstance
      rw [Group.rank_quotient_frattini] at hrank1
      have _ : IsCyclic P := Group.isCyclic_iff_rank_le_one.mpr hrank1
      exact hcomm ⟨⟨IsCyclic.commGroup.mul_comm⟩⟩
    obtain ⟨K, hK_norm, hK_inv, hKD, hDK_card⟩ :=
      exists_characteristic_le_commutator_card_quotient_prime hP hcomm
    have _ := hK_norm
    let Q := P ⧸ K
    have hQ_p : IsPGroup p Q := hP.to_quotient K
    have _ : Group.IsMetacyclic Q :=
      Group.IsMetacyclic.of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
    let φQ : Γ →* MulAut Q := invariantQuotientAut φ K (fun γ ↦ hK_inv (φ γ))
    have hDQ_eq : commutator Q = D.map (QuotientGroup.mk' K) :=
      (map_commutator_surjective (QuotientGroup.mk'_surjective K)).symm
    have hcard_DQ : Nat.card (commutator Q) = p := by
      rw [hDQ_eq]
      let fDK : D →* Q := (QuotientGroup.mk' K).comp D.subtype
      have hker_fDK : K.subgroupOf D = fDK.ker := by
        ext x; rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
        exact (QuotientGroup.eq_one_iff x.1).symm
      have hrange_fDK : fDK.range = D.map (QuotientGroup.mk' K) := by
        ext q; rw [MonoidHom.mem_range, Subgroup.mem_map]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩,
          fun ⟨x, hxD, hxq⟩ ↦ ⟨⟨x, hxD⟩, hxq⟩⟩
      let eDK : (D ⧸ K.subgroupOf D) ≃* D.map (QuotientGroup.mk' K) :=
        (QuotientGroup.quotientMulEquivOfEq hker_fDK).trans
          ((QuotientGroup.quotientKerEquivRange fDK).trans (MulEquiv.subgroupCongr hrange_fDK))
      rw [← Nat.card_congr eDK.toEquiv, hDK_card]
    have hDQ_center : commutator Q ≤ Subgroup.center Q :=
      normal_le_center_of_card_eq_prime hQ_p (commutator Q) hcard_DQ
    have hcomm_p_one : ∀ x y : Q, ⁅x, y⁆ ^ p = 1 := fun x y ↦
      congrArg Subtype.val (hcard_DQ ▸ pow_card_eq_one' (x := (⟨⁅x, y⁆,
        _root_.commutator_def Q ▸
          Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ :
          commutator Q)))
    have hmul_pow_p : ∀ x y : Q, (x * y) ^ p = x ^ p * y ^ p := fun x y ↦ by
      rw [mul_pow_eq_of_commutator_le_center hDQ_center]
      obtain ⟨c, hc⟩ := dvd_choose_two_of_odd hodd
      rw [hc, pow_mul, hcomm_p_one, one_pow, mul_one]
    have hmul_pow_ps : ∀ (s : ℕ), 1 ≤ s →
        ∀ x y : Q, (x * y) ^ (p ^ s) = x ^ (p ^ s) * y ^ (p ^ s) := by
      intro s hs
      induction s with
      | zero => omega
      | succ s ih =>
        rcases eq_zero_or_pos s with rfl | hs_pos
        · simpa using hmul_pow_p
        · intro x y; rw [pow_succ', pow_mul, pow_mul, pow_mul, hmul_pow_p, ih hs_pos]
    let πQD : Q →* (P ⧸ D) := QuotientGroup.map K D (MonoidHom.id P) (by simpa using hKD)
    have hπQD_ker : πQD.ker = commutator Q := by
      ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K q
      rw [MonoidHom.mem_ker, hDQ_eq]
      change QuotientGroup.mk' D x = 1 ↔ QuotientGroup.mk' K x ∈ D.map (QuotientGroup.mk' K)
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_map]
      refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
      rintro ⟨d, hd, hd_eq⟩
      have hd_eq' : QuotientGroup.mk (s := K) d = QuotientGroup.mk (s := K) x := hd_eq
      have hd' : d * (d⁻¹ * x) ∈ D := mul_mem hd (hKD (QuotientGroup.eq.mp hd_eq'))
      simpa using hd'
    have finish_from_split :
        ∀ (eA eB : ℕ), 1 ≤ eA → 1 ≤ eB →
          ∀ (bar_a : P ⧸ D) (QA QB : Subgroup (P ⧸ D)),
          QA = Subgroup.zpowers bar_a → Nat.card QA = p ^ eA → Nat.card QB = p ^ eB →
          IsCyclic QB →
          (∀ γ : Γ, QA.map (φAb γ).toMonoidHom = QA) →
          (∀ γ : Γ, QB.map (φAb γ).toMonoidHom = QB) →
          QA ⊓ QB = ⊥ → QA ⊔ QB = ⊤ →
          (∃ a_P : P, QuotientGroup.mk' D a_P = bar_a ∧
            (QuotientGroup.mk' K a_P) ^ (p ^ eA) ≠ 1) →
          ∃ (m n : ℕ)
            (ψ : (Multiplicative (ZMod (p ^ (m + n))) × Γ) →*
              MulAut (Multiplicative (ZMod (p ^ m))))
            (π : Multiplicative (ZMod (p ^ m)) ⋊[ψ]
              (Multiplicative (ZMod (p ^ (m + n))) × Γ) →* P ⋊[φ] Γ),
            Function.Surjective π ∧
              SemidirectProduct.rightHom.comp π =
                (MonoidHom.snd (Multiplicative (ZMod (p ^ (m + n)))) Γ).comp
                  SemidirectProduct.rightHom := by
      intro eA eB heA1 heB1 bar_a QA QB hQA_eq hcardQA hcardQB hQB_cyc
        hQA_inv hQB_inv hQ_inf hQ_sup ⟨a_P, ha_P_bar, hqA_pow_ne⟩
      let qA : Q := QuotientGroup.mk' K a_P
      let AP : Subgroup P := QA.comap (QuotientGroup.mk' D)
      have _ : AP.Normal := Subgroup.Normal.comap inferInstance (QuotientGroup.mk' D)
      have hD_le_AP : D ≤ AP := fun d hd ↦ by
        rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff d).mpr hd]
        exact one_mem QA
      have ha_pow_memD : a_P ^ (p ^ eA) ∈ D := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' D (a_P ^ (p ^ eA)) = 1
        rw [map_pow, ha_P_bar]
        exact congrArg Subtype.val
          (hcardQA ▸ pow_card_eq_one'
            (x := (⟨bar_a, hQA_eq ▸ Subgroup.mem_zpowers bar_a⟩ : QA)))
      have hD_le_zpow : D ≤ Subgroup.zpowers a_P := by
        let d₀ : D := ⟨a_P ^ (p ^ eA), ha_pow_memD⟩
        have hKD_idx : (K.subgroupOf D).index = p :=
          (K.subgroupOf D).index_eq_card.trans hDK_card
        have hKD_coatom : IsCoatom (K.subgroupOf D) :=
          Subgroup.isCoatom_of_index_prime (hKD_idx.symm ▸ hp)
        have hΦD_le : frattini D ≤ K.subgroupOf D := frattini_le_coatom hKD_coatom
        have hΦD_eq : frattini D = K.subgroupOf D := by
          have hrankD : Group.rank D ≤ 1 := Group.isCyclic_iff_rank_le_one.mp inferInstance
          have hidxΦ : (frattini D).index = p ^ Group.rank D :=
            (hP.to_subgroup D).index_frattini_eq_pow_rank
          have hle_idx : (frattini D).index ≤ (K.subgroupOf D).index := by
            rw [hidxΦ, hKD_idx]
            simpa using Nat.pow_le_pow_right hp.pos hrankD
          have hmulΦ := (frattini D).card_mul_index
          have hmulKD := (K.subgroupOf D).card_mul_index
          have hpos_idx : 0 < (K.subgroupOf D).index := by rw [hKD_idx]; exact hp.pos
          exact Subgroup.eq_of_le_of_card_ge hΦD_le (by nlinarith)
        have hd₀_not_Φ : d₀ ∉ frattini D := fun hmemΦ ↦
          hqA_pow_ne (by
            rw [← map_pow, QuotientGroup.mk'_apply]
            exact (QuotientGroup.eq_one_iff (a_P ^ (p ^ eA))).mpr
              (Subgroup.mem_subgroupOf.mp (hΦD_eq ▸ hmemΦ)))
        have htop_D : Subgroup.zpowers d₀ = ⊤ := by
          by_contra hne_top
          obtain ⟨M_D, hcoatom_MD, hle_MD⟩ :=
            (IsCoatomic.eq_top_or_exists_le_coatom (Subgroup.zpowers d₀)).resolve_left hne_top
          have hΦD_le_MD : frattini D ≤ M_D := frattini_le_coatom hcoatom_MD
          have hMD_idx : M_D.index = p :=
            ((hP.to_subgroup D).normal_and_index_eq_prime_of_isCoatom hcoatom_MD).2
          have hMD_eq_ΦD : M_D = frattini D := by
            have hrankD : Group.rank D ≤ 1 := Group.isCyclic_iff_rank_le_one.mp inferInstance
            have hidxΦ : (frattini D).index = p ^ Group.rank D :=
              (hP.to_subgroup D).index_frattini_eq_pow_rank
            have hle_idx : (frattini D).index ≤ M_D.index := by
              rw [hidxΦ, hMD_idx]; simpa using Nat.pow_le_pow_right hp.pos hrankD
            have hmulΦ := (frattini D).card_mul_index
            have hmulMD := M_D.card_mul_index
            have hpos_idx : 0 < M_D.index := by rw [hMD_idx]; exact hp.pos
            exact (Subgroup.eq_of_le_of_card_ge hΦD_le_MD (by nlinarith)).symm
          exact hd₀_not_Φ (hMD_eq_ΦD ▸ hle_MD (Subgroup.mem_zpowers d₀))
        intro d hd
        obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp
          (htop_D ▸ Subgroup.mem_top (⟨d, hd⟩ : D))
        have hval : (a_P ^ (p ^ eA)) ^ t = d := congrArg Subtype.val ht
        rw [← zpow_natCast, ← zpow_mul] at hval
        exact ⟨(p ^ eA : ℤ) * t, hval⟩
      have hAP_eq_zpow : AP = Subgroup.zpowers a_P := by
        refine le_antisymm (fun x hx ↦ ?_) ?_
        · have hx' : QuotientGroup.mk' D x ∈ Subgroup.zpowers bar_a := hQA_eq ▸ hx
          obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hx'
          rw [← ha_P_bar, ← map_zpow] at ht
          have hprod : a_P ^ t * ((a_P ^ t)⁻¹ * x) ∈ Subgroup.zpowers a_P :=
            mul_mem (Subgroup.zpow_mem_zpowers a_P t) (hD_le_zpow (QuotientGroup.eq.mp ht))
          simpa using hprod
        · rw [Subgroup.zpowers_le, Subgroup.mem_comap, QuotientGroup.mk'_apply,
            show QuotientGroup.mk a_P = bar_a from ha_P_bar, hQA_eq]
          exact Subgroup.mem_zpowers bar_a
      have hAP_cyc : IsCyclic AP := hAP_eq_zpow ▸ inferInstance
      have hAP_inv : ∀ γ : Γ, AP.map (φ γ).toMonoidHom = AP := fun γ ↦ by
        ext y; rw [Subgroup.mem_map]; refine ⟨?_, ?_⟩
        · rintro ⟨x, hx, rfl⟩
          rw [Subgroup.mem_comap]; change φAb γ (QuotientGroup.mk' D x) ∈ QA
          exact hQA_inv γ ▸ ⟨QuotientGroup.mk' D x, hx, rfl⟩
        · intro hy; refine ⟨(φ γ).symm y, ?_, (φ γ).apply_symm_apply y⟩
          rw [Subgroup.mem_comap]
          have hsymm : (φ γ).symm = φ γ⁻¹ := by rw [map_inv]; rfl
          have hmk1 : QuotientGroup.mk' D ((φ γ).symm y) =
              φAb γ⁻¹ (QuotientGroup.mk' D y) := by
            rw [hsymm]; rfl
          rw [hmk1]
          exact hQA_inv γ⁻¹ ▸ ⟨QuotientGroup.mk' D y, hy, rfl⟩
      obtain ⟨bar_b_sub, hbarb_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hQB_cyc
      let bar_b : P ⧸ D := bar_b_sub.1
      obtain ⟨b_P, hb_P_bar⟩ := QuotientGroup.mk'_surjective D bar_b
      let qB : Q := QuotientGroup.mk' K b_P
      have hQ_gen : Subgroup.closure ({qA, qB} : Set Q) = ⊤ := by
        rw [Subgroup.closure_eq_top_iff_quotient_frattini, eq_top_iff]; intro v _
        obtain ⟨q_el, rfl⟩ := QuotientGroup.mk'_surjective (frattini Q) v
        have hπ_mem : πQD q_el ∈ (QA : Set (P ⧸ D)) * (QB : Set (P ⧸ D)) := by
          rw [(Subgroup.normal_mul QA QB).symm, hQ_sup]; trivial
        obtain ⟨ua, hua, ub, hub, hu_eq⟩ := Set.mem_mul.mp hπ_mem
        obtain ⟨ka, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hQA_eq ▸ hua)
        obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp
          (hbarb_gen ▸ Subgroup.mem_top (⟨ub, hub⟩ : QB))
        have hub_eq : bar_b ^ kb = ub := congrArg Subtype.val hkb
        subst hub_eq
        have hπ_prod : πQD (qA ^ ka * qB ^ kb) = πQD q_el := by
          rw [map_mul, map_zpow, map_zpow]
          have hπA : πQD qA = bar_a := ha_P_bar
          have hπB : πQD qB = bar_b := hb_P_bar
          rw [hπA, hπB, hu_eq]
        have hmem_ΦQ : (qA ^ ka * qB ^ kb)⁻¹ * q_el ∈ frattini Q :=
          hQ_p.commutator_le_frattini (by
            rw [← hπQD_ker, MonoidHom.mem_ker, map_mul, map_inv, hπ_prod, inv_mul_cancel])
        have hmk_eq : QuotientGroup.mk' (frattini Q) (qA ^ ka * qB ^ kb) =
            QuotientGroup.mk' (frattini Q) q_el := QuotientGroup.eq.mpr hmem_ΦQ
        rw [← hmk_eq, map_mul, map_zpow, map_zpow]
        exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) ka)
          (zpow_mem (Subgroup.subset_closure (by simp)) kb)
      have hcomm_ne_one : ⁅qA, qB⁆ ≠ 1 := fun h1 ↦ by
        have hc_AB : Commute qA qB := commutatorElement_eq_one_iff_mul_comm.mp h1
        have hQ_comm : IsMulCommutative Q := by
          have hc_set : ∀ x ∈ Subgroup.closure ({qA, qB} : Set Q),
              ∀ y ∈ Subgroup.closure ({qA, qB} : Set Q), Commute x y := fun x hx y hy ↦ by
            induction hx using Subgroup.closure_induction with
            | mem u hu =>
              induction hy using Subgroup.closure_induction with
              | mem v hv =>
                rcases Set.mem_insert_iff.mp hu with rfl | hu' <;>
                  rcases Set.mem_insert_iff.mp hv with rfl | hv'
                · rfl
                · rw [Set.mem_singleton_iff.mp hv']; exact hc_AB
                · rw [Set.mem_singleton_iff.mp hu']; exact hc_AB.symm
                · rw [Set.mem_singleton_iff.mp hu', Set.mem_singleton_iff.mp hv']
              | one => exact Commute.one_right u
              | mul _ _ _ _ ih1 ih2 => exact ih1.mul_right ih2
              | inv _ _ ih => exact ih.inv_right
            | one => exact Commute.one_left y
            | mul _ _ _ _ ih1 ih2 => exact ih1.mul_left ih2
            | inv _ _ ih => exact ih.inv_left
          exact ⟨⟨fun x y ↦ hc_set x (hQ_gen ▸ Subgroup.mem_top x)
            y (hQ_gen ▸ Subgroup.mem_top y)⟩⟩
        rw [commutator_eq_bot_of_comm, Subgroup.card_bot] at hcard_DQ
        exact hp.ne_one hcard_DQ.symm
      have hQB_triv : ∀ γ : Γ, invariantSubgroupAut φAb QB hQB_inv γ = 1 := by
        have hQB_p : IsPGroup p QB := (hP.to_quotient D).to_subgroup QB
        have hQA_p : IsPGroup p QA := (hP.to_quotient D).to_subgroup QA
        intro γ
        have hcop_γB : (orderOf (invariantSubgroupAut φAb QB hQB_inv γ)).Coprime p :=
          hcop.coprime_dvd_left
            ((orderOf_map_dvd (invariantSubgroupAut φAb QB hQB_inv) γ).trans
              (orderOf_dvd_natCard γ))
        refine hQB_p.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime ?_ hcop_γB
        rw [MulAut.mem_ker_mapQuotient_iff]
        let bar_a_sub : QA := ⟨bar_a, hQA_eq ▸ Subgroup.mem_zpowers bar_a⟩
        have hbara_gen : Subgroup.zpowers bar_a_sub = ⊤ := by
          rw [eq_top_iff]; rintro ⟨y, hy⟩ _
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hQA_eq ▸ hy)
          exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩
        obtain ⟨rA_int, hrA_int⟩ := Subgroup.mem_zpowers_iff.mp
          (hbara_gen ▸ Subgroup.mem_top (invariantSubgroupAut φAb QA hQA_inv γ bar_a_sub))
        obtain ⟨rB_int, hrB_int⟩ := Subgroup.mem_zpowers_iff.mp
          (hbarb_gen ▸ Subgroup.mem_top (invariantSubgroupAut φAb QB hQB_inv γ bar_b_sub))
        have _ : NeZero (p ^ eA) := ⟨(pow_pos hp.pos eA).ne'⟩
        have _ : NeZero (p ^ eB) := ⟨(pow_pos hp.pos eB).ne'⟩
        let rA : ℕ := (rA_int : ZMod (p ^ eA)).val
        let rB : ℕ := (rB_int : ZMod (p ^ eB)).val
        have hbara_pow_eA : bar_a_sub ^ (p ^ eA) = 1 := hcardQA ▸ pow_card_eq_one'
        have hbarb_pow_eB : bar_b_sub ^ (p ^ eB) = 1 := hcardQB ▸ pow_card_eq_one'
        have hrA_eq : invariantSubgroupAut φAb QA hQA_inv γ bar_a_sub = bar_a_sub ^ rA := by
          rw [← hrA_int]
          obtain ⟨t, ht⟩ :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd (rA_int - rA) (p ^ eA)).mp (by simp [rA])
          have hsub : bar_a_sub ^ (rA_int - (rA : ℤ)) = 1 := by
            rw [ht, zpow_mul, zpow_natCast, hbara_pow_eA, one_zpow]
          rw [zpow_sub, zpow_natCast, mul_inv_eq_one] at hsub
          exact hsub
        have hrB_eq : invariantSubgroupAut φAb QB hQB_inv γ bar_b_sub = bar_b_sub ^ rB := by
          rw [← hrB_int]
          obtain ⟨t, ht⟩ :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd (rB_int - rB) (p ^ eB)).mp (by simp [rB])
          have hsub : bar_b_sub ^ (rB_int - (rB : ℤ)) = 1 := by
            rw [ht, zpow_mul, zpow_natCast, hbarb_pow_eB, one_zpow]
          rw [zpow_sub, zpow_natCast, mul_inv_eq_one] at hsub
          exact hsub
        have hnot_rA : ¬ p ∣ rA := fun hd ↦ by
          obtain ⟨t, ht⟩ := hd
          have hgen_pow : (bar_a_sub ^ rA) ^ (p ^ (eA - 1)) = 1 := by
            have he_split : p ^ eA = p * p ^ (eA - 1) := by rw [← pow_succ']; congr 1; omega
            rw [← pow_mul, ht, mul_assoc, mul_comm t, ← mul_assoc, ← he_split, pow_mul,
              hbara_pow_eA, one_pow]
          rw [← hrA_eq, ← map_pow] at hgen_pow
          have h1 : bar_a_sub ^ (p ^ (eA - 1)) = 1 :=
            (invariantSubgroupAut φAb QA hQA_inv γ).injective (hgen_pow.trans (map_one _).symm)
          have hord : orderOf bar_a_sub = p ^ eA := by
            rw [← Nat.card_zpowers, hbara_gen, Subgroup.card_top, hcardQA]
          have hdvd := orderOf_dvd_of_pow_eq_one h1
          rw [hord] at hdvd
          have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
          have hlt : p ^ (eA - 1) < p ^ eA :=
            Nat.pow_lt_pow_right hp.one_lt (by omega)
          omega
        have hπ_φqA : πQD (φQ γ qA) = bar_a ^ rA := by
          change QuotientGroup.mk' D (φ γ a_P) = bar_a ^ rA
          have hmk1 : QuotientGroup.mk' D (φ γ a_P) = φAb γ (QuotientGroup.mk' D a_P) := rfl
          rw [hmk1, ha_P_bar]
          exact congrArg Subtype.val hrA_eq
        have hπ_φqB : πQD (φQ γ qB) = bar_b ^ rB := by
          change QuotientGroup.mk' D (φ γ b_P) = bar_b ^ rB
          have hmk1 : QuotientGroup.mk' D (φ γ b_P) = φAb γ (QuotientGroup.mk' D b_P) := rfl
          rw [hmk1, hb_P_bar]
          exact congrArg Subtype.val hrB_eq
        have hdA_mem : (qA ^ rA)⁻¹ * φQ γ qA ∈ commutator Q := by
          rw [← hπQD_ker, MonoidHom.mem_ker, map_mul, map_inv, map_pow,
            show πQD qA = bar_a from ha_P_bar, hπ_φqA, inv_mul_cancel]
        have hdB_mem : (qB ^ rB)⁻¹ * φQ γ qB ∈ commutator Q := by
          rw [← hπQD_ker, MonoidHom.mem_ker, map_mul, map_inv, map_pow,
            show πQD qB = bar_b from hb_P_bar, hπ_φqB, inv_mul_cancel]
        let dA : Q := (qA ^ rA)⁻¹ * φQ γ qA
        let dB : Q := (qB ^ rB)⁻¹ * φQ γ qB
        have hφqA : φQ γ qA = qA ^ rA * dA := by simp [dA]
        have hφqB : φQ γ qB = qB ^ rB * dB := by simp [dB]
        have hdA_Z : dA ∈ Subgroup.center Q := hDQ_center hdA_mem
        have hdB_Z : dB ∈ Subgroup.center Q := hDQ_center hdB_mem
        have hφ_comm : φQ γ ⁅qA, qB⁆ = ⁅qA, qB⁆ ^ (rA * rB) := by
          have h1 : ⁅qA ^ rA * dA, qB ^ rB * dB⁆ = ⁅qA ^ rA, qB ^ rB⁆ := by
            rw [commutatorElement_def, commutatorElement_def]
            have hcA1 : dA * qB ^ rB = qB ^ rB * dA := (Subgroup.mem_center_iff.mp hdA_Z _).symm
            have hcB1 : ∀ g : Q, dB * g = g * dB := fun g ↦
              (Subgroup.mem_center_iff.mp hdB_Z g).symm
            calc (qA ^ rA * dA) * (qB ^ rB * dB) * (qA ^ rA * dA)⁻¹ * (qB ^ rB * dB)⁻¹
                = qA ^ rA * (dA * qB ^ rB) * (dB * (dA⁻¹ * (qA ^ rA)⁻¹)) * dB⁻¹ *
                    (qB ^ rB)⁻¹ := by group
              _ = qA ^ rA * qB ^ rB * (dA * dA⁻¹) * (qA ^ rA)⁻¹ * (dB * dB⁻¹) *
                    (qB ^ rB)⁻¹ := by rw [hcA1, hcB1 (dA⁻¹ * (qA ^ rA)⁻¹)]; group
              _ = qA ^ rA * qB ^ rB * (qA ^ rA)⁻¹ * (qB ^ rB)⁻¹ := by group
          rw [map_commutatorElement, hφqA, hφqB, h1,
            commutatorElement_pow_left_of_commutator_le_center hDQ_center,
            commutatorElement_pow_right_of_commutator_le_center hDQ_center, ← pow_mul,
            mul_comm rB rA]
        let cSub : commutator Q := ⟨⁅qA, qB⁆, _root_.commutator_def Q ▸
          Subgroup.commutator_mem_commutator (Subgroup.mem_top qA) (Subgroup.mem_top qB)⟩
        have hc_ord : orderOf cSub = p := by
          rcases hp.eq_one_or_self_of_dvd _ (hcard_DQ ▸ orderOf_dvd_natCard cSub) with h1 | hp'
          · exact (hcomm_ne_one (congrArg Subtype.val (orderOf_eq_one_iff.mp h1))).elim
          · exact hp'
        have hc_top : Subgroup.zpowers cSub = ⊤ :=
          Subgroup.eq_top_of_card_eq _ ((Nat.card_zpowers cSub).trans (hc_ord.trans hcard_DQ.symm))
        let z₀ : Q := qA ^ (p ^ eA)
        have hz₀_mem : z₀ ∈ commutator Q := by
          rw [← hπQD_ker, MonoidHom.mem_ker, map_pow, show πQD qA = bar_a from ha_P_bar]
          exact congrArg Subtype.val hbara_pow_eA
        obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp
          (hc_top ▸ Subgroup.mem_top (⟨z₀, hz₀_mem⟩ : commutator Q))
        have hz₀_eq : ⁅qA, qB⁆ ^ s = z₀ := congrArg Subtype.val hs
        have hway1 : φQ γ z₀ = z₀ ^ (rA * rB) := by
          rw [← hz₀_eq, map_zpow, hφ_comm, ← zpow_natCast, ← zpow_mul,
            mul_comm ((rA * rB : ℕ) : ℤ) s, zpow_mul, zpow_natCast]
        have hdA_pow : dA ^ (p ^ eA) = 1 := by
          have hdAp : dA ^ p = 1 := congrArg Subtype.val
            (hcard_DQ ▸ pow_card_eq_one' (x := (⟨dA, hdA_mem⟩ : commutator Q)))
          have heA_split : p ^ eA = p * p ^ (eA - 1) := by rw [← pow_succ']; congr 1; omega
          rw [heA_split, pow_mul, hdAp, one_pow]
        have hway2 : φQ γ z₀ = z₀ ^ rA := by
          have hc_qd : Commute (qA ^ rA) dA := Subgroup.mem_center_iff.mp hdA_Z (qA ^ rA)
          have hz₀_val : z₀ = qA ^ (p ^ eA) := rfl
          conv_lhs =>
            rw [hz₀_val, map_pow, hφqA, hc_qd.mul_pow, hdA_pow, mul_one, ← pow_mul,
              mul_comm rA, pow_mul]
        have hz₀_pow_eq : z₀ ^ (rA * rB) = z₀ ^ rA := hway1.symm.trans hway2
        have hz₀_p : z₀ ^ p = 1 := congrArg Subtype.val
          (hcard_DQ ▸ pow_card_eq_one' (x := (⟨z₀, hz₀_mem⟩ : commutator Q)))
        have hz₀_ord : orderOf z₀ = p := by
          rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hz₀_p) with h1 | hp'
          · exact (hqA_pow_ne (orderOf_eq_one_iff.mp h1)).elim
          · exact hp'
        have hrB_pos : 1 ≤ rB := by
          rcases Nat.eq_zero_or_pos rB with hrB0 | hrBpos
          · exfalso; rw [hrB0, mul_zero, pow_zero] at hz₀_pow_eq
            exact hnot_rA (hz₀_ord ▸ orderOf_dvd_of_pow_eq_one hz₀_pow_eq.symm)
          · exact hrBpos
        have hdvd_diff : p ∣ rA * rB - rA := by
          have hle_mul : rA ≤ rA * rB := Nat.le_mul_of_pos_right rA hrB_pos
          have hz_sub : z₀ ^ (rA * rB - rA) = 1 := by
            rw [← Nat.sub_add_cancel hle_mul, pow_add] at hz₀_pow_eq
            conv_rhs at hz₀_pow_eq => rw [← one_mul (z₀ ^ rA)]
            exact mul_right_cancel hz₀_pow_eq
          exact hz₀_ord ▸ orderOf_dvd_of_pow_eq_one hz_sub
        have hdvd_rB1 : p ∣ rB - 1 := by
          have hfac : rA * rB - rA = rA * (rB - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          rw [hfac] at hdvd_diff
          exact (hp.dvd_mul.mp hdvd_diff).resolve_left hnot_rA
        have hgen_frat :
            (invariantSubgroupAut φAb QB hQB_inv γ bar_b_sub : QB)⁻¹ * bar_b_sub ∈
              frattini QB := by
          rw [hrB_eq]; obtain ⟨t, ht⟩ := hdvd_rB1
          have hbar_split : (bar_b_sub ^ rB)⁻¹ * bar_b_sub = (bar_b_sub ^ p)⁻¹ ^ t := by
            have hrB_eq1 : rB = p * t + 1 := by omega
            rw [hrB_eq1, pow_succ', mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
              ← inv_pow, ← inv_pow, ← pow_mul, mul_comm p t]
          rw [hbar_split]
          have hpow_p : bar_b_sub ^ p ∈ frattini QB := by
            rw [← QuotientGroup.eq_one_iff]
            change (QuotientGroup.mk (s := frattini QB) bar_b_sub) ^ p = 1
            exact hQB_p.mk_quotient_frattini_pow_eq_one bar_b_sub
          exact Subgroup.pow_mem (frattini QB) (Subgroup.inv_mem (frattini QB) hpow_p) t
        have hmk_bar : QuotientGroup.mk (s := frattini QB)
            (invariantSubgroupAut φAb QB hQB_inv γ bar_b_sub) =
            QuotientGroup.mk (s := frattini QB) bar_b_sub :=
          QuotientGroup.eq.mpr hgen_frat
        intro qb; obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp
          (hbarb_gen ▸ Subgroup.mem_top qb)
        rw [← hkb]
        change QuotientGroup.mk (s := frattini QB)
            (invariantSubgroupAut φAb QB hQB_inv γ (bar_b_sub ^ kb)) =
          QuotientGroup.mk (s := frattini QB) (bar_b_sub ^ kb)
        rw [map_zpow, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, hmk_bar]
      have hfix_bar_b : ∀ γ : Γ, (φ γ b_P : P ⧸ AP) = (b_P : P ⧸ AP) := fun γ ↦ by
        have hb_fix_QB : invariantSubgroupAut φAb QB hQB_inv γ bar_b_sub = bar_b_sub := by
          rw [hQB_triv γ, MulAut.one_apply]
        have hb_fix_Ab : QuotientGroup.mk' D (φ γ b_P) = QuotientGroup.mk' D b_P := by
          have h1 : φAb γ bar_b = bar_b := congrArg Subtype.val hb_fix_QB
          have h2 : QuotientGroup.mk' D (φ γ b_P) = φAb γ (QuotientGroup.mk' D b_P) := rfl
          rw [h2, hb_P_bar, h1]
        exact QuotientGroup.eq.mpr (hD_le_AP (QuotientGroup.eq.mp hb_fix_Ab))
      obtain ⟨mA, hmA⟩ := IsPGroup.iff_card.mp (hP.to_subgroup AP)
      have hcop_AP : Nat.Coprime (Nat.card Γ) (Nat.card AP) := hmA ▸ hcop.pow_right mA
      have _ : IsMulCommutative AP := ⟨⟨IsCyclic.commGroup.mul_comm⟩⟩
      obtain ⟨b_fix, hb_coset, hb_fix_pt⟩ :=
        exists_fixed_lift_of_comm φ AP hAP_inv hcop_AP b_P hfix_bar_b
      have hb_gen_PQ : Subgroup.zpowers (b_fix : P ⧸ AP) = ⊤ := by
        rw [hb_coset, eq_top_iff]; intro q _
        obtain ⟨x_q, rfl⟩ := QuotientGroup.mk'_surjective AP q
        let πPQ : (P ⧸ D) →* (P ⧸ AP) :=
          QuotientGroup.map D AP (MonoidHom.id P) (by simpa using hD_le_AP)
        have hq_mul : QuotientGroup.mk' D x_q ∈
            (QA : Set (P ⧸ D)) * (QB : Set (P ⧸ D)) := by
          rw [(Subgroup.normal_mul QA QB).symm, hQ_sup]; trivial
        obtain ⟨ua, hua, ub, hub, hu_eq⟩ := Set.mem_mul.mp hq_mul
        obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp
          (hbarb_gen ▸ Subgroup.mem_top (⟨ub, hub⟩ : QB))
        have hub_eq : bar_b ^ kb = ub := congrArg Subtype.val hkb
        have hπ_out : πPQ (QuotientGroup.mk' D x_q) = QuotientGroup.mk' AP x_q := rfl
        have hπ_ua : πPQ ua = 1 := by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D ua
          exact (QuotientGroup.eq_one_iff x).mpr hua
        have hπ_b : πPQ bar_b = (b_P : P ⧸ AP) := by rw [← hb_P_bar]; rfl
        rw [← hπ_out, ← hu_eq, map_mul, hπ_ua, one_mul, ← hub_eq, map_zpow, hπ_b]
        exact Subgroup.zpow_mem_zpowers (b_P : P ⧸ AP) kb
      exact semidirect_surjection_of_cyclic_normal_fixed_lift hp hP φ AP hAP_cyc hAP_inv
        b_fix hb_fix_pt hb_gen_PQ
    rcases coprime_abelian_metacyclic_cases hp (hP.to_quotient D) φAb hcop with
      hcyc_Ab | ⟨k, hk1, ⟨eAb⟩⟩ |
        ⟨eA, eB, heB1, heBA, bar_a, QA, QB, _, hQA_eq, hcardQA, hcardQB, _,
          _, hQB_cyc, hQA_inv, hQB_inv, hQ_inf, hQ_sup⟩
    · exact (hAb_not_cyc hcyc_Ab).elim
    · have _ : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
      have hcard_Ab : Nat.card (P ⧸ D) = p ^ k * p ^ k := by
        rw [Nat.card_congr eAb.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
          Nat.card_zmod]
      have hcard_Q : Nat.card Q = p * (p ^ k * p ^ k) := by
        let eQAb : (Q ⧸ commutator Q) ≃* (P ⧸ D) :=
          (QuotientGroup.quotientMulEquivOfEq hDQ_eq).trans
            (QuotientGroup.quotientQuotientEquivQuotient K D hKD)
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator Q),
          Nat.card_congr eQAb.toEquiv, hcard_Ab, hcard_DQ, mul_comm]
      have hpow_mem : ∀ x : Q, x ^ (p ^ k) ∈ commutator Q := fun x ↦ by
        let eQAb : (Q ⧸ commutator Q) ≃* (P ⧸ D) :=
          (QuotientGroup.quotientMulEquivOfEq hDQ_eq).trans
            (QuotientGroup.quotientQuotientEquivQuotient K D hKD)
        have hexp_Ab : eAb (eQAb (QuotientGroup.mk' (commutator Q) x)) ^ (p ^ k) = 1 := by
          set z := (eAb (eQAb (QuotientGroup.mk' (commutator Q) x))).toAdd
          change (Multiplicative.ofAdd z) ^ (p ^ k) = 1; rw [← ofAdd_nsmul]
          have hz : (p ^ k) • z = 0 := Prod.ext
            (by change (p ^ k) • z.1 = 0; simp [nsmul_eq_mul])
            (by change (p ^ k) • z.2 = 0; simp [nsmul_eq_mul])
          rw [hz, ofAdd_zero]
        have hq1 : QuotientGroup.mk (s := commutator Q) (x ^ (p ^ k)) = 1 := by
          change QuotientGroup.mk' (commutator Q) (x ^ (p ^ k)) = 1; rw [map_pow]
          exact eQAb.injective (eAb.injective (by rw [map_pow, map_pow, hexp_Ab, map_one, map_one]))
        exact (QuotientGroup.eq_one_iff _).mp hq1
      let fPow : Q →* commutator Q :=
        ⟨⟨fun x ↦ ⟨x ^ (p ^ k), hpow_mem x⟩, Subtype.ext (one_pow _)⟩,
          fun x y ↦ Subtype.ext (hmul_pow_ps k hk1 x y)⟩
      have hfPow_surj : Function.Surjective fPow := by
        rcases (Nat.dvd_prime hp).mp
            (hcard_DQ ▸ Subgroup.card_subgroup_dvd_card fPow.range) with h1 | hp'
        · exfalso
          have hbot : fPow.range = ⊥ := Subgroup.eq_bot_of_card_eq _ h1
          have hall : ∀ x : Q, x ^ (p ^ k) = 1 := fun x ↦ by
            have hx_rng : fPow x ∈ fPow.range := ⟨x, rfl⟩
            rw [hbot, Subgroup.mem_bot] at hx_rng
            exact congrArg Subtype.val hx_rng
          have hle := natCard_le_sq_of_isMetacyclic_forall_pow_eq_one (one_le_pow₀ hp.pos) hall
          rw [hcard_Q] at hle
          have hpos : 0 < p ^ k * p ^ k := by positivity
          have hlt : 1 * (p ^ k * p ^ k) < p * (p ^ k * p ^ k) :=
            Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
          omega
        · rw [← MonoidHom.range_eq_top]
          exact Subgroup.eq_top_of_card_eq _ (hp'.trans hcard_DQ.symm)
      have hDQ_le_ker : commutator Q ≤ fPow.ker := fun d hd ↦ by
        rw [MonoidHom.mem_ker]; apply Subtype.ext
        have hdp : d ^ p = 1 :=
          congrArg Subtype.val (hcard_DQ ▸ pow_card_eq_one' (x := (⟨d, hd⟩ : commutator Q)))
        have hk_split : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
        change d ^ (p ^ k) = 1; rw [hk_split, pow_mul, hdp, one_pow]
      have hcomm_cyc : IsCyclic (commutator Q) := isCyclic_of_prime_card hcard_DQ
      obtain ⟨z_gen, hz_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcomm_cyc
      have hz_p : z_gen ^ p = 1 := hcard_DQ ▸ pow_card_eq_one'
      let zmodHom : Multiplicative (ZMod p) →* commutator Q :=
        { toFun := fun w ↦ z_gen ^ w.toAdd.val
          map_one' := by change z_gen ^ (0 : ZMod p).val = 1; simp
          map_mul' := fun x y ↦ by
            have hmod : ∀ t : ℕ, z_gen ^ (t % p) = z_gen ^ t := fun t ↦ by
              conv_rhs => rw [← Nat.div_add_mod t p, pow_add, pow_mul, hz_p, one_pow, one_mul]
            change z_gen ^ (x.toAdd + y.toAdd).val = z_gen ^ x.toAdd.val * z_gen ^ y.toAdd.val
            rw [ZMod.val_add, hmod, pow_add] }
      let ez : Multiplicative (ZMod p) ≃* commutator Q :=
        MulEquiv.ofBijective zmodHom (by
          have hsurj : Function.Surjective zmodHom := by
            rw [← MonoidHom.range_eq_top, eq_top_iff, ← hz_gen, Subgroup.zpowers_le]
            refine ⟨Multiplicative.ofAdd (1 : ZMod p), ?_⟩
            change z_gen ^ (1 : ZMod p).val = z_gen
            have hmod : z_gen ^ (1 % p) = z_gen ^ 1 := by
              conv_rhs => rw [← Nat.div_add_mod 1 p, pow_add, pow_mul, hz_p, one_pow, one_mul]
            rw [ZMod.val_one_eq_one_mod, hmod, pow_one]
          let _ := Fintype.ofFinite (commutator Q)
          have hcard_eq : Fintype.card (Multiplicative (ZMod p)) = Fintype.card (commutator Q) := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
              Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hcard_DQ]
          exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard_eq⟩)
      let eQAb : (Q ⧸ commutator Q) ≃* (P ⧸ D) :=
        (QuotientGroup.quotientMulEquivOfEq hDQ_eq).trans
          (QuotientGroup.quotientQuotientEquivQuotient K D hKD)
      let q_hom : (P ⧸ D) →* Multiplicative (ZMod p) :=
        (ez.symm : commutator Q →* Multiplicative (ZMod p)).comp
          ((QuotientGroup.lift (commutator Q) fPow hDQ_le_ker).comp eQAb.symm.toMonoidHom)
      let q : (ZMod (p ^ k) × ZMod (p ^ k)) →+ ZMod p :=
        { toFun := fun m ↦ (q_hom (eAb.symm (Multiplicative.ofAdd m))).toAdd
          map_zero' := by simp
          map_add' := fun m₁ m₂ ↦ by rw [ofAdd_add, map_mul, map_mul, toAdd_mul] }
      have hq_surj : Function.Surjective q := fun c ↦ by
        obtain ⟨x, hx⟩ := hfPow_surj (ez (Multiplicative.ofAdd c))
        refine ⟨(eAb (eQAb (QuotientGroup.mk' (commutator Q) x))).toAdd, ?_⟩
        dsimp only [q, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [ofAdd_toAdd, eAb.symm_apply_apply]
        have he1 : eQAb.symm (eQAb (QuotientGroup.mk' (commutator Q) x)) =
            QuotientGroup.mk' (commutator Q) x := eQAb.symm_apply_apply _
        change (ez.symm (QuotientGroup.lift (commutator Q) fPow hDQ_le_ker
          (eQAb.symm (eQAb (QuotientGroup.mk' (commutator Q) x))))).toAdd = c
        rw [he1]
        change (ez.symm (QuotientGroup.lift (commutator Q) fPow hDQ_le_ker
          (QuotientGroup.mk x))).toAdd = c
        rw [QuotientGroup.lift_mk, hx, ez.symm_apply_apply, toAdd_ofAdd]
      obtain ⟨v₀, hv₀⟩ := hq_surj 1
      have hker_inv : ∀ (γ : Γ) (m : ZMod (p ^ k) × ZMod (p ^ k)), q m = 0 →
          q ((eAb (φAb γ (eAb.symm (Multiplicative.ofAdd m)))).toAdd) = 0 := fun γ m hm0 ↦ by
        obtain ⟨x, hx⟩ := eQAb.surjective (eAb.symm (Multiplicative.ofAdd m))
        obtain ⟨x₀, rfl⟩ := QuotientGroup.mk'_surjective (commutator Q) x
        obtain ⟨a_x, rfl⟩ := QuotientGroup.mk'_surjective K x₀
        have hq_mk : ∀ y : P, q (eAb (QuotientGroup.mk' D y)).toAdd =
            (ez.symm (fPow (QuotientGroup.mk' K y))).toAdd := fun y ↦ by
          dsimp only [q, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [ofAdd_toAdd, eAb.symm_apply_apply]
          have hlift : eQAb.symm (QuotientGroup.mk' D y) =
              QuotientGroup.mk (s := commutator Q) (QuotientGroup.mk' K y) :=
            eQAb.injective (by rw [eQAb.apply_symm_apply]; rfl)
          change (ez.symm (QuotientGroup.lift (commutator Q) fPow hDQ_le_ker
            (eQAb.symm (QuotientGroup.mk' D y)))).toAdd = _
          rw [hlift, QuotientGroup.lift_mk]
        have hm_eq : m = (eAb (QuotientGroup.mk' D a_x)).toAdd := by
          have h1 : eQAb (QuotientGroup.mk' (commutator Q) (QuotientGroup.mk' K a_x)) =
              QuotientGroup.mk' D a_x := rfl
          rw [h1] at hx; rw [hx]; simp
        rw [hm_eq] at hm0 ⊢
        rw [ofAdd_toAdd, eAb.symm_apply_apply]
        change q (eAb (φAb γ (QuotientGroup.mk' D a_x))).toAdd = 0
        rw [QuotientGroup.mk'_apply, invariantQuotientAut_mk, ← QuotientGroup.mk'_apply, hq_mk]
        rw [hq_mk] at hm0
        have hx_pow1 : (QuotientGroup.mk' K a_x) ^ (p ^ k) = 1 := by
          have h0 : ez.symm (fPow (QuotientGroup.mk' K a_x)) = 1 :=
            Multiplicative.toAdd.injective hm0
          exact congrArg Subtype.val (ez.symm.injective (h0.trans (map_one _).symm) :
            fPow (QuotientGroup.mk' K a_x) = 1)
        have hφ_pow1 : (QuotientGroup.mk' K (φ γ a_x)) ^ (p ^ k) = 1 := by
          have h1 : QuotientGroup.mk' K (φ γ a_x) = φQ γ (QuotientGroup.mk' K a_x) := rfl
          rw [h1, ← map_pow, hx_pow1, map_one]
        have hf_one : fPow (QuotientGroup.mk' K (φ γ a_x)) = 1 := Subtype.ext hφ_pow1
        rw [hf_one, map_one]; rfl
      obtain ⟨bar_a, QA, QB, _, hQA_eq, hcardQA, hqa₀, _, _, hQB_cyc,
          hQA_inv, hQB_inv, hQ_inf, hQ_sup⟩ :=
        split_by_invariant_hyperplane hp (hP.to_quotient D) hk1 le_rfl eAb φAb hcop
          q v₀ hv₀ (Or.inl rfl) hker_inv
      have hcardQB : Nat.card QB = p ^ k := by
        have hcomp : QA.IsComplement' QB := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
          (disjoint_iff.mpr hQ_inf) (by rw [(Subgroup.normal_mul QA QB).symm, hQ_sup]; rfl)
        have hmul_card := hcomp.card_mul_card; rw [hcardQA, hcard_Ab] at hmul_card
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) hmul_card
      obtain ⟨a_P, ha_P_bar⟩ := QuotientGroup.mk'_surjective D bar_a
      have hqA_ne : (QuotientGroup.mk' K a_P) ^ (p ^ k) ≠ 1 := fun h1 ↦ by
        have hq0 : q (eAb bar_a).toAdd = 0 := by
          rw [← ha_P_bar]
          dsimp only [q, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [ofAdd_toAdd, eAb.symm_apply_apply]
          have hlift : eQAb.symm (QuotientGroup.mk' D a_P) =
              QuotientGroup.mk (s := commutator Q) (QuotientGroup.mk' K a_P) :=
            eQAb.injective (by rw [eQAb.apply_symm_apply]; rfl)
          change (ez.symm (QuotientGroup.lift (commutator Q) fPow hDQ_le_ker
            (eQAb.symm (QuotientGroup.mk' D a_P)))).toAdd = 0
          rw [hlift, QuotientGroup.lift_mk]
          have hf1 : fPow (QuotientGroup.mk' K a_P) = 1 := Subtype.ext h1
          rw [hf1, map_one]; rfl
        exact one_ne_zero (hqa₀.symm.trans hq0)
      exact finish_from_split k k hk1 hk1 bar_a QA QB hQA_eq hcardQA hcardQB
        hQB_cyc hQA_inv hQB_inv hQ_inf hQ_sup ⟨a_P, ha_P_bar, hqA_ne⟩
    · obtain ⟨bar_b_sub, hbarb_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hQB_cyc
      let bar_b : P ⧸ D := bar_b_sub.1
      obtain ⟨a_P, ha_P_bar⟩ := QuotientGroup.mk'_surjective D bar_a
      obtain ⟨b_P, hb_P_bar⟩ := QuotientGroup.mk'_surjective D bar_b
      by_cases hqA_ne : (QuotientGroup.mk' K a_P) ^ (p ^ eA) ≠ 1
      · exact finish_from_split eA eB (le_trans heB1 heBA.le) heB1 bar_a QA QB
          hQA_eq hcardQA hcardQB hQB_cyc hQA_inv hQB_inv hQ_inf hQ_sup
          ⟨a_P, ha_P_bar, hqA_ne⟩
      · push Not at hqA_ne
        have hqB_ne : (QuotientGroup.mk' K b_P) ^ (p ^ eB) ≠ 1 := by
          intro hqB_eq
          let qA : Q := QuotientGroup.mk' K a_P
          let qB : Q := QuotientGroup.mk' K b_P
          obtain ⟨NQ, hNQ_norm, hNQ_cyc, hQNQ_cyc⟩ :=
            Group.IsMetacyclic.exists_normal_isCyclic_quotient (G := Q)
          have _ := hNQ_norm; have _ := hNQ_cyc; have _ := hQNQ_cyc
          have hDQ_le_NQ : commutator Q ≤ NQ :=
            Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
              ⟨⟨IsCyclic.commGroup.mul_comm⟩⟩
          have hNQ_ne_DQ : NQ ≠ commutator Q := fun heq ↦ by
            have hcyc_Ab : IsCyclic (Q ⧸ commutator Q) :=
              (QuotientGroup.quotientMulEquivOfEq heq).isCyclic.mp hQNQ_cyc
            let eQAb : (Q ⧸ commutator Q) ≃* (P ⧸ D) :=
              (QuotientGroup.quotientMulEquivOfEq hDQ_eq).trans
                (QuotientGroup.quotientQuotientEquivQuotient K D hKD)
            exact hAb_not_cyc (eQAb.isCyclic.mp hcyc_Ab)
          have hDQ_lt_NQ : commutator Q < NQ := lt_of_le_of_ne hDQ_le_NQ hNQ_ne_DQ.symm
          obtain ⟨g_sub, hg_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hNQ_cyc
          let g : Q := g_sub.1
          have hg_mul : πQD g ∈ (QA : Set (P ⧸ D)) * (QB : Set (P ⧸ D)) := by
            rw [(Subgroup.normal_mul QA QB).symm, hQ_sup]; trivial
          obtain ⟨ua, hua, ub, hub, hu_eq⟩ := Set.mem_mul.mp hg_mul
          obtain ⟨ia, hia⟩ := Subgroup.mem_zpowers_iff.mp (hQA_eq ▸ hua)
          obtain ⟨ib, hib⟩ := Subgroup.mem_zpowers_iff.mp
            (hbarb_gen ▸ Subgroup.mem_top (⟨ub, hub⟩ : QB))
          have hib_val : bar_b ^ ib = ub := congrArg Subtype.val hib
          have hz_mem : (qA ^ ia * qB ^ ib)⁻¹ * g ∈ commutator Q := by
            rw [← hπQD_ker, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_zpow, map_zpow]
            have hπA : πQD qA = bar_a := ha_P_bar
            have hπB : πQD qB = bar_b := hb_P_bar
            rw [hπA, hπB, hia, hib_val, hu_eq, inv_mul_cancel]
          let z : Q := (qA ^ ia * qB ^ ib)⁻¹ * g
          have hg_eq : g = (qA ^ ia * qB ^ ib) * z := by dsimp [z]; group
          have hz_p : z ^ p = 1 := congrArg Subtype.val
            (hcard_DQ ▸ pow_card_eq_one' (x := (⟨z, hz_mem⟩ : commutator Q)))
          have hgp : g ^ p = qA ^ (ia * p) * qB ^ (ib * p) := by
            rw [hg_eq, hmul_pow_p, hz_p, mul_one, hmul_pow_p, ← zpow_natCast, ← zpow_natCast,
              ← zpow_mul, ← zpow_mul]
          obtain ⟨mNQ, hmNQ⟩ := IsPGroup.iff_card.mp (hP.to_quotient K |>.to_subgroup NQ)
          have hmNQ2 : 2 ≤ mNQ := by
            by_contra hm_lt
            have hm_le : mNQ ≤ 1 := by omega
            have hcard_NQ_le : Nat.card NQ ≤ p := by
              rw [hmNQ]
              simpa using Nat.pow_le_pow_right hp.pos hm_le
            have hcard_lt : Nat.card (commutator Q) < Nat.card NQ := by
              refine lt_of_le_of_ne (Subgroup.card_le_of_le hDQ_lt_NQ.le) fun heq ↦ ?_
              exact hDQ_lt_NQ.ne (Subgroup.eq_of_le_of_card_ge hDQ_lt_NQ.le heq.symm.le)
            rw [hcard_DQ] at hcard_lt; omega
          have hcomm_cyc : IsCyclic (commutator Q) := isCyclic_of_prime_card hcard_DQ
          obtain ⟨c_D, hc_D_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcomm_cyc
          have hc_D_ne : c_D.1 ≠ 1 := fun h1 ↦ by
            have hcard1 : Nat.card (commutator Q) = 1 := by
              rw [← Subgroup.card_top (G := commutator Q), ← hc_D_gen,
                show c_D = 1 from Subtype.ext h1, Subgroup.zpowers_one_eq_bot, Subgroup.card_bot]
            exact hp.ne_one (hcard_DQ.symm.trans hcard1)
          obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp
            (hg_gen ▸ Subgroup.mem_top (⟨c_D.1, hDQ_le_NQ c_D.2⟩ : NQ))
          have ht_val : g ^ t = c_D.1 := congrArg Subtype.val ht
          have hord_g : orderOf g_sub = p ^ mNQ := by
            rw [← Nat.card_zpowers, hg_gen, Subgroup.card_top, hmNQ]
          have hcp1 : (⟨c_D.1, hDQ_le_NQ c_D.2⟩ : NQ) ^ p = 1 := by
            have hc_p : c_D ^ p = 1 := hcard_DQ ▸ pow_card_eq_one' (x := c_D)
            exact Subtype.ext (by simpa using congrArg Subtype.val hc_p)
          have hgt_p1 : g_sub ^ (t * (p : ℤ)) = 1 := by rw [zpow_mul, ht, zpow_natCast, hcp1]
          have hdvd_g : ((p ^ mNQ : ℕ) : ℤ) ∣ t * (p : ℤ) := by
            rw [← hord_g]; exact orderOf_dvd_iff_zpow_eq_one.mpr hgt_p1
          have hdvd_t : (p : ℤ) ∣ t := by
            have hm_split : ((p ^ mNQ : ℕ) : ℤ) = (p ^ (mNQ - 1) : ℕ) * (p : ℤ) := by
              push_cast; rw [← pow_succ]; congr 2; omega
            rw [hm_split] at hdvd_g
            have h1 : ((p ^ (mNQ - 1) : ℕ) : ℤ) ∣ t :=
              (mul_dvd_mul_iff_right (Nat.cast_ne_zero.mpr hp.ne_zero)).mp hdvd_g
            exact (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))).trans h1
          obtain ⟨s, rfl⟩ := hdvd_t
          have hc_comm : Commute (qA ^ (ia * p)) (qB ^ (ib * p)) := by
            have h1 : ⁅qA ^ (ia * p), qB ^ (ib * p)⁆ = 1 := by
              rw [commutatorElement_zpow_left_of_commutator_le_center hDQ_center,
                commutatorElement_zpow_right_of_commutator_le_center hDQ_center, ← zpow_mul]
              obtain ⟨u, hu⟩ : (p : ℤ) ∣ (ib * p) * (ia * p) :=
                dvd_mul_of_dvd_right (dvd_mul_left (p : ℤ) ia) _
              rw [hu, zpow_mul, zpow_natCast, hcomm_p_one, one_zpow]
            exact commutatorElement_eq_one_iff_mul_comm.mp h1
          have hc_eq_pow : c_D.1 = qA ^ (ia * p * s) * qB ^ (ib * p * s) := by
            rw [← ht_val, zpow_mul g (p : ℤ) s, zpow_natCast, hgp, hc_comm.mul_zpow,
              ← zpow_mul, ← zpow_mul]
          have hc_bar : πQD c_D.1 = 1 := by rw [← MonoidHom.mem_ker, hπQD_ker]; exact c_D.2
          rw [hc_eq_pow, map_mul, map_zpow, map_zpow,
            show πQD qA = bar_a from ha_P_bar, show πQD qB = bar_b from hb_P_bar] at hc_bar
          have ha_mem_inf : bar_a ^ (ia * p * s) ∈ QA ⊓ QB := by
            refine ⟨hQA_eq ▸ Subgroup.zpow_mem_zpowers bar_a _, ?_⟩
            rw [eq_inv_of_mul_eq_one_left hc_bar]
            exact Subgroup.inv_mem QB (Subtype.coe_prop (bar_b_sub ^ (ib * p * s)))
          rw [hQ_inf, Subgroup.mem_bot] at ha_mem_inf
          have hb_eq1 : bar_b ^ (ib * p * s) = 1 := by rwa [ha_mem_inf, one_mul] at hc_bar
          obtain ⟨ta, hta⟩ : ((p ^ eA : ℕ) : ℤ) ∣ ia * p * s := by
            have h1 : Nat.card (Subgroup.zpowers bar_a) = p ^ eA := hQA_eq ▸ hcardQA
            rw [Nat.card_zpowers] at h1; rw [← h1]
            exact orderOf_dvd_iff_zpow_eq_one.mpr ha_mem_inf
          obtain ⟨tb, htb⟩ : ((p ^ eB : ℕ) : ℤ) ∣ ib * p * s := by
            have h1 : orderOf bar_b = p ^ eB := by
              rw [Subgroup.orderOf_coe bar_b_sub, ← Nat.card_zpowers, hbarb_gen,
                Subgroup.card_top, hcardQB]
            rw [← h1]; exact orderOf_dvd_iff_zpow_eq_one.mpr hb_eq1
          have hc1 : c_D.1 = 1 := by
            rw [hc_eq_pow, hta, htb, zpow_mul, zpow_natCast, show qA ^ (p ^ eA) = 1 from hqA_ne,
              one_zpow, one_mul, zpow_mul, zpow_natCast, show qB ^ (p ^ eB) = 1 from hqB_eq,
              one_zpow]
          exact hc_D_ne hc1
        have hQB_eq_zpow : QB = Subgroup.zpowers bar_b := by
          ext y; rw [Subgroup.mem_zpowers_iff]; constructor
          · intro hy; obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp
              (hbarb_gen ▸ Subgroup.mem_top (⟨y, hy⟩ : QB))
            exact ⟨kb, congrArg Subtype.val hkb⟩
          · rintro ⟨kb, rfl⟩; exact Subtype.coe_prop (bar_b_sub ^ kb)
        have hQA_cyc : IsCyclic QA := hQA_eq ▸ inferInstance
        exact finish_from_split eB eA heB1 (le_trans heB1 heBA.le) bar_b QB QA
          hQB_eq_zpow hcardQB hcardQA hQA_cyc hQB_inv hQA_inv
          (inf_comm QA QB ▸ hQ_inf) (sup_comm QA QB ▸ hQ_sup) ⟨b_P, hb_P_bar, hqB_ne⟩

/-! ### 2. Coprime Frattini-quotient automorphisms on metacyclic $3$-groups -/

private lemma zmod_three_neg_one_ne_one : (-1 : ZMod 3) ≠ (1 : ZMod 3) := by decide

private lemma zmod_three_eq_neg_self (c : ZMod 3) (h : c = -c) : c = 0 := by revert c h; decide

private lemma zmod_three_ne_zero (c : ZMod 3) (h : c ≠ 0) : c = 1 ∨ c = -1 := by
  revert c h; decide

/-- Any automorphism of `N ⧸ frattini N` for a finite $3$-group $N$ mapping to `-1` under an
isomorphism with `GL(Fin d, ZMod 3)` acts as inversion on `N ⧸ frattini N`. -/
lemma mulAut_frattini_quotient_neg_one_inv {N : Type*} [Group N] [Finite N]
    (hN : IsPGroup 3 N) {d : ℕ} (eGL : MulAut (N ⧸ frattini N) ≃*
      Matrix.GeneralLinearGroup (Fin d) (ZMod 3))
    {α : MulAut (N ⧸ frattini N)} (hα : eGL α = -1) (q : N ⧸ frattini N) :
    α q = q⁻¹ := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : IsMulCommutative (N ⧸ frattini N) := hN.isMulCommutative_quotient_frattini
  by_cases hd0 : d = 0
  · subst hd0
    have hcard1 : Nat.card (N ⧸ frattini N) = 1 := by
      have hrank0 : Group.rank N = 0 := by
        have h1 := Nat.card_congr eGL.toEquiv
        rw [hN.natCard_mulAut_quotient_frattini, Matrix.card_GL_field, Matrix.card_GL_field] at h1
        by_contra hne
        have hge1 : 1 ≤ Group.rank N := Nat.pos_of_ne_zero hne
        have hne_neg : (-1 : Matrix.GeneralLinearGroup (Fin (Group.rank N)) (ZMod 3)) ≠ 1 :=
          fun heq ↦ zmod_three_neg_one_ne_one (by
            simpa using congrArg
              (fun g : Matrix.GeneralLinearGroup (Fin (Group.rank N)) (ZMod 3) ↦
                g.1 ⟨0, hge1⟩ ⟨0, hge1⟩) heq)
        have _ : Nontrivial (Matrix.GeneralLinearGroup (Fin (Group.rank N)) (ZMod 3)) :=
          ⟨⟨-1, 1, hne_neg⟩⟩
        have hcard_r : 2 ≤ Nat.card (Matrix.GeneralLinearGroup (Fin (Group.rank N)) (ZMod 3)) :=
          Finite.one_lt_card_iff_nontrivial.mpr inferInstance
        rw [Matrix.card_GL_field, h1] at hcard_r; simp at hcard_r
      rw [hN.natCard_quotient_frattini_eq_pow_rank, hrank0, pow_zero]
    have _ : Subsingleton (N ⧸ frattini N) := (Nat.card_eq_one_iff_unique.mp hcard1).1
    exact Subsingleton.elim _ _
  · have hα_cent : ∀ β : MulAut (N ⧸ frattini N), α * β = β * α := fun β ↦
      eGL.injective (by rw [map_mul, map_mul, hα]; ext; simp)
    have hα_ne1 : α ≠ 1 := fun h1 ↦ by
      rw [h1, map_one] at hα
      exact zmod_three_neg_one_ne_one.symm (by
        simpa using congrArg (fun g : Matrix.GeneralLinearGroup (Fin d) (ZMod 3) ↦
          g.1 ⟨0, Nat.pos_of_ne_zero hd0⟩ ⟨0, Nat.pos_of_ne_zero hd0⟩) hα)
    obtain ⟨eV⟩ := hN.nonempty_quotient_frattini_mulEquiv
    let r := Group.rank N
    let αV : MulAut (Multiplicative (Fin r → ZMod 3)) := eV.symm.trans (α.trans eV)
    have hαV_cent : ∀ βV : MulAut (Multiplicative (Fin r → ZMod 3)), αV * βV = βV * αV :=
      fun βV ↦ MulEquiv.ext fun x ↦ by
        let β : MulAut (N ⧸ frattini N) := eV.trans (βV.trans eV.symm)
        simpa [αV, β, MulAut.mul_apply] using
          congrArg eV (MulEquiv.congr_fun (hα_cent β) (eV.symm x))
    have hαV_ne1 : αV ≠ 1 := fun h1 ↦ hα_ne1 (MulEquiv.ext fun y ↦ by
      simpa [αV] using congrArg eV.symm (MulEquiv.congr_fun h1 (eV y)))
    let _ := Fintype.ofFinite (Fin r)
    let e_vec (k : Fin r) : Multiplicative (Fin r → ZMod 3) :=
      Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ZMod 3) k 1)
    have hv_decomp : ∀ v : Multiplicative (Fin r → ZMod 3),
        v = ∏ k : Fin r, (e_vec k) ^ (v.toAdd k).val := fun v ↦
      Multiplicative.toAdd.injective (by
        ext k; rw [toAdd_prod, Finset.sum_apply]; simp [e_vec, Pi.single_apply])
    have hbasis : ∀ i : Fin r, αV (e_vec i) = (e_vec i)⁻¹ := fun i ↦ by
      let ρ_i : MulAut (Multiplicative (Fin r → ZMod 3)) :=
        AddEquiv.toMultiplicative
          { toFun := fun f j ↦ if j = i then f j else -f j
            invFun := fun f j ↦ if j = i then f j else -f j
            left_inv := fun f ↦ funext fun j ↦ by by_cases h : j = i <;> simp [h]
            right_inv := fun f ↦ funext fun j ↦ by by_cases h : j = i <;> simp [h]
            map_add' := fun f₁ f₂ ↦ funext fun j ↦ by
              by_cases h : j = i <;> simp [h]; ring }
      have hcomm_i := MulEquiv.congr_fun (hαV_cent ρ_i) (e_vec i)
      have hρ_fix : ρ_i (e_vec i) = e_vec i :=
        Multiplicative.toAdd.injective
          (by ext j; by_cases h : j = i <;> simp [ρ_i, e_vec, h, Pi.single_apply])
      change αV (ρ_i _) = ρ_i (αV _) at hcomm_i; rw [hρ_fix] at hcomm_i
      let w : Fin r → ZMod 3 := (αV (e_vec i)).toAdd
      have hw_other : ∀ j : Fin r, j ≠ i → w j = 0 := fun j hj ↦
        zmod_three_eq_neg_self (w j) (by
          simpa [w, ρ_i, hj] using congrFun (congrArg Multiplicative.toAdd hcomm_i) j)
      have hw_ne0 : w ≠ 0 := fun h0 ↦ by
        have h2 := αV.injective ((Multiplicative.toAdd.injective h0).trans (map_one αV).symm)
        have h3 := congrFun (congrArg Multiplicative.toAdd h2) i; simp [e_vec] at h3
      have hwi_ne0 : w i ≠ 0 := fun hwi ↦ hw_ne0 (funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; exact hwi
        · exact hw_other j hj)
      have hwi_neg1 : w i = -1 := by
        rcases zmod_three_ne_zero (w i) hwi_ne0 with h1 | hm1
        · exfalso
          have hw_eq : αV (e_vec i) = e_vec i :=
            Multiplicative.toAdd.injective (funext fun j ↦ by
              by_cases hj : j = i
              · subst hj; simpa [w, e_vec] using h1
              · simpa [w, e_vec, hj] using hw_other j hj)
          have hall_fix : ∀ k : Fin r, αV (e_vec k) = e_vec k := fun k ↦ by
            let σ_ik : MulAut (Multiplicative (Fin r → ZMod 3)) :=
              AddEquiv.toMultiplicative
                { toFun := fun f j ↦ f (Equiv.swap i k j)
                  invFun := fun f j ↦ f (Equiv.swap i k j)
                  left_inv := fun f ↦ funext fun j ↦ by simp
                  right_inv := fun f ↦ funext fun j ↦ by simp
                  map_add' := fun _ _ ↦ rfl }
            have hσ_map : σ_ik (e_vec i) = e_vec k :=
              Multiplicative.toAdd.injective (funext fun j ↦ by
                change Pi.single (M := fun _ ↦ ZMod 3) i 1 (Equiv.swap i k j) =
                  Pi.single (M := fun _ ↦ ZMod 3) k 1 j
                by_cases hj : j = k
                · subst hj; simp
                · by_cases hji : j = i
                  · subst hji; simp [Ne.symm hj, hj]
                  · simp [Equiv.swap_apply_of_ne_of_ne hji hj, hji, hj])
            have hc := MulEquiv.congr_fun (hαV_cent σ_ik) (e_vec i)
            change αV (σ_ik _) = σ_ik (αV _) at hc
            rwa [hσ_map, hw_eq, hσ_map] at hc
          refine hαV_ne1 (MulEquiv.ext fun v ↦ ?_)
          rw [hv_decomp v, map_prod]
          exact Finset.prod_congr rfl fun k _ ↦ by rw [map_pow, hall_fix k]
        · exact hm1
      refine Multiplicative.toAdd.injective (funext fun j ↦ ?_)
      change w j = -(Pi.single (M := fun _ ↦ ZMod 3) i 1 j)
      by_cases hj : j = i
      · subst hj; simp [hwi_neg1]
      · simp [hj, hw_other j hj]
    have hαV_inv : ∀ v : Multiplicative (Fin r → ZMod 3), αV v = v⁻¹ := fun v ↦ by
      have hcomm_inv : (∏ k : Fin r, (e_vec k) ^ (v.toAdd k).val)⁻¹ =
          ∏ k : Fin r, ((e_vec k)⁻¹) ^ (v.toAdd k).val :=
        Multiplicative.toAdd.injective (by simp [toAdd_prod])
      rw [hv_decomp v, map_prod, hcomm_inv]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [map_pow, hbasis k]
    simpa [αV] using congrArg eV.symm (hαV_inv (eV q))

/-- On the Frattini quotient of a finite rank-$2$ $3$-group $N$, any automorphism $\alpha$
satisfying $\alpha^3 = 1$ annihilates the norm $q \cdot \alpha(q) \cdot \alpha^2(q) = 1$. -/
lemma mulAut_frattini_quotient_order_three_prod_eq_one {N : Type*} [Group N] [Finite N]
    (hN : IsPGroup 3 N) (hrank : Group.rank N = 2) {α : MulAut (N ⧸ frattini N)}
    (hα3 : α ^ 3 = 1) (q : N ⧸ frattini N) :
    q * α q * (α ^ 2) q = 1 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : IsMulCommutative (N ⧸ frattini N) := hN.isMulCommutative_quotient_frattini
  by_cases hα1 : α = 1
  · subst hα1
    simp only [one_pow, MulAut.one_apply]
    have hq3 : q * q * q = q ^ 3 := by rw [pow_succ, sq]
    rw [hq3]; exact hN.quotient_frattini_pow_eq_one q
  · let Q := N ⧸ frattini N
    have hcardQ : Nat.card Q = 9 := by
      rw [hN.natCard_quotient_frattini_eq_pow_rank, hrank]; rfl
    let Fix : Subgroup Q :=
      { carrier := {x : Q | α x = x}
        mul_mem' := fun {x y} hx hy ↦ by change α (x * y) = x * y; rw [map_mul, hx, hy]
        one_mem' := map_one α
        inv_mem' := fun {x} hx ↦ by change α x⁻¹ = x⁻¹; rw [map_inv, hx] }
    have hFix_ne_top : Fix ≠ ⊤ := fun htop ↦
      hα1 (MulEquiv.ext fun x ↦ (show x ∈ Fix from htop ▸ Subgroup.mem_top x))
    have hFix_dvd : Nat.card Fix ∣ 9 := hcardQ ▸ Fix.card_subgroup_dvd_card
    let D_hom : Q →* Q :=
      { toFun := fun x ↦ x⁻¹ * α x
        map_one' := by simp
        map_mul' := fun x y ↦ by
          rw [mul_inv_rev, map_mul]
          calc y⁻¹ * x⁻¹ * (α x * α y) = y⁻¹ * (x⁻¹ * α x) * α y := by group
            _ = (x⁻¹ * α x) * y⁻¹ * α y := by rw [mul_comm' y⁻¹ (x⁻¹ * α x)]
            _ = (x⁻¹ * α x) * (y⁻¹ * α y) := by group }
    have hD_ker : D_hom.ker = Fix := by
      ext x; change x⁻¹ * α x = 1 ↔ α x = x; rw [inv_mul_eq_one, eq_comm]
    have hFix_1_or_3 : Nat.card Fix = 1 ∨ Nat.card Fix = 3 := by
      obtain ⟨j, hj2, hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
        (show Nat.card Fix ∣ 3 ^ 2 from hFix_dvd)
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact Or.inl hj
      · exact Or.inr hj
      · exact absurd (Subgroup.eq_top_of_card_eq Fix (hj.trans hcardQ.symm)) hFix_ne_top
    rcases hFix_1_or_3 with h1 | h3
    · have hmul := D_hom.ker.card_mul_index
      rw [Subgroup.index_ker, hD_ker, h1, one_mul, hcardQ] at hmul
      have hD_top : D_hom.range = ⊤ := Subgroup.eq_top_of_card_eq _ (hmul.trans hcardQ.symm)
      obtain ⟨x, hx⟩ : q ∈ D_hom.range := hD_top ▸ Subgroup.mem_top q
      rw [← hx]
      change (x⁻¹ * α x) * α (x⁻¹ * α x) * (α ^ 2) (x⁻¹ * α x) = 1
      have h2 : α (α x) = (α ^ 2) x := rfl
      have h3' : (α ^ 2) (α x) = x := by change (α ^ 3) x = x; rw [hα3, MulAut.one_apply]
      rw [map_mul, map_inv, map_mul, map_inv, h2, h3']
      calc (x⁻¹ * α x) * ((α x)⁻¹ * (α ^ 2) x) * (((α ^ 2) x)⁻¹ * x)
          = x⁻¹ * (α x * (α x)⁻¹) * ((α ^ 2) x * ((α ^ 2) x)⁻¹) * x := by group
        _ = 1 := by simp
    · have hmul := D_hom.ker.card_mul_index
      rw [Subgroup.index_ker, hD_ker, h3, hcardQ] at hmul
      have hD_card3 : Nat.card D_hom.range = 3 := by omega
      have hD_inv : D_hom.range.map α.toMonoidHom = D_hom.range := by
        apply Subgroup.eq_of_le_of_card_ge
        · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
          refine ⟨α x, ?_⟩
          change (α x)⁻¹ * α (α x) = α (x⁻¹ * α x); rw [map_mul, map_inv]
        · rw [Nat.card_congr (D_hom.range.equivMapOfInjective α.toMonoidHom α.injective).toEquiv]
      let αD : MulAut D_hom.range :=
        (α.subgroupMap D_hom.range).trans (MulEquiv.subgroupCongr hD_inv)
      have hαD_3 : αD ^ 3 = 1 := by
        ext ⟨y, _⟩; change (α ^ 3) y = y; rw [hα3, MulAut.one_apply]
      have hcard_AutD2 : Nat.card (MulAut D_hom.range) = 2 := by
        have _ : IsCyclic D_hom.range := isCyclic_of_prime_card hD_card3
        let _ : CommGroup D_hom.range := IsCyclic.commGroup
        let _ := Fintype.ofFinite D_hom.range; let _ := Fintype.ofFinite (MulAut D_hom.range)
        rw [IsCyclic.card_mulAut, hD_card3]; decide
      have hαD_2 : αD ^ 2 = 1 := hcard_AutD2 ▸ pow_card_eq_one'
      have hαD_1 : αD = 1 := by calc
        αD = αD ^ 3 * (αD ^ 2)⁻¹ := by group
        _ = 1 := by rw [hαD_3, hαD_2]; simp
      let u : N ⧸ frattini N := q⁻¹ * α q
      have hu_fix : α u = u :=
        congrArg Subtype.val (MulEquiv.congr_fun hαD_1 ⟨u, ⟨q, rfl⟩⟩)
      have hαq : α q = q * u := by dsimp [u]; group
      have hα2q : (α ^ 2) q = q * u ^ 2 := by
        change α (α q) = q * u ^ 2; rw [hαq, map_mul, hαq, hu_fix, mul_assoc, ← sq]
      rw [hαq, hα2q]
      have hqu : Commute q u := (commute_iff_eq q u).mpr (mul_comm' q u)
      calc q * (q * u) * (q * u ^ 2)
          = q * (q * (u * q)) * u ^ 2 := by group
        _ = q * (q * (q * u)) * u ^ 2 := by rw [hqu.symm.eq]
        _ = (q * q * q) * (u * u ^ 2) := by group
        _ = q ^ 3 * u ^ 3 := by rw [show q * q * q = q ^ 3 by rw [pow_succ, sq], ← pow_succ']
        _ = 1 := by
            rw [hN.quotient_frattini_pow_eq_one q, hN.quotient_frattini_pow_eq_one u, one_mul]

/-- Any involutive automorphism $\tau$ ($\tau^2 = 1$) of a finite commutative $3$-group $A$ that
acts as inversion on $A / \Phi(A)$ acts as inversion on $A$ itself. -/
lemma inv_of_involution_inverting_frattini_quotient {A : Type*} [Group A] [Finite A]
    [IsMulCommutative A] (hA : IsPGroup 3 A) {τ : MulAut A} (hτ2 : τ ^ 2 = 1)
    (hfrat : ∀ a : A, (τ a : A ⧸ frattini A) = (a : A ⧸ frattini A)⁻¹) :
    ∀ a : A, τ a = a⁻¹ := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let Hplus : Subgroup A :=
    { carrier := {x : A | τ x = x}
      mul_mem' := fun {x y} hx hy ↦ by change τ (x * y) = x * y; rw [map_mul, hx, hy]
      one_mem' := map_one τ
      inv_mem' := fun {x} hx ↦ by change τ x⁻¹ = x⁻¹; rw [map_inv, hx] }
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hA
  have hpowA : ∀ x : A, x ^ (3 ^ m) = 1 := fun x ↦ hm ▸ pow_card_eq_one'
  obtain ⟨r, hr⟩ : Odd (3 ^ m) := Odd.pow (by decide : Odd 3)
  have h2r1 : 2 * (r + 1) = 3 ^ m + 1 := by omega
  have hfixed_trivial : Hplus = ⊥ := by
    by_contra hne
    have hH_3 : IsPGroup 3 Hplus := hA.to_subgroup Hplus
    have hgt : 1 < Nat.card Hplus := Hplus.one_lt_card_iff_ne_bot.mpr hne
    have hfrat_lt : frattini Hplus < ⊤ := by
      rw [lt_top_iff_ne_top]; intro htop
      have _ : Nontrivial Hplus := Finite.one_lt_card_iff_nontrivial.mp hgt
      obtain ⟨M, hM, -⟩ :=
        (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup Hplus)).resolve_left bot_ne_top
      exact hM.1 (top_unique (htop ▸ frattini_le_coatom hM))
    obtain ⟨u, hu_nfrat⟩ : ∃ u : Hplus, u ∉ frattini Hplus := by
      by_contra! hall; exact hfrat_lt.ne (eq_top_iff.mpr fun x _ ↦ hall x)
    have hu_fix : τ u.1 = u.1 := u.2
    have hq_sq : (u.1 : A ⧸ frattini A) ^ 2 = 1 := by
      rw [sq, mul_eq_one_iff_eq_inv]; simpa [hu_fix] using hfrat u.1
    have hq_3 : (u.1 : A ⧸ frattini A) ^ 3 = 1 := hA.mk_quotient_frattini_pow_eq_one u.1
    have hq_1 : (u.1 : A ⧸ frattini A) = 1 := by
      calc (u.1 : A ⧸ frattini A)
          = (u.1 : A ⧸ frattini A) ^ 3 * ((u.1 : A ⧸ frattini A) ^ 2)⁻¹ := by group
        _ = 1 := by rw [hq_3, hq_sq]; simp
    have hu_fratA : u.1 ∈ frattini A := (QuotientGroup.eq_one_iff u.1).mp hq_1
    rw [hA.frattini_eq_top_agemo_one, Subgroup.mem_top_agemo_iff_exists_pow, pow_one] at hu_fratA
    obtain ⟨x, hx_eq⟩ := hu_fratA
    let y : A := (x * τ x) ^ (r + 1)
    have hy_H : y ∈ Hplus := by
      change τ ((x * τ x) ^ (r + 1)) = (x * τ x) ^ (r + 1)
      have hτ2x : τ (τ x) = x := by change (τ ^ 2) x = x; rw [hτ2, MulAut.one_apply]
      rw [map_pow, map_mul, hτ2x, mul_comm' (τ x) x]
    have hy3 : (⟨y, hy_H⟩ : Hplus) ^ 3 = u := Subtype.ext (by
      change ((x * τ x) ^ (r + 1)) ^ 3 = u.1
      calc ((x * τ x) ^ (r + 1)) ^ 3
          = (x ^ 3 * (τ x) ^ 3) ^ (r + 1) := by
              rw [← pow_mul, mul_comm (r + 1) 3, pow_mul,
                Commute.mul_pow ((commute_iff_eq x (τ x)).mpr (mul_comm' x (τ x))) 3]
        _ = (u.1 * u.1) ^ (r + 1) := by rw [← map_pow τ x 3, hx_eq, hu_fix]
        _ = u.1 ^ (2 * (r + 1)) := by rw [← sq, ← pow_mul]
        _ = u.1 ^ (3 ^ m) * u.1 := by rw [h2r1, pow_succ]
        _ = u.1 := by rw [hpowA u.1, one_mul])
    exact hu_nfrat (by
      rw [hH_3.frattini_eq_top_agemo_one]
      exact hy3 ▸ Subgroup.pow_mem_agemo (Subgroup.mem_top _))
  intro a
  have hprod_mem : a * τ a ∈ Hplus := by
    change τ (a * τ a) = a * τ a
    have hτ2a : τ (τ a) = a := by change (τ ^ 2) a = a; rw [hτ2, MulAut.one_apply]
    rw [map_mul, hτ2a, mul_comm' (τ a) a]
  exact eq_inv_of_mul_eq_one_right (Subgroup.mem_bot.mp (hfixed_trivial ▸ hprod_mem))

private lemma mapQuotient_inv_frattini {M : Type*} [Group M] [Finite M] (hM : IsPGroup 3 M)
    (L : Subgroup M) [L.Characteristic] {σ : MulAut M}
    (hσ : ∀ a : M, (σ a : M ⧸ frattini M) = (a : M ⧸ frattini M)⁻¹) (q : M ⧸ L) :
    (MulAut.mapQuotient L σ q : (M ⧸ L) ⧸ frattini (M ⧸ L)) =
      (q : (M ⧸ L) ⧸ frattini (M ⧸ L))⁻¹ := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective L q
  have hmk := congrArg (QuotientGroup.mk' (frattini (M ⧸ L))) (MulAut.mapQuotient_mk L σ a)
  change QuotientGroup.mk' (frattini (M ⧸ L)) (MulAut.mapQuotient L σ (a : M ⧸ L)) =
    (QuotientGroup.mk' (frattini (M ⧸ L)) (a : M ⧸ L))⁻¹
  rw [hmk]
  have hmap_frat := hM.map_frattini_eq_of_surjective (QuotientGroup.mk'_surjective L)
  have hmem : σ a * a ∈ frattini M := (QuotientGroup.eq_one_iff (σ a * a)).mp
    (by rw [QuotientGroup.mk_mul, hσ a, inv_mul_cancel])
  have hmemQ : (QuotientGroup.mk' L) (σ a) * (QuotientGroup.mk' L) a ∈ frattini (M ⧸ L) := by
    rw [← map_mul]; exact hmap_frat ▸ Subgroup.mem_map_of_mem _ hmem
  have hq1 := (QuotientGroup.eq_one_iff _).mpr hmemQ
  rw [← QuotientGroup.mk'_apply, map_mul] at hq1
  exact eq_inv_of_mul_eq_one_left hq1

/-- Any finite metacyclic $3$-group $N$ admitting an involutive automorphism $\tau$ ($\tau^2 = 1$)
that acts as inversion on $N / \Phi(N)$ is commutative. -/
lemma isMulCommutative_of_involution_inverting_frattini_quotient
    {N : Type*} [Group N] [Finite N] [Group.IsMetacyclic N] (hN : IsPGroup 3 N)
    {τ : MulAut N} (hτ2 : τ ^ 2 = 1)
    (hfrat : ∀ a : N, (τ a : N ⧸ frattini N) = (a : N ⧸ frattini N)⁻¹) :
    IsMulCommutative N := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  by_contra hncomm
  obtain ⟨K, hK_norm, hK_inv, hKD, hDK_card⟩ :=
    exists_characteristic_le_commutator_card_quotient_prime hN hncomm
  have _ : K.Normal := hK_norm
  have _ : K.Characteristic := ⟨fun α ↦ by
    ext x; rw [Subgroup.mem_comap]
    exact ⟨fun hx ↦ hK_inv α.symm ▸ ⟨α x, hx, α.symm_apply_apply x⟩,
      fun hx ↦ hK_inv α ▸ ⟨x, hx, rfl⟩⟩⟩
  let Q₀ := N ⧸ K
  have hQ₀_3 : IsPGroup 3 Q₀ := hN.to_quotient K
  have _ : Group.IsMetacyclic Q₀ :=
    Group.IsMetacyclic.of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
  have hDQ_eq : commutator Q₀ = (commutator N).map (QuotientGroup.mk' K) :=
    (map_commutator_surjective (QuotientGroup.mk'_surjective K)).symm
  have hcard_DQ₀ : Nat.card (commutator Q₀) = 3 := by
    rw [hDQ_eq]
    let fDK : commutator N →* Q₀ := (QuotientGroup.mk' K).comp (commutator N).subtype
    have hker_fDK : K.subgroupOf (commutator N) = fDK.ker := by
      ext x; rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff x.1).symm
    have hrange_fDK : fDK.range = (commutator N).map (QuotientGroup.mk' K) := by
      ext q; rw [MonoidHom.mem_range, Subgroup.mem_map]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩,
        fun ⟨x, hxD, hxq⟩ ↦ ⟨⟨x, hxD⟩, hxq⟩⟩
    let eDK : (↥(commutator N) ⧸ K.subgroupOf (commutator N)) ≃*
        (commutator N).map (QuotientGroup.mk' K) :=
      (QuotientGroup.quotientMulEquivOfEq hker_fDK).trans
        ((QuotientGroup.quotientKerEquivRange fDK).trans (MulEquiv.subgroupCongr hrange_fDK))
    rw [← Nat.card_congr eDK.toEquiv, hDK_card]
  have hDQ₀_center : commutator Q₀ ≤ Subgroup.center Q₀ :=
    normal_le_center_of_card_eq_prime hQ₀_3 (commutator Q₀) hcard_DQ₀
  let τ₀ : MulAut Q₀ := MulAut.mapQuotient K τ
  have hτ₀_2 : τ₀ ^ 2 = 1 := by rw [← map_pow (MulAut.mapQuotient K) τ 2, hτ2, map_one]
  let A₀ := Q₀ ⧸ commutator Q₀
  have _ : IsMulCommutative A₀ :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
  let τA : MulAut A₀ := MulAut.mapQuotient (commutator Q₀) τ₀
  have hτA_2 : τA ^ 2 = 1 := by
    rw [← map_pow (MulAut.mapQuotient (commutator Q₀)) τ₀ 2, hτ₀_2, map_one]
  have hτA_inv : ∀ z : A₀, τA z = z⁻¹ :=
    inv_of_involution_inverting_frattini_quotient (hQ₀_3.to_quotient (commutator Q₀)) hτA_2
      (mapQuotient_inv_frattini hQ₀_3 (commutator Q₀) (mapQuotient_inv_frattini hN K hfrat))
  have hτ₀_mod_D : ∀ q : Q₀, ∃ c ∈ commutator Q₀, τ₀ q = q⁻¹ * c := fun q ↦ by
    have hz : (τ₀ q : A₀) = (q : A₀)⁻¹ :=
      (MulAut.mapQuotient_mk (commutator Q₀) τ₀ q).symm.trans (hτA_inv (q : A₀))
    have hmem : q * τ₀ q ∈ commutator Q₀ :=
      (QuotientGroup.eq_one_iff (q * τ₀ q)).mp (by rw [QuotientGroup.mk_mul, hz, mul_inv_cancel])
    exact ⟨q * τ₀ q, hmem, by group⟩
  have hτ₀_fix_comm : ∀ u v : Q₀, τ₀ ⁅u, v⁆ = ⁅u, v⁆ := fun u v ↦ by
    obtain ⟨cu, hcu, hu_eq⟩ := hτ₀_mod_D u
    obtain ⟨cv, hcv, hv_eq⟩ := hτ₀_mod_D v
    have hcu_Z := Subgroup.mem_center_iff.mp (hDQ₀_center hcu)
    have hcv_Z := Subgroup.mem_center_iff.mp (hDQ₀_center hcv)
    have hcomm_inv : ⁅u⁻¹ * cu, v⁻¹ * cv⁆ = ⁅u⁻¹, v⁻¹⁆ := by
      have h1 :=
        commutatorElement_mul_left_of_commutator_le_center hDQ₀_center u⁻¹ cu (v⁻¹ * cv)
      have h2 := commutatorElement_mul_right_of_commutator_le_center hDQ₀_center u⁻¹ v⁻¹ cv
      have hc1 := commutatorElement_eq_one_iff_mul_comm.mpr (hcu_Z (v⁻¹ * cv)).symm
      have hc2 := commutatorElement_eq_one_iff_mul_comm.mpr (hcv_Z u⁻¹)
      rw [h1, h2, hc1, hc2, mul_one, mul_one]
    have hinv_comm : ⁅u⁻¹, v⁻¹⁆ = ⁅u, v⁆ := by
      have h1 := commutatorElement_zpow_left_of_commutator_le_center hDQ₀_center u v⁻¹ (-1)
      have h2 := commutatorElement_zpow_right_of_commutator_le_center hDQ₀_center u v (-1)
      rw [zpow_neg_one, zpow_neg_one] at h1 h2; rw [h1, h2, inv_inv]
    rw [map_commutatorElement, hu_eq, hv_eq, hcomm_inv, hinv_comm]
  have hτ₀_fix_D : ∀ d ∈ commutator Q₀, τ₀ d = d := fun d hd ↦ by
    rw [_root_.commutator_def] at hd
    refine Subgroup.closure_induction (p := fun x _ ↦ τ₀ x = x) ?_ (map_one τ₀)
      (fun x y _ _ hx hy ↦ by rw [map_mul, hx, hy]) (fun x _ hx ↦ by rw [map_inv, hx]) hd
    rintro _ ⟨u, -, v, -, rfl⟩; exact hτ₀_fix_comm u v
  have hpow3_D : ∀ d ∈ commutator Q₀, d ^ 3 = 1 := fun d hd ↦
    congrArg Subtype.val (hcard_DQ₀ ▸ pow_card_eq_one' (x := (⟨d, hd⟩ : commutator Q₀)))
  have hτ₀_cube : ∀ q : Q₀, τ₀ (q ^ 3) = (q ^ 3)⁻¹ := fun q ↦ by
    obtain ⟨c, hc, hq_eq⟩ := hτ₀_mod_D q
    have hcZ : Commute q⁻¹ c := Subgroup.mem_center_iff.mp (hDQ₀_center hc) q⁻¹
    rw [map_pow, hq_eq, hcZ.mul_pow 3, hpow3_D c hc, mul_one, inv_pow]
  obtain ⟨NQ, hNQ_norm, hNQ_cyc, hQ_NQ_cyc⟩ :=
    Group.IsMetacyclic.exists_normal_isCyclic_quotient (G := Q₀)
  have _ : NQ.Normal := hNQ_norm; have _ : IsCyclic NQ := hNQ_cyc
  have _ : IsCyclic (Q₀ ⧸ NQ) := hQ_NQ_cyc
  have _ : IsMulCommutative (Q₀ ⧸ NQ) :=
    ⟨⟨(IsCyclic.commGroup (α := Q₀ ⧸ NQ)).mul_comm⟩⟩
  have hDQ_le_NQ : commutator Q₀ ≤ NQ :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
  have hNQ_gt : 3 < Nat.card NQ := by
    by_contra hle3
    have hNQ_eq : commutator Q₀ = NQ := Subgroup.eq_of_le_of_card_ge hDQ_le_NQ (by
      have hge3 := hcard_DQ₀ ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hDQ_le_NQ)
      omega)
    let πZ : Q₀ ⧸ NQ →* Q₀ ⧸ Subgroup.center Q₀ :=
      QuotientGroup.map NQ (Subgroup.center Q₀) (MonoidHom.id Q₀)
        (by simpa [Subgroup.map_id] using (hNQ_eq ▸ hDQ₀_center))
    have _ : IsCyclic (Q₀ ⧸ Subgroup.center Q₀) := isCyclic_of_surjective πZ fun z ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ z; exact ⟨(g : Q₀ ⧸ NQ), rfl⟩
    have _ : IsMulCommutative Q₀ :=
      (QuotientGroup.mk' (Subgroup.center Q₀)).isMulCommutative_of_isCyclic_of_ker_le_center
        (QuotientGroup.ker_mk' _).le
    rw [commutator_eq_bot_of_comm, Subgroup.card_bot] at hcard_DQ₀; omega
  obtain ⟨mN, hmN⟩ := IsPGroup.iff_card.mp (hQ₀_3.to_subgroup NQ)
  have hmN_ge2 : 2 ≤ mN := by
    by_contra hlt2; rcases (by omega : mN = 0 ∨ mN = 1) with rfl | rfl <;> omega
  obtain ⟨gN, hgN⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hNQ_cyc
  have hord_gN : orderOf gN.1 = 3 ^ mN := by
    rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hgN, Subgroup.card_top, hmN]
  let d₀ : Q₀ := (gN.1 ^ (3 ^ (mN - 2))) ^ 3
  have hd₀_pow : d₀ = gN.1 ^ (3 ^ (mN - 1)) := by
    dsimp [d₀]; rw [← pow_mul, ← pow_succ, show mN - 2 + 1 = mN - 1 by omega]
  have hd₀_ord : orderOf d₀ = 3 := by
    rw [hd₀_pow, orderOf_pow, hord_gN, Nat.gcd_eq_right (Nat.pow_dvd_pow 3 (by omega)),
      show 3 ^ mN = 3 ^ (mN - 1) * 3 by rw [← pow_succ, show mN - 1 + 1 = mN by omega],
      Nat.mul_div_cancel_left _ (pow_pos (by decide) _)]
  let D_sub : Subgroup NQ := (commutator Q₀).subgroupOf NQ
  let d₀_sub : NQ := ⟨d₀, hd₀_pow ▸ pow_mem gN.2 _⟩
  let Z_sub : Subgroup NQ := Subgroup.zpowers d₀_sub
  have hDZ_eq : D_sub = Z_sub := by
    refine Subgroup.eq_of_le_of_card_ge (fun x hx ↦ ?_) (by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDQ_le_NQ).toEquiv, hcard_DQ₀,
        Nat.card_zpowers, ← Subgroup.orderOf_coe, hd₀_ord])
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgN.symm ▸ Subgroup.mem_top x)
    have hdvd_ord := orderOf_dvd_iff_zpow_eq_one.mpr
      (zpow_mul gN.1 k 3 ▸ (mod_cast hpow3_D (gN.1 ^ k) hx : (gN.1 ^ k) ^ (3 : ℤ) = 1))
    rw [hord_gN, Nat.cast_pow, Nat.cast_ofNat] at hdvd_ord; obtain ⟨t, ht⟩ := hdvd_ord
    have hk_eq : k = (3 : ℤ) ^ (mN - 1) * t := by
      rw [show (3 : ℤ) ^ mN = (3 : ℤ) ^ (mN - 1) * 3 by
        rw [← pow_succ, show mN - 1 + 1 = mN by omega]] at ht; linarith
    refine Subgroup.mem_zpowers_iff.mpr ⟨t, Subtype.ext ?_⟩
    change d₀ ^ t = gN.1 ^ k; rw [hd₀_pow, hk_eq, zpow_mul]; norm_cast
  have hd₀_mem_D : d₀ ∈ commutator Q₀ :=
    show d₀_sub ∈ D_sub from hDZ_eq.symm ▸ Subgroup.mem_zpowers d₀_sub
  have hd₀_sq : d₀ ^ 2 = 1 := by
    rw [sq, mul_eq_one_iff_eq_inv]
    exact (hτ₀_fix_D d₀ hd₀_mem_D).symm.trans (hτ₀_cube (gN.1 ^ (3 ^ (mN - 2))))
  exact absurd (hd₀_ord ▸ orderOf_dvd_of_pow_eq_one hd₀_sq : 3 ∣ 2) (by decide)

end TauCeti.Algebra.SchacherSonnProof

