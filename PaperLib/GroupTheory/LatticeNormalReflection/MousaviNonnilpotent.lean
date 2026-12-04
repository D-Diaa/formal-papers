module

public import PaperLib.GroupTheory.LatticeNormalReflection.MousaviCases
public import PaperLib.GroupTheory.LatticeNormalReflection.MousaviConverse

import PaperLib.GroupTheory.Finite.CoprimeActionReduction
import PaperLib.GroupTheory.Finite.NormalSylowComplement
import PaperLib.GroupTheory.LatticeNormalReflection.BrandlClassification
import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.Torsion.PiCoprimeDecomposition
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.PGroup
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Mousavi's Classification: Non-Nilpotent and Composite Nilpotent Cases ($\gamma(G) = 2$)

This module proves the **non-nilpotent** and **composite nilpotent** halves of **Mousavi's
Theorem (1999)** classifying finite groups with exactly two conjugacy classes of non-normal
subgroups ($\gamma(G) = \mathrm{nonNormalConjClassCount}(G) = 2$). Combined with the converse
computations in `MousaviConverse.lean`, this completely settles Types (1)–(5) of Mousavi's
classification.

## Main declarations

- `Group.mousavi_of_isNilpotent_not_isPGroup`: a finite nilpotent group $G$ which is not a
  $p$-group for any prime $p$ and satisfies $\gamma(G) = 2$ is isomorphic to
  $\mathrm{ModularMaximalCyclicGroup}\ p\ k \times$
  $\mathrm{Multiplicative}\ (\mathbb{Z}/q\mathbb{Z})$
  for distinct primes $p, q$ and $k \in \mathbb{N}$ with $p \neq 2 \lor 0 < k$ (Type (5)).
- `Group.mousavi_of_not_isNilpotent`: a finite non-nilpotent group $G$ with $\gamma(G) = 2$ is
  isomorphic to one of the four non-nilpotent families:
  1. $A_4 = \mathrm{alternatingGroup}\ (\mathrm{Fin}\ 4)$;
  2. $\mathrm{SplitMetacyclicGroup}\ q\ (p^n)\ u\ hu$ with $p, q$ prime, $n \ge 2$,
     $\mathrm{orderOf}\ u = p^2$;
  3. $\mathrm{SplitMetacyclicGroup}\ r\ (p^n)\ u\ hu \times$
     $\mathrm{Multiplicative}\ (\mathbb{Z}/q\mathbb{Z})$
     with primes $p, q, r$, $p \neq q$, $q \neq r$, $n \ge 1$, $\mathrm{orderOf}\ u = p$;
  4. $\mathrm{SplitMetacyclicGroup}\ (q^2)\ (p^n)\ u\ hu$ with distinct primes $p, q$,
     $n \ge 1$, $\mathrm{orderOf}\ u = p$.

## Source correspondence

- Mousavi (1999), *On finite groups with few non-normal subgroups*, Comm. Algebra 27 (1999),
  3143–3151.
- Lazorec & Tărnăuceanu (2018), *Finite groups with two relative subgroup commutativity degrees*
  (`arXiv:1801.09133`), Theorem 2.2 (types (1)–(5)).
-/

@[expose] public section

open scoped Pointwise commutatorElement
open PaperLib.Subgroup PaperLib.Sylow

namespace Group

section CompositeNilpotent

variable {G : Type*} [Group G]

private lemma commute_of_normal_disjoint {M P₀ : Subgroup G} [hM : M.Normal] [hP₀ : P₀.Normal]
    (hinf : M ⊓ P₀ = ⊥) {x m : G} (hx : x ∈ P₀) (hm : m ∈ M) : Commute x m :=
  (Subgroup.commute_of_normal_of_disjoint M P₀ hM hP₀ (disjoint_iff.mpr hinf) m x hm hx).symm

/-- A finite nilpotent group whose Sylow subgroups are all Dedekind is itself Dedekind. -/
private lemma isDedekind_of_forall_sylow_isDedekind [Finite G] (hnil : IsNilpotent G)
    (hsylow : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsDedekind P) : IsDedekind G := by
  suffices h : ∀ (n : ℕ) (H : Type _) [Group H] [Finite H], Nat.card H = n → IsNilpotent H →
      (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p H), IsDedekind P) → IsDedekind H from
    h (Nat.card G) G rfl hnil hsylow
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H _ _ hcard hH_nil hH_syl
    by_cases hH1 : n ≤ 1
    · have htriv : Subsingleton H :=
        Finite.card_le_one_iff_subsingleton.mp (hcard ▸ hH1)
      exact ⟨fun K ↦ ⟨fun x hx g ↦ by
        rw [Subsingleton.elim (g * x * g⁻¹) x]; exact hx⟩⟩
    · have hn_gt : 1 < n := by omega
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn_gt.ne'
      have : Fact p.Prime := ⟨hp⟩
      obtain P : Sylow p H := Classical.arbitrary ..
      have hH_norm : ∀ (s : ℕ) [Fact s.Prime] (R : Sylow s H), (R : Subgroup H).Normal :=
        ((isNilpotent_of_finite_tfae (G := H)).out 1 4 rfl rfl).mp hH_nil
      obtain ⟨K, hK_norm, hK_cop, hK_inf_P, hK_sup_P, hH_card_mul, _⟩ :=
        exists_normal_hall_complement P fun s _ R _ ↦ hH_norm s R
      let PSub : Subgroup H := (P : Subgroup H)
      have hP_norm : PSub.Normal := hH_norm p P
      let e : H ≃* PSub × K :=
        mulEquivProdOfNormal (A := PSub) (B := K) (by rwa [inf_comm]) (by rwa [sup_comm])
      have hP_gt : 1 < Nat.card PSub := by
        change 1 < Nat.card (P : Subgroup H)
        rw [P.card_eq_multiplicity]
        exact one_lt_pow₀ hp.one_lt
          (Nat.Prime.factorization_pos_of_dvd hp (by omega) (hcard ▸ hpdvd)).ne'
      have hK_lt : Nat.card K < n := by
        rw [← hcard, hH_card_mul]
        exact lt_mul_of_one_lt_right Nat.card_pos hP_gt
      have hK_ded : IsDedekind K := by
        refine ih (Nat.card K) hK_lt K rfl (Subgroup.isNilpotent K) fun q hq Q ↦ ?_
        have hQ_p : IsPGroup q ((Q : Subgroup K).map K.subtype) :=
          Q.isPGroup.map K.subtype
        obtain ⟨R, hQ_le_R⟩ := hQ_p.exists_le_sylow
        have hR_ded : IsDedekind R := hH_syl q R
        refine ⟨fun J ↦ ⟨fun x hx g ↦ ?_⟩⟩
        let J' : Subgroup R :=
          ((J.map (Q : Subgroup K).subtype).map K.subtype).subgroupOf (R : Subgroup H)
        have hJ'_norm : J'.Normal := hR_ded.normal J'
        have hxJ' : (⟨(x.1 : H), hQ_le_R ⟨x.1, x.2, rfl⟩⟩ : R) ∈ J' :=
          ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
        have hg_mem : (g.1 : H) ∈ (R : Subgroup H) := hQ_le_R ⟨g.1, g.2, rfl⟩
        have hconj := hJ'_norm.conj_mem _ hxJ' ⟨g.1, hg_mem⟩
        rcases hconj with ⟨y, ⟨z, hzJ, hyz⟩, hEq⟩
        have hz_eq : (z.1 : H) = (g.1 : H) * (x.1 : H) * (g.1 : H)⁻¹ := by
          simpa [← hyz] using hEq
        have hz_eq_Q : z = g * x * g⁻¹ := Subtype.ext (Subtype.ext hz_eq)
        exact hz_eq_Q ▸ hzJ
      have hP_ded : IsDedekind PSub := hH_syl p P
      have hcop : AreCoprimeMulTorsion PSub K := by
        apply areCoprimeMulTorsion_of_natCoprime_card
        change Nat.Coprime (Nat.card (P : Subgroup H)) (Nat.card K)
        rw [P.card_eq_multiplicity]
        exact hK_cop.symm.pow_left _
      have hγ_zero : nonNormalConjClassCount (PSub × K) = 0 := by
        rw [nonNormalConjClassCount_prod_of_isDedekind_right hcop,
          (nonNormalConjClassCount_eq_zero_iff (G := PSub)).mpr hP_ded, zero_mul]
      rw [← nonNormalConjClassCount_eq_zero_iff, nonNormalConjClassCount_congr e, hγ_zero]

/-- **Composite nilpotent case of Mousavi's Theorem** (Type (5)): a finite nilpotent group `G`
which is not a `p`-group for any prime `p` and satisfies $\gamma(G) = 2$ is isomorphic to
$\mathrm{Mod}_{p, k} \times \mathbb{Z}_q$ for distinct primes $p, q$ and $k \in \mathbb{N}$ with
$p \neq 2 \lor 0 < k$. -/
theorem mousavi_of_isNilpotent_not_isPGroup [Finite G]
    (hγ : nonNormalConjClassCount G = 2) (hnil : IsNilpotent G)
    (hnp : ∀ p, p.Prime → ¬ IsPGroup p G) :
    ∃ (p q k : ℕ), p.Prime ∧ q.Prime ∧ p ≠ q ∧ (p ≠ 2 ∨ 0 < k) ∧
      Nonempty (G ≃* ModularMaximalCyclicGroup p k × Multiplicative (ZMod q)) := by
  have hsylow_norm : ∀ (s : ℕ) [Fact s.Prime] (R : Sylow s G), (R : Subgroup G).Normal :=
    ((isNilpotent_of_finite_tfae (G := G)).out 1 4 rfl rfl).mp hnil
  obtain ⟨H₁, _, hH₁_not_norm, _, _, _⟩ :=
    nonNormalConjClassCount_eq_two_iff_exists_orbits.mp hγ
  have hnot_ded : ¬ IsDedekind G := fun hD ↦ hH₁_not_norm (hD.normal H₁)
  have hex_p : ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), ¬ IsDedekind P := by
    by_contra hall_ded
    push Not at hall_ded
    exact hnot_ded (isDedekind_of_forall_sylow_isDedekind hnil fun p _ P ↦ hall_ded p ‹_› P)
  obtain ⟨p, hp_fact, P, hP_not_ded⟩ := hex_p
  have hp : p.Prime := hp_fact.out
  obtain ⟨K, hK_norm, hK_cop, hK_inf_P, hK_sup_P, _, _⟩ :=
    exists_normal_hall_complement P fun s _ R _ ↦ hsylow_norm s R
  let PSub : Subgroup G := (P : Subgroup G)
  have hP_norm : PSub.Normal := hsylow_norm p P
  let e : G ≃* PSub × K :=
    mulEquivProdOfNormal (A := PSub) (B := K) (by rwa [inf_comm]) (by rwa [sup_comm])
  have hcop_PK : AreCoprimeMulTorsion PSub K := by
    apply areCoprimeMulTorsion_of_natCoprime_card
    change Nat.Coprime (Nat.card (P : Subgroup G)) (Nat.card K)
    rw [P.card_eq_multiplicity]
    exact hK_cop.symm.pow_left _
  have hK_ne_bot : K ≠ ⊥ := fun hbot ↦ hnp p hp <| by
    have hP_top : (P : Subgroup G) = ⊤ := by rwa [hbot, bot_sup_eq] at hK_sup_P
    exact IsPGroup.of_surjective P.isPGroup (P : Subgroup G).subtype
      (fun g ↦ ⟨⟨g, hP_top ▸ Subgroup.mem_top g⟩, rfl⟩)
  have hγ_prod : nonNormalConjClassCount (PSub × K) = 2 := by
    rw [← nonNormalConjClassCount_congr e, hγ]
  have hK_ded : IsDedekind K := by
    by_contra hK_not_ded
    have hex_H : ∃ H : Subgroup PSub, ¬ H.Normal := by
      by_contra h; push Not at h; exact hP_not_ded ⟨h⟩
    have hex_J : ∃ J : Subgroup K, ¬ J.Normal := by
      by_contra h; push Not at h; exact hK_not_ded ⟨h⟩
    obtain ⟨H, hH⟩ := hex_H
    obtain ⟨J, hJ⟩ := hex_J
    obtain ⟨A, B, _, _, _, hall⟩ := nonNormalConjClassCount_eq_two_iff_exists_orbits.mp hγ_prod
    have h1_nn : ¬ (H.prod (⊥ : Subgroup K)).Normal := fun hN ↦ hH ⟨fun x hx g ↦ by
      have := hN.conj_mem (x, 1) ⟨hx, rfl⟩ (g, 1)
      simpa using this.1⟩
    have h2_nn : ¬ ((⊥ : Subgroup PSub).prod J).Normal := fun hN ↦ hJ ⟨fun y hy k ↦ by
      have := hN.conj_mem (1, y) ⟨rfl, hy⟩ (1, k)
      simpa using this.2⟩
    have h3_nn : ¬ (H.prod (⊤ : Subgroup K)).Normal := fun hN ↦ hH ⟨fun x hx g ↦ by
      have := hN.conj_mem (x, 1) ⟨hx, trivial⟩ (g, 1)
      simpa using this.1⟩
    have hcard_prod : ∀ (U : Subgroup PSub) (V : Subgroup K),
        Nat.card (U.prod V) = Nat.card U * Nat.card V := fun U V ↦ by
      rw [Nat.card_congr (U.prodEquiv V).toEquiv, Nat.card_prod]
    have h12_ne : Nat.card (H.prod (⊥ : Subgroup K)) ≠
        Nat.card ((⊥ : Subgroup PSub).prod J) := fun heq ↦ by
      rw [hcard_prod, hcard_prod, Subgroup.card_bot, Subgroup.card_bot, mul_one, one_mul] at heq
      have hH_gt : 1 < Nat.card H :=
        (Subgroup.one_lt_card_iff_ne_bot H).mpr fun hb ↦ hH (hb ▸ Subgroup.normal_bot)
      have hcop_HJ : Nat.Coprime (Nat.card H) (Nat.card J) :=
        ((hK_cop.symm.pow_left _).coprime_dvd_left
          (P.card_eq_multiplicity ▸ Subgroup.card_subgroup_dvd_card H)).coprime_dvd_right
          (Subgroup.card_subgroup_dvd_card J)
      rw [heq] at hcop_HJ
      have hJ1 : Nat.card J = 1 := Nat.eq_one_of_dvd_coprimes hcop_HJ dvd_rfl dvd_rfl
      omega
    have h13_ne :
        Nat.card (H.prod (⊥ : Subgroup K)) ≠ Nat.card (H.prod (⊤ : Subgroup K)) := by
      rw [hcard_prod, hcard_prod, Subgroup.card_bot, Subgroup.card_top, mul_one]
      have hK_gt : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK_ne_bot
      have hH_pos : 0 < Nat.card H := Nat.card_pos
      nlinarith
    have h23_ne : Nat.card ((⊥ : Subgroup PSub).prod J) ≠
        Nat.card (H.prod (⊤ : Subgroup K)) := fun heq ↦ by
      rw [hcard_prod, hcard_prod, Subgroup.card_bot, Subgroup.card_top, one_mul] at heq
      have hH_gt : 1 < Nat.card H :=
        (Subgroup.one_lt_card_iff_ne_bot H).mpr fun hb ↦ hH (hb ▸ Subgroup.normal_bot)
      have hJ_le : Nat.card J ≤ Nat.card K :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card J)
      have hK_pos : 0 < Nat.card K := Nat.card_pos
      nlinarith
    rcases hall _ h1_nn with h1A | h1B <;> rcases hall _ h2_nn with h2A | h2B <;>
        rcases hall _ h3_nn with h3A | h3B
    · exact h12_ne ((natCard_eq_of_mem_orbit h1A).trans (natCard_eq_of_mem_orbit h2A).symm)
    · exact h12_ne ((natCard_eq_of_mem_orbit h1A).trans (natCard_eq_of_mem_orbit h2A).symm)
    · exact h13_ne ((natCard_eq_of_mem_orbit h1A).trans (natCard_eq_of_mem_orbit h3A).symm)
    · exact h23_ne ((natCard_eq_of_mem_orbit h2B).trans (natCard_eq_of_mem_orbit h3B).symm)
    · exact h23_ne ((natCard_eq_of_mem_orbit h2A).trans (natCard_eq_of_mem_orbit h3A).symm)
    · exact h13_ne ((natCard_eq_of_mem_orbit h1B).trans (natCard_eq_of_mem_orbit h3B).symm)
    · exact h12_ne ((natCard_eq_of_mem_orbit h1B).trans (natCard_eq_of_mem_orbit h2B).symm)
    · exact h12_ne ((natCard_eq_of_mem_orbit h1B).trans (natCard_eq_of_mem_orbit h2B).symm)
  have hprod_eq := nonNormalConjClassCount_prod_of_isDedekind_right hcop_PK
  rw [hγ_prod] at hprod_eq
  have hγP_pos : 0 < nonNormalConjClassCount PSub := by
    by_contra h0
    have h0' : nonNormalConjClassCount PSub = 0 := by omega
    rw [h0', zero_mul] at hprod_eq
    omega
  classical
  have hK_sub_ge : 2 ≤ Nat.card (Subgroup K) := by
    have hbot_ne_top : (⊥ : Subgroup K) ≠ (⊤ : Subgroup K) := fun heq ↦ by
      have hK1 : Nat.card K = 1 := by
        rw [← Subgroup.card_top, ← heq, Subgroup.card_bot]
      exact hK_ne_bot ((Subgroup.eq_bot_iff_card K).mpr hK1)
    let _ := Fintype.ofFinite (Subgroup K)
    rw [Nat.card_eq_fintype_card]
    have hsub : ({⊥, ⊤} : Finset (Subgroup K)) ⊆ Finset.univ := Finset.subset_univ _
    have hcard_pair : ({⊥, ⊤} : Finset (Subgroup K)).card = 2 := Finset.card_pair hbot_ne_top
    exact hcard_pair ▸ Finset.card_le_card hsub
  have hγP_eq : nonNormalConjClassCount PSub = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp ⟨Nat.card (Subgroup K), hprod_eq⟩ with h1 | h2
    · exact h1
    · rw [h2] at hprod_eq
      have : Nat.card (Subgroup K) = 1 := by omega
      omega
  have hK_sub_eq : Nat.card (Subgroup K) = 2 := by
    rw [hγP_eq, one_mul] at hprod_eq; exact hprod_eq.symm
  have hK_gt : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK_ne_bot
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hK_gt.ne'
  have hqp_ne : p ≠ q := fun heq ↦
    hq.not_dvd_one (hK_cop.gcd_eq_one ▸ Nat.dvd_gcd hqdvd (heq ▸ dvd_rfl))
  have hK_card : Nat.card K = q := by
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨Q₀, hQ₀⟩ :=
      Sylow.exists_subgroup_card_pow_prime (G := K) q (n := 1) (by rw [pow_one]; exact hqdvd)
    have hQ₀_ne_bot : Q₀ ≠ ⊥ :=
      (Subgroup.one_lt_card_iff_ne_bot Q₀).mp (by rw [hQ₀, pow_one]; exact hq.one_lt)
    have hQ₀_eq_top : Q₀ = ⊤ := by
      by_contra hne_top
      let _ := Fintype.ofFinite (Subgroup K)
      have hbot_ne_top : (⊥ : Subgroup K) ≠ (⊤ : Subgroup K) := fun heq ↦ by
        have hK1 : Nat.card K = 1 := by rw [← Subgroup.card_top, ← heq, Subgroup.card_bot]
        omega
      have hcard3 : ({⊥, Q₀, ⊤} : Finset (Subgroup K)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne_top]
        simp [hQ₀_ne_bot.symm, hbot_ne_top]
      have hle : 3 ≤ Nat.card (Subgroup K) := by
        rw [Nat.card_eq_fintype_card, ← hcard3]
        exact Finset.card_le_card (Finset.subset_univ _)
      omega
    rw [← Subgroup.card_top, ← hQ₀_eq_top, hQ₀, pow_one]
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  let eK : K ≃* Multiplicative (ZMod q) :=
    mulEquivOfPrimeCardEq hK_card (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  obtain ⟨k, hk_cond, ⟨eP⟩⟩ := brandl_of_isPGroup hp P.isPGroup hγP_eq
  exact ⟨p, q, k, hp, hq, hqp_ne, hk_cond, ⟨e.trans (MulEquiv.prodCongr eP eK)⟩⟩

end CompositeNilpotent

section NonNilpotent

variable {G : Type*} [Group G]

/-- **Case C of Mousavi's non-nilpotent theorem**: `G = M ⋊ P` where `P` is a non-normal Sylow
`p`-subgroup, `M ⊴ G` is the Hall `p'`-subgroup, and the second non-normal orbit representative
`K` is neither contained in `M` nor conjugate to a subgroup of `P`. Then `G` is Type (3)
`(Z_r ⋊ Z_{p^n}) × Z_q` or Type (4) `Z_{q^2} ⋊ Z_{p^n}`. -/
private lemma mousavi_caseC [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hP_nn : ¬ (P : Subgroup G).Normal) {M K : Subgroup G} [hM_norm : M.Normal]
    (hM_cop : Nat.Coprime (Nat.card M) p) (hM_inf_P : M ⊓ (P : Subgroup G) = ⊥)
    (hM_sup_P : M ⊔ (P : Subgroup G) = ⊤)
    (hG_card : Nat.card G = Nat.card M * Nat.card (P : Subgroup G))
    (hK_nn : ¬ K.Normal) (hK_not_M : ¬ K ≤ M)
    (hK_not_conjP : ∀ g : ConjAct G, ¬ (g • K ≤ (P : Subgroup G)))
    (hall : ∀ H : Subgroup G, ¬ H.Normal →
      H ∈ MulAction.orbit (ConjAct G) (P : Subgroup G) ∨
      H ∈ MulAction.orbit (ConjAct G) K) :
    (∃ q r n, q.Prime ∧ r.Prime ∧ p ≠ q ∧ q ≠ r ∧ 1 ≤ n ∧
      ∃ (u : (ZMod r)ˣ), orderOf u = p ∧ ∃ (hu : u ^ (p ^ n) = 1),
        Nonempty (G ≃* SplitMetacyclicGroup r (p ^ n) u hu × Multiplicative (ZMod q))) ∨
    (∃ q n, q.Prime ∧ p ≠ q ∧ 1 ≤ n ∧
      ∃ (u : (ZMod (q ^ 2))ˣ), orderOf u = p ∧ ∃ (hu : u ^ (p ^ n) = 1),
        Nonempty (G ≃* SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu)) := by
  have hp : p.Prime := Fact.out
  have hP_pos : 0 < (Nat.card G).factorization p := by
    by_contra h0
    have h0' : (Nat.card G).factorization p = 0 := by omega
    have hbot : (P : Subgroup G) = ⊥ :=
      (Subgroup.eq_bot_iff_card _).mpr (by rw [P.card_eq_multiplicity, h0', pow_zero])
    exact hP_nn (hbot ▸ Subgroup.normal_bot)
  have hM_sub_norm : ∀ S : Subgroup G, S ≤ M → S.Normal := fun S hSM ↦ by
    by_contra hS_nn
    rcases hall S hS_nn with ho | ⟨g, hg⟩
    · have hEq := natCard_eq_of_mem_orbit ho
      have hcop := hM_cop.coprime_dvd_left (Subgroup.card_dvd_of_le hSM)
      rw [hEq, P.card_eq_multiplicity] at hcop
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p hP_pos.ne') dvd_rfl)
    · apply hK_not_M
      intro x hxK
      have h1 : ConjAct.ofConjAct g * x * (ConjAct.ofConjAct g)⁻¹ ∈ S := by
        rw [← hg, ← ConjAct.toConjAct_ofConjAct g, mem_toConjAct_smul_iff]
        simpa [mul_assoc] using hxK
      simpa [mul_assoc] using hM_norm.conj_mem' _ (hSM h1) (ConjAct.ofConjAct g)
  have hP_lt_norm : ∀ H : Subgroup G, H < (P : Subgroup G) → H.Normal := fun H hH ↦ by
    by_contra hH_nn
    rcases hall H hH_nn with ho | ⟨g, hg⟩
    · exact (card_lt_of_lt hH).ne (natCard_eq_of_mem_orbit ho)
    · have hg' : g • K = H := hg
      exact hK_not_conjP g (hg' ▸ hH.le)
  have hP_cyc : IsCyclic (P : Subgroup G) := isCyclic_of_forall_lt_normal hP_nn hP_lt_norm
  set n := (Nat.card G).factorization p with hn_def
  obtain ⟨b, P₀, hbP, hb_ord, hP_eq, hP₀_eq, hP₀_lt, _, _⟩ :=
    exists_unique_maximal_of_isCyclic_prime_pow hp hP_pos hP_cyc P.card_eq_multiplicity
  have hP₀_norm : P₀.Normal := hP_lt_norm P₀ hP₀_lt
  have hbp_comm_M : ∀ x ∈ M, Commute (b ^ p) x := fun x hx ↦
    commute_of_normal_disjoint (eq_bot_iff.mpr ((inf_le_inf_left M hP₀_lt.le).trans hM_inf_P.le))
      (hP₀_eq ▸ Subgroup.mem_zpowers (b ^ p)) hx
  let L : Subgroup G := M ⊓ K
  have hL_le_M : L ≤ M := inf_le_left
  have hL_norm : L.Normal := hM_sub_norm L hL_le_M
  have hL_ne_bot : L ≠ ⊥ := fun hbot ↦ by
    have hinj : Function.Injective ((QuotientGroup.mk' M).domRestrict K) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro ⟨x, hx⟩ hker
      have hker' : QuotientGroup.mk' M x = 1 := hker
      have hxM : x ∈ M := (QuotientGroup.eq_one_iff x).mp hker'
      have hxL : x ∈ L := ⟨hxM, hx⟩
      rw [hbot, Subgroup.mem_bot] at hxL
      exact Subtype.ext hxL
    have hK_dvd_P : Nat.card K ∣ Nat.card (P : Subgroup G) := by
      have h1 : Nat.card K = Nat.card ((QuotientGroup.mk' M).domRestrict K).range :=
        Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
      have hq_card : Nat.card (G ⧸ M) = Nat.card (P : Subgroup G) := by
        have hm := M.index_mul_card
        rw [M.index_eq_card, hG_card, mul_comm] at hm
        exact Nat.mul_left_cancel Nat.card_pos hm
      rw [h1, ← hq_card]
      exact Subgroup.card_subgroup_dvd_card _
    have hK_p : IsPGroup p K := by
      rw [IsPGroup.iff_card]
      exact (Nat.dvd_prime_pow hp).mp (P.card_eq_multiplicity ▸ hK_dvd_P) |>.imp
        fun _ h ↦ h.2
    obtain ⟨PK, hK_le_PK⟩ := hK_p.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G PK P
    refine hK_not_conjP (ConjAct.toConjAct g) ?_
    intro x hx
    rw [mem_toConjAct_smul_iff] at hx
    have hx' : x ∈ (g • PK : Sylow p G) := by
      refine ⟨g⁻¹ * x * g, hK_le_PK hx, ?_⟩
      change g * (g⁻¹ * x * g) * g⁻¹ = x; group
    rwa [hg] at hx'
  have hL_lt_M : L < M := lt_of_le_of_ne hL_le_M fun heq ↦ by
    have hM_le_K : M ≤ K := heq ▸ inf_le_right
    apply hK_nn
    have hG_quot_comm : IsMulCommutative (G ⧸ M) := by
      have hsurj : Function.Surjective ((QuotientGroup.mk' M).domRestrict (P : Subgroup G)) := by
        intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
        have hg : g ∈ (((P : Subgroup G) ⊔ M : Subgroup G) : Set G) := by
          rw [sup_comm, hM_sup_P]; exact Subgroup.mem_top g
        rw [Subgroup.mul_normal (P : Subgroup G) M] at hg
        rcases Set.mem_mul.mp hg with ⟨y, hy, m, hm, rfl⟩
        refine ⟨⟨y, hy⟩, ?_⟩
        change QuotientGroup.mk' M y = QuotientGroup.mk' M (y * m)
        have hm1 : QuotientGroup.mk' M m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
        rw [map_mul, hm1, mul_one]
      have hP_comm : IsMulCommutative (P : Subgroup G) :=
        ⟨⟨(IsCyclic.commGroup (α := (P : Subgroup G))).mul_comm⟩⟩
      refine ⟨⟨fun x y ↦ ?_⟩⟩
      obtain ⟨a, rfl⟩ := hsurj x
      obtain ⟨c, rfl⟩ := hsurj y
      rw [← map_mul, ← map_mul, hP_comm.is_comm.comm a c]
    refine ⟨fun x hx g ↦ ?_⟩
    have hcomm : ⁅g, x⁆ ∈ M := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' M ⁅g, x⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact hG_quot_comm.is_comm.comm _ _
    have heq' : g * x * g⁻¹ = ⁅g, x⁆ * x := by rw [commutatorElement_def]; group
    rw [heq']
    exact K.mul_mem (hM_le_K hcomm) hx
  have hcomm_ne : ⁅M, (P : Subgroup G)⁆ ≠ ⊥ :=
    commutator_ne_bot_of_not_normal hM_sup_P hP_nn
  have hSP_norm_of_ne : ∀ S : Subgroup G, S ≠ ⊥ → S < M → S ≠ L →
      (S ⊔ (P : Subgroup G)).Normal := by
    intro S hS_ne hS_lt hS_ne_L
    have hS_norm : S.Normal := hM_sub_norm S hS_lt.le
    by_contra hSP_nn
    rcases hall (S ⊔ (P : Subgroup G)) hSP_nn with ho | ⟨g, hg⟩
    · have hgt : (P : Subgroup G) < S ⊔ (P : Subgroup G) :=
        lt_sup_of_disjoint_ne_bot hM_inf_P hS_lt.le hS_ne
      exact (card_lt_of_lt hgt).ne' (natCard_eq_of_mem_orbit ho)
    · have hmod : M ⊓ (S ⊔ (P : Subgroup G)) = S := by
        have h1 := Subgroup.inf_sup_assoc_of_le (H := (P : Subgroup G)) (K := M) (N := S)
          (Subgroup.mul_normal (P : Subgroup G) S) hS_lt.le
        rw [sup_comm S (P : Subgroup G), ← h1, hM_inf_P, bot_sup_eq]
      have hM_inf_gK : M ⊓ (g • K) = L := by
        ext x
        rw [Subgroup.mem_inf, ← ConjAct.toConjAct_ofConjAct g, mem_toConjAct_smul_iff]
        constructor
        · rintro ⟨hxM, hxK⟩
          have hxM' : (ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g ∈ M :=
            hM_norm.conj_mem' x hxM (ConjAct.ofConjAct g)
          have hmemL : (ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g ∈ L := ⟨hxM', hxK⟩
          simpa [mul_assoc] using hL_norm.conj_mem _ hmemL (ConjAct.ofConjAct g)
        · intro hxL
          refine ⟨hL_le_M hxL, ?_⟩
          exact (hL_norm.conj_mem' x hxL (ConjAct.ofConjAct g)).2
      exact hS_ne_L (by rw [← hmod, ← hg, hM_inf_gK])
  have hcomm_le_of_ne : ∀ S : Subgroup G, S ≠ ⊥ → S < M → S ≠ L →
      ⁅M, (P : Subgroup G)⁆ ≤ S := by
    intro S hS_ne hS_lt hS_ne_L
    have hS_norm : S.Normal := hM_sub_norm S hS_lt.le
    exact commutator_le_of_sup_normal hM_inf_P hS_lt.le (hSP_norm_of_ne S hS_ne hS_lt hS_ne_L)
  have hL_gt : 1 < Nat.card L := (Subgroup.one_lt_card_iff_ne_bot L).mpr hL_ne_bot
  obtain ⟨q, hq, hq_dvd_L⟩ := Nat.exists_prime_and_dvd hL_gt.ne'
  have : Fact q.Prime := ⟨hq⟩
  have hqp : q ≠ p := fun heq ↦
    hq.not_dvd_one (hM_cop.gcd_eq_one ▸
      Nat.dvd_gcd (hq_dvd_L.trans (Subgroup.card_dvd_of_le hL_le_M)) (heq ▸ dvd_rfl))
  by_cases hM_q : IsPGroup q M
  · -- **Subcase C2**: `M` is a `q`-group! Show `M` is cyclic of order `q ^ 2` (Type (4)).
    obtain ⟨d, hd_card⟩ := hM_q.exists_card_eq
    have hd_ge2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d ≤ 1 := by omega
      interval_cases d
      · rw [pow_zero] at hd_card
        exact hL_ne_bot (eq_bot_iff.mpr ((Subgroup.eq_bot_iff_card M).mpr hd_card ▸ hL_le_M))
      · rw [pow_one] at hd_card
        rcases (Nat.dvd_prime hq).mp (hd_card ▸ Subgroup.card_dvd_of_le hL_le_M) with h1 | hq'
        · exact hL_ne_bot ((Subgroup.eq_bot_iff_card L).mpr h1)
        · exact hL_lt_M.ne (Subgroup.eq_of_le_of_card_ge hL_le_M (by rw [hq', hd_card]))
    -- `M` has a unique subgroup of order `q`.
    have huniq_q : ∀ (S₁ S₂ : Subgroup G), S₁ ≤ M → S₂ ≤ M →
        Nat.card S₁ = q → Nat.card S₂ = q → S₁ = S₂ := by
      intro S₁ S₂ hS₁M hS₂M hS₁_card hS₂_card
      by_contra hne
      have hS₁_norm : S₁.Normal := hM_sub_norm S₁ hS₁M
      have hS₂_norm : S₂.Normal := hM_sub_norm S₂ hS₂M
      have hinf : S₁ ⊓ S₂ = ⊥ := by
        rcases (Nat.dvd_prime hq).mp
            (hS₁_card ▸ Subgroup.card_dvd_of_le inf_le_left) with h1 | hq'
        · exact (Subgroup.eq_bot_iff_card _).mpr h1
        · exfalso
          have h1 : S₁ ⊓ S₂ = S₁ :=
            Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hq', hS₁_card])
          have hle : S₁ ≤ S₂ := h1 ▸ inf_le_right
          exact hne (Subgroup.eq_of_le_of_card_ge hle (by rw [hS₁_card, hS₂_card]))
      have hS₁_cyc : IsCyclic S₁ := isCyclic_of_prime_card hS₁_card
      have hS₂_cyc : IsCyclic S₂ := isCyclic_of_prime_card hS₂_card
      obtain ⟨g₁, hg₁⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := S₁)
      obtain ⟨g₂, hg₂⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := S₂)
      have hg₁_ord : orderOf (g₁ : G) = q := by rw [Subgroup.orderOf_coe, hg₁, hS₁_card]
      have hg₂_ord : orderOf (g₂ : G) = q := by rw [Subgroup.orderOf_coe, hg₂, hS₂_card]
      let S₃ : Subgroup G := Subgroup.zpowers ((g₁ : G) * (g₂ : G))
      have hcomm12 : Commute (g₁ : G) (g₂ : G) :=
        (commute_of_normal_disjoint hinf g₂.2 g₁.2).symm
      have hg12_ord : orderOf ((g₁ : G) * (g₂ : G)) = q := by
        have hpow : ((g₁ : G) * (g₂ : G)) ^ q = 1 := by
          have hp1 : (g₁ : G) ^ q = 1 := hg₁_ord ▸ pow_orderOf_eq_one (g₁ : G)
          have hp2 : (g₂ : G) ^ q = 1 := hg₂_ord ▸ pow_orderOf_eq_one (g₂ : G)
          rw [hcomm12.mul_pow, hp1, hp2, one_mul]
        rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hpow) with h1 | hq'
        · exfalso
          have heq1 : (g₁ : G) * (g₂ : G) = 1 := orderOf_eq_one_iff.mp h1
          have hg1_inv : (g₁ : G) = (g₂ : G)⁻¹ := eq_inv_of_mul_eq_one_left heq1
          have hmem : (g₁ : G) ∈ S₁ ⊓ S₂ := ⟨g₁.2, hg1_inv ▸ S₂.inv_mem g₂.2⟩
          rw [hinf, Subgroup.mem_bot] at hmem
          rw [hmem, orderOf_one] at hg₁_ord
          exact hq.ne_one hg₁_ord.symm
        · exact hq'
      have hS₃_card : Nat.card S₃ = q := by rw [Nat.card_zpowers, hg12_ord]
      have hS₃_le_M : S₃ ≤ M :=
        Subgroup.zpowers_le.mpr (M.mul_mem (hS₁M g₁.2) (hS₂M g₂.2))
      have hS₃_ne_S₁ : S₃ ≠ S₁ := fun heq ↦ by
        have hmem : (g₁ : G) * (g₂ : G) ∈ S₁ :=
          (SetLike.ext_iff.mp heq ((g₁ : G) * (g₂ : G))).mp (Subgroup.mem_zpowers _)
        have hg₂_S₁ : (g₂ : G) ∈ S₁ := by
          have := S₁.mul_mem (S₁.inv_mem g₁.2) hmem; simpa [mul_assoc] using this
        have hmem_inf : (g₂ : G) ∈ S₁ ⊓ S₂ := ⟨hg₂_S₁, g₂.2⟩
        rw [hinf, Subgroup.mem_bot] at hmem_inf
        rw [hmem_inf, orderOf_one] at hg₂_ord
        exact hq.ne_one hg₂_ord.symm
      have hS₃_ne_S₂ : S₃ ≠ S₂ := fun heq ↦ by
        have hmem : (g₁ : G) * (g₂ : G) ∈ S₂ :=
          (SetLike.ext_iff.mp heq ((g₁ : G) * (g₂ : G))).mp (Subgroup.mem_zpowers _)
        have hg₁_S₂ : (g₁ : G) ∈ S₂ := by
          have := S₂.mul_mem hmem (S₂.inv_mem g₂.2); simpa [mul_assoc] using this
        have hmem_inf : (g₁ : G) ∈ S₁ ⊓ S₂ := ⟨g₁.2, hg₁_S₂⟩
        rw [hinf, Subgroup.mem_bot] at hmem_inf
        rw [hmem_inf, orderOf_one] at hg₁_ord
        exact hq.ne_one hg₁_ord.symm
      have htwo : ∃ A B : Subgroup G, A ≤ M ∧ B ≤ M ∧
          Nat.card A = q ∧ Nat.card B = q ∧ A ≠ B ∧ A ≠ L ∧ B ≠ L := by
        by_cases h1 : S₁ = L
        · exact ⟨S₂, S₃, hS₂M, hS₃_le_M, hS₂_card, hS₃_card, hS₃_ne_S₂.symm,
            fun h ↦ hne (h1.trans h.symm), h1 ▸ hS₃_ne_S₁⟩
        · by_cases h2 : S₂ = L
          · exact ⟨S₁, S₃, hS₁M, hS₃_le_M, hS₁_card, hS₃_card, hS₃_ne_S₁.symm,
              h1, h2 ▸ hS₃_ne_S₂⟩
          · exact ⟨S₁, S₂, hS₁M, hS₂M, hS₁_card, hS₂_card, hne, h1, h2⟩
      obtain ⟨A, B, hAM, hBM, hAc, hBc, hAB_ne, hAL, hBL⟩ := htwo
      have hA_ne : A ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot A).mp (hAc ▸ hq.one_lt)
      have hB_ne : B ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot B).mp (hBc ▸ hq.one_lt)
      have hA_lt : A < M := lt_of_le_of_ne hAM fun heq ↦ by
        have h1 : Nat.card A = Nat.card M := by rw [heq]
        rw [hAc, hd_card] at h1
        have h1' : q ^ 1 = q ^ d := by simpa [pow_one] using h1
        have := Nat.pow_right_injective hq.two_le h1'
        omega
      have hB_lt : B < M := lt_of_le_of_ne hBM fun heq ↦ by
        have h1 : Nat.card B = Nat.card M := by rw [heq]
        rw [hBc, hd_card] at h1
        have h1' : q ^ 1 = q ^ d := by simpa [pow_one] using h1
        have := Nat.pow_right_injective hq.two_le h1'
        omega
      have hAB_inf : A ⊓ B = ⊥ := by
        rcases (Nat.dvd_prime hq).mp (hAc ▸ Subgroup.card_dvd_of_le inf_le_left) with h1 | hq'
        · exact (Subgroup.eq_bot_iff_card _).mpr h1
        · exfalso
          have h1 : A ⊓ B = A := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hq', hAc])
          exact hAB_ne (Subgroup.eq_of_le_of_card_ge (h1 ▸ inf_le_right) (by rw [hAc, hBc]))
      exact hcomm_ne (eq_bot_iff.mpr (hAB_inf ▸ le_inf
        (hcomm_le_of_ne A hA_ne hA_lt hAL) (hcomm_le_of_ne B hB_ne hB_lt hBL)))
    have hM_ded : IsDedekind M := ⟨fun S ↦ by
      have hSm : (S.map M.subtype).Normal := hM_sub_norm _ (Subgroup.map_subtype_le S)
      refine ⟨fun x hx g ↦ ?_⟩
      have h1 := hSm.conj_mem (x : G) ⟨x, hx, rfl⟩ (g : G)
      rcases h1 with ⟨y, hy, hy_eq⟩
      have hy_eq' : y = g * x * g⁻¹ := Subtype.ext hy_eq
      exact hy_eq' ▸ hy⟩
    have hM_uniq_sub :
        ∀ H₁ H₂ : Subgroup M, Nat.card H₁ = q → Nat.card H₂ = q → H₁ = H₂ := by
      intro H₁ H₂ h1 h2
      have hEq := huniq_q (H₁.map M.subtype) (H₂.map M.subtype)
        (Subgroup.map_subtype_le _) (Subgroup.map_subtype_le _)
        (by rw [Subgroup.card_map_of_injective M.subtype_injective, h1])
        (by rw [Subgroup.card_map_of_injective M.subtype_injective, h2])
      exact Subgroup.map_injective M.subtype_injective hEq
    have hM_uniq_ord :
        ∀ a c : M, orderOf a = q → orderOf c = q → Subgroup.zpowers a = Subgroup.zpowers c :=
      fun a c ha hc ↦
        hM_uniq_sub _ _ (by rw [Nat.card_zpowers, ha]) (by rw [Nat.card_zpowers, hc])
    have hM_cyc : IsCyclic M := by
      rcases isMulCommutative_or_quaternion_two_of_isDedekind_unique_order_prime hq hM_q
          hM_uniq_ord with hM_comm | ⟨hq2, _⟩
      · exact isCyclic_of_isPGroup_of_isMulCommutative_of_unique_order_prime hq hM_q hM_uniq_ord
      · exfalso
        subst hq2
        apply hcomm_ne
        refine commutator_eq_bot_of_conj_mem_frattini hp Nat.prime_two hqp.symm hM_q hb_ord
          hP_eq fun m ↦ ?_
        have hzm_norm : (Subgroup.zpowers (m : G)).Normal :=
          hM_sub_norm _ (Subgroup.zpowers_le.mpr m.2)
        have hconj : b * (m : G) * b⁻¹ ∈ Subgroup.zpowers (m : G) :=
          hzm_norm.conj_mem (m : G) (Subgroup.mem_zpowers _) b
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj
        have hαm_eq : (⟨b * (m : G) * b⁻¹, hM_norm.conj_mem _ m.2 b⟩ : M) = m ^ k :=
          Subtype.ext (by simpa [Subgroup.coe_zpow] using hk.symm)
        have hsq_frat : ∀ x : M, x ^ 2 ∈ frattini M := fun x ↦ by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
          exact hM_q.mk_quotient_frattini_pow_eq_one x
        rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have hαm_frat :
              (⟨b * (m : G) * b⁻¹, hM_norm.conj_mem _ m.2 b⟩ : M) ∈ frattini M := by
            rw [hαm_eq, ← two_mul, zpow_mul, zpow_ofNat]
            exact zpow_mem (hsq_frat m) r
          let σ : MulAut M :=
            { toFun := fun z ↦ ⟨b⁻¹ * (z : G) * b, hM_norm.conj_mem' _ z.2 b⟩
              invFun := fun z ↦ ⟨b * (z : G) * b⁻¹, hM_norm.conj_mem _ z.2 b⟩
              left_inv := fun z ↦ Subtype.ext (by group)
              right_inv := fun z ↦ Subtype.ext (by group)
              map_mul' := fun z₁ z₂ ↦ Subtype.ext (by simp [mul_assoc]) }
          have hchar : (frattini M).map σ.toMonoidHom = frattini M :=
            hM_q.map_frattini_eq_of_surjective σ.surjective
          have hm_frat : m ∈ frattini M := by
            have h1 : σ ⟨b * (m : G) * b⁻¹, hM_norm.conj_mem _ m.2 b⟩ ∈ frattini M :=
              hchar ▸ ⟨_, hαm_frat, rfl⟩
            have h2 : σ ⟨b * (m : G) * b⁻¹, hM_norm.conj_mem _ m.2 b⟩ = m :=
              Subtype.ext (by change b⁻¹ * (b * (m : G) * b⁻¹) * b = (m : G); group)
            rwa [h2] at h1
          exact (frattini M).mul_mem hαm_frat (inv_mem hm_frat)
        · have hdiff :
              (⟨b * (m : G) * b⁻¹, hM_norm.conj_mem _ m.2 b⟩ : M) * m⁻¹ =
                (m ^ 2) ^ r := by
            rw [hαm_eq, zpow_add, zpow_one, mul_inv_cancel_right, zpow_mul, zpow_ofNat]
          rw [hdiff]
          exact zpow_mem (hsq_frat m) r
    have hd_eq_two : d = 2 := by
      by_contra hd_ne
      have hd_ge3 : 3 ≤ d := by omega
      obtain ⟨S₁, hS₁_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := M) q (n := 1)
        (by rw [hd_card]; exact pow_dvd_pow q (by omega))
      obtain ⟨S₂, hS₂_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := M) q (n := 2)
        (by rw [hd_card]; exact pow_dvd_pow q (by omega))
      let T₁ := S₁.map M.subtype
      let T₂ := S₂.map M.subtype
      have hT₁_card : Nat.card T₁ = q := by
        rw [Subgroup.card_map_of_injective M.subtype_injective, hS₁_card, pow_one]
      have hT₂_card : Nat.card T₂ = q ^ 2 := by
        rw [Subgroup.card_map_of_injective M.subtype_injective, hS₂_card]
      have hT₁_ne_T₂ : T₁ ≠ T₂ := fun heq ↦ by
        have h1 : q = q ^ 2 :=
          hT₁_card.symm.trans
            ((congrArg (fun S : Subgroup G ↦ Nat.card S) heq).trans hT₂_card)
        have : 1 < q := hq.one_lt; nlinarith
      have hex_S :
          ∃ S : Subgroup M, S < ⊤ ∧ S.map M.subtype ≠ ⊥ ∧ S.map M.subtype ≠ L := by
        by_cases h1 : T₁ = L
        · refine ⟨S₂, lt_top_iff_ne_top.mpr fun ht ↦ ?_,
            (Subgroup.one_lt_card_iff_ne_bot T₂).mp
              (hT₂_card ▸ one_lt_pow₀ hq.one_lt (by decide)),
            h1 ▸ hT₁_ne_T₂.symm⟩
          have h2 : Nat.card S₂ = Nat.card M := by rw [ht, Subgroup.card_top]
          rw [hS₂_card, hd_card] at h2
          have := Nat.pow_right_injective hq.two_le h2; omega
        · refine ⟨S₁, lt_top_iff_ne_top.mpr fun ht ↦ ?_,
            (Subgroup.one_lt_card_iff_ne_bot T₁).mp (hT₁_card ▸ hq.one_lt), h1⟩
          have h2 : Nat.card S₁ = Nat.card M := by rw [ht, Subgroup.card_top]
          rw [hS₁_card, hd_card] at h2
          have := Nat.pow_right_injective hq.two_le h2; omega
      obtain ⟨S, hS_lt, hSm_ne, hSm_neL⟩ := hex_S
      have hSm_lt : S.map M.subtype < M := lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦ by
        apply hS_lt.ne
        rw [eq_top_iff]; intro x _
        have hx : (x : G) ∈ S.map M.subtype := by rw [heq]; exact x.2
        rcases hx with ⟨y, hy, hyx⟩
        exact (Subtype.ext hyx) ▸ hy
      have hcomm_le_Sm : ⁅M, (P : Subgroup G)⁆ ≤ S.map M.subtype :=
        hcomm_le_of_ne _ hSm_ne hSm_lt hSm_neL
      obtain ⟨_, M₀, _, _, _, _, _, hM₀_card, hM_max⟩ :=
        exists_unique_maximal_of_isCyclic_prime_pow hq (by omega : 1 ≤ d) hM_cyc hd_card
      have hS_le_frat : S ≤ frattini M := by
        rw [frattini, Order.radical]
        refine le_iInf₂ fun U hU ↦ ?_
        have hUm_lt : U.map M.subtype < M :=
          lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦ by
            apply hU.ne_top
            rw [eq_top_iff]; intro x _
            have hx : (x : G) ∈ U.map M.subtype := by rw [heq]; exact x.2
            rcases hx with ⟨y, hy, hyx⟩
            exact (Subtype.ext hyx) ▸ hy
        have hU_idx : U.index = q := (hM_q.normal_and_index_eq_prime_of_isCoatom hU).2
        have hUm_card : Nat.card (U.map M.subtype) = q ^ (d - 1) := by
          rw [Subgroup.card_map_of_injective M.subtype_injective]
          have h1 := U.index_mul_card
          rw [hU_idx, hd_card] at h1
          have hqd : q ^ d = q * q ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
          rw [hqd] at h1
          exact Nat.mul_left_cancel hq.pos h1
        have hUm_eq_M₀ : U.map M.subtype = M₀ :=
          Subgroup.eq_of_le_of_card_ge (hM_max _ hUm_lt) (by rw [hUm_card, hM₀_card])
        intro x hxS
        have hxM₀ : (x : G) ∈ U.map M.subtype :=
          hUm_eq_M₀ ▸ hM_max _ hSm_lt ⟨x, hxS, rfl⟩
        rcases hxM₀ with ⟨y, hyU, hyx⟩
        exact (Subtype.ext hyx) ▸ hyU
      apply hcomm_ne
      refine commutator_eq_bot_of_conj_mem_frattini hp hq hqp.symm hM_q hb_ord hP_eq fun m ↦ ?_
      have h1 : ⁅b, (m : G)⁆ ∈ S.map M.subtype := by
        rw [← commutatorElement_inv]
        exact inv_mem (hcomm_le_Sm (Subgroup.commutator_mem_commutator m.2 hbP))
      rcases h1 with ⟨y, hyS, hy_eq⟩
      have hmy : (⟨b * (m : G) * b⁻¹, hM_norm.conj_mem _ m.2 b⟩ : M) * m⁻¹ = y := by
        apply Subtype.ext
        change b * (m : G) * b⁻¹ * (m : G)⁻¹ = (y : G)
        rw [← commutatorElement_def]
        exact hy_eq.symm
      rw [hmy]; exact hS_le_frat hyS
    subst hd_eq_two
    have hG_card_eq : Nat.card G = q ^ 2 * p ^ n := by
      rw [hG_card, hd_card, P.card_eq_multiplicity]
    obtain ⟨a, u, hu_pn, haM, _, hM_eq, _, huk_iff, ⟨e⟩⟩ :=
      exists_splitMetacyclic_of_cyclic_base (pow_pos hq.pos 2) hp hd_card hM_cyc hb_ord hP_eq
        hM_inf_P hG_card_eq
    have hup : u ^ p = 1 := (huk_iff p).mpr (hbp_comm_M a haM)
    have hu_ne : u ≠ 1 := fun hu1 ↦ by
      have hba : Commute b a := by simpa using (huk_iff 1).mp (by rw [pow_one, hu1])
      apply hcomm_ne
      rw [eq_bot_iff, Subgroup.commutator_le]
      intro m hm h hh
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hM_eq ▸ hm)
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hP_eq ▸ hh)
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
      exact (hba.symm.zpow_left i).zpow_right j
    have hu_ord : orderOf u = p :=
      ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hup)).resolve_left fun h1 ↦
        hu_ne (orderOf_eq_one_iff.mp h1)
    exact Or.inr ⟨q, n, hq, hqp.symm, hP_pos, u, hu_ord, hu_pn, ⟨e⟩⟩
  · -- **Subcase C1**: `M` has a prime divisor `r ≠ q` (Type (3)).
    have hex_r : ∃ r : ℕ, r.Prime ∧ r ≠ q ∧ r ∣ Nat.card M := by
      by_contra hno
      push Not at hno
      apply hM_q
      rw [IsPGroup.iff_card]
      refine ⟨(Nat.card M).factorization q, ?_⟩
      refine Nat.dvd_antisymm ?_ (Nat.ordProj_dvd (Nat.card M) q)
      rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' (pow_pos hq.pos _).ne']
      intro r
      by_cases hr_pf : r ∈ (Nat.card M).primeFactors
      · have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
        by_cases hrq : r = q
        · subst hrq; rw [Nat.Prime.factorization_pow hq, Finsupp.single_eq_same]
        · exact absurd (Nat.dvd_of_mem_primeFactors hr_pf) (hno r hrp hrq)
      · have h0 : (Nat.card M).factorization r = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [h0]; exact Nat.zero_le _
    obtain ⟨r, hr, hrq, hr_dvd_M⟩ := hex_r
    have : Fact r.Prime := ⟨hr⟩
    obtain R_sub : Sylow r M := Classical.arbitrary ..
    obtain Q_sub : Sylow q M := Classical.arbitrary ..
    let R : Subgroup G := (R_sub : Subgroup M).map M.subtype
    let Q : Subgroup G := (Q_sub : Subgroup M).map M.subtype
    have hR_le_M : R ≤ M := Subgroup.map_subtype_le _
    have hQ_le_M : Q ≤ M := Subgroup.map_subtype_le _
    have hR_norm : R.Normal := hM_sub_norm R hR_le_M
    have hQ_norm : Q.Normal := hM_sub_norm Q hQ_le_M
    have hR_card : Nat.card R = r ^ (Nat.card M).factorization r := by
      rw [Subgroup.card_map_of_injective M.subtype_injective, R_sub.card_eq_multiplicity]
    have hQ_card : Nat.card Q = q ^ (Nat.card M).factorization q := by
      rw [Subgroup.card_map_of_injective M.subtype_injective, Q_sub.card_eq_multiplicity]
    have hR_ne : R ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot R).mp <| by
      rw [hR_card]
      exact one_lt_pow₀ hr.one_lt
        (Nat.Prime.factorization_pos_of_dvd hr Nat.card_pos.ne' hr_dvd_M).ne'
    have hQ_ne : Q ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot Q).mp <| by
      rw [hQ_card]
      have hq_dvd_M : q ∣ Nat.card M := hq_dvd_L.trans (Subgroup.card_dvd_of_le hL_le_M)
      exact one_lt_pow₀ hq.one_lt
        (Nat.Prime.factorization_pos_of_dvd hq Nat.card_pos.ne' hq_dvd_M).ne'
    have hR_lt : R < M := lt_of_le_of_ne hR_le_M fun heq ↦ by
      have hq_dvd_R : q ∣ Nat.card R :=
        (hq_dvd_L.trans (Subgroup.card_dvd_of_le hL_le_M)).trans (heq ▸ dvd_rfl)
      rw [hR_card] at hq_dvd_R
      exact hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hq_dvd_R)).symm
    have hQ_lt : Q < M := lt_of_le_of_ne hQ_le_M fun heq ↦ by
      have hr_dvd_Q : r ∣ Nat.card Q := hr_dvd_M.trans (heq ▸ dvd_rfl)
      rw [hQ_card] at hr_dvd_Q
      exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hr_dvd_Q))
    have hR_ne_L : R ≠ L := fun heq ↦ by
      have hq_dvd_R : q ∣ Nat.card R := heq ▸ hq_dvd_L
      rw [hR_card] at hq_dvd_R
      exact hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hq_dvd_R)).symm
    have hcomm_le_R : ⁅M, (P : Subgroup G)⁆ ≤ R := hcomm_le_of_ne R hR_ne hR_lt hR_ne_L
    have hR_inf_Q : R ⊓ Q = ⊥ :=
      (Subgroup.eq_bot_iff_card _).mpr <| Nat.eq_one_of_dvd_coprimes
        (by
          rw [hR_card, hQ_card]
          exact ((hr.coprime_iff_not_dvd.mpr fun h ↦
            hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)).pow_left _).pow_right _)
        (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)
    have hQ_eq_L : Q = L := by
      by_contra hne
      have hle : ⁅M, (P : Subgroup G)⁆ ≤ Q := hcomm_le_of_ne Q hQ_ne hQ_lt hne
      exact hcomm_ne (eq_bot_iff.mpr (hR_inf_Q ▸ le_inf hcomm_le_R hle))
    have hQ_card_q : Nat.card Q = q := by
      obtain ⟨Q₀, hQ₀_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := Q) q (n := 1)
        (by rw [pow_one, hQ_eq_L]; exact hq_dvd_L)
      let T := Q₀.map Q.subtype
      have hT_le_Q : T ≤ Q := Subgroup.map_subtype_le _
      have hT_card : Nat.card T = q := by
        rw [Subgroup.card_map_of_injective Q.subtype_injective, hQ₀_card, pow_one]
      have hT_ne : T ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot T).mp (hT_card ▸ hq.one_lt)
      have hT_lt_M : T < M := lt_of_le_of_lt hT_le_Q hQ_lt
      have hT_eq_L : T = L := by
        by_contra hne
        have hle := hcomm_le_of_ne T hT_ne hT_lt_M hne
        have hinf : R ⊓ T = ⊥ := eq_bot_iff.mpr ((inf_le_inf_left R hT_le_Q).trans hR_inf_Q.le)
        exact hcomm_ne (eq_bot_iff.mpr (hinf ▸ le_inf hcomm_le_R hle))
      rw [hQ_eq_L, ← hT_eq_L, hT_card]
    have hM_eq_RQ : R ⊔ Q = M := by
      refine Subgroup.eq_of_le_of_card_ge (sup_le hR_le_M hQ_le_M) ?_
      have hRQ_card : Nat.card (R ⊔ Q : Subgroup G) = Nat.card R * Nat.card Q := by
        have h1 := card_sup_mul_card_inf_of_normal R Q
        rwa [hR_inf_Q, Subgroup.card_bot, mul_one] at h1
      rw [hRQ_card, hR_card, hQ_card]
      refine Nat.le_of_dvd (mul_pos (pow_pos hr.pos _) (pow_pos hq.pos _)) ?_
      rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne'
        (mul_ne_zero (pow_pos hr.pos _).ne' (pow_pos hq.pos _).ne')]
      intro s
      by_cases hs_pf : s ∈ (Nat.card M).primeFactors
      · have hsp : s.Prime := Nat.prime_of_mem_primeFactors hs_pf
        have : Fact s.Prime := ⟨hsp⟩
        by_cases hsr : s = r
        · subst hsr
          rw [Nat.factorization_mul (pow_pos hr.pos _).ne' (pow_pos hq.pos _).ne',
            Finsupp.add_apply, Nat.Prime.factorization_pow hr, Finsupp.single_eq_same]
          omega
        · by_cases hsq : s = q
          · subst hsq
            rw [Nat.factorization_mul (pow_pos hr.pos _).ne' (pow_pos hq.pos _).ne',
              Finsupp.add_apply, Nat.Prime.factorization_pow hq, Finsupp.single_eq_same]
            omega
          · exfalso
            obtain S_sub : Sylow s M := Classical.arbitrary ..
            let S : Subgroup G := (S_sub : Subgroup M).map M.subtype
            have hS_le_M : S ≤ M := Subgroup.map_subtype_le _
            have hS_card : Nat.card S = s ^ (Nat.card M).factorization s := by
              rw [Subgroup.card_map_of_injective M.subtype_injective, S_sub.card_eq_multiplicity]
            have hS_ne : S ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot S).mp <| by
              rw [hS_card]
              exact one_lt_pow₀ hsp.one_lt
                (Nat.Prime.factorization_pos_of_dvd hsp Nat.card_pos.ne'
                  (Nat.dvd_of_mem_primeFactors hs_pf)).ne'
            have hS_lt : S < M := lt_of_le_of_ne hS_le_M fun heq ↦ by
              have hqdvd : q ∣ Nat.card S :=
                (hq_dvd_L.trans (Subgroup.card_dvd_of_le hL_le_M)).trans (heq ▸ dvd_rfl)
              rw [hS_card] at hqdvd
              exact hsq ((Nat.prime_dvd_prime_iff_eq hq hsp).mp (hq.dvd_of_dvd_pow hqdvd)).symm
            have hS_ne_L : S ≠ L := fun heq ↦ by
              have hqdvd : q ∣ Nat.card S := heq ▸ hq_dvd_L
              rw [hS_card] at hqdvd
              exact hsq ((Nat.prime_dvd_prime_iff_eq hq hsp).mp (hq.dvd_of_dvd_pow hqdvd)).symm
            have hR_inf_S : R ⊓ S = ⊥ :=
              (Subgroup.eq_bot_iff_card _).mpr <| Nat.eq_one_of_dvd_coprimes
                (by
                  rw [hR_card, hS_card]
                  exact ((hr.coprime_iff_not_dvd.mpr fun h ↦
                    hsr ((Nat.prime_dvd_prime_iff_eq hr hsp).mp h).symm).pow_left _).pow_right _)
                (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)
            exact hcomm_ne (eq_bot_iff.mpr (hR_inf_S ▸ le_inf hcomm_le_R
              (hcomm_le_of_ne S hS_ne hS_lt hS_ne_L)))
      · have h0 : (Nat.card M).factorization s = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [h0]; exact Nat.zero_le _
    have hQ_le_Z : Q ≤ Subgroup.center G := by
      intro x hxQ
      rw [Subgroup.mem_center_iff]
      intro g
      have hg : g ∈ (((P : Subgroup G) ⊔ M : Subgroup G) : Set G) := by
        rw [sup_comm, hM_sup_P]; exact Subgroup.mem_top g
      rw [Subgroup.mul_normal (P : Subgroup G) M] at hg
      rcases Set.mem_mul.mp hg with ⟨y, hyP, m, hmM, rfl⟩
      have hm' : m ∈ ((R ⊔ Q : Subgroup G) : Set G) := hM_eq_RQ.symm ▸ hmM
      rw [Subgroup.mul_normal R Q] at hm'
      rcases Set.mem_mul.mp hm' with ⟨r', hr'R, q', hq'Q, rfl⟩
      have hcy : Commute x y := by
        have hcm : ⁅x, y⁆ ∈ R ⊓ Q := by
          refine ⟨hcomm_le_R (Subgroup.commutator_mem_commutator (hQ_le_M hxQ) hyP), ?_⟩
          have heq : ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹) := by rw [commutatorElement_def]; group
          exact heq ▸ Q.mul_mem hxQ (hQ_norm.conj_mem _ (inv_mem hxQ) y)
        rwa [hR_inf_Q, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hcm
      have hcr : Commute x r' := (commute_of_normal_disjoint hR_inf_Q hxQ hr'R)
      have hcq : Commute x q' := by
        have hQ_cyc : IsCyclic Q := isCyclic_of_prime_card hQ_card_q
        have hc := (IsCyclic.commGroup (α := Q)).mul_comm ⟨x, hxQ⟩ ⟨q', hq'Q⟩
        exact congrArg Subtype.val hc
      exact (hcy.mul_right (hcr.mul_right hcq)).symm.eq
    have hRP_norm : (R ⊔ (P : Subgroup G)).Normal := hSP_norm_of_ne R hR_ne hR_lt hR_ne_L
    have hcomm_RP_ne : ⁅R, (P : Subgroup G)⁆ ≠ ⊥ := fun hbot ↦ by
      apply hcomm_ne
      rw [eq_bot_iff, Subgroup.commutator_le]
      intro m hmM y hyP
      have hm' : m ∈ ((R ⊔ Q : Subgroup G) : Set G) := hM_eq_RQ.symm ▸ hmM
      rw [Subgroup.mul_normal R Q] at hm'
      rcases Set.mem_mul.mp hm' with ⟨r', hr'R, q', hq'Q, rfl⟩
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
      have hcr : Commute r' y := commutatorElement_eq_one_iff_commute.mp <| by
        have h1 : ⁅r', y⁆ ∈ ⁅R, (P : Subgroup G)⁆ :=
          Subgroup.commutator_mem_commutator hr'R hyP
        rwa [hbot, Subgroup.mem_bot] at h1
      have hcq : Commute q' y := (Subgroup.mem_center_iff.mp (hQ_le_Z hq'Q) y).symm
      exact hcr.mul_left hcq
    have hR_cop_p : Nat.Coprime (Nat.card R) p :=
      hM_cop.coprime_dvd_left (Subgroup.card_dvd_of_le hR_le_M)
    obtain ⟨r', hr', _, hR_card_r'⟩ :=
      card_eq_prime_of_commutator_le_all hp hR_cop_p hR_ne hcomm_RP_ne hbP hb_ord hP_eq
        fun S hS_ne hS_lt ↦ by
          have hS_lt_M : S < M := lt_trans hS_lt hR_lt
          have hS_ne_L : S ≠ L := fun heq ↦ by
            have hqdvd : q ∣ Nat.card R :=
              (heq ▸ hq_dvd_L).trans (Subgroup.card_dvd_of_le hS_lt.le)
            rw [hR_card] at hqdvd
            exact hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hqdvd)).symm
          exact (Subgroup.commutator_mono hR_le_M le_rfl).trans
            (hcomm_le_of_ne S hS_ne hS_lt_M hS_ne_L)
    have hr'_eq_r : r' = r := by
      have hdvd : r' ∣ r ^ (Nat.card M).factorization r :=
        (hR_card_r'.symm.trans hR_card) ▸ dvd_rfl
      exact (Nat.prime_dvd_prime_iff_eq hr' hr).mp (hr'.dvd_of_dvd_pow hdvd)
    have hR_card_r : Nat.card R = r := hr'_eq_r ▸ hR_card_r'
    let H : Subgroup G := R ⊔ (P : Subgroup G)
    have hR_inf_P : R ⊓ (P : Subgroup G) = ⊥ :=
      eq_bot_iff.mpr ((inf_le_inf_right _ hR_le_M).trans hM_inf_P.le)
    have hH_card : Nat.card H = r * p ^ n := by
      have h1 := card_sup_mul_card_inf_of_normal R (P : Subgroup G)
      rwa [hR_inf_P, Subgroup.card_bot, mul_one, hR_card_r, P.card_eq_multiplicity] at h1
    have hH_inf_Q : H ⊓ Q = ⊥ := by
      have hcop_HQ : Nat.Coprime (Nat.card H) (Nat.card Q) := by
        rw [hH_card, hQ_card_q]
        exact (hr.coprime_iff_not_dvd.mpr fun h ↦
          hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)).mul_left
          ((hp.coprime_iff_not_dvd.mpr fun h ↦
            hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm).pow_left n)
      exact (Subgroup.eq_bot_iff_card _).mpr <| Nat.eq_one_of_dvd_coprimes hcop_HQ
        (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)
    have hH_sup_Q : H ⊔ Q = ⊤ := by
      dsimp only [H]
      rw [sup_right_comm, hM_eq_RQ, hM_sup_P]
    let eProd : G ≃* H × Q := mulEquivProdOfNormal hH_inf_Q hH_sup_Q
    have : NeZero q := ⟨hq.ne_zero⟩
    let eQ : Q ≃* Multiplicative (ZMod q) :=
      mulEquivOfPrimeCardEq hQ_card_q (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    let R_H : Subgroup H := R.subgroupOf H
    let P_H : Subgroup H := (P : Subgroup G).subgroupOf H
    have hRH_norm : R_H.Normal := Subgroup.normal_subgroupOf
    have hRH_card : Nat.card R_H = r := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv, hR_card_r]
    have hRH_cyc : IsCyclic R_H := isCyclic_of_prime_card hRH_card
    have hR_le_H : R ≤ H := le_sup_left
    have hP_le_H : (P : Subgroup G) ≤ H := le_sup_right
    let bH : H := ⟨b, hP_le_H hbP⟩
    have hbH_ord : orderOf bH = p ^ n := by rw [← Subgroup.orderOf_coe, hb_ord]
    have hPH_eq : P_H = Subgroup.zpowers bH := by
      ext ⟨x, hx⟩
      change x ∈ (P : Subgroup G) ↔ ⟨x, hx⟩ ∈ Subgroup.zpowers bH
      rw [hP_eq, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext (by simpa [Subgroup.coe_zpow] using hk)⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, by simpa [Subgroup.coe_zpow] using congrArg Subtype.val hk⟩⟩
    have hRH_inf_PH : R_H ⊓ P_H = ⊥ := by
      rw [eq_bot_iff]
      intro ⟨x, hx⟩ ⟨hxR, hxP⟩
      have hxbot : x ∈ M ⊓ (P : Subgroup G) := ⟨hR_le_M hxR, hxP⟩
      rw [hM_inf_P, Subgroup.mem_bot] at hxbot
      exact Subtype.ext hxbot
    obtain ⟨aH, u, hu_pn, haHR, _, hRH_eq, _, huk_iff, ⟨eH⟩⟩ :=
      exists_splitMetacyclic_of_cyclic_base hr.pos hp hRH_card hRH_cyc hbH_ord hPH_eq
        hRH_inf_PH hH_card
    have hup : u ^ p = 1 := (huk_iff p).mpr <| by
      have hc := hbp_comm_M (aH : G) (hR_le_M haHR)
      exact Subtype.ext (by simpa [Subgroup.coe_pow] using hc.eq)
    have hu_ne : u ≠ 1 := fun hu1 ↦ by
      have hba : Commute bH aH := by simpa using (huk_iff 1).mp (by rw [pow_one, hu1])
      have hbaG : Commute b (aH : G) := congrArg Subtype.val hba.eq
      apply hcomm_RP_ne
      rw [eq_bot_iff, Subgroup.commutator_le]
      intro x hxR y hyP
      have hxRH : (⟨x, hR_le_H hxR⟩ : H) ∈ Subgroup.zpowers aH := hRH_eq ▸ hxR
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hxRH
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hP_eq ▸ hyP)
      have hx_eq : x = (aH : G) ^ i := by
        simpa [Subgroup.coe_zpow] using (congrArg Subtype.val hi).symm
      rw [hx_eq, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
      exact (hbaG.symm.zpow_left i).zpow_right j
    have hu_ord : orderOf u = p :=
      ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hup)).resolve_left fun h1 ↦
        hu_ne (orderOf_eq_one_iff.mp h1)
    exact Or.inl ⟨q, r, n, hq, hr, hqp.symm, hrq.symm, hP_pos, u, hu_ord, hu_pn,
      ⟨eProd.trans (MulEquiv.prodCongr eH eQ)⟩⟩

/-- **Non-nilpotent half of Mousavi's Theorem (1999)** (Types (1)–(4)): a finite non-nilpotent
group $G$ with $\gamma(G) = \mathrm{nonNormalConjClassCount}(G) = 2$ is isomorphic to one of:
1. $A_4 = \mathrm{alternatingGroup}\ (\mathrm{Fin}\ 4)$;
2. $\mathrm{SplitMetacyclicGroup}\ q\ (p^n)\ u\ hu$ with $p, q$ prime, $n \ge 2$, and
   $\mathrm{orderOf}\ u = p^2$;
3. $\mathrm{SplitMetacyclicGroup}\ r\ (p^n)\ u\ hu \times
   \mathrm{Multiplicative}\ (\mathbb{Z}/q\mathbb{Z})$
   with primes $p, q, r$, $p \neq q$, $q \neq r$, $n \ge 1$, and $\mathrm{orderOf}\ u = p$;
4. $\mathrm{SplitMetacyclicGroup}\ (q^2)\ (p^n)\ u\ hu$ with distinct primes $p, q$, $n \ge 1$,
   and $\mathrm{orderOf}\ u = p$. -/
theorem mousavi_of_not_isNilpotent [Finite G]
    (hγ : nonNormalConjClassCount G = 2) (hnn : ¬ IsNilpotent G) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
    (∃ p q n, p.Prime ∧ q.Prime ∧ 2 ≤ n ∧ ∃ (u : (ZMod q)ˣ), orderOf u = p ^ 2 ∧
      ∃ (hu : u ^ (p ^ n) = 1), Nonempty (G ≃* SplitMetacyclicGroup q (p ^ n) u hu)) ∨
    (∃ p q r n, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ q ≠ r ∧ 1 ≤ n ∧
      ∃ (u : (ZMod r)ˣ), orderOf u = p ∧ ∃ (hu : u ^ (p ^ n) = 1),
        Nonempty (G ≃* SplitMetacyclicGroup r (p ^ n) u hu × Multiplicative (ZMod q))) ∨
    (∃ p q n, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ n ∧
      ∃ (u : (ZMod (q ^ 2))ˣ), orderOf u = p ∧ ∃ (hu : u ^ (p ^ n) = 1),
        Nonempty (G ≃* SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu)) := by
  obtain ⟨H₁, H₂, hH₁_nn, hH₂_nn, _, hall₀⟩ :=
    nonNormalConjClassCount_eq_two_iff_exists_orbits.mp hγ
  have hex_sylow :
      ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), ¬ (P : Subgroup G).Normal := by
    by_contra h
    push Not at h
    exact hnn (((isNilpotent_of_finite_tfae (G := G)).out 4 1 rfl rfl).mp h)
  obtain ⟨p, hp_fact, P, hP_nn⟩ := hex_sylow
  have hp : p.Prime := hp_fact.out
  obtain ⟨K, hK_nn, hall⟩ : ∃ K : Subgroup G, ¬ K.Normal ∧
      ∀ H : Subgroup G, ¬ H.Normal →
        H ∈ MulAction.orbit (ConjAct G) (P : Subgroup G) ∨
        H ∈ MulAction.orbit (ConjAct G) K := by
    rcases hall₀ P hP_nn with hP₁ | hP₂
    · exact ⟨H₂, hH₂_nn, fun H hH ↦
        (hall₀ H hH).imp (fun h ↦ MulAction.orbit_eq_iff.mpr hP₁ ▸ h) id⟩
    · exact ⟨H₁, hH₁_nn, fun H hH ↦
        (hall₀ H hH).symm.imp (fun h ↦ MulAction.orbit_eq_iff.mpr hP₂ ▸ h) id⟩
  have hsylow_norm :
      ∀ (s : ℕ) [Fact s.Prime] (R : Sylow s G), s ≠ p → (R : Subgroup G).Normal :=
    fun s _ R hsp ↦ normal_of_ne_of_two_nonnormal_orbits P hP_nn hall R hsp
  obtain ⟨M, hM_norm, hM_cop, hM_inf_P, hM_sup_P, hG_card, _⟩ :=
    exists_normal_hall_complement P hsylow_norm
  by_cases hA : K ≤ M
  · exact Or.inl (mousavi_caseA P hP_nn hM_cop hM_inf_P hM_sup_P hG_card hK_nn hA hall)
  · by_cases hB : ∃ g : ConjAct G, g • K ≤ (P : Subgroup G)
    · obtain ⟨g, hgK_le⟩ := hB
      let K' : Subgroup G := g • K
      have hK'_nn : ¬ K'.Normal := fun hN ↦ hK_nn <| by
        have h1 : K = g⁻¹ • K' := by rw [inv_smul_smul]
        rw [h1]
        refine ⟨fun x hx a ↦ ?_⟩
        rw [← ConjAct.toConjAct_ofConjAct g⁻¹, mem_toConjAct_smul_iff] at hx ⊢
        have := hN.conj_mem _ hx (ConjAct.ofConjAct g * a * (ConjAct.ofConjAct g)⁻¹)
        simpa [mul_assoc] using this
      have hK'_orb : K' ∈ MulAction.orbit (ConjAct G) K := MulAction.mem_orbit K g
      have hall' : ∀ H : Subgroup G, ¬ H.Normal →
          H ∈ MulAction.orbit (ConjAct G) (P : Subgroup G) ∨
          H ∈ MulAction.orbit (ConjAct G) K' := fun H hH ↦
        (hall H hH).imp id fun h ↦ MulAction.orbit_eq_iff.mpr hK'_orb ▸ h
      have hK'_lt : K' < (P : Subgroup G) := lt_of_le_of_ne hgK_le fun heq ↦ by
        have hK_orbP : K ∈ MulAction.orbit (ConjAct G) (P : Subgroup G) := by
          rw [← heq]; exact ⟨g⁻¹, inv_smul_smul g K⟩
        have hγ1 : nonNormalConjClassCount G = 1 :=
          nonNormalConjClassCount_eq_one_iff_exists_orbit.mpr ⟨P, hP_nn, fun H hH ↦ by
            rcases hall H hH with h1 | h2
            · exact h1
            · exact MulAction.orbit_eq_iff.mpr hK_orbP ▸ h2⟩
        omega
      obtain ⟨q, n, hq, hn, u, hu_ord, hu, he⟩ :=
        mousavi_caseB P hP_nn hM_cop hM_inf_P hM_sup_P hG_card hK'_nn hK'_lt hall'
      exact Or.inr (Or.inl ⟨p, q, n, hp, hq, hn, u, hu_ord, hu, he⟩)
    · push Not at hB
      rcases mousavi_caseC P hP_nn hM_cop hM_inf_P hM_sup_P hG_card hK_nn hA hB hall with
        ⟨q, r, n, hq, hr, hpq, hqr, hn, u, hu_ord, hu, he⟩ |
        ⟨q, n, hq, hpq, hn, u, hu_ord, hu, he⟩
      · exact Or.inr (Or.inr (Or.inl
          ⟨p, q, r, n, hp, hq, hr, hpq, hqr, hn, u, hu_ord, hu, he⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨p, q, n, hp, hq, hpq, hn, u, hu_ord, hu, he⟩))

end NonNilpotent

end Group
