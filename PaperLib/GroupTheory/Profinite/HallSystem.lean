/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Profinite.Prosolvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.GroupTheory.Factorization.Basic
import PaperLib.GroupTheory.Finite.Hall.Converse
import PaperLib.GroupTheory.Profinite.ProsolvableHall
import Mathlib.GroupTheory.Sylow
import Mathlib.Topology.Separation.Connected
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Profinite Hall Systems

This module develops the theory of profinite Hall systems in prosolvable profinite groups under
standard Lean axioms, establishing intersection and product characterizations, existence, global
conjugacy, and infinite positive and negative witnesses.

## Main definitions

* `PaperLib.ProfiniteGrp.IsProfiniteHallSystem`: a family `H : Set ℕ → Subgroup G` selecting a
  profinite Hall $\pi$-subgroup for every $\pi \subseteq \mathbb{N}$ whose members pairwise
  permute as subsets of `G`.

## Main results

* `PaperLib.ProfiniteGrp.IsProfiniteHallSystem.eq_iInf_compl`: every member $H(\pi)$ of a
  profinite Hall system is the intersection $\bigcap_{p \notin \pi} H(\{p\}^c)$ of its Sylow
  $p$-complements.
* `PaperLib.ProfiniteGrp.IsProfiniteHallSystem.mul_eq_union` and
  `PaperLib.ProfiniteGrp.IsProfiniteHallSystem.inf_eq_inter`: compatibility of profinite Hall
  systems with finite unions (products) and intersections.
* `PaperLib.ProfiniteGrp.IsProSolvable.exists_isProfiniteHallSystem`: every prosolvable profinite
  group admits a profinite Hall system.
* `PaperLib.ProfiniteGrp.IsProSolvable.exists_conj_eq_of_isProfiniteHallSystem`: any two
  profinite Hall systems of a prosolvable profinite group are simultaneously conjugate.
* `PaperLib.ProfiniteGrp.exists_isProfiniteHallSystem_nat_perm_fin_three` and
  `PaperLib.ProfiniteGrp.not_isProSolvable_nat_alternatingGroup_fin_five`: infinite non-abelian
  profinite witnesses on $\mathbb{N} \to S_3$ and $\mathbb{N} \to A_5$.

## References

* E. D. Bolker, *Inverse limits of solvable groups*, Proc. Amer. Math. Soc. 14 (1963), 147–152.
* P. Hall, *A characteristic property of soluble groups*, J. London Math. Soc. 12 (1937), 198–200.
* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Springer (2010), Section 2.3.
-/

public section

open scoped Pointwise

namespace PaperLib.ProfiniteGrp

open _root_.ProfiniteGrp (IsProSolvable IsProfiniteHallPiSubgroup isProSolvable_iff
  isProSolvable_iff_isSolvable_of_discrete isProfiniteHallPiSubgroup_iff_of_discrete
  isProfiniteHallPiSubgroup_limitSubgroup isProSolvable_nat_perm_fin_three)

universe u

/-! ### Profinite Hall systems -/

/-- A **profinite Hall system** of a topological group `G` is a family `H : Set ℕ → Subgroup G`
selecting a profinite Hall $\pi$-subgroup for every set of primes $\pi \subseteq \mathbb{N}$ such
that any two members permute as subsets of `G`. -/
def IsProfiniteHallSystem {G : Type*} [Group G] [TopologicalSpace G]
    (H : Set ℕ → Subgroup G) : Prop :=
  (∀ π : Set ℕ, IsProfiniteHallPiSubgroup π (H π)) ∧
    ∀ π σ : Set ℕ, (H π : Set G) * (H σ : Set G) = (H σ : Set G) * (H π : Set G)

/-- Propositional unfolding of `PaperLib.ProfiniteGrp.IsProfiniteHallSystem`. -/
theorem isProfiniteHallSystem_def {G : Type*} [Group G] [TopologicalSpace G]
    (H : Set ℕ → Subgroup G) :
    IsProfiniteHallSystem H =
      ((∀ π : Set ℕ, IsProfiniteHallPiSubgroup π (H π)) ∧
        ∀ π σ : Set ℕ, (H π : Set G) * (H σ : Set G) = (H σ : Set G) * (H π : Set G)) := by
  rfl

/-- Characterization of `PaperLib.ProfiniteGrp.IsProfiniteHallSystem`. -/
@[grind =]
theorem isProfiniteHallSystem_iff {G : Type*} [Group G] [TopologicalSpace G]
    {H : Set ℕ → Subgroup G} :
    IsProfiniteHallSystem H ↔
      (∀ π : Set ℕ, IsProfiniteHallPiSubgroup π (H π)) ∧
        ∀ π σ : Set ℕ, (H π : Set G) * (H σ : Set G) = (H σ : Set G) * (H π : Set G) := by
  rfl

namespace IsProfiniteHallSystem

/-- Every member `H π` of a profinite Hall system is a profinite Hall $\pi$-subgroup. -/
theorem isProfiniteHallPiSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    {H : Set ℕ → Subgroup G} (hH : IsProfiniteHallSystem H) (π : Set ℕ) :
    IsProfiniteHallPiSubgroup π (H π) :=
  hH.1 π

/-- Any two members of a profinite Hall system permute as subsets of `G`. -/
theorem commute_mul {G : Type*} [Group G] [TopologicalSpace G]
    {H : Set ℕ → Subgroup G} (hH : IsProfiniteHallSystem H) (π σ : Set ℕ) :
    (H π : Set G) * (H σ : Set G) = (H σ : Set G) * (H π : Set G) :=
  hH.2 π σ

end IsProfiniteHallSystem

section HallSystemTheory

private theorem isHallPiSubgroup_map_of_surjective {π : Set ℕ} {A B : Type*} [Group A] [Group B]
    {H : Subgroup A} (hH : H.IsHallPiSubgroup π) (f : A →* B) (hf : Function.Surjective f) :
    (H.map f).IsHallPiSubgroup π := by
  have hdvd : (H.map f).index ∣ H.index := H.index_map_dvd hf
  refine ⟨hH.isPiGroup.map f, ?_, fun p hp hpπ hpdiv ↦ hH.not_dvd_index hp hpπ (hpdiv.trans hdvd)⟩
  intro h0
  exact hH.index_ne_zero (zero_dvd_iff.mp (h0 ▸ hdvd))

private theorem eq_of_isHallPiSubgroup_le {π : Set ℕ} {Q : Type*} [Group Q] [Finite Q]
    {A B : Subgroup Q} (hA : A.IsHallPiSubgroup π) (hB : IsPiGroup π B) (hAB : A ≤ B) :
    A = B := by
  refine le_antisymm hAB ?_
  have hrel_dvd_idx : A.relIndex B ∣ A.index := Subgroup.relIndex_dvd_index_of_le hAB
  have hrel_dvd_card : A.relIndex B ∣ Nat.card B := by
    rw [Subgroup.relIndex]
    exact Subgroup.index_dvd_card (A.subgroupOf B)
  have hrel_one : A.relIndex B = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    exact hA.not_dvd_index hp ((isPiGroup_iff_prime_dvd_card.mp hB) p hp
      (hpdvd.trans hrel_dvd_card)) (hpdvd.trans hrel_dvd_idx)
  have htop : A.subgroupOf B = ⊤ := Subgroup.index_eq_one.mp hrel_one
  exact fun b hb ↦ (htop ▸ Subgroup.mem_top (⟨b, hb⟩ : B) : (⟨b, hb⟩ : B) ∈ A.subgroupOf B)

private theorem index_iInf_compl_finset {Q : Type*} [Group Q] [Finite Q]
    (M : Nat.Primes → Subgroup Q) (hM : ∀ p : Nat.Primes, (M p).IsHallPiSubgroup {(p : ℕ)}ᶜ)
    (S : Finset Nat.Primes) :
    (⨅ p ∈ S, M p).index = ∏ p ∈ S, (M p).index ∧
      ∀ q : ℕ, q.Prime → q ∣ (⨅ p ∈ S, M p).index → ∃ p ∈ S, (p : ℕ) = q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun q hq hdvd ↦ ?_⟩
    simp only [Finset.notMem_empty, iInf_false, iInf_top, Subgroup.index_top, Nat.dvd_one] at hdvd
    exact absurd hdvd hq.ne_one
  | @insert p S hpS ih =>
    obtain ⟨hidx, hprimes⟩ := ih
    let A : Subgroup Q := ⨅ r ∈ S, M r
    have hcop : A.index.Coprime (M p).index := Nat.coprime_of_dvd fun q hq hqA hqM ↦ by
      obtain ⟨r, hrS, hrq⟩ := hprimes q hq hqA
      refine (hM p).not_dvd_index hq (fun heq ↦ hpS ?_) hqM
      have hrp : r = p := Subtype.ext (hrq.trans heq)
      rwa [← hrp]
    have hidx_ins : (⨅ r ∈ insert p S, M r).index = (M p).index * A.index := by
      rw [Finset.iInf_insert, inf_comm]
      have hmul := Subgroup.relIndex_mul_index (inf_le_left : A ⊓ M p ≤ A)
      rw [Subgroup.relIndex_inf_eq_index_of_coprime_index A (M p) hcop] at hmul
      exact hmul.symm
    refine ⟨by rw [hidx_ins, Finset.prod_insert hpS, hidx], fun q hq hdvd ↦ ?_⟩
    rw [hidx_ins] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqM | hqA
    · by_cases hqp : (p : ℕ) = q
      · exact ⟨p, Finset.mem_insert_self p S, hqp⟩
      · exact absurd hqM ((hM p).not_dvd_index hq (Ne.symm hqp))
    · obtain ⟨r, hrS, hrq⟩ := hprimes q hq hqA
      exact ⟨r, Finset.mem_insert_of_mem hrS, hrq⟩

private theorem compl_eq_top_of_not_dvd_card {Q : Type*} [Group Q]
    {p : Nat.Primes} {M : Subgroup Q} (hM : M.IsHallPiSubgroup {(p : ℕ)}ᶜ)
    (hndvd : ¬ (p : ℕ) ∣ Nat.card Q) : M = ⊤ := by
  refine Subgroup.index_eq_one.mp ?_
  by_contra hne
  obtain ⟨q, hq, hqM⟩ := Nat.exists_prime_and_dvd hne
  have hqp : q = (p : ℕ) := by_contra fun hne' ↦ hM.not_dvd_index hq hne' hqM
  exact hndvd (hqp ▸ hqM.trans (Subgroup.index_dvd_card M))

private theorem isHallPiSubgroup_iInf_compl {Q : Type*} [Group Q] [Finite Q]
    (M : Nat.Primes → Subgroup Q) (hM : ∀ p : Nat.Primes, (M p).IsHallPiSubgroup {(p : ℕ)}ᶜ)
    (π : Set ℕ) :
    (⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π}, M p.1).IsHallPiSubgroup π := by
  classical
  let L : Subgroup Q := ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π}, M p.1
  let F : Finset ℕ := (Nat.card Q).primeFactors.filter (· ∉ π)
  let S : Finset Nat.Primes :=
    F.attach.image fun x ↦
      (⟨x.1, Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp x.2).1⟩ : Nat.Primes)
  have hS_mem (p : Nat.Primes) : p ∈ S ↔ (p : ℕ) ∣ Nat.card Q ∧ (p : ℕ) ∉ π := by
    constructor
    · intro hp
      obtain ⟨⟨n, hn⟩, -, hnp⟩ := Finset.mem_image.mp hp
      obtain ⟨hpf, hnπ⟩ := Finset.mem_filter.mp hn
      have hpeq : (p : ℕ) = n := congrArg Subtype.val hnp.symm
      exact hpeq ▸ ⟨Nat.dvd_of_mem_primeFactors hpf, hnπ⟩
    · rintro ⟨hdvd, hpπ⟩
      have hn : (p : ℕ) ∈ F :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨p.prop, hdvd, Nat.card_pos.ne'⟩, hpπ⟩
      exact Finset.mem_image.mpr ⟨⟨p.1, hn⟩, Finset.mem_attach F ⟨p.1, hn⟩, Subtype.ext rfl⟩
  have hL_eq : L = ⨅ p ∈ S, M p := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun p ↦ le_iInf fun hpS ↦ ?_
      exact iInf_le (fun q : {q : Nat.Primes // (q : ℕ) ∉ π} ↦ M q.1) ⟨p, ((hS_mem p).mp hpS).2⟩
    · refine le_iInf fun p ↦ ?_
      by_cases hdvd : (p.1 : ℕ) ∣ Nat.card Q
      · exact iInf₂_le p.1 ((hS_mem p.1).mpr ⟨hdvd, p.2⟩)
      · rw [compl_eq_top_of_not_dvd_card (hM p.1) hdvd]
        exact le_top
  rw [Subgroup.isHallPiSubgroup_iff_of_finite]
  refine ⟨?_, fun q hq hqπ hqL ↦ ?_⟩
  · rw [isPiGroup_iff_prime_dvd_card]
    intro q hq hqL
    by_contra hqπ
    let q' : {p : Nat.Primes // (p : ℕ) ∉ π} := ⟨⟨q, hq⟩, hqπ⟩
    have hqM : q ∣ Nat.card (M q'.1) := hqL.trans
      (Subgroup.card_dvd_of_le (iInf_le (fun p : {p : Nat.Primes // (p : ℕ) ∉ π} ↦ M p.1) q'))
    exact (isPiGroup_iff_prime_dvd_card.mp (hM q'.1).isPiGroup) q hq hqM rfl
  · change q ∣ L.index at hqL
    rw [hL_eq] at hqL
    obtain ⟨r, hrS, hrq⟩ := (index_iInf_compl_finset M hM S).2 q hq hqL
    exact ((hS_mem r).mp hrS).2 (hrq.symm ▸ hqπ)

private theorem finite_mul_iInf_compl {Q : Type*} [Group Q] [Finite Q]
    (M : Nat.Primes → Subgroup Q) (hM : ∀ p : Nat.Primes, (M p).IsHallPiSubgroup {(p : ℕ)}ᶜ)
    (π σ : Set ℕ) :
    ((⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π}, M p.1 : Subgroup Q) : Set Q) *
        ((⨅ p : {p : Nat.Primes // (p : ℕ) ∉ σ}, M p.1 : Subgroup Q) : Set Q) =
      ((⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π ∪ σ}, M p.1 : Subgroup Q) : Set Q) := by
  let L (τ : Set ℕ) : Subgroup Q := ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ τ}, M p.1
  have hπ_le : L π ≤ L (π ∪ σ) := le_iInf fun p ↦
    iInf_le (fun q : {q : Nat.Primes // (q : ℕ) ∉ π} ↦ M q.1) ⟨p.1, fun h ↦ p.2 (Or.inl h)⟩
  have hσ_le : L σ ≤ L (π ∪ σ) := le_iInf fun p ↦
    iInf_le (fun q : {q : Nat.Primes // (q : ℕ) ∉ σ} ↦ M q.1) ⟨p.1, fun h ↦ p.2 (Or.inr h)⟩
  let A : Subgroup (L (π ∪ σ)) := (L π).subgroupOf (L (π ∪ σ))
  let B : Subgroup (L (π ∪ σ)) := (L σ).subgroupOf (L (π ∪ σ))
  have hA : A.IsHallPiSubgroup π := (isHallPiSubgroup_iInf_compl M hM π).subgroupOf hπ_le
  have hB : B.IsHallPiSubgroup σ := (isHallPiSubgroup_iInf_compl M hM σ).subgroupOf hσ_le
  have hU : IsPiGroup (π ∪ σ) (L (π ∪ σ)) := (isHallPiSubgroup_iInf_compl M hM (π ∪ σ)).isPiGroup
  have hcop : A.index.Coprime B.index := Nat.coprime_of_dvd fun q hq hqA hqB ↦ by
    rcases (isPiGroup_iff_prime_dvd_card.mp hU) q hq (hqA.trans (Subgroup.index_dvd_card A)) with
      hqπ | hqσ
    · exact hA.not_dvd_index hq hqπ hqA
    · exact hB.not_dvd_index hq hqσ hqB
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (L (π ∪ σ)).mul_mem (hπ_le ha) (hσ_le hb)
  · obtain ⟨a, ha, b, hb, hab⟩ := (Subgroup.isFactorization_of_coprime_index A B hcop).exists_mul_eq
      ⟨x, hx⟩
    exact ⟨a.1, ha, b.1, hb, congrArg Subtype.val hab⟩

private theorem finite_hallSystem_eq_iInf_compl {Q : Type*} [Group Q] [Finite Q]
    (H : Set ℕ → Subgroup Q) (hHall : ∀ π : Set ℕ, (H π).IsHallPiSubgroup π)
    (hcomm : ∀ π σ : Set ℕ, (H π : Set Q) * (H σ : Set Q) = (H σ : Set Q) * (H π : Set Q))
    (π : Set ℕ) :
    H π = ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π}, H {(p.1 : ℕ)}ᶜ := by
  have hmono : ∀ {τ₁ τ₂ : Set ℕ}, τ₁ ⊆ τ₂ → H τ₁ ≤ H τ₂ := fun {τ₁ τ₂} hsub ↦ by
    have hsup_coe : ((H τ₁ ⊔ H τ₂ : Subgroup Q) : Set Q) = (H τ₁ : Set Q) * (H τ₂ : Set Q) :=
      (Subgroup.coe_sup_eq_mul_iff_commute (H τ₁) (H τ₂)).mpr (hcomm τ₁ τ₂)
    have hlf : (H τ₁).IsLocalFactorization (H τ₂) (H τ₁ ⊔ H τ₂) :=
      ⟨le_sup_left, le_sup_right, hsup_coe.symm⟩
    have hcard := hlf.card_mul_card_inf
    have hsup_pi : IsPiGroup τ₂ (H τ₁ ⊔ H τ₂ : Subgroup Q) := by
      rw [isPiGroup_iff_prime_dvd_card]
      intro q hq hqdvd
      have hmul : q ∣ Nat.card (H τ₁) * Nat.card (H τ₂) :=
        hcard ▸ hqdvd.trans (dvd_mul_right _ _)
      rcases hq.dvd_mul.mp hmul with h1 | h2
      · exact hsub ((isPiGroup_iff_prime_dvd_card.mp (hHall τ₁).isPiGroup) q hq h1)
      · exact (isPiGroup_iff_prime_dvd_card.mp (hHall τ₂).isPiGroup) q hq h2
    exact le_sup_left.trans (eq_of_isHallPiSubgroup_le (hHall τ₂) hsup_pi le_sup_right).symm.le
  have hle : H π ≤ ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π}, H {(p.1 : ℕ)}ᶜ :=
    le_iInf fun p ↦ hmono fun x hx hxp ↦ p.2 ((Set.mem_singleton_iff.mp hxp) ▸ hx)
  have hrhs : (⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π}, H {(p : ℕ)}ᶜ).IsHallPiSubgroup π :=
    isHallPiSubgroup_iInf_compl (fun p ↦ H {(p : ℕ)}ᶜ) (fun p ↦ hHall {(p : ℕ)}ᶜ) π
  exact eq_of_isHallPiSubgroup_le (hHall π) hrhs.isPiGroup hle

private theorem normal_le_of_isHallPiSubgroup {π : Set ℕ} {Q : Type*} [Group Q] [Finite Q]
    {N K : Subgroup Q} [N.Normal] (hN : IsPiGroup π N) (hK : K.IsHallPiSubgroup π) : N ≤ K :=
  le_sup_left.trans (eq_of_isHallPiSubgroup_le hK (hN.sup_of_normal_left hK.isPiGroup)
    le_sup_right).symm.le

private theorem mulAut_conj_smul_eq_self_of_mem {G : Type*} [Group G] {R : Subgroup G} {a : G}
    (ha : a ∈ R) : MulAut.conj a • R = R := by
  ext z
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
  exact ⟨fun hz ↦ by simpa [mul_assoc] using R.mul_mem (R.mul_mem ha hz) (R.inv_mem ha),
    fun hz ↦ R.mul_mem (R.mul_mem (R.inv_mem ha) hz) ha⟩

private theorem exists_conj_eq_compl_family_of_isSolvable :
    ∀ (n : ℕ) {Q : Type u} [Group Q] [Finite Q] [Group.IsSolvable Q],
      Nat.card Q ≤ n →
      ∀ (M₁ M₂ : Nat.Primes → Subgroup Q),
        (∀ p : Nat.Primes, (M₁ p).IsHallPiSubgroup {(p : ℕ)}ᶜ) →
        (∀ p : Nat.Primes, (M₂ p).IsHallPiSubgroup {(p : ℕ)}ᶜ) →
        ∃ g : Q, ∀ p : Nat.Primes, MulAut.conj g • M₁ p = M₂ p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q _ _ _ hcard M₁ M₂ hM₁ hM₂
    by_cases hsub : Subsingleton Q
    · exact ⟨1, fun p ↦ by ext x; simp [Subsingleton.elim x 1]⟩
    · have _ : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hsub
      -- Step 1: pick a nontrivial normal q-subgroup N and conjugate modulo N by induction.
      obtain ⟨q, N, hq, hNnorm, hNne, hNp⟩ :=
        Group.IsSolvable.exists_normal_isPGroup_ne_bot (G := Q)
      have _ : Fact q.Prime := ⟨hq⟩
      have hcardN_gt : 1 < Nat.card N := by
        have _ : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNne
        exact Finite.one_lt_card
      have hlt_card : Nat.card (Q ⧸ N) < n := by
        have hmul : Nat.card (Q ⧸ N) * Nat.card N = Nat.card Q := by
          rw [← Subgroup.index_eq_card, mul_comm, Subgroup.card_mul_index]
        have hlt : Nat.card (Q ⧸ N) < Nat.card Q := by
          calc Nat.card (Q ⧸ N) = Nat.card (Q ⧸ N) * 1 := (mul_one _).symm
            _ < Nat.card (Q ⧸ N) * Nat.card N :=
                Nat.mul_lt_mul_of_pos_left hcardN_gt Nat.card_pos
            _ = Nat.card Q := hmul
        exact lt_of_lt_of_le hlt hcard
      obtain ⟨x, hx⟩ := ih (Nat.card (Q ⧸ N)) hlt_card le_rfl
        (fun p ↦ (M₁ p).map (QuotientGroup.mk' N)) (fun p ↦ (M₂ p).map (QuotientGroup.mk' N))
        (fun p ↦ (hM₁ p).map_quotient N) (fun p ↦ (hM₂ p).map_quotient N)
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective N x
      have hsup_eq (p : Nat.Primes) : (MulAut.conj g₁ • M₁ p) ⊔ N = M₂ p ⊔ N := by
        have hxp := hx p
        have hmap_conj : MulAut.conj (QuotientGroup.mk' N g₁) • (M₁ p).map (QuotientGroup.mk' N) =
            (MulAut.conj g₁ • M₁ p).map (QuotientGroup.mk' N) :=
          (Subgroup.map_map_conj (M₁ p) (QuotientGroup.mk' N) g₁).symm
        rw [hmap_conj] at hxp
        have hcomap := congrArg (Subgroup.comap (QuotientGroup.mk' N)) hxp
        simpa [Subgroup.comap_map_eq, QuotientGroup.ker_mk'] using hcomap
      -- Step 2: for p ≠ q, N lies inside both p'-complements, forcing equality.
      have hNpi_of_ne (p : Nat.Primes) (hpq : (p : ℕ) ≠ q) :
          IsPiGroup ({(p : ℕ)}ᶜ : Set ℕ) N :=
        (isPiGroup_singleton_iff_isPGroup.mpr hNp).mono fun r hr ↦ by
          rw [Set.mem_singleton_iff] at hr
          exact hr.symm ▸ hpq.symm
      have hne_eq (p : Nat.Primes) (hpq : (p : ℕ) ≠ q) : MulAut.conj g₁ • M₁ p = M₂ p := by
        have hNpi := hNpi_of_ne p hpq
        have h1 : N ≤ MulAut.conj g₁ • M₁ p :=
          normal_le_of_isHallPiSubgroup hNpi ((hM₁ p).conj_smul g₁)
        have h2 : N ≤ M₂ p := normal_le_of_isHallPiSubgroup hNpi (hM₂ p)
        have hs := hsup_eq p
        rwa [sup_of_le_left h1, sup_of_le_left h2] at hs
      -- Step 3: for p = q, conjugate inside K₁ ⊔ N = N * K₁ by an element m ∈ N.
      let q' : Nat.Primes := ⟨q, hq⟩
      let K₁ : Subgroup Q := MulAut.conj g₁ • M₁ q'
      let K₂ : Subgroup Q := M₂ q'
      let S : Subgroup Q := K₁ ⊔ N
      have hK₂_le : K₂ ≤ S := by dsimp [S]; rw [hsup_eq q']; exact le_sup_left
      obtain ⟨y, hy⟩ := (((hM₁ q').conj_smul g₁).subgroupOf le_sup_left).exists_conj_eq
        ((hM₂ q').subgroupOf hK₂_le)
      have hy_coe : y.1 ∈ (N : Set Q) * (K₁ : Set Q) := by
        have hmul : (N : Set Q) * (K₁ : Set Q) = (S : Set Q) := by
          dsimp [S]
          rw [Subgroup.mul_normal K₁ N]
          ext z
          exact ⟨fun ⟨n, hn, k, hk, h⟩ ↦ ⟨k, hk, k⁻¹ * n * k, hNnorm.conj_mem' n hn k, by
              rw [← h]; group⟩,
            fun ⟨k, hk, n, hn, h⟩ ↦ ⟨k * n * k⁻¹, hNnorm.conj_mem n hn k, k, hk, by
              rw [← h]; group⟩⟩
        exact hmul.symm ▸ y.2
      obtain ⟨m, hmN, k, hkK₁, hmk⟩ := hy_coe
      have hmk' : m * k = y.1 := hmk
      have hconj_q : MulAut.conj m • K₁ = K₂ := by
        have hy_map : MulAut.conj y.1 • K₁ = K₂ := by
          have h1 := congrArg (Subgroup.map S.subtype) hy
          have hconj_sub : (MulAut.conj y • K₁.subgroupOf S).map S.subtype =
              MulAut.conj y.1 • K₁ := by
            ext z
            simp only [Subgroup.mem_map, Subgroup.coe_subtype,
              Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
            refine ⟨fun ⟨_, hw, h⟩ ↦ h ▸ hw, fun hz ↦ ?_⟩
            have hzK : y.1⁻¹ * z * y.1 ∈ K₁ := hz
            have hzS : z ∈ S := by
              have hmem : y.1 * (y.1⁻¹ * z * y.1) * y.1⁻¹ ∈ S :=
                S.mul_mem (S.mul_mem y.2 (le_sup_left (b := N) hzK)) (S.inv_mem y.2)
              simpa [mul_assoc] using hmem
            exact ⟨⟨z, hzS⟩, hzK, rfl⟩
          rwa [hconj_sub, Subgroup.map_subgroupOf_eq_of_le hK₂_le] at h1
        rw [← mulAut_conj_smul_eq_self_of_mem hkK₁, ← mul_smul, ← map_mul, hmk']
        exact hy_map
      refine ⟨m * g₁, fun p ↦ ?_⟩
      rw [map_mul, mul_smul]
      by_cases hpq : (p : ℕ) = q
      · have hpq' : p = q' := Subtype.ext hpq
        subst hpq'
        exact hconj_q
      · rw [hne_eq p hpq]
        exact mulAut_conj_smul_eq_self_of_mem
          (normal_le_of_isHallPiSubgroup (hNpi_of_ne p hpq) (hM₂ p) hmN)

private theorem mem_of_forall_mk'_mem_image {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {C : Set G}
    (hC : IsClosed C) {x : G}
    (hx : ∀ U : OpenNormalSubgroup G,
      QuotientGroup.mk' U.toSubgroup x ∈ QuotientGroup.mk' U.toSubgroup '' C) : x ∈ C := by
  let t (U : OpenNormalSubgroup G) : Set G :=
    C ∩ (QuotientGroup.mk' U.toSubgroup ⁻¹' {QuotientGroup.mk' U.toSubgroup x})
  have ht_closed (U : OpenNormalSubgroup G) : IsClosed (t U) :=
    hC.inter ((isClosed_discrete _).preimage QuotientGroup.continuous_mk)
  have ht_mono {U V : OpenNormalSubgroup G} (hVU : V ≤ U) : t V ⊆ t U := by
    rintro c ⟨hcC, hcx⟩
    refine ⟨hcC, ?_⟩
    have hVU' : V.toSubgroup ≤ U.toSubgroup := fun _ h ↦ hVU h
    have hmap := congrArg (TauCeti.QuotientGroup.mapOfLE hVU') hcx
    have hcomp := DFunLike.congr_fun (TauCeti.QuotientGroup.mapOfLE_comp_mk' hVU')
    change QuotientGroup.mk' U.toSubgroup c = QuotientGroup.mk' U.toSubgroup x
    rw [← hcomp c, ← hcomp x]
    exact hmap
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    (fun U V ↦ ⟨U ⊓ V, ht_mono inf_le_left, ht_mono inf_le_right⟩)
    (fun U ↦ by obtain ⟨c, hcC, hcx⟩ := hx U; exact ⟨c, hcC, hcx⟩)
    (fun U ↦ (ht_closed U).isCompact) ht_closed
  have hcx : c = x := TauCeti.eq_of_forall_mk_eq fun U ↦ (Set.mem_iInter.mp hc U).2
  exact hcx ▸ (Set.mem_iInter.mp hc ⊤).1

private theorem iInf_compl_profinite_api {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (K : Nat.Primes → Subgroup G)
    (hK : ∀ p : Nat.Primes, IsProfiniteHallPiSubgroup {(p : ℕ)}ᶜ (K p)) :
    let H (π : Set ℕ) : Subgroup G := ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π}, K p.1
    (∀ π : Set ℕ, IsProfiniteHallPiSubgroup π (H π)) ∧
      (∀ π σ : Set ℕ, (H π : Set G) * (H σ : Set G) = (H (π ∪ σ) : Set G)) := by
  intro H
  have hL_hall (π : Set ℕ) (U : OpenNormalSubgroup G) :
      (⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π},
        (K p.1).map (QuotientGroup.mk' U.toSubgroup)).IsHallPiSubgroup π := by
    have _ : Finite (G ⧸ U.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
    exact isHallPiSubgroup_iInf_compl (fun p ↦ (K p).map (QuotientGroup.mk' U.toSubgroup))
      (fun p ↦ (hK p).to_isHallPiSubgroup U) π
  have hL_compat (π : Set ℕ) ⦃U V : OpenNormalSubgroup G⦄ (hUV : U ≤ V) :
      (⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π},
        (K p.1).map (QuotientGroup.mk' U.toSubgroup)).map (TauCeti.QuotientGroup.mapOfLE hUV) =
      ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π},
        (K p.1).map (QuotientGroup.mk' V.toSubgroup) := by
    have _ : Finite (G ⧸ V.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen V.toSubgroup V.toOpenSubgroup.isOpen
    have hle : (⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π},
        (K p.1).map (QuotientGroup.mk' U.toSubgroup)).map (TauCeti.QuotientGroup.mapOfLE hUV) ≤
        ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π},
          (K p.1).map (QuotientGroup.mk' V.toSubgroup) := le_iInf fun p ↦ by
      calc _ ≤ ((K p.1).map (QuotientGroup.mk' U.toSubgroup)).map
              (TauCeti.QuotientGroup.mapOfLE hUV) := Subgroup.map_mono (iInf_le _ p)
        _ = (K p.1).map (QuotientGroup.mk' V.toSubgroup) := by
              rw [Subgroup.map_map, TauCeti.QuotientGroup.mapOfLE_comp_mk']
    exact eq_of_isHallPiSubgroup_le (isHallPiSubgroup_map_of_surjective (hL_hall π U)
      (TauCeti.QuotientGroup.mapOfLE hUV) (TauCeti.QuotientGroup.mapOfLE_surjective hUV))
      (hL_hall π V).isPiGroup hle
  have hH_eq_lim (π : Set ℕ) :
      H π = TauCeti.limitSubgroup fun U : OpenNormalSubgroup G ↦
        ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π},
          (K p.1).map (QuotientGroup.mk' U.toSubgroup) := by
    ext g
    simp only [H, Subgroup.mem_iInf, TauCeti.mem_limitSubgroup_iff]
    rw [forall_comm]
    refine forall_congr' fun p ↦ ?_
    rw [← TauCeti.mem_limitSubgroup_iff,
      Subgroup.limitSubgroup_map_mk' (K p.1) (hK p.1).isClosed]
  have hH_hall (π : Set ℕ) : IsProfiniteHallPiSubgroup π (H π) := by
    rw [hH_eq_lim π]
    exact isProfiniteHallPiSubgroup_limitSubgroup (fun U ↦ ⟨_, hL_hall π U⟩) (hL_compat π)
  have hH_map (π : Set ℕ) (U : OpenNormalSubgroup G) :
      (H π).map (QuotientGroup.mk' U.toSubgroup) =
        ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π},
          (K p.1).map (QuotientGroup.mk' U.toSubgroup) := by
    rw [hH_eq_lim π]
    exact TauCeti.map_mk'_limitSubgroup (hL_compat π) U
  refine ⟨hH_hall, fun π σ ↦ ?_⟩
  have hπ_le : H π ≤ H (π ∪ σ) := le_iInf fun p ↦
    iInf_le (fun q : {q : Nat.Primes // (q : ℕ) ∉ π} ↦ K q.1) ⟨p.1, fun h ↦ p.2 (Or.inl h)⟩
  have hσ_le : H σ ≤ H (π ∪ σ) := le_iInf fun p ↦
    iInf_le (fun q : {q : Nat.Primes // (q : ℕ) ∉ σ} ↦ K q.1) ⟨p.1, fun h ↦ p.2 (Or.inr h)⟩
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (H (π ∪ σ)).mul_mem (hπ_le ha) (hσ_le hb)
  · have hC : IsClosed ((H π : Set G) * (H σ : Set G)) :=
      ((hH_hall π).isClosed.isCompact.mul (hH_hall σ).isClosed.isCompact).isClosed
    refine mem_of_forall_mk'_mem_image hC fun U ↦ ?_
    have _ : Finite (G ⧸ U.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
    have himg : QuotientGroup.mk' U.toSubgroup '' ((H π : Set G) * (H σ : Set G)) =
        ((H (π ∪ σ)).map (QuotientGroup.mk' U.toSubgroup) : Set (G ⧸ U.toSubgroup)) := by
      rw [Set.image_mul (QuotientGroup.mk' U.toSubgroup), ← Subgroup.coe_map,
        ← Subgroup.coe_map, hH_map π U, hH_map σ U, hH_map (π ∪ σ) U]
      exact finite_mul_iInf_compl (fun p ↦ (K p).map (QuotientGroup.mk' U.toSubgroup))
        (fun p ↦ (hK p).to_isHallPiSubgroup U) π σ
    rw [himg]
    exact Subgroup.mem_map_of_mem _ hx

/-- Every member of a profinite Hall system is the intersection of the Sylow $p$-complements
$H(\{p\}^c)$ over primes $p \notin \pi$. -/
theorem IsProfiniteHallSystem.eq_iInf_compl {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {H : Set ℕ → Subgroup G} (hH : IsProfiniteHallSystem H) (π : Set ℕ) :
    H π = ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π}, H {(p.1 : ℕ)}ᶜ := by
  have hquot (U : OpenNormalSubgroup G) :
      (H π).map (QuotientGroup.mk' U.toSubgroup) =
        ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π},
          (H {(p.1 : ℕ)}ᶜ).map (QuotientGroup.mk' U.toSubgroup) := by
    have _ : Finite (G ⧸ U.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
    refine finite_hallSystem_eq_iInf_compl
      (fun τ ↦ (H τ).map (QuotientGroup.mk' U.toSubgroup))
      (fun τ ↦ (hH.isProfiniteHallPiSubgroup τ).to_isHallPiSubgroup U) (fun τ₁ τ₂ ↦ ?_) π
    simp only [Subgroup.coe_map, ← Set.image_mul (QuotientGroup.mk' U.toSubgroup)]
    rw [hH.commute_mul τ₁ τ₂]
  have hlim_rhs : TauCeti.limitSubgroup
      (fun U : OpenNormalSubgroup G ↦
        ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π},
          (H {(p.1 : ℕ)}ᶜ).map (QuotientGroup.mk' U.toSubgroup)) =
      ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π}, H {(p.1 : ℕ)}ᶜ := by
    ext g
    simp only [TauCeti.mem_limitSubgroup_iff, Subgroup.mem_iInf]
    rw [forall_comm]
    refine forall_congr' fun p ↦ ?_
    rw [← TauCeti.mem_limitSubgroup_iff,
      Subgroup.limitSubgroup_map_mk' (H {(p.1 : ℕ)}ᶜ) (hH.isProfiniteHallPiSubgroup _).isClosed]
  rw [← Subgroup.limitSubgroup_map_mk' (H π) (hH.isProfiniteHallPiSubgroup π).isClosed, ← hlim_rhs]
  exact congrArg TauCeti.limitSubgroup (funext hquot)

/-- In a profinite Hall system, the product of the $\pi$-member and the $\sigma$-member equals
the $(\pi \cup \sigma)$-member. -/
theorem IsProfiniteHallSystem.mul_eq_union {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {H : Set ℕ → Subgroup G} (hH : IsProfiniteHallSystem H) (π σ : Set ℕ) :
    (H π : Set G) * (H σ : Set G) = (H (π ∪ σ) : Set G) := by
  rw [hH.eq_iInf_compl π, hH.eq_iInf_compl σ, hH.eq_iInf_compl (π ∪ σ)]
  exact (iInf_compl_profinite_api (fun p ↦ H {(p : ℕ)}ᶜ)
    (fun p ↦ hH.isProfiniteHallPiSubgroup _)).2 π σ

/-- In a profinite Hall system, the intersection of the $\pi$-member and the $\sigma$-member equals
the $(\pi \cap \sigma)$-member. -/
theorem IsProfiniteHallSystem.inf_eq_inter {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {H : Set ℕ → Subgroup G} (hH : IsProfiniteHallSystem H) (π σ : Set ℕ) :
    H π ⊓ H σ = H (π ∩ σ) := by
  rw [hH.eq_iInf_compl π, hH.eq_iInf_compl σ, hH.eq_iInf_compl (π ∩ σ)]
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_iInf, Subtype.forall, Set.mem_inter_iff]
  refine ⟨fun ⟨h1, h2⟩ p hp ↦ ?_, fun h ↦ ⟨fun p hp ↦ h p fun hm ↦ hp hm.1,
    fun p hp ↦ h p fun hm ↦ hp hm.2⟩⟩
  by_cases hpπ : (p : ℕ) ∈ π
  · exact h2 p fun hpσ ↦ hp ⟨hpπ, hpσ⟩
  · exact h1 p hpπ

/-- **Existence of profinite Hall systems.** Every prosolvable profinite group admits a profinite
Hall system. -/
theorem IsProSolvable.exists_isProfiniteHallSystem {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProSolvable G) : ∃ H : Set ℕ → Subgroup G, IsProfiniteHallSystem H := by
  choose K hK using fun p : Nat.Primes ↦
    _root_.ProfiniteGrp.IsProSolvable.exists_isProfiniteHallPiSubgroup hG {(p : ℕ)}ᶜ
  obtain ⟨hH_hall, hH_mul⟩ := iInf_compl_profinite_api K hK
  exact ⟨fun π ↦ ⨅ p : {p : Nat.Primes // (p : ℕ) ∉ π}, K p.1, hH_hall,
    fun π σ ↦ by rw [hH_mul π σ, hH_mul σ π, Set.union_comm]⟩

/-- **Conjugacy of profinite Hall systems.** Any two profinite Hall systems of a prosolvable
profinite group are conjugate by a single element of the group. -/
theorem IsProSolvable.exists_conj_eq_of_isProfiniteHallSystem {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProSolvable G) {H₁ H₂ : Set ℕ → Subgroup G} (h₁ : IsProfiniteHallSystem H₁)
    (h₂ : IsProfiniteHallSystem H₂) :
    ∃ g : G, ∀ π : Set ℕ, MulAut.conj g • H₁ π = H₂ π := by
  -- Step 1: define the closed sets t(U) of simultaneous conjugators modulo U.
  let conjugators (U : OpenNormalSubgroup G) : Set (G ⧸ U.toSubgroup) :=
    {x | ∀ p : Nat.Primes,
      MulAut.conj x • (H₁ {(p : ℕ)}ᶜ).map (QuotientGroup.mk' U.toSubgroup) =
        (H₂ {(p : ℕ)}ᶜ).map (QuotientGroup.mk' U.toSubgroup)}
  let t (U : OpenNormalSubgroup G) : Set G := QuotientGroup.mk' U.toSubgroup ⁻¹' conjugators U
  have mem_t {U : OpenNormalSubgroup G} {g : G} : g ∈ t U ↔
      ∀ p : Nat.Primes,
        (MulAut.conj g • H₁ {(p : ℕ)}ᶜ).map (QuotientGroup.mk' U.toSubgroup) =
          (H₂ {(p : ℕ)}ᶜ).map (QuotientGroup.mk' U.toSubgroup) := by
    simp only [t, conjugators, Set.mem_preimage, Set.mem_ofPred_eq]
    refine forall_congr' fun p ↦ ?_
    have h := Subgroup.map_map_conj (H₁ {(p : ℕ)}ᶜ) (QuotientGroup.mk' U.toSubgroup) g
    exact ⟨fun h' ↦ h.trans h', fun h' ↦ h.symm.trans h'⟩
  -- Step 2: verify t(U) is nonempty, closed, and downward directed in U.
  have ht_nonempty (U : OpenNormalSubgroup G) : (t U).Nonempty := by
    have _ : Finite (G ⧸ U.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
    have _ : Group.IsSolvable (G ⧸ U.toSubgroup) := (isProSolvable_iff G).mp hG U
    obtain ⟨x, hx⟩ := exists_conj_eq_compl_family_of_isSolvable (Nat.card (G ⧸ U.toSubgroup))
      le_rfl (fun p ↦ (H₁ {(p : ℕ)}ᶜ).map (QuotientGroup.mk' U.toSubgroup))
      (fun p ↦ (H₂ {(p : ℕ)}ᶜ).map (QuotientGroup.mk' U.toSubgroup))
      (fun p ↦ (h₁.isProfiniteHallPiSubgroup _).to_isHallPiSubgroup U)
      (fun p ↦ (h₂.isProfiniteHallPiSubgroup _).to_isHallPiSubgroup U)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup x
    exact ⟨g, hx⟩
  have ht_closed (U : OpenNormalSubgroup G) : IsClosed (t U) :=
    (isClosed_discrete (conjugators U)).preimage QuotientGroup.continuous_mk
  have ht_mono {U V : OpenNormalSubgroup G} (hVU : V ≤ U) : t V ⊆ t U := by
    intro g hg
    have hVU' : V.toSubgroup ≤ U.toSubgroup := fun _ hx ↦ hVU hx
    have hmap (R : Subgroup G) :
        (R.map (QuotientGroup.mk' V.toSubgroup)).map (TauCeti.QuotientGroup.mapOfLE hVU') =
          R.map (QuotientGroup.mk' U.toSubgroup) := by
      rw [Subgroup.map_map, TauCeti.QuotientGroup.mapOfLE_comp_mk']
    rw [mem_t] at hg ⊢
    intro p
    rw [← hmap (MulAut.conj g • H₁ {(p : ℕ)}ᶜ), ← hmap (H₂ {(p : ℕ)}ᶜ), hg p]
  -- Step 3: intersect over all U via compactness and lift from p'-complements via eq_iInf_compl.
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    (fun U V ↦ ⟨U ⊓ V, ht_mono inf_le_left, ht_mono inf_le_right⟩)
    ht_nonempty (fun U ↦ (ht_closed U).isCompact) ht_closed
  have hcompl (p : Nat.Primes) : MulAut.conj g • H₁ {(p : ℕ)}ᶜ = H₂ {(p : ℕ)}ᶜ := by
    rw [← Subgroup.limitSubgroup_map_mk' (MulAut.conj g • H₁ {(p : ℕ)}ᶜ)
        ((h₁.isProfiniteHallPiSubgroup _).conj_smul g).isClosed,
      ← Subgroup.limitSubgroup_map_mk' (H₂ {(p : ℕ)}ᶜ)
        (h₂.isProfiniteHallPiSubgroup _).isClosed]
    exact congrArg TauCeti.limitSubgroup (funext fun U ↦ mem_t.mp (Set.mem_iInter.mp hg U) p)
  refine ⟨g, fun π ↦ ?_⟩
  rw [h₁.eq_iInf_compl π, h₂.eq_iInf_compl π]
  ext z
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_iInf]
  refine forall_congr' fun p ↦ ?_
  rw [← Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hcompl p.1]

end HallSystemTheory

/-! ### Positive and negative infinite witnesses -/

/-- **Positive Hall-system witness:** with the discrete topology on $S_3$ and the product
topology on $\mathbb{N} \to S_3$, the infinite non-abelian profinite group $\mathbb{N} \to S_3$
admits a profinite Hall system. -/
theorem exists_isProfiniteHallSystem_nat_perm_fin_three :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    Infinite (ℕ → Equiv.Perm (Fin 3)) ∧
      ¬ (∀ a b : ℕ → Equiv.Perm (Fin 3), a * b = b * a) ∧
      ∃ H : Set ℕ → Subgroup (ℕ → Equiv.Perm (Fin 3)), IsProfiniteHallSystem H := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have hw := isProSolvable_nat_perm_fin_three
  exact ⟨hw.1, hw.2.1, IsProSolvable.exists_isProfiniteHallSystem hw.2.2.1⟩

private theorem not_exists_isHallPiSubgroup_compl_two_A5 :
    ¬ ∃ H : Subgroup (alternatingGroup (Fin 5)), H.IsHallPiSubgroup ({2}ᶜ : Set ℕ) := by
  rintro ⟨H, hH⟩
  apply _root_.not_exists_isHallPiSubgroup_three_five_alternatingGroup_fin_five
  refine ⟨H, Subgroup.isHallPiSubgroup_iff_of_finite.mpr ⟨?_, fun p hp hp35 ↦ ?_⟩⟩
  · rw [isPiGroup_iff_prime_dvd_card]
    intro p hp hdvd
    have hcardA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      rw [nat_card_alternatingGroup]
      simp [Nat.factorial]
    have hp60 : p ∣ 60 := hcardA5 ▸ hdvd.trans H.card_subgroup_dvd_card
    have hp60' : p ∣ 2 * 2 * (3 * 5) := by
      simpa only [show (60 : ℕ) = 2 * 2 * (3 * 5) by decide] using hp60
    have hp_ne2 : p ≠ 2 := (isPiGroup_iff_prime_dvd_card.mp hH.isPiGroup) p hp hdvd
    rcases hp.dvd_mul.mp hp60' with hp4 | hp15
    · rcases hp.dvd_mul.mp hp4 with hp2 | hp2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2) hp_ne2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2) hp_ne2
    · rcases hp.dvd_mul.mp hp15 with hp3 | hp5
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3]
        simp
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hp5]
        simp
  · have hp_ne2 : p ≠ 2 := by rcases hp35 with rfl | rfl <;> decide
    exact hH.not_dvd_index hp hp_ne2

/-- **Negative witness:** with the discrete topology on $A_5$ and the product topology on
$\mathbb{N} \to A_5$, the infinite profinite group $\mathbb{N} \to A_5$ is infinite, not
prosolvable, and has no profinite Hall $\{2\}^c$-subgroup. -/
theorem not_isProSolvable_nat_alternatingGroup_fin_five :
    let _ : TopologicalSpace (alternatingGroup (Fin 5)) := ⊥
    Infinite (ℕ → alternatingGroup (Fin 5)) ∧
      ¬ IsProSolvable (ℕ → alternatingGroup (Fin 5)) ∧
      ¬ ∃ H : Subgroup (ℕ → alternatingGroup (Fin 5)),
          IsProfiniteHallPiSubgroup ({2}ᶜ : Set ℕ) H := by
  let _ : TopologicalSpace (alternatingGroup (Fin 5)) := ⊥
  have _ : DiscreteTopology (alternatingGroup (Fin 5)) := ⟨rfl⟩
  have hA5_not_solv : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := fun hsolv ↦
    not_exists_isHallPiSubgroup_compl_two_A5
      (Group.IsSolvable.exists_isHallPiSubgroup (G := alternatingGroup (Fin 5)) ({2}ᶜ : Set ℕ))
  have _ : Nontrivial (alternatingGroup (Fin 5)) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hA5_not_solv inferInstance
  obtain ⟨x, hx⟩ := exists_ne (1 : alternatingGroup (Fin 5))
  have hinf : Infinite (ℕ → alternatingGroup (Fin 5)) :=
    Infinite.of_injective (fun n k : ℕ ↦ if k = n then x else 1) fun m n hmn ↦
      by_contra fun hne ↦ by
        have h := congrFun hmn m
        simp only [↓reduceIte, hne] at h
        exact hx h
  have hproj_cont : Continuous (Pi.evalMonoidHom (fun _ : ℕ ↦ alternatingGroup (Fin 5)) 0) :=
    continuous_apply 0
  have hproj_surj : Function.Surjective
      (Pi.evalMonoidHom (fun _ : ℕ ↦ alternatingGroup (Fin 5)) 0) := fun a ↦ ⟨fun _ ↦ a, rfl⟩
  exact ⟨hinf,
    fun hps ↦ hA5_not_solv ((isProSolvable_iff_isSolvable_of_discrete _).mp
      (_root_.ProfiniteGrp.IsProSolvable.of_surjective hps _ hproj_cont hproj_surj)),
    fun ⟨_, hH⟩ ↦ not_exists_isHallPiSubgroup_compl_two_A5
      ⟨_, isProfiniteHallPiSubgroup_iff_of_discrete.mp
        (_root_.ProfiniteGrp.IsProfiniteHallPiSubgroup.map_surjective hH _ hproj_cont
          hproj_surj)⟩⟩

end PaperLib.ProfiniteGrp
