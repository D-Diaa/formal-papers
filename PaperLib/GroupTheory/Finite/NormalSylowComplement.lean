/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Tactic.Group

/-!
# Normal Sylow Complements and Two-Orbit Normality Reductions

This module develops reusable structural reductions for normal subgroups, cyclic prime-power
subgroups, normal Hall $p'$-complements, and Sylow normality under bounded non-normal conjugacy
orbits, all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.Subgroup.mulEquivProdOfNormal`, `PaperLib.Subgroup.mulEquivProdOfNormal_apply`,
  `PaperLib.Subgroup.mulEquivProdOfNormal_symm_apply`:
  internal direct product isomorphism `G ≃* A × B` for complementary normal subgroups `A, B ⊴ G`.
- `PaperLib.Subgroup.isCyclic_of_forall_lt_normal`: any subgroup `H ≤ G` (without finiteness)
  that is not normal in `G` and whose every proper subgroup is normal in `G` is cyclic.
- `PaperLib.Subgroup.exists_unique_maximal_of_isCyclic_prime_pow`: unique maximal subgroup
  `P₀ = ⟨b ^ p⟩` of order `p ^ (n - 1)` inside a cyclic subgroup of prime-power order `p ^ n`.
- `PaperLib.Sylow.exists_normal_hall_complement`: existence of the normal Hall $p'$-complement
  `M ⊴ G` formed as the join of all Sylow `s`-subgroups (`s ≠ p`) when each is normal in `G`.
- `PaperLib.Sylow.normal_of_ne_of_two_nonnormal_orbits`: if `P ∈ Syl_p(G)` is non-normal and
  every non-normal subgroup of `G` is conjugate to `P` or to a fixed subgroup `K`, then every
  Sylow `q`-subgroup for `q ≠ p` is normal in `G`.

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

/-- Internal direct product equivalence `G ≃* A × B` for normal subgroups `A, B` with
`A ⊓ B = ⊥` and `A ⊔ B = ⊤`. -/
noncomputable def mulEquivProdOfNormal {A B : _root_.Subgroup G} [hA : A.Normal] [hB : B.Normal]
    (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = ⊤) : G ≃* A × B := by
  have hcomm : ∀ (a : A) (b : B), (a : G) * (b : G) = (b : G) * (a : G) := fun a b ↦ by
    have hmem : ⁅(a : G), (b : G)⁆ ∈ A ⊓ B := by
      refine ⟨?_, ?_⟩
      · have heq : ⁅(a : G), (b : G)⁆ = (a : G) * ((b : G) * (a : G)⁻¹ * (b : G)⁻¹) := by
          rw [commutatorElement_def]; group
        exact heq ▸ A.mul_mem a.2 (hA.conj_mem _ (A.inv_mem a.2) b)
      · have heq : ⁅(a : G), (b : G)⁆ = ((a : G) * (b : G) * (a : G)⁻¹) * (b : G)⁻¹ := by
          rw [commutatorElement_def]
        exact heq ▸ B.mul_mem (hB.conj_mem _ b.2 a) (B.inv_mem b.2)
    rw [hinf, _root_.Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hmem
    exact hmem.eq
  let φ : A × B →* G :=
    { toFun := fun p ↦ (p.1 : G) * (p.2 : G)
      map_one' := by simp
      map_mul' := fun p q ↦ by
        change ((p.1 : G) * (q.1 : G)) * ((p.2 : G) * (q.2 : G)) =
          ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G))
        rw [mul_assoc, ← mul_assoc (q.1 : G), hcomm q.1 p.2, mul_assoc (p.2 : G), ← mul_assoc] }
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro ⟨a, b⟩ hker
    rw [MonoidHom.mem_ker] at hker
    change (a : G) * (b : G) = 1 at hker
    have hab : (a : G) = (b : G)⁻¹ := eq_inv_of_mul_eq_one_left hker
    have ha_mem : (a : G) ∈ A ⊓ B := ⟨a.2, hab ▸ B.inv_mem b.2⟩
    rw [hinf, _root_.Subgroup.mem_bot] at ha_mem
    have hb_mem : (b : G) = 1 := by simpa [ha_mem] using hker
    rw [_root_.Subgroup.mem_bot]
    exact Prod.ext (Subtype.ext ha_mem) (Subtype.ext hb_mem)
  have hsurj : Function.Surjective φ := fun g ↦ by
    have hg : g ∈ ((A ⊔ B : _root_.Subgroup G) : Set G) := hsup ▸ _root_.Subgroup.mem_top g
    rw [_root_.Subgroup.mul_normal A B] at hg
    rcases Set.mem_mul.mp hg with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact (MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- Applying `(mulEquivProdOfNormal hinf hsup).symm` to `(a, b)` gives `(a : G) * (b : G)`. -/
@[simp]
theorem mulEquivProdOfNormal_symm_apply {A B : _root_.Subgroup G} [A.Normal] [B.Normal]
    (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = ⊤) (a : A) (b : B) :
    (mulEquivProdOfNormal hinf hsup).symm (a, b) = (a : G) * (b : G) := by
  dsimp only [mulEquivProdOfNormal]
  rw [MulEquiv.symm_symm]
  rfl

/-- Applying `mulEquivProdOfNormal hinf hsup` decomposes `g` as `(g₁, g₂)` with `g₁ * g₂ = g`. -/
@[simp]
theorem mulEquivProdOfNormal_apply {A B : _root_.Subgroup G} [A.Normal] [B.Normal]
    (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = ⊤) (g : G) :
    ((mulEquivProdOfNormal hinf hsup g).1 : G) *
      ((mulEquivProdOfNormal hinf hsup g).2 : G) = g := by
  have h := mulEquivProdOfNormal_symm_apply hinf hsup
    (mulEquivProdOfNormal hinf hsup g).1 (mulEquivProdOfNormal hinf hsup g).2
  simpa using h.symm

/-- A subgroup `H` of a group `G` which is not normal in `G` and whose every proper subgroup is
normal in `G` is cyclic. -/
theorem isCyclic_of_forall_lt_normal {H : _root_.Subgroup G}
    (hH_not_norm : ¬ H.Normal) (hlt : ∀ K : _root_.Subgroup G, K < H → K.Normal) : IsCyclic H := by
  by_contra hnc
  apply hH_not_norm
  have hsup : ⨆ x : H, _root_.Subgroup.zpowers (x : G) = H := by
    refine le_antisymm (iSup_le fun x ↦ _root_.Subgroup.zpowers_le.mpr x.2) ?_
    intro x hx
    exact le_iSup (fun y : H ↦ _root_.Subgroup.zpowers (y : G)) ⟨x, hx⟩
      (_root_.Subgroup.mem_zpowers x)
  rw [← hsup]
  have hnorm : ∀ x : H, (_root_.Subgroup.zpowers (x : G)).Normal := fun x ↦ by
    refine hlt _ (lt_of_le_of_ne (_root_.Subgroup.zpowers_le.mpr x.2) fun heq ↦ hnc ?_)
    refine ⟨⟨x, fun y ↦ ?_⟩⟩
    have hy : (y : G) ∈ _root_.Subgroup.zpowers (x : G) := by rw [heq]; exact y.2
    obtain ⟨k, hk⟩ := _root_.Subgroup.mem_zpowers_iff.mp hy
    exact ⟨k, Subtype.ext hk⟩
  exact _root_.Subgroup.iSup_normal (fun x : H ↦ _root_.Subgroup.zpowers (x : G))

/-- In a finite group `G`, if a `p`-group `P` is cyclic of order `p ^ n` (`n ≥ 1`), then it has a
unique subgroup `P₀` of index `p` (generated by `b ^ p` for a generator `b` of `P`), and every
proper subgroup of `P` is contained in `P₀`. -/
theorem exists_unique_maximal_of_isCyclic_prime_pow [Finite G] {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) {P : _root_.Subgroup G} (hP_cyc : IsCyclic P) (hP_card : Nat.card P = p ^ n) :
    ∃ (b : G) (P₀ : _root_.Subgroup G), b ∈ P ∧ orderOf b = p ^ n ∧
      P = _root_.Subgroup.zpowers b ∧ P₀ = _root_.Subgroup.zpowers (b ^ p) ∧
      P₀ < P ∧ Nat.card P₀ = p ^ (n - 1) ∧ ∀ K : _root_.Subgroup G, K < P → K ≤ P₀ := by
  obtain ⟨b_sub, hb_ord_sub⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
  let b : G := b_sub
  have hb_mem : b ∈ P := b_sub.2
  have hb_ord : orderOf b = p ^ n := by rw [_root_.Subgroup.orderOf_coe, hb_ord_sub, hP_card]
  have hP_eq : P = _root_.Subgroup.zpowers b :=
    (_root_.Subgroup.eq_of_le_of_card_ge (_root_.Subgroup.zpowers_le.mpr hb_mem)
      (by rw [Nat.card_zpowers, hb_ord, hP_card])).symm
  let P₀ : _root_.Subgroup G := _root_.Subgroup.zpowers (b ^ p)
  have hP₀_le : P₀ ≤ P := _root_.Subgroup.zpowers_le.mpr (pow_mem hb_mem p)
  have hP₀_card : Nat.card P₀ = p ^ (n - 1) := by
    rw [Nat.card_zpowers, orderOf_pow' b hp.ne_zero, hb_ord,
      Nat.gcd_eq_right (dvd_pow_self p (by omega))]
    calc p ^ n / p = p ^ (n - 1 + 1) / p := by congr 2; omega
      _ = (p ^ (n - 1) * p) / p := by rw [pow_succ]
      _ = p ^ (n - 1) := Nat.mul_div_cancel _ hp.pos
  have hP₀_lt : P₀ < P := lt_of_le_of_ne hP₀_le fun heq ↦ by
    have h1 : Nat.card P₀ = Nat.card P := by rw [heq]
    rw [hP₀_card, hP_card] at h1
    have h2 := Nat.pow_right_injective hp.two_le h1
    omega
  refine ⟨b, P₀, hb_mem, hb_ord, hP_eq, rfl, hP₀_lt, hP₀_card, fun K hK_lt ↦ ?_⟩
  have hK_dvd : Nat.card K ∣ p ^ n := hP_card ▸ _root_.Subgroup.card_dvd_of_le hK_lt.le
  obtain ⟨m, hm_le, hKm⟩ := (Nat.dvd_prime_pow hp).mp hK_dvd
  have hm_lt : m < n := by
    rcases eq_or_lt_of_le hm_le with rfl | hlt
    · exact absurd (_root_.Subgroup.eq_of_le_of_card_ge hK_lt.le (by rw [hKm, hP_card])) hK_lt.ne
    · exact hlt
  intro k hk
  obtain ⟨z, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp (hP_eq ▸ hK_lt.le hk)
  have hkz : (b ^ z) ^ (p ^ m) = 1 := by
    have h1 : (⟨b ^ z, hk⟩ : K) ^ Nat.card K = 1 := by
      obtain ⟨c, hc⟩ := orderOf_dvd_natCard (⟨b ^ z, hk⟩ : K)
      rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [hKm] at h1
    exact congrArg Subtype.val h1
  rw [← zpow_natCast, ← zpow_mul] at hkz
  have hdvd : (p ^ n : ℤ) ∣ z * (p ^ m : ℤ) := by
    simpa [hb_ord] using orderOf_dvd_iff_zpow_eq_one.mpr hkz
  have hpn_split : (p ^ n : ℤ) = (p ^ (n - m) : ℤ) * (p ^ m : ℤ) := by
    rw [← pow_add]; congr 1; omega
  have h1 : (p ^ (n - m) : ℤ) ∣ z := by
    have hpos : (0 : ℤ) < (p ^ m : ℤ) := Int.natCast_pos.mpr (pow_pos hp.pos m)
    exact (mul_dvd_mul_iff_right hpos.ne').mp (hpn_split ▸ hdvd)
  have hp_dvd : (p : ℤ) ∣ z := dvd_trans (dvd_pow_self (p : ℤ) (by omega)) h1
  obtain ⟨t, rfl⟩ := hp_dvd
  rw [_root_.Subgroup.mem_zpowers_iff]
  exact ⟨t, by rw [← zpow_natCast, ← zpow_mul]⟩

end Subgroup

namespace Sylow

variable {G : Type*} [Group G]

/-- For a finite group `G` and a prime `p` such that every Sylow `s`-subgroup for `s ≠ p` is
normal in `G`, the join `M` of all such Sylow subgroups is a normal Hall `p'`-subgroup satisfying
`M ⊓ P = ⊥`, `M ⊔ P = ⊤`, and `Nat.card G = Nat.card M * Nat.card P` for any Sylow `p`-subgroup
`P`. -/
theorem exists_normal_hall_complement [Finite G] {p : ℕ} [Fact p.Prime] (P : _root_.Sylow p G)
    (hsylow_norm : ∀ (s : ℕ) [Fact s.Prime] (R : _root_.Sylow s G), s ≠ p →
      (R : _root_.Subgroup G).Normal) :
    ∃ M : _root_.Subgroup G, M.Normal ∧ Nat.Coprime (Nat.card M) p ∧
      M ⊓ (P : _root_.Subgroup G) = ⊥ ∧ M ⊔ (P : _root_.Subgroup G) = ⊤ ∧
      Nat.card G = Nat.card M * Nat.card (P : _root_.Subgroup G) ∧
      ∀ (s : ℕ) [Fact s.Prime] (R : _root_.Sylow s G), s ≠ p → (R : _root_.Subgroup G) ≤ M := by
  classical
  have hp : p.Prime := Fact.out
  let _ := Fintype.ofFinite G
  let S : Finset (_root_.Subgroup G) :=
    ((Nat.card G).primeFactors.filter (· ≠ p)).biUnion fun s ↦
      if hs : s.Prime then
        have : Fact s.Prime := ⟨hs⟩
        Finset.univ.image fun R : _root_.Sylow s G ↦ (R : _root_.Subgroup G)
      else ∅
  have hS_prop : ∀ N ∈ S, N.Normal ∧ Nat.Coprime (Nat.card N) p := by
    intro N hN
    simp only [S, Finset.mem_biUnion, Finset.mem_filter] at hN
    rcases hN with ⟨s, ⟨hs_pf, hsp_ne⟩, hN'⟩
    have hsp : s.Prime := Nat.prime_of_mem_primeFactors hs_pf
    have : Fact s.Prime := ⟨hsp⟩
    simp only [hsp, ↓reduceDIte] at hN'
    rcases Finset.mem_image.mp hN' with ⟨R, _, rfl⟩
    refine ⟨hsylow_norm s R hsp_ne, ?_⟩
    obtain ⟨k, hk⟩ := R.isPGroup.exists_card_eq
    rw [hk]
    exact (hsp.coprime_iff_not_dvd.mpr fun h ↦
      hsp_ne ((Nat.prime_dvd_prime_iff_eq hsp hp).mp h)).pow_left k
  let M : _root_.Subgroup G := ⨆ N ∈ S, N
  have hcop_join : ∀ T : Finset (_root_.Subgroup G),
      (∀ N ∈ T, N.Normal ∧ Nat.Coprime (Nat.card N) p) →
        (⨆ N ∈ T, N).Normal ∧ Nat.Coprime (Nat.card (⨆ N ∈ T, N : _root_.Subgroup G)) p := by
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
      refine ⟨_root_.Subgroup.sup_normal A _, ?_⟩
      have hdvd : Nat.card (A ⊔ ⨆ N ∈ U, N : _root_.Subgroup G) ∣
          Nat.card A * Nat.card (⨆ N ∈ U, N : _root_.Subgroup G) :=
        ⟨Nat.card (A ⊓ ⨆ N ∈ U, N : _root_.Subgroup G),
          (_root_.Group.card_sup_mul_card_inf_of_normal A (⨆ N ∈ U, N)).symm⟩
      exact (hA.2.mul_left hU.2).coprime_dvd_left hdvd
  have hM_norm : M.Normal := (hcop_join S hS_prop).1
  have hM_cop : Nat.Coprime (Nat.card M) p := (hcop_join S hS_prop).2
  have hP_card : Nat.card (P : _root_.Subgroup G) = p ^ (Nat.card G).factorization p :=
    P.card_eq_multiplicity
  have hM_inf_P : M ⊓ (P : _root_.Subgroup G) = ⊥ :=
    (_root_.Subgroup.eq_bot_iff_card _).mpr <|
      Nat.eq_one_of_dvd_coprimes (hM_cop.pow_right _)
        (_root_.Subgroup.card_dvd_of_le inf_le_left)
        (hP_card ▸ _root_.Subgroup.card_dvd_of_le inf_le_right)
  have hMP_card : Nat.card (M ⊔ (P : _root_.Subgroup G) : _root_.Subgroup G) =
      Nat.card M * Nat.card (P : _root_.Subgroup G) := by
    have h1 := _root_.Group.card_sup_mul_card_inf_of_normal M (P : _root_.Subgroup G)
    rwa [hM_inf_P, _root_.Subgroup.card_bot, mul_one] at h1
  have hR_le_M :
      ∀ (s : ℕ) [Fact s.Prime] (R : _root_.Sylow s G), s ≠ p → (R : _root_.Subgroup G) ≤ M := by
    intro s hs R hsp_ne
    by_cases hs_pf : s ∈ (Nat.card G).primeFactors
    · have hR_mem : (R : _root_.Subgroup G) ∈ S := by
        simp only [S, Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨s, ⟨hs_pf, hsp_ne⟩, ?_⟩
        simp only [hs.out, ↓reduceDIte]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ R)
      exact le_biSup (fun N : _root_.Subgroup G ↦ N) hR_mem
    · have h0 : (Nat.card G).factorization s = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      have hR_bot : (R : _root_.Subgroup G) = ⊥ :=
        (_root_.Subgroup.eq_bot_iff_card _).mpr (by rw [R.card_eq_multiplicity, h0, pow_zero])
      rw [hR_bot]; exact bot_le
  have hMP_top : M ⊔ (P : _root_.Subgroup G) = ⊤ := by
    refine _root_.Subgroup.eq_top_of_card_eq _
      (Nat.dvd_antisymm (_root_.Subgroup.card_subgroup_dvd_card _) ?_)
    rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
    intro s
    by_cases hs_pf : s ∈ (Nat.card G).primeFactors
    · have hsp : s.Prime := Nat.prime_of_mem_primeFactors hs_pf
      have : Fact s.Prime := ⟨hsp⟩
      by_cases hsp_eq : s = p
      · subst hsp_eq
        have hdvd : Nat.card (P : _root_.Subgroup G) ∣
            Nat.card (M ⊔ (P : _root_.Subgroup G) : _root_.Subgroup G) :=
          _root_.Subgroup.card_dvd_of_le le_sup_right
        rw [P.card_eq_multiplicity] at hdvd
        exact (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
      · obtain R : _root_.Sylow s G := Classical.arbitrary ..
        have hdvd : Nat.card (R : _root_.Subgroup G) ∣
            Nat.card (M ⊔ (P : _root_.Subgroup G) : _root_.Subgroup G) :=
          _root_.Subgroup.card_dvd_of_le ((hR_le_M s R hsp_eq).trans le_sup_left)
        rw [R.card_eq_multiplicity] at hdvd
        exact (hsp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
    · have h0 : (Nat.card G).factorization s = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [h0]; exact Nat.zero_le _
  have hG_card : Nat.card G = Nat.card M * Nat.card (P : _root_.Subgroup G) := by
    rw [← _root_.Subgroup.card_top, ← hMP_top, hMP_card]
  exact ⟨M, hM_norm, hM_cop, hM_inf_P, hMP_top, hG_card, hR_le_M⟩

/-- Frattini argument for a normal subgroup `A ⊔ Q ⊴ G` where `A` is a `p`-group and `Q` is a
Sylow `q`-subgroup (`q ≠ p`): `A ⊔ N_G(Q) = ⊤`. -/
private lemma frat_sup_normalizer_eq_top [Finite G] {p q a : ℕ} [Fact q.Prime]
    (hp : p.Prime) (hqp : q ≠ p) {A : _root_.Subgroup G} (Q : _root_.Sylow q G)
    (hA_card : Nat.card A = p ^ a)
    (hAQ_card : Nat.card (A ⊔ (Q : _root_.Subgroup G) : _root_.Subgroup G) =
      Nat.card A * Nat.card (Q : _root_.Subgroup G))
    (hAQ_norm : (A ⊔ (Q : _root_.Subgroup G)).Normal) :
    A ⊔ _root_.Subgroup.normalizer (Q : _root_.Subgroup G) = ⊤ := by
  have hq : q.Prime := Fact.out
  rw [eq_top_iff]
  intro g _
  have hQ_sub : (Q : _root_.Subgroup G) ≤ A ⊔ (Q : _root_.Subgroup G) := le_sup_right
  have hgQ_sub : (ConjAct.toConjAct g • (Q : _root_.Subgroup G)) ≤ A ⊔ (Q : _root_.Subgroup G) := by
    intro x hx
    rw [_root_.Group.mem_toConjAct_smul_iff] at hx
    have h1 : g⁻¹ * x * g ∈ A ⊔ (Q : _root_.Subgroup G) := hQ_sub hx
    simpa [mul_assoc] using hAQ_norm.conj_mem _ h1 g
  have hfact_q : (Nat.card (A ⊔ (Q : _root_.Subgroup G) : _root_.Subgroup G)).factorization q =
      (Nat.card G).factorization q := by
    rw [hAQ_card, hA_card, Q.card_eq_multiplicity,
      Nat.factorization_mul (pow_pos hp.pos _).ne' (pow_pos hq.pos _).ne',
      Finsupp.add_apply, Nat.Prime.factorization_pow hp,
      Finsupp.single_eq_of_ne hqp, Nat.Prime.factorization_pow hq,
      Finsupp.single_eq_same, zero_add]
  let Q₁ : _root_.Sylow q (A ⊔ (Q : _root_.Subgroup G) : _root_.Subgroup G) :=
    _root_.Sylow.ofCard ((Q : _root_.Subgroup G).subgroupOf _) (by
      rw [Nat.card_congr (_root_.Subgroup.subgroupOfEquivOfLe hQ_sub).toEquiv, hfact_q,
        Q.card_eq_multiplicity])
  let Q₂ : _root_.Sylow q (A ⊔ (Q : _root_.Subgroup G) : _root_.Subgroup G) :=
    _root_.Sylow.ofCard ((ConjAct.toConjAct g • (Q : _root_.Subgroup G)).subgroupOf _) (by
      rw [Nat.card_congr (_root_.Subgroup.subgroupOfEquivOfLe hgQ_sub).toEquiv,
        _root_.Group.natCard_eq_of_mem_orbit
          (MulAction.mem_orbit (Q : _root_.Subgroup G) (ConjAct.toConjAct g)),
        hfact_q, Q.card_eq_multiplicity])
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq (A ⊔ (Q : _root_.Subgroup G) : _root_.Subgroup G) Q₁ Q₂
  have hk_eq : ConjAct.toConjAct (k : G) • (Q : _root_.Subgroup G) =
      ConjAct.toConjAct g • (Q : _root_.Subgroup G) := by
    ext x
    have hmem : ∀ y : G, y ∈ ConjAct.toConjAct (k : G) • (Q : _root_.Subgroup G) ↔
        ∃ h : (A ⊔ (Q : _root_.Subgroup G) : _root_.Subgroup G),
          h ∈ k • Q₁ ∧ (h : G) = y := fun y ↦ by
      constructor
      · intro hy
        rw [_root_.Group.mem_toConjAct_smul_iff] at hy
        have hy_AQ : y ∈ A ⊔ (Q : _root_.Subgroup G) := by
          have h1 : (k : G)⁻¹ * y * (k : G) ∈ A ⊔ (Q : _root_.Subgroup G) := hQ_sub hy
          simpa [mul_assoc] using (A ⊔ (Q : _root_.Subgroup G)).mul_mem
            ((A ⊔ (Q : _root_.Subgroup G)).mul_mem k.2 h1) (inv_mem k.2)
        refine ⟨⟨y, hy_AQ⟩, ?_, rfl⟩
        refine ⟨⟨(k : G)⁻¹ * y * (k : G), hQ_sub hy⟩, hy, ?_⟩
        apply Subtype.ext
        change (k : G) * ((k : G)⁻¹ * y * (k : G)) * (k : G)⁻¹ = y
        group
      · rintro ⟨h, ⟨y', hy', rfl⟩, rfl⟩
        rw [_root_.Group.mem_toConjAct_smul_iff]
        have hy'Q : (y' : G) ∈ (Q : _root_.Subgroup G) := hy'
        change (k : G)⁻¹ * ((k : G) * (y' : G) * (k : G)⁻¹) * (k : G) ∈ (Q : _root_.Subgroup G)
        simpa [mul_assoc] using hy'Q
    rw [hmem, hk]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact hh
    · intro hx; exact ⟨⟨x, hgQ_sub hx⟩, hx, rfl⟩
  have hkinvg_norm : (k : G)⁻¹ * g ∈ _root_.Subgroup.normalizer (Q : _root_.Subgroup G) := by
    have h1 : ConjAct.toConjAct ((k : G)⁻¹ * g) • (Q : _root_.Subgroup G) =
        (Q : _root_.Subgroup G) := by
      rw [map_mul, mul_smul, ← hk_eq, map_inv, inv_smul_smul]
    rw [_root_.Subgroup.mem_normalizer_iff]
    intro x
    have h2 := SetLike.ext_iff.mp h1 (((k : G)⁻¹ * g) * x * ((k : G)⁻¹ * g)⁻¹)
    rw [_root_.Group.mem_toConjAct_smul_iff] at h2
    simpa [mul_assoc] using h2
  have hk_mem : (k : G) ∈ A ⊔ _root_.Subgroup.normalizer (Q : _root_.Subgroup G) :=
    sup_le le_sup_left (_root_.Subgroup.le_normalizer.trans le_sup_right) k.2
  have hg_eq : g = (k : G) * ((k : G)⁻¹ * g) := by group
  rw [hg_eq]
  exact mul_mem hk_mem (le_sup_right (α := _root_.Subgroup G) hkinvg_norm)

/-- If `P` is a non-normal Sylow `p`-subgroup of a finite group `G` and every non-normal subgroup
of `G` is conjugate to either `P` or a fixed subgroup `K`, then every Sylow `q`-subgroup of `G`
for `q ≠ p` is normal in `G`. -/
theorem normal_of_ne_of_two_nonnormal_orbits [Finite G]
    {p : ℕ} [Fact p.Prime] (P : _root_.Sylow p G) (hP_nn : ¬ (P : _root_.Subgroup G).Normal)
    {K : _root_.Subgroup G}
    (hall : ∀ H : _root_.Subgroup G, ¬ H.Normal →
      H ∈ MulAction.orbit (ConjAct G) (P : _root_.Subgroup G) ∨
      H ∈ MulAction.orbit (ConjAct G) K)
    {q : ℕ} [Fact q.Prime] (Q : _root_.Sylow q G) (hqp : q ≠ p) :
    (Q : _root_.Subgroup G).Normal := by
  by_contra hQ_nn
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hP_pos : 0 < (Nat.card G).factorization p := by
    by_contra h0
    have h0' : (Nat.card G).factorization p = 0 := by omega
    have hbot : (P : _root_.Subgroup G) = ⊥ :=
      (_root_.Subgroup.eq_bot_iff_card _).mpr (by rw [P.card_eq_multiplicity, h0', pow_zero])
    exact hP_nn (hbot ▸ _root_.Subgroup.normal_bot)
  have hQ_pos : 0 < (Nat.card G).factorization q := by
    by_contra h0
    have h0' : (Nat.card G).factorization q = 0 := by omega
    have hbot : (Q : _root_.Subgroup G) = ⊥ :=
      (_root_.Subgroup.eq_bot_iff_card _).mpr (by rw [Q.card_eq_multiplicity, h0', pow_zero])
    exact hQ_nn (hbot ▸ _root_.Subgroup.normal_bot)
  have hQ_not_orbP :
      (Q : _root_.Subgroup G) ∉ MulAction.orbit (ConjAct G) (P : _root_.Subgroup G) := fun h ↦ by
    have hEq := _root_.Group.natCard_eq_of_mem_orbit h
    rw [Q.card_eq_multiplicity, P.card_eq_multiplicity] at hEq
    have hpdvd : p ∣ q ^ (Nat.card G).factorization q := hEq ▸ dvd_pow_self p hP_pos.ne'
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpdvd)).symm
  have hQ_orbK : (Q : _root_.Subgroup G) ∈ MulAction.orbit (ConjAct G) K :=
    (hall Q hQ_nn).resolve_left hQ_not_orbP
  have hall_PQ : ∀ H : _root_.Subgroup G, ¬ H.Normal →
      H ∈ MulAction.orbit (ConjAct G) (P : _root_.Subgroup G) ∨
      H ∈ MulAction.orbit (ConjAct G) (Q : _root_.Subgroup G) := fun H hH ↦ by
    rcases hall H hH with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (MulAction.orbit_eq_iff.mpr hQ_orbK ▸ h2)
  have hcard_or : ∀ H : _root_.Subgroup G, ¬ H.Normal →
      Nat.card H = Nat.card (P : _root_.Subgroup G) ∨
      Nat.card H = Nat.card (Q : _root_.Subgroup G) :=
    fun H hH ↦ (hall_PQ H hH).imp
      _root_.Group.natCard_eq_of_mem_orbit _root_.Group.natCard_eq_of_mem_orbit
  have hnorm_of_card_ne : ∀ H : _root_.Subgroup G,
      Nat.card H ≠ Nat.card (P : _root_.Subgroup G) →
      Nat.card H ≠ Nat.card (Q : _root_.Subgroup G) → H.Normal := fun H _ _ ↦ by
    by_contra hnn
    rcases hcard_or H hnn with heq | heq <;> contradiction
  have hP_lt_norm : ∀ H : _root_.Subgroup G, H < (P : _root_.Subgroup G) → H.Normal := fun H hH ↦ by
    refine hnorm_of_card_ne H (_root_.Group.card_lt_of_lt hH).ne fun hEq ↦ ?_
    have hqdvd1 : q ∣ Nat.card H := by
      rw [hEq, Q.card_eq_multiplicity]; exact dvd_pow_self q hQ_pos.ne'
    have hqdvd : q ∣ p ^ (Nat.card G).factorization p := by
      rw [← P.card_eq_multiplicity]; exact hqdvd1.trans (_root_.Subgroup.card_dvd_of_le hH.le)
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd))
  have hQ_lt_norm : ∀ H : _root_.Subgroup G, H < (Q : _root_.Subgroup G) → H.Normal := fun H hH ↦ by
    refine hnorm_of_card_ne H (fun hEq ↦ ?_) (_root_.Group.card_lt_of_lt hH).ne
    have hpdvd1 : p ∣ Nat.card H := by
      rw [hEq, P.card_eq_multiplicity]; exact dvd_pow_self p hP_pos.ne'
    have hpdvd : p ∣ q ^ (Nat.card G).factorization q := by
      rw [← Q.card_eq_multiplicity]; exact hpdvd1.trans (_root_.Subgroup.card_dvd_of_le hH.le)
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpdvd)).symm
  have hP_cyc : IsCyclic (P : _root_.Subgroup G) :=
    Subgroup.isCyclic_of_forall_lt_normal hP_nn hP_lt_norm
  have hQ_cyc : IsCyclic (Q : _root_.Subgroup G) :=
    Subgroup.isCyclic_of_forall_lt_normal hQ_nn hQ_lt_norm
  have hR_norm : ∀ (r : ℕ) [Fact r.Prime] (R : _root_.Sylow r G), r ≠ p → r ≠ q →
      (R : _root_.Subgroup G).Normal := fun r hr R hrp hrq ↦ by
    refine hnorm_of_card_ne (R : _root_.Subgroup G) (fun hEq ↦ ?_) (fun hEq ↦ ?_)
    · have hpdvd : p ∣ r ^ (Nat.card G).factorization r := by
        rw [← R.card_eq_multiplicity, hEq, P.card_eq_multiplicity]
        exact dvd_pow_self p hP_pos.ne'
      exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr.out).mp (hp.dvd_of_dvd_pow hpdvd)).symm
    · have hqdvd : q ∣ r ^ (Nat.card G).factorization r := by
        rw [← R.card_eq_multiplicity, hEq, Q.card_eq_multiplicity]
        exact dvd_pow_self q hQ_pos.ne'
      exact hrq ((Nat.prime_dvd_prime_iff_eq hq hr.out).mp (hq.dvd_of_dvd_pow hqdvd)).symm
  -- Form the normal Hall `{p, q}'`-subgroup `R` from all Sylow `r`-subgroups (`r ≠ p, q`).
  classical
  let _ := Fintype.ofFinite G
  let S : Finset (_root_.Subgroup G) :=
    ((Nat.card G).primeFactors.filter fun r ↦ r ≠ p ∧ r ≠ q).biUnion fun r ↦
      if hr : r.Prime then
        have : Fact r.Prime := ⟨hr⟩
        Finset.univ.image fun R : _root_.Sylow r G ↦ (R : _root_.Subgroup G)
      else ∅
  have hS_prop : ∀ N ∈ S, N.Normal ∧ Nat.Coprime (Nat.card N) (p * q) := by
    intro N hN
    simp only [S, Finset.mem_biUnion, Finset.mem_filter] at hN
    rcases hN with ⟨r, ⟨hr_pf, hrp, hrq⟩, hN'⟩
    have hrp' : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
    have : Fact r.Prime := ⟨hrp'⟩
    simp only [hrp', ↓reduceDIte] at hN'
    rcases Finset.mem_image.mp hN' with ⟨R, _, rfl⟩
    refine ⟨hR_norm r R hrp hrq, ?_⟩
    obtain ⟨k, hk⟩ := R.isPGroup.exists_card_eq
    rw [hk]
    exact ((hrp'.coprime_iff_not_dvd.mpr fun h ↦
      hrp ((Nat.prime_dvd_prime_iff_eq hrp' hp).mp h)).mul_right
      (hrp'.coprime_iff_not_dvd.mpr fun h ↦
        hrq ((Nat.prime_dvd_prime_iff_eq hrp' hq).mp h))).pow_left k
  let R : _root_.Subgroup G := ⨆ N ∈ S, N
  have hR_join : ∀ T : Finset (_root_.Subgroup G),
      (∀ N ∈ T, N.Normal ∧ Nat.Coprime (Nat.card N) (p * q)) →
        (⨆ N ∈ T, N).Normal ∧ Nat.Coprime (Nat.card (⨆ N ∈ T, N : _root_.Subgroup G)) (p * q) := by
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
      refine ⟨_root_.Subgroup.sup_normal A _, ?_⟩
      have hdvd : Nat.card (A ⊔ ⨆ N ∈ U, N : _root_.Subgroup G) ∣
          Nat.card A * Nat.card (⨆ N ∈ U, N : _root_.Subgroup G) :=
        ⟨Nat.card (A ⊓ ⨆ N ∈ U, N : _root_.Subgroup G),
          (_root_.Group.card_sup_mul_card_inf_of_normal A (⨆ N ∈ U, N)).symm⟩
      exact (hA.2.mul_left hU.2).coprime_dvd_left hdvd
  have hR_normal : R.Normal := (hR_join S hS_prop).1
  have hR_cop_pq : Nat.Coprime (Nat.card R) (p * q) := (hR_join S hS_prop).2
  have hR_cop_p : Nat.Coprime (Nat.card R) p := hR_cop_pq.coprime_dvd_right (dvd_mul_right p q)
  have hR_cop_q : Nat.Coprime (Nat.card R) q := hR_cop_pq.coprime_dvd_right (dvd_mul_left q p)
  have hcopPQ :
      Nat.Coprime (Nat.card (P : _root_.Subgroup G)) (Nat.card (Q : _root_.Subgroup G)) := by
    rw [P.card_eq_multiplicity, Q.card_eq_multiplicity]
    exact ((hp.coprime_iff_not_dvd.mpr fun h ↦
      hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm).pow_left _).pow_right _
  have hG_eq : Nat.card G = Nat.card R * (Nat.card (P : _root_.Subgroup G) *
      Nat.card (Q : _root_.Subgroup G)) := by
    refine Nat.dvd_antisymm ?_ ?_
    · rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne'
        (mul_ne_zero Nat.card_pos.ne' (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'))]
      intro r
      by_cases hr_pf : r ∈ (Nat.card G).primeFactors
      · have hrp' : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
        have : Fact r.Prime := ⟨hrp'⟩
        by_cases hrp : r = p
        · subst hrp
          rw [Nat.factorization_mul Nat.card_pos.ne'
              (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'),
            Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
            Finsupp.add_apply, Finsupp.add_apply, P.card_eq_multiplicity,
            Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
          omega
        · by_cases hrq : r = q
          · subst hrq
            rw [Nat.factorization_mul Nat.card_pos.ne'
                (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'),
              Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
              Finsupp.add_apply, Finsupp.add_apply, Q.card_eq_multiplicity,
              Nat.Prime.factorization_pow hq, Finsupp.single_eq_same]
            omega
          · obtain Rr : _root_.Sylow r G := Classical.arbitrary ..
            have hRr_mem : (Rr : _root_.Subgroup G) ∈ S := by
              simp only [S, Finset.mem_biUnion, Finset.mem_filter]
              refine ⟨r, ⟨hr_pf, hrp, hrq⟩, ?_⟩
              simp only [hrp', ↓reduceDIte]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ Rr)
            have hRr_le : (Rr : _root_.Subgroup G) ≤ R :=
              le_biSup (fun N : _root_.Subgroup G ↦ N) hRr_mem
            have hdvd : r ^ (Nat.card G).factorization r ∣ Nat.card R := by
              rw [← Rr.card_eq_multiplicity]; exact _root_.Subgroup.card_dvd_of_le hRr_le
            have hle := (hrp'.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
            rw [Nat.factorization_mul Nat.card_pos.ne'
                (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'), Finsupp.add_apply]
            omega
      · have h0 : (Nat.card G).factorization r = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [h0]; exact Nat.zero_le _
    · have hcop1 : Nat.Coprime (Nat.card R) (Nat.card (P : _root_.Subgroup G)) :=
        P.card_eq_multiplicity ▸ hR_cop_p.pow_right _
      have hcop2 : Nat.Coprime (Nat.card R) (Nat.card (Q : _root_.Subgroup G)) :=
        Q.card_eq_multiplicity ▸ hR_cop_q.pow_right _
      have hdvd_PQ :
          Nat.card (P : _root_.Subgroup G) * Nat.card (Q : _root_.Subgroup G) ∣ Nat.card G :=
        hcopPQ.mul_dvd_of_dvd_of_dvd (_root_.Subgroup.card_subgroup_dvd_card _)
          (_root_.Subgroup.card_subgroup_dvd_card _)
      exact (hcop1.mul_right hcop2).mul_dvd_of_dvd_of_dvd
        (_root_.Subgroup.card_subgroup_dvd_card R) hdvd_PQ
  have hR_idx : R.index = Nat.card (P : _root_.Subgroup G) * Nat.card (Q : _root_.Subgroup G) := by
    have hmul := R.index_mul_card
    rw [hG_eq, mul_comm] at hmul
    exact Nat.mul_left_cancel Nat.card_pos hmul
  have hR_cop_idx : Nat.Coprime (Nat.card R) R.index := by
    rw [hR_idx, P.card_eq_multiplicity, Q.card_eq_multiplicity]
    exact (hR_cop_p.pow_right _).mul_right (hR_cop_q.pow_right _)
  -- Split on `R = ⊥` vs `R ≠ ⊥`.
  by_cases hR_bot : R = ⊥
  · have hG_card : Nat.card G =
        Nat.card (P : _root_.Subgroup G) * Nat.card (Q : _root_.Subgroup G) := by
      rw [hG_eq, hR_bot, _root_.Subgroup.card_bot, one_mul]
    obtain ⟨_, P₀, _, _, _, _, hP₀_lt, hP₀_card, hP_max⟩ :=
      Subgroup.exists_unique_maximal_of_isCyclic_prime_pow hp hP_pos hP_cyc P.card_eq_multiplicity
    obtain ⟨_, Q₀, _, _, _, _, hQ₀_lt, hQ₀_card, hQ_max⟩ :=
      Subgroup.exists_unique_maximal_of_isCyclic_prime_pow hq hQ_pos hQ_cyc Q.card_eq_multiplicity
    have hP₀_norm : P₀.Normal := hP_lt_norm P₀ hP₀_lt
    have hQ₀_norm : Q₀.Normal := hQ_lt_norm Q₀ hQ₀_lt
    have hPQ_top : (P : _root_.Subgroup G) ⊔ (Q : _root_.Subgroup G) = ⊤ := by
      refine _root_.Subgroup.eq_top_of_card_eq _ ?_
      have hdvd := hcopPQ.mul_dvd_of_dvd_of_dvd (_root_.Subgroup.card_dvd_of_le le_sup_left)
        (_root_.Subgroup.card_dvd_of_le le_sup_right)
      exact Nat.dvd_antisymm (_root_.Subgroup.card_subgroup_dvd_card _) (hG_card ▸ hdvd)
    -- Show `a = 1` via Frattini on `P₀ ⊔ Q`.
    have ha_eq_one : (Nat.card G).factorization p = 1 := by
      by_contra ha_ne
      have ha_ge : 2 ≤ (Nat.card G).factorization p := by omega
      have hP₀_ne_bot : P₀ ≠ ⊥ := (_root_.Subgroup.one_lt_card_iff_ne_bot P₀).mp <| by
        rw [hP₀_card]; exact one_lt_pow₀ hp.one_lt (by omega)
      have hP₀_inf_Q : P₀ ⊓ (Q : _root_.Subgroup G) = ⊥ :=
        (_root_.Subgroup.eq_bot_iff_card _).mpr <| Nat.eq_one_of_dvd_coprimes
          (by
            rw [hP₀_card, Q.card_eq_multiplicity]
            exact ((hp.coprime_iff_not_dvd.mpr fun h ↦
              hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm).pow_left _).pow_right _)
          (_root_.Subgroup.card_dvd_of_le inf_le_left)
          (_root_.Subgroup.card_dvd_of_le inf_le_right)
      have hP₀Q_card : Nat.card (P₀ ⊔ (Q : _root_.Subgroup G) : _root_.Subgroup G) =
          Nat.card P₀ * Nat.card (Q : _root_.Subgroup G) := by
        have h1 := _root_.Group.card_sup_mul_card_inf_of_normal P₀ (Q : _root_.Subgroup G)
        rwa [hP₀_inf_Q, _root_.Subgroup.card_bot, mul_one] at h1
      have hP₀Q_norm : (P₀ ⊔ (Q : _root_.Subgroup G)).Normal := by
        refine hnorm_of_card_ne _ (fun hEq ↦ ?_) (fun hEq ↦ ?_)
        · rw [hP₀Q_card, Q.card_eq_multiplicity, P.card_eq_multiplicity] at hEq
          have hqdvd : q ∣ p ^ (Nat.card G).factorization p :=
            hEq ▸ dvd_mul_of_dvd_right (dvd_pow_self q hQ_pos.ne') _
          exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd))
        · rw [hP₀Q_card] at hEq
          have hP₀_gt : 1 < Nat.card P₀ :=
            (_root_.Subgroup.one_lt_card_iff_ne_bot P₀).mpr hP₀_ne_bot
          have hQ_pos' : 0 < Nat.card (Q : _root_.Subgroup G) := Nat.card_pos
          nlinarith
      have hfrat : P₀ ⊔ _root_.Subgroup.normalizer (Q : _root_.Subgroup G) = ⊤ :=
        frat_sup_normalizer_eq_top hp hqp Q hP₀_card hP₀Q_card hP₀Q_norm
      have hP_le_normQ : (P : _root_.Subgroup G) ≤
          _root_.Subgroup.normalizer (Q : _root_.Subgroup G) := by
        by_contra hnot
        have hinf_lt : (P : _root_.Subgroup G) ⊓
            _root_.Subgroup.normalizer (Q : _root_.Subgroup G) < (P : _root_.Subgroup G) :=
          lt_of_le_of_ne inf_le_left fun heq ↦ hnot (heq ▸ inf_le_right)
        have hinf_le_P₀ := hP_max _ hinf_lt
        have hP_le_P₀ : (P : _root_.Subgroup G) ≤ P₀ := by
          intro x hx
          have hx_top : x ∈ ((_root_.Subgroup.normalizer (Q : _root_.Subgroup G) ⊔ P₀ :
              _root_.Subgroup G) : Set G) := by
            rw [sup_comm, hfrat]; exact _root_.Subgroup.mem_top x
          rw [_root_.Subgroup.mul_normal
            (_root_.Subgroup.normalizer (Q : _root_.Subgroup G)) P₀] at hx_top
          rcases Set.mem_mul.mp hx_top with ⟨n, hn_norm, a, haP₀, rfl⟩
          have hnP : n ∈ (P : _root_.Subgroup G) := by
            have := (P : _root_.Subgroup G).mul_mem hx (inv_mem (hP₀_lt.le haP₀))
            simpa [mul_assoc] using this
          exact P₀.mul_mem (hinf_le_P₀ ⟨hnP, hn_norm⟩) haP₀
        exact hP₀_lt.not_ge hP_le_P₀
      exact hQ_nn <| _root_.Subgroup.normalizer_eq_top_iff.mp <|
        eq_top_iff.mpr (hPQ_top ▸ sup_le hP_le_normQ _root_.Subgroup.le_normalizer)
    -- Show `b = 1` via Frattini on `Q₀ ⊔ P`.
    have hb_eq_one : (Nat.card G).factorization q = 1 := by
      by_contra hb_ne
      have hb_ge : 2 ≤ (Nat.card G).factorization q := by omega
      have hQ₀_ne_bot : Q₀ ≠ ⊥ := (_root_.Subgroup.one_lt_card_iff_ne_bot Q₀).mp <| by
        rw [hQ₀_card]; exact one_lt_pow₀ hq.one_lt (by omega)
      have hQ₀_inf_P : Q₀ ⊓ (P : _root_.Subgroup G) = ⊥ :=
        (_root_.Subgroup.eq_bot_iff_card _).mpr <| Nat.eq_one_of_dvd_coprimes
          (by
            rw [hQ₀_card, P.card_eq_multiplicity]
            exact ((hq.coprime_iff_not_dvd.mpr fun h ↦
              hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)).pow_left _).pow_right _)
          (_root_.Subgroup.card_dvd_of_le inf_le_left)
          (_root_.Subgroup.card_dvd_of_le inf_le_right)
      have hQ₀P_card : Nat.card (Q₀ ⊔ (P : _root_.Subgroup G) : _root_.Subgroup G) =
          Nat.card Q₀ * Nat.card (P : _root_.Subgroup G) := by
        have h1 := _root_.Group.card_sup_mul_card_inf_of_normal Q₀ (P : _root_.Subgroup G)
        rwa [hQ₀_inf_P, _root_.Subgroup.card_bot, mul_one] at h1
      have hQ₀P_norm : (Q₀ ⊔ (P : _root_.Subgroup G)).Normal := by
        refine hnorm_of_card_ne _ (fun hEq ↦ ?_) (fun hEq ↦ ?_)
        · rw [hQ₀P_card] at hEq
          have hQ₀_gt : 1 < Nat.card Q₀ :=
            (_root_.Subgroup.one_lt_card_iff_ne_bot Q₀).mpr hQ₀_ne_bot
          have hP_pos' : 0 < Nat.card (P : _root_.Subgroup G) := Nat.card_pos
          nlinarith
        · rw [hQ₀P_card, P.card_eq_multiplicity, Q.card_eq_multiplicity] at hEq
          have hpdvd : p ∣ q ^ (Nat.card G).factorization q :=
            hEq ▸ dvd_mul_of_dvd_right (dvd_pow_self p hP_pos.ne') _
          exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpdvd)).symm
      have hfrat : Q₀ ⊔ _root_.Subgroup.normalizer (P : _root_.Subgroup G) = ⊤ :=
        frat_sup_normalizer_eq_top hq hqp.symm P hQ₀_card hQ₀P_card hQ₀P_norm
      have hQ_le_normP : (Q : _root_.Subgroup G) ≤
          _root_.Subgroup.normalizer (P : _root_.Subgroup G) := by
        by_contra hnot
        have hinf_lt : (Q : _root_.Subgroup G) ⊓
            _root_.Subgroup.normalizer (P : _root_.Subgroup G) < (Q : _root_.Subgroup G) :=
          lt_of_le_of_ne inf_le_left fun heq ↦ hnot (heq ▸ inf_le_right)
        have hinf_le_Q₀ := hQ_max _ hinf_lt
        have hQ_le_Q₀ : (Q : _root_.Subgroup G) ≤ Q₀ := by
          intro x hx
          have hx_top : x ∈ ((_root_.Subgroup.normalizer (P : _root_.Subgroup G) ⊔ Q₀ :
              _root_.Subgroup G) : Set G) := by
            rw [sup_comm, hfrat]; exact _root_.Subgroup.mem_top x
          rw [_root_.Subgroup.mul_normal
            (_root_.Subgroup.normalizer (P : _root_.Subgroup G)) Q₀] at hx_top
          rcases Set.mem_mul.mp hx_top with ⟨n, hn_norm, a, haQ₀, rfl⟩
          have hnQ : n ∈ (Q : _root_.Subgroup G) := by
            have := (Q : _root_.Subgroup G).mul_mem hx (inv_mem (hQ₀_lt.le haQ₀))
            simpa [mul_assoc] using this
          exact Q₀.mul_mem (hinf_le_Q₀ ⟨hnQ, hn_norm⟩) haQ₀
        exact hQ₀_lt.not_ge hQ_le_Q₀
      exact hP_nn <| _root_.Subgroup.normalizer_eq_top_iff.mp <|
        eq_top_iff.mpr (hPQ_top ▸ sup_le _root_.Subgroup.le_normalizer hQ_le_normP)
    -- Now `|G| = p * q`, so the Sylow subgroup of the larger prime has index `minFac |G|`.
    have hP_card : Nat.card (P : _root_.Subgroup G) = p := by
      rw [P.card_eq_multiplicity, ha_eq_one, pow_one]
    have hQ_card : Nat.card (Q : _root_.Subgroup G) = q := by
      rw [Q.card_eq_multiplicity, hb_eq_one, pow_one]
    rw [hP_card, hQ_card] at hG_card
    have hG_ne_one : Nat.card G ≠ 1 := by
      rw [hG_card]; have := hp.two_le; have := hq.two_le; nlinarith
    rcases lt_or_gt_of_ne hqp with hq_lt_p | hp_lt_q
    · have hmin : (Nat.card G).minFac = q := by
        refine le_antisymm
          (Nat.minFac_le_of_dvd hq.two_le (hG_card ▸ dvd_mul_left q p)) ?_
        have hle := (Nat.le_minFac (m := q) (n := Nat.card G)).mpr fun r hr hdvd ↦ by
          rw [hG_card] at hdvd
          rcases hr.dvd_mul.mp hdvd with h1 | h2
          · exact le_of_lt (((Nat.prime_dvd_prime_iff_eq hr hp).mp h1) ▸ hq_lt_p)
          · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h2).symm
        exact hle.resolve_left hG_ne_one
      have hidxP : (P : _root_.Subgroup G).index = (Nat.card G).minFac := by
        have hmul := (P : _root_.Subgroup G).index_mul_card
        rw [hP_card, hG_card] at hmul
        rw [hmin]
        exact Nat.mul_right_cancel hp.pos (hmul.trans (mul_comm p q))
      exact hP_nn (_root_.Subgroup.normal_of_index_eq_minFac_card hidxP)
    · have hmin : (Nat.card G).minFac = p := by
        refine le_antisymm
          (Nat.minFac_le_of_dvd hp.two_le (hG_card ▸ dvd_mul_right p q)) ?_
        have hle := (Nat.le_minFac (m := p) (n := Nat.card G)).mpr fun r hr hdvd ↦ by
          rw [hG_card] at hdvd
          rcases hr.dvd_mul.mp hdvd with h1 | h2
          · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hr hp).mp h1).symm
          · exact le_of_lt (((Nat.prime_dvd_prime_iff_eq hr hq).mp h2) ▸ hp_lt_q)
        exact hle.resolve_left hG_ne_one
      have hidxQ : (Q : _root_.Subgroup G).index = (Nat.card G).minFac := by
        have hmul := (Q : _root_.Subgroup G).index_mul_card
        rw [hQ_card, hG_card] at hmul
        rw [hmin]
        exact Nat.mul_right_cancel hq.pos hmul
      exact hQ_nn (_root_.Subgroup.normal_of_index_eq_minFac_card hidxQ)
  · -- `R ≠ ⊥`: Schur–Zassenhaus gives a complement `H` of `R` of order `|P| * |Q|`.
    obtain ⟨H, hH_comp⟩ := _root_.Subgroup.exists_right_complement'_of_coprime hR_cop_idx
    have hH_card : Nat.card H = Nat.card (P : _root_.Subgroup G) *
        Nat.card (Q : _root_.Subgroup G) := by
      have h1 : Nat.card H = R.index := hH_comp.symm.index_eq_card.symm
      exact h1.trans hR_idx
    have hH_norm : H.Normal := by
      refine hnorm_of_card_ne H (fun hEq ↦ ?_) (fun hEq ↦ ?_)
      · rw [hH_card] at hEq
        have hQ_gt : 1 < Nat.card (Q : _root_.Subgroup G) := by
          rw [Q.card_eq_multiplicity]; exact one_lt_pow₀ hq.one_lt hQ_pos.ne'
        have hP_pos' : 0 < Nat.card (P : _root_.Subgroup G) := Nat.card_pos
        nlinarith
      · rw [hH_card] at hEq
        have hP_gt : 1 < Nat.card (P : _root_.Subgroup G) := by
          rw [P.card_eq_multiplicity]; exact one_lt_pow₀ hp.one_lt hP_pos.ne'
        have hQ_pos' : 0 < Nat.card (Q : _root_.Subgroup G) := Nat.card_pos
        nlinarith
    have hPR_inf : R ⊓ (P : _root_.Subgroup G) = ⊥ :=
      (_root_.Subgroup.eq_bot_iff_card _).mpr <| Nat.eq_one_of_dvd_coprimes
        (P.card_eq_multiplicity ▸ hR_cop_p.pow_right _)
        (_root_.Subgroup.card_dvd_of_le inf_le_left)
        (_root_.Subgroup.card_dvd_of_le inf_le_right)
    have hPR_card : Nat.card (R ⊔ (P : _root_.Subgroup G) : _root_.Subgroup G) =
        Nat.card R * Nat.card (P : _root_.Subgroup G) := by
      have h1 := _root_.Group.card_sup_mul_card_inf_of_normal R (P : _root_.Subgroup G)
      rwa [hPR_inf, _root_.Subgroup.card_bot, mul_one] at h1
    have hPR_norm : (R ⊔ (P : _root_.Subgroup G)).Normal := by
      refine hnorm_of_card_ne _ (fun hEq ↦ ?_) (fun hEq ↦ ?_)
      · rw [hPR_card] at hEq
        have hR_gt : 1 < Nat.card R := (_root_.Subgroup.one_lt_card_iff_ne_bot R).mpr hR_bot
        have hP_pos' : 0 < Nat.card (P : _root_.Subgroup G) := Nat.card_pos
        nlinarith
      · rw [hPR_card, P.card_eq_multiplicity, Q.card_eq_multiplicity] at hEq
        have hpdvd : p ∣ q ^ (Nat.card G).factorization q :=
          hEq ▸ dvd_mul_of_dvd_right (dvd_pow_self p hP_pos.ne') _
        exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpdvd)).symm
    have hH_fact_p : (Nat.card H).factorization p = (Nat.card G).factorization p := by
      rw [hH_card, P.card_eq_multiplicity, Q.card_eq_multiplicity,
        Nat.factorization_mul (pow_pos hp.pos _).ne' (pow_pos hq.pos _).ne', Finsupp.add_apply,
        Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
        Nat.Prime.factorization_pow hq, Finsupp.single_eq_of_ne hqp.symm, add_zero]
    obtain P'_sub : _root_.Sylow p H := Classical.arbitrary ..
    let P' : _root_.Subgroup G := (P'_sub : _root_.Subgroup H).map H.subtype
    have hP'_card : Nat.card P' = Nat.card (P : _root_.Subgroup G) := by
      rw [_root_.Subgroup.card_map_of_injective H.subtype_injective, P'_sub.card_eq_multiplicity,
        hH_fact_p, P.card_eq_multiplicity]
    let P'_syl : _root_.Sylow p G :=
      _root_.Sylow.ofCard P' (by rw [hP'_card, P.card_eq_multiplicity])
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P P'_syl
    have hP'_le_RP : P' ≤ R ⊔ (P : _root_.Subgroup G) := by
      intro x hx
      have hx' : x ∈ (g • P : _root_.Sylow p G) := by rwa [hg]
      rcases hx' with ⟨y, hyP, rfl⟩
      exact hPR_norm.conj_mem y (le_sup_right (α := _root_.Subgroup G) hyP) g
    have hP'_le_H : P' ≤ H := _root_.Subgroup.map_subtype_le _
    have hRP_inf_H : (R ⊔ (P : _root_.Subgroup G)) ⊓ H = P' := by
      refine (_root_.Subgroup.eq_of_le_of_card_ge (le_inf hP'_le_RP hP'_le_H) ?_).symm
      have hR_inf_H : R ⊓ H = ⊥ := eq_bot_iff.mpr hH_comp.disjoint.le_bot
      have hRH_top : H ⊔ R = ⊤ := by rw [sup_comm]; exact hH_comp.sup_eq_top
      have hsup_eq :
          R ⊔ ((R ⊔ (P : _root_.Subgroup G)) ⊓ H) = R ⊔ (P : _root_.Subgroup G) := by
        have h1 := _root_.Subgroup.inf_sup_assoc_of_le (H := H)
          (K := R ⊔ (P : _root_.Subgroup G)) (N := R)
          (_root_.Subgroup.mul_normal H R) le_sup_left
        rw [sup_comm R ((R ⊔ (P : _root_.Subgroup G)) ⊓ H), h1, hRH_top, inf_top_eq]
      have hcard_mul :=
        _root_.Group.card_sup_mul_card_inf_of_normal R ((R ⊔ (P : _root_.Subgroup G)) ⊓ H)
      have hinf_bot : R ⊓ ((R ⊔ (P : _root_.Subgroup G)) ⊓ H) = ⊥ :=
        eq_bot_iff.mpr (by
          calc R ⊓ ((R ⊔ (P : _root_.Subgroup G)) ⊓ H) ≤ R ⊓ H := inf_le_inf_left R inf_le_right
            _ = ⊥ := hR_inf_H)
      rw [hsup_eq, hinf_bot, _root_.Subgroup.card_bot, mul_one, hPR_card] at hcard_mul
      have hEq := Nat.mul_left_cancel Nat.card_pos hcard_mul
      rw [hP'_card, hEq]
    have hP'_norm : P'.Normal := hRP_inf_H ▸ _root_.Subgroup.normal_inf_normal _ _
    apply hP_nn
    have hP_eq_conj : (P : _root_.Subgroup G) = ConjAct.toConjAct g⁻¹ • P' := by
      have h1 : P = g⁻¹ • P'_syl := by rw [← hg, inv_smul_smul]
      ext x
      rw [h1, _root_.Group.mem_toConjAct_smul_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : y ∈ P' := hy
        change (g⁻¹)⁻¹ * (g⁻¹ * y * (g⁻¹)⁻¹) * g⁻¹ ∈ P'
        simpa [mul_assoc] using hy'
      · intro hx
        have hx' : g * x * g⁻¹ ∈ P' := by simpa [mul_assoc] using hx
        refine ⟨g * x * g⁻¹, hx', ?_⟩
        change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x
        group
    rw [hP_eq_conj]
    refine ⟨fun x hx a ↦ ?_⟩
    rw [_root_.Group.mem_toConjAct_smul_iff] at hx ⊢
    have h1 := hP'_norm.conj_mem _ hx (g * a * g⁻¹)
    simpa [mul_assoc] using h1

end Sylow

end PaperLib
