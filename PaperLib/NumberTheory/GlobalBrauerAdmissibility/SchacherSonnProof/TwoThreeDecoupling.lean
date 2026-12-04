module

public import PaperLib.GroupTheory.Finite.Fitting
public import PaperLib.GroupTheory.SemidirectProduct.LeviDecomposition
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CoprimeActions
public import Mathlib.GroupTheory.Frattini

import PaperLib.GroupTheory.Finite.Gaschutz.InvariantComplement
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.OddMetacyclicAction
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Decoupling the Normal $2$-Core Complement in Solvable Sylow-Metacyclic $\{2, 3\}$-Groups

This module develops the group-theoretic decoupling machinery needed for the structural
classification of finite solvable Sylow-metacyclic $\{2, 3\}$-groups in J. Sonn's rational
admissibility theorem (*$\mathbb{Q}$-admissibility of solvable groups*, Journal of Algebra
**84** (1983), 411–419).

Given a finite solvable Sylow-metacyclic $\{2, 3\}$-group $G$ with $N_3 = O_3(G)$ and
$3 \mid |G / N_3|$, the main theorem `normal_twoCore_preimage_complement` constructs a normal
$2$-subgroup $M_2 \trianglelefteq G$ that is disjoint from $N_3$, maps onto $O_2(G / N_3)$,
and centralizes $N_3$. The proof analyzes the conjugation action on $N_3 / \Phi(N_3)$ via
$\mathrm{SL}_2(\mathbb{Z}/3\mathbb{Z})$ and excludes an involution inverting a rank-$2$
normal $3$-core when $3 \mid |G / N_3|$.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.isPGroup_of_prime_dvd_eq`
- `TauCeti.Algebra.SchacherSonnProof.two_three_of_quotient`
- `TauCeti.Algebra.SchacherSonnProof.two_three_of_subgroup`
- `TauCeti.Algebra.SchacherSonnProof.semidirectEquivOfNormalComplement`
- `TauCeti.Algebra.SchacherSonnProof.semidirectCongr`
- `TauCeti.Algebra.SchacherSonnProof.pCore_quotient_pCore_eq_bot`
- `TauCeti.Algebra.SchacherSonnProof.fittingSubgroup_eq_pCore_two_of_pCore_three_eq_bot`
- `TauCeti.Algebra.SchacherSonnProof.centralizer_pCore_two_le_of_pCore_three_eq_bot`
- `TauCeti.Algebra.SchacherSonnProof.frattini_quaternionGroup_two`
- `TauCeti.Algebra.SchacherSonnProof.natCard_mulAut_quaternionGroup_two_dvd`
- `TauCeti.Algebra.SchacherSonnProof.rank_two_of_zmod_sq_or_quaternion`
- `TauCeti.Algebra.SchacherSonnProof.normal_twoCore_preimage_complement`
-/

public section

open scoped commutatorElement Pointwise

namespace TauCeti.Algebra.SchacherSonnProof

/-! ### 1. Semidirect splitting, prime-divisor helpers, and Fitting self-centralizer -/

/-- A finite group whose prime order divisors all equal a prime `p` is a `p`-group. -/
theorem isPGroup_of_prime_dvd_eq {H : Type*} [Group H] [Finite H] {p : ℕ} (hp : p.Prime)
    (hdvd : ∀ q : ℕ, q.Prime → q ∣ Nat.card H → q = p) : IsPGroup p H := by
  have _ : Fact p.Prime := ⟨hp⟩
  refine IsPGroup.iff_card.mpr ?_
  have hcard_pos : 0 < Nat.card H := Nat.card_pos
  have hfac := Nat.prod_primeFactorsList hcard_pos.ne'
  have hall : ∀ q ∈ (Nat.card H).primeFactorsList, q = p := fun q hq ↦
    hdvd q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)
  refine ⟨(Nat.card H).primeFactorsList.length, ?_⟩
  rw [← List.prod_replicate, ← List.eq_replicate_iff.mpr ⟨rfl, hall⟩, hfac]

/-- Quotients of finite `{2, 3}`-groups are `{2, 3}`-groups. -/
theorem two_three_of_quotient {G : Type*} [Group G]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3)
    (N : Subgroup G) :
    ∀ p : ℕ, p.Prime → p ∣ Nat.card (G ⧸ N) → p = 2 ∨ p = 3 := by
  intro p hp hpQ
  refine h23 p hp (hpQ.trans ?_)
  rw [← N.card_mul_index, Subgroup.index_eq_card]
  exact dvd_mul_left _ _

/-- Subgroups of finite `{2, 3}`-groups are `{2, 3}`-groups. -/
theorem two_three_of_subgroup {G : Type*} [Group G]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3)
    (H : Subgroup G) :
    ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3 :=
  fun p hp hpH ↦ h23 p hp (hpH.trans H.card_subgroup_dvd_card)

/-- A normal subgroup `N ◸ G` with a right complement `K` splits `G` as `N ⋊ K`. -/
noncomputable def semidirectEquivOfNormalComplement {G : Type*} [Group G]
    {N K : Subgroup G} [hN : N.Normal] (hNK : N.IsComplement' K) :
    G ≃* N ⋊[(leviDecomposition_iff_normal_and_isComplement'.mpr ⟨hN, hNK.symm⟩).conjAutHom] K :=
  (leviDecomposition_iff_normal_and_isComplement'.mpr ⟨hN, hNK.symm⟩).semidirectProductMulEquiv.symm

/-- Transport a semidirect product along isomorphisms of both factors. -/
noncomputable def semidirectCongr {N₁ N₂ K₁ K₂ : Type*} [Group N₁] [Group N₂]
    [Group K₁] [Group K₂] {φ : K₁ →* MulAut N₁} (eN : N₁ ≃* N₂) (eK : K₁ ≃* K₂) :
    (N₁ ⋊[φ] K₁) ≃*
      (N₂ ⋊[((MulAut.congr eN).toMonoidHom.comp φ).comp eK.symm.toMonoidHom] K₂) :=
  SemidirectProduct.congr eN eK fun _ ↦ by ext; simp [MulAut.congr_apply]

/-- Quotienting a finite group by its `p`-core yields a group with trivial `p`-core. -/
theorem pCore_quotient_pCore_eq_bot {G : Type*} [Group G] (p : ℕ) :
    Subgroup.pCore p (G ⧸ Subgroup.pCore p G) = ⊥ := by
  let N := Subgroup.pCore p G
  let M := Subgroup.pCore p (G ⧸ N)
  let K := M.comap (QuotientGroup.mk' N)
  have hK_norm : K.Normal := inferInstance
  have hN_p : IsPGroup p N := Subgroup.isPGroup_pCore p G
  have hM_p : IsPGroup p M := Subgroup.isPGroup_pCore p (G ⧸ N)
  let πK : K →* M := ((QuotientGroup.mk' N).comp K.subtype).codRestrict M fun x ↦ x.2
  have hker : πK.ker = N.subgroupOf K := by
    ext x
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, πK, Subtype.ext_iff, Subgroup.coe_one]
    exact QuotientGroup.eq_one_iff x.1
  have hK_p : IsPGroup p K := by
    intro x
    obtain ⟨a, ha⟩ := hM_p (πK x)
    have hmem : x ^ (p ^ a) ∈ πK.ker := by rw [MonoidHom.mem_ker, map_pow, ha]
    rw [hker, Subgroup.mem_subgroupOf] at hmem
    obtain ⟨b, hb⟩ := hN_p ⟨(x ^ (p ^ a)).1, hmem⟩
    refine ⟨a + b, Subtype.ext ?_⟩
    have hb' : ((x.1 : G) ^ (p ^ a)) ^ (p ^ b) = 1 := congrArg Subtype.val hb
    simpa [pow_add, pow_mul] using hb'
  have hK_le : K ≤ N := Subgroup.le_pCore_iff_of_normal.mpr hK_p
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr (hK_le hq))

/-- In a finite `{2, 3}`-group with `O₃(Q) = ⊥`, the Fitting subgroup equals `O₂(Q)`. -/
theorem fittingSubgroup_eq_pCore_two_of_pCore_three_eq_bot {Q : Type*} [Group Q] [Finite Q]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card Q → p = 2 ∨ p = 3)
    (hO3 : Subgroup.pCore 3 Q = ⊥) :
    Subgroup.fittingSubgroup Q = Subgroup.pCore 2 Q := by
  rw [Subgroup.fittingSubgroup_eq_iSup_pCore]
  apply le_antisymm
  · refine iSup₂_le fun p hp ↦ ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ Nat.card Q := Nat.dvd_of_mem_primeFactors hp
    rcases h23 p hpp hdvd with rfl | rfl
    · exact le_rfl
    · rw [hO3]; exact bot_le
  · by_cases hmem : 2 ∈ (Nat.card Q).primeFactors
    · exact le_iSup₂ (f := fun p _ ↦ Subgroup.pCore p Q) 2 hmem
    · have hndvd : ¬ 2 ∣ Nat.card Q := fun hd ↦
        hmem (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, Nat.card_pos.ne'⟩)
      have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (Subgroup.isPGroup_pCore 2 Q)
      have hm0 : m = 0 := by
        by_contra hm_ne
        exact hndvd ((dvd_pow_self 2 hm_ne).trans
          (hm ▸ (Subgroup.pCore 2 Q).card_subgroup_dvd_card))
      have hbot : Subgroup.pCore 2 Q = ⊥ :=
        Subgroup.eq_bot_of_card_eq _ (by rw [hm, hm0, pow_zero])
      rw [hbot]; exact bot_le

/-- In a finite solvable `{2, 3}`-group with `O₃(Q) = ⊥`, `C_Q(O₂(Q)) ≤ O₂(Q)`. -/
theorem centralizer_pCore_two_le_of_pCore_three_eq_bot {Q : Type*} [Group Q] [Finite Q]
    [Group.IsSolvable Q]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card Q → p = 2 ∨ p = 3)
    (hO3 : Subgroup.pCore 3 Q = ⊥) :
    Subgroup.centralizer (Subgroup.pCore 2 Q : Set Q) ≤ Subgroup.pCore 2 Q := by
  have hF := fittingSubgroup_eq_pCore_two_of_pCore_three_eq_bot h23 hO3
  simpa only [hF] using Subgroup.centralizer_fittingSubgroup_le_of_isSolvable (G := Q)

/-! ### 2. Automorphisms of `Q₈`, `SL(2, ZMod 3)`, and decoupling of `M₂` from `N₃` -/

/-- The Frattini subgroup of `Q₈` is its order-`2` center `⟨a 2⟩`. -/
theorem frattini_quaternionGroup_two :
    frattini (QuaternionGroup 2) = Subgroup.zpowers (QuaternionGroup.a 2) := by
  have hP : IsPGroup 2 (QuaternionGroup 2) :=
    IsPGroup.of_card (n := 3) (by rw [QuaternionGroup.nat_card]; decide)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply le_antisymm
  · rw [hP.frattini_eq_top_agemo_sup_commutator, sup_le_iff, Subgroup.agemo_le_iff, pow_one,
      QuaternionGroup.commutator_eq_zpowers_a_two]
    refine ⟨fun x _ ↦ ?_, le_rfl⟩
    have hsq : x ^ 2 = 1 ∨ x ^ 2 = QuaternionGroup.a 2 := by
      rcases x with i | i <;> fin_cases i <;> decide
    exact hsq.elim (fun h ↦ h ▸ one_mem _) (fun h ↦ h ▸ Subgroup.mem_zpowers _)
  · exact QuaternionGroup.commutator_eq_zpowers_a_two 2 ▸ hP.commutator_le_frattini

/-- The automorphism group of `Q₈` has order dividing `24`. -/
theorem natCard_mulAut_quaternionGroup_two_dvd :
    Nat.card (MulAut (QuaternionGroup 2)) ∣ 24 := by
  have hP : IsPGroup 2 (QuaternionGroup 2) :=
    IsPGroup.of_card (n := 3) (by rw [QuaternionGroup.nat_card]; decide)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard_frat : Nat.card (frattini (QuaternionGroup 2)) = 2 := by
    rw [frattini_quaternionGroup_two]
    exact (QuaternionGroup.natCard_subgroup_eq_two_iff (by decide : (2 : ℕ) ≠ 0)).mpr rfl
  have hrank : Group.rank (QuaternionGroup 2) = 2 := by
    have hmul := (frattini (QuaternionGroup 2)).card_mul_index
    rw [hcard_frat, hP.index_frattini_eq_pow_rank, QuaternionGroup.nat_card] at hmul
    have hp : 2 ^ Group.rank (QuaternionGroup 2) = 2 ^ 2 := by omega
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hp
  have hdvd := hP.natCard_mulAut_dvd
  rwa [hcard_frat, hrank, Matrix.card_GL_field, show (2 ^ 2 * ∏ i : Fin 2,
      (Fintype.card (ZMod 2) ^ 2 - Fintype.card (ZMod 2) ^ (i : ℕ))) = 24 by decide] at hdvd

/-- Every element of an order-`2` subgroup containing an involution `u` is `1` or `u`. -/
theorem eq_one_or_eq_of_card_two_sq_eq_one {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hcard : Nat.card H = 2) {u : G} (huH : u ∈ H) (hu1 : u ≠ 1) (hu2 : u ^ 2 = 1) :
    ∀ w ∈ H, w = 1 ∨ w = u := fun w hw ↦ by
  have hsub : Subgroup.zpowers u = H := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr huH)
    (by rw [hcard, Nat.card_zpowers, orderOf_eq_prime hu2 hu1])
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hsub ▸ hw)
  have hu2z : u ^ (2 : ℤ) = 1 := mod_cast hu2
  rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · left; rw [← two_mul, zpow_mul, hu2z, one_zpow]
  · right; rw [zpow_add, zpow_mul, zpow_one, hu2z, one_zpow, one_mul]

private lemma closure_commutators_eq_top_of_order_three {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (hPrank : Group.rank P = 2) {α : MulAut P} (hα3 : orderOf α = 3) :
    Subgroup.closure (Set.range fun x : P ↦ x * (α x)⁻¹) = ⊤ := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let β : MulAut (P ⧸ frattini P) := MulAut.mapQuotient (frattini P) α
  have hβ_ne1 : β ≠ 1 := fun h1 ↦ by
    have hα1 := hP.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime
      (MonoidHom.mem_ker.mpr h1) (by rw [hα3]; decide)
    rw [hα1, orderOf_one] at hα3; omega
  have hβ3 : β ^ 3 = 1 := by
    rw [← map_pow (MulAut.mapQuotient (frattini P)) α 3, ← hα3, pow_orderOf_eq_one, map_one]
  let Q := P ⧸ frattini P
  have _ : IsMulCommutative Q := hP.isMulCommutative_quotient_frattini
  have hcardQ : Nat.card Q = 4 := by rw [hP.natCard_quotient_frattini_eq_pow_rank, hPrank]; rfl
  let f : Q →* Q :=
    { toFun := fun q ↦ q * (β q)⁻¹
      map_one' := by simp
      map_mul' := fun q₁ q₂ ↦ by
        rw [map_mul, mul_inv_rev]
        calc q₁ * q₂ * ((β q₂)⁻¹ * (β q₁)⁻¹)
            = q₁ * (q₂ * (β q₂)⁻¹ * (β q₁)⁻¹) := by group
          _ = q₁ * ((β q₁)⁻¹ * (q₂ * (β q₂)⁻¹)) := by rw [mul_comm' (q₂ * (β q₂)⁻¹) (β q₁)⁻¹]
          _ = (q₁ * (β q₁)⁻¹) * (q₂ * (β q₂)⁻¹) := by group }
  have hf_ker : f.ker = ⊥ := by
    by_contra hne
    have hgt : 1 < Nat.card f.ker := f.ker.one_lt_card_iff_ne_bot.mpr hne
    obtain ⟨j, hj2, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show Nat.card f.ker ∣ 2 ^ 2 by
        have hd := f.ker.card_subgroup_dvd_card; rwa [hcardQ] at hd)
    have hj0 : j ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hj; omega
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · have hcard2 : Nat.card f.ker = 2 := hj
      have hinv : ∀ q ∈ f.ker, β q = q := fun q hq ↦
        (eq_of_mul_inv_eq_one (MonoidHom.mem_ker.mp hq)).symm
      obtain ⟨u, hu_ker, hu_ne1⟩ : ∃ u ∈ f.ker, u ≠ 1 := by
        by_contra! hall; exact hne ((Subgroup.eq_bot_iff_forall _).mpr hall)
      have hu2 : u ^ 2 = 1 := hP.quotient_frattini_pow_eq_one u
      obtain ⟨v, hv_nker⟩ : ∃ v : Q, v ∉ f.ker := by
        by_contra! hall
        have htop : f.ker = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
        rw [htop, Subgroup.card_top, hcardQ] at hcard2; omega
      have hker_elem := eq_one_or_eq_of_card_two_sq_eq_one hcard2 hu_ker hu_ne1 hu2
      have hmem : ∀ q : Q, q = 1 ∨ q = u ∨ q = v ∨ q = v * u := fun q ↦ by
        by_cases hq_ker : q ∈ f.ker
        · exact (hker_elem q hq_ker).elim Or.inl (fun h ↦ Or.inr (Or.inl h))
        · have hcard_quot : Nat.card (Q ⧸ f.ker) = 2 := by
            have hm := f.ker.card_mul_index; rw [hcard2, hcardQ, f.ker.index_eq_card] at hm; omega
          have hv1 : (v : Q ⧸ f.ker) ≠ 1 := fun h ↦ hv_nker ((QuotientGroup.eq_one_iff v).mp h)
          have hv2 : (v : Q ⧸ f.ker) ^ 2 = 1 := by
            rw [← QuotientGroup.mk_pow, hP.quotient_frattini_pow_eq_one, QuotientGroup.mk_one]
          have h2q := eq_one_or_eq_of_card_two_sq_eq_one (H := ⊤)
            (by rwa [Subgroup.card_top]) (Subgroup.mem_top (v : Q ⧸ f.ker)) hv1 hv2
            (q : Q ⧸ f.ker) (Subgroup.mem_top _)
          have hvq_ker : v⁻¹ * q ∈ f.ker := h2q.elim
            (fun h1 ↦ absurd ((QuotientGroup.eq_one_iff q).mp h1) hq_ker)
            (fun hvq ↦ QuotientGroup.eq.mp hvq.symm)
          exact (hker_elem (v⁻¹ * q) hvq_ker).elim
            (fun h1 ↦ Or.inr (Or.inr (Or.inl (eq_of_inv_mul_eq_one h1).symm)))
            (fun hu' ↦ Or.inr (Or.inr (Or.inr (eq_mul_of_inv_mul_eq hu'))))
      have hv_ord : β v = v * u := by
        rcases hmem (β v) with h1 | hu' | hv' | hvu
        · exact absurd (β.injective (h1.trans (map_one β).symm) ▸ one_mem _) hv_nker
        · exact absurd (β.injective (hu'.trans (hinv u hu_ker).symm) ▸ hu_ker) hv_nker
        · exact absurd (MonoidHom.mem_ker.mpr
            (by change v * (β v)⁻¹ = 1; rw [hv', mul_inv_cancel])) hv_nker
        · exact hvu
      have hβ2v : (β ^ 2) v = v := by
        change β (β v) = v
        rw [hv_ord, map_mul, hv_ord, hinv u hu_ker, mul_assoc, ← sq, hu2, mul_one]
      have hβ3v : (β ^ 3) v = v * u := by change β ((β ^ 2) v) = v * u; rw [hβ2v, hv_ord]
      rw [hβ3, MulAut.one_apply] at hβ3v
      exact hu_ne1 (mul_left_cancel (hβ3v.symm.trans (mul_one v).symm))
    · have htop : f.ker = ⊤ := Subgroup.eq_top_of_card_eq _ (hj.trans hcardQ.symm)
      exact hβ_ne1 (MulEquiv.ext fun q ↦
        (eq_of_mul_inv_eq_one (MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top q))).symm)
  let _ := Fintype.ofFinite Q
  have hf_surj : Function.Surjective f :=
    Finite.injective_iff_surjective.mp ((MonoidHom.ker_eq_bot_iff f).mp hf_ker)
  refine (Subgroup.closure_eq_top_iff_quotient_frattini (G := P)).mpr (eq_top_iff.mpr fun q _ ↦ ?_)
  obtain ⟨u, rfl⟩ := hf_surj q; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) u
  refine Subgroup.subset_closure ⟨x * (α x)⁻¹, ⟨x, rfl⟩, ?_⟩
  change QuotientGroup.mk' (frattini P) (x * (α x)⁻¹) =
    QuotientGroup.mk' (frattini P) x * (β (QuotientGroup.mk' (frattini P) x))⁻¹
  rw [map_mul, map_inv, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, MulAut.mapQuotient_mk]

private lemma sq_eq_one_quaternionGroup_two_iff (q : QuaternionGroup 2) :
    q ^ 2 = 1 ↔ q = 1 ∨ q = QuaternionGroup.a 2 := by
  revert q; decide

private lemma isCyclic_of_comm_subgroup_quaternionGroup_two
    (K : Subgroup (QuaternionGroup 2)) [IsMulCommutative K] : IsCyclic K := by
  obtain ⟨j, hj3, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show Nat.card K ∣ 2 ^ 3 by
      have hd := K.card_subgroup_dvd_card; rwa [QuaternionGroup.nat_card] at hd)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · have _ : Subsingleton K := (Nat.card_eq_one_iff_unique.mp hj).1; infer_instance
  · have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact isCyclic_of_prime_card hj
  · by_cases hex4 : ∃ x : K, orderOf x = 4
    · obtain ⟨x, hx⟩ := hex4
      exact isCyclic_iff_exists_zpowers_eq_top.mpr
        ⟨x, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hx, hj]; norm_num)⟩
    · exfalso; push Not at hex4
      have hexp2 : ∀ x : K, x ^ 2 = 1 := fun x ↦ by
        obtain ⟨i, hi2, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hj ▸ orderOf_dvd_natCard x)
        have hi_ne2 : i ≠ 2 := fun h2 ↦ hex4 x (by rw [hi, h2]; norm_num)
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [orderOf_eq_one_iff.mp hi, one_pow]
        · exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hi)
      let f : K → Bool := fun x ↦ decide (x.1 = 1)
      have hf_inj : Function.Injective f := fun x y hxy ↦ by
        rcases (sq_eq_one_quaternionGroup_two_iff x.1).mp (congrArg Subtype.val (hexp2 x)) with
          hx1 | hxa <;>
        rcases (sq_eq_one_quaternionGroup_two_iff y.1).mp (congrArg Subtype.val (hexp2 y)) with
          hy1 | hya
        · exact Subtype.ext (hx1.trans hy1.symm)
        · exact Bool.noConfusion ((decide_eq_true hx1).symm.trans
            (hxy.trans (decide_eq_false (by rw [hya]; decide))))
        · exact Bool.noConfusion ((decide_eq_false (by rw [hxa]; decide)).symm.trans
            (hxy.trans (decide_eq_true hy1)))
        · exact Subtype.ext (hxa.trans hya.symm)
      have hle2 := Nat.card_le_card_of_injective f hf_inj; simp at hle2; omega
  · exfalso
    have htop : K = ⊤ := Subgroup.eq_top_of_card_eq _
      (by rw [hj, QuaternionGroup.nat_card]; decide)
    have hcommQ : IsMulCommutative (QuaternionGroup 2) :=
      ⟨⟨fun x y ↦ congrArg Subtype.val (mul_comm' (⟨x, htop ▸ Subgroup.mem_top x⟩ : K)
        ⟨y, htop ▸ Subgroup.mem_top y⟩)⟩⟩
    exact absurd (QuaternionGroup.commutative_iff.mp hcommQ) (by decide)

private lemma isCyclic_of_comm_subgroup_sl_two_zmod_three
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)))
    (h2 : IsPGroup 2 H) [IsMulCommutative H] : IsCyclic H := by
  have hle_Q8 : H ≤ PaperLib.Matrix.SpecialLinearGroup.quaternionSubgroup := by
    intro g hg
    rw [PaperLib.Matrix.SpecialLinearGroup.mem_quaternionSubgroup_iff]
    rcases PaperLib.Matrix.SpecialLinearGroup.pow_four_eq_one_or_pow_six_eq_one_zmod_three g with
        h4 | h6
    · exact h4
    · obtain ⟨r, hr⟩ := h2 ⟨g, hg⟩
      have hpow2r : g ^ (2 ^ r) = 1 := congrArg Subtype.val hr
      have hdvd6 : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one h6
      have hdvd2r : orderOf g ∣ 2 ^ r := orderOf_dvd_of_pow_eq_one hpow2r
      have hdvd2 : orderOf g ∣ 2 := by
        obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2r
        rcases k with _ | _ | k
        · rw [hk, pow_zero]; exact one_dvd 2
        · rw [hk, pow_one]
        · exfalso
          have h4dvd : 4 ∣ orderOf g := ⟨2 ^ k, by rw [hk, pow_add]; ring⟩
          exact absurd (h4dvd.trans hdvd6) (by decide)
      have hsq : g ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd2
      calc g ^ 4 = (g ^ 2) ^ 2 := by group
        _ = 1 := by rw [hsq, one_pow]
  let eQ := PaperLib.Matrix.SpecialLinearGroup.quaternionSubgroupMulEquiv
  let K : Subgroup (QuaternionGroup 2) :=
    (H.subgroupOf PaperLib.Matrix.SpecialLinearGroup.quaternionSubgroup).map eQ.toMonoidHom
  let eHK : H ≃* K :=
    (Subgroup.subgroupOfEquivOfLe hle_Q8).symm.trans
      ((H.subgroupOf _).equivMapOfInjective eQ.toMonoidHom eQ.injective)
  have _ : IsMulCommutative K := ⟨⟨fun x y ↦ by
    obtain ⟨ux, rfl⟩ := eHK.surjective x
    obtain ⟨uy, rfl⟩ := eHK.surjective y
    rw [← map_mul, ← map_mul, mul_comm' ux uy]⟩⟩
  have _ : IsCyclic K := isCyclic_of_comm_subgroup_quaternionGroup_two K
  exact isCyclic_of_surjective eHK.symm eHK.symm.surjective

/-! ### 3. Decoupling `M₂` from `N₃ = O₃(G)` -/

private lemma zmod_two_prod_sq_eq_one (z : Multiplicative (ZMod 2 × ZMod 2)) : z ^ 2 = 1 := by
  revert z; decide

/-- Any `2`-group isomorphic to `(ZMod (2 ^ k))²` (`k ≥ 1`) or `Q₈` has rank `2`. -/
theorem rank_two_of_zmod_sq_or_quaternion {P : Type*} [Group P] [Finite P]
    (hP_2 : IsPGroup 2 P)
    (hcases : (∃ k ≥ 1,
        Nonempty (P ≃* Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k)))) ∨
      Nonempty (P ≃* QuaternionGroup 2)) :
    Group.rank P = 2 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases hcases with ⟨k, hk1, ⟨eP⟩⟩ | ⟨⟨eP⟩⟩
  · have h2m : IsPGroup 2 (Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k))) :=
      hP_2.of_surjective eP.toMonoidHom eP.surjective
    let cast2 : ZMod (2 ^ k) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (by omega : k ≠ 0)) (ZMod 2)
    let f : Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k)) →* Multiplicative (ZMod 2 × ZMod 2) :=
      AddMonoidHom.toMultiplicative (cast2.toAddMonoidHom.prodMap cast2.toAddMonoidHom)
    have hf_surj : Function.Surjective f := fun y ↦ by
      obtain ⟨a, ha⟩ := ZMod.castHom_surjective (dvd_pow_self 2 (by omega : k ≠ 0)) y.toAdd.1
      obtain ⟨b, hb⟩ := ZMod.castHom_surjective (dvd_pow_self 2 (by omega : k ≠ 0)) y.toAdd.2
      exact ⟨Multiplicative.ofAdd (a, b), Multiplicative.toAdd.injective (Prod.ext ha hb)⟩
    have hf_ker : f.ker = frattini (Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k))) := by
      apply le_antisymm
      · intro x hx
        have hx2 := Prod.ext_iff.mp (Multiplicative.toAdd.congr_arg hx)
        have h1_c : cast2 x.toAdd.1 = 0 := hx2.1
        have h2_c : cast2 x.toAdd.2 = 0 := hx2.2
        rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1_c h2_c
        obtain ⟨u₁, hu₁⟩ := (ZMod.natCast_eq_zero_iff _ 2).mp h1_c
        obtain ⟨u₂, hu₂⟩ := (ZMod.natCast_eq_zero_iff _ 2).mp h2_c
        rw [h2m.frattini_eq_top_agemo_one, Subgroup.mem_top_agemo_iff_exists_pow, pow_one]
        refine ⟨Multiplicative.ofAdd ((u₁ : ZMod (2 ^ k)), (u₂ : ZMod (2 ^ k))), ?_⟩
        rw [sq, ← ofAdd_add]
        refine Multiplicative.toAdd.injective (Prod.ext ?_ ?_)
        · change (u₁ : ZMod (2 ^ k)) + (u₁ : ZMod (2 ^ k)) = x.toAdd.1
          have hc : ((2 * u₁ : ℕ) : ZMod (2 ^ k)) = x.toAdd.1 := by
            rw [← hu₁, ZMod.natCast_zmod_val]
          rw [← hc]; push_cast; ring
        · change (u₂ : ZMod (2 ^ k)) + (u₂ : ZMod (2 ^ k)) = x.toAdd.2
          have hc : ((2 * u₂ : ℕ) : ZMod (2 ^ k)) = x.toAdd.2 := by
            rw [← hu₂, ZMod.natCast_zmod_val]
          rw [← hc]; push_cast; ring
      · rw [h2m.frattini_le_iff]
        refine ⟨⟨⟨fun a b ↦ ?_⟩⟩, fun q ↦ ?_⟩
        · obtain ⟨xa, rfl⟩ := QuotientGroup.mk'_surjective f.ker a
          obtain ⟨xb, rfl⟩ := QuotientGroup.mk'_surjective f.ker b
          rw [← map_mul, ← map_mul, mul_comm' xa xb]
        · obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective f.ker q
          rw [← map_pow]
          exact (QuotientGroup.eq_one_iff (x ^ 2)).mpr
            (MonoidHom.mem_ker.mpr ((map_pow f x 2).trans (zmod_two_prod_sq_eq_one (f x))))
    have hfrat_eq : (Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k))) ⧸
        frattini (Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k))) ≃*
          Multiplicative (ZMod 2 × ZMod 2) :=
      (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
    have hcard_frat : Nat.card (P ⧸ frattini P) = 4 := by
      let eF := QuotientGroup.congr (frattini P) _ eP
        (hP_2.map_frattini_eq_of_surjective (f := eP.toMonoidHom) eP.surjective)
      rw [Nat.card_congr eF.toEquiv, Nat.card_congr hfrat_eq.toEquiv,
        Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
    rw [hP_2.natCard_quotient_frattini_eq_pow_rank] at hcard_frat
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using hcard_frat)
  · have hcard_frat : Nat.card (P ⧸ frattini P) = 4 := by
      let eF := QuotientGroup.congr (frattini P) (frattini (QuaternionGroup 2)) eP
        (hP_2.map_frattini_eq_of_surjective (f := eP.toMonoidHom) eP.surjective)
      rw [Nat.card_congr eF.toEquiv]
      have hmul := (frattini (QuaternionGroup 2)).card_mul_index
      have hcard_z2 : Nat.card (frattini (QuaternionGroup 2)) = 2 := by
        rw [frattini_quaternionGroup_two]
        exact (QuaternionGroup.natCard_subgroup_eq_two_iff (by decide : 2 ≠ 0)).mpr rfl
      rw [hcard_z2, Subgroup.index_eq_card, QuaternionGroup.nat_card] at hmul; omega
    rw [hP_2.natCard_quotient_frattini_eq_pow_rank] at hcard_frat
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using hcard_frat)

private lemma factor_two_of_three_pow_mul_two_pow (a b : ℕ) :
    (3 ^ a * 2 ^ b).factorization 2 = b := by
  rw [Nat.factorization_mul (pow_ne_zero a (by decide)) (pow_ne_zero b (by decide)),
    Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd
      (fun hdvd ↦ absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd) (by decide)), zero_add]

private lemma not_involution_inverting_rank_two_three_core {G : Type*} [Group G] [Finite G]
    [Group.HasMetacyclicSylowSubgroups G] (N₃ : Subgroup G) [N₃.Normal]
    (hN₃_3 : IsPGroup 3 N₃) (hr2 : Group.rank N₃ = 2)
    (h3Q : 3 ∣ Nat.card (G ⧸ N₃))
    (ZP_Q : Subgroup (G ⧸ N₃)) [ZP_Q.Normal]
    (z_bar : G ⧸ N₃) (hz_bar_ord : orderOf z_bar = 2) (hZP_Q_eq : ZP_Q = Subgroup.zpowers z_bar)
    (m₀ : G) (hm₀_ord : orderOf m₀ = 2) (hm₀_eq : QuotientGroup.mk' N₃ m₀ = z_bar)
    (hfrat : ∀ a : N₃,
      ((MulAut.conjNormal (H := N₃) m₀) a : N₃ ⧸ frattini N₃) = (a : N₃ ⧸ frattini N₃)⁻¹) :
    False := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Group.IsMetacyclic N₃ :=
    (Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup hN₃_3).mp inferInstance
  let π := QuotientGroup.mk' N₃
  let ψN : G →* MulAut N₃ := MulAut.conjNormal
  let ψ : G →* MulAut (N₃ ⧸ frattini N₃) := (MulAut.mapQuotient (frattini N₃)).comp ψN
  let H₀ : Subgroup G := ZP_Q.comap π
  have _ : H₀.Normal := inferInstance
  have hm₀_H₀ : m₀ ∈ H₀ := by
    change π m₀ ∈ ZP_Q; rw [hm₀_eq, hZP_Q_eq]; exact Subgroup.mem_zpowers _
  have hZ_le_H₀ : Subgroup.zpowers m₀ ≤ H₀ := Subgroup.zpowers_le.mpr hm₀_H₀
  have hcard_H₀ : Nat.card H₀ = Nat.card N₃ * 2 := by
    have hN₃_le_H₀ : N₃ ≤ H₀ := fun x hx ↦ by
      change π x ∈ ZP_Q
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact ZP_Q.one_mem
    let fH : H₀ →* ZP_Q := (π.comp H₀.subtype).codRestrict ZP_Q fun x ↦ x.2
    have hfH_surj : Function.Surjective fH := fun ⟨z, hz⟩ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N₃ z; exact ⟨⟨g, hz⟩, rfl⟩
    have hfH_ker : fH.ker = N₃.subgroupOf H₀ := by
      ext x; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      exact ⟨fun h ↦ (QuotientGroup.eq_one_iff x.1).mp (congrArg Subtype.val h),
        fun h ↦ Subtype.ext ((QuotientGroup.eq_one_iff x.1).mpr h)⟩
    have hmul := (N₃.subgroupOf H₀).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN₃_le_H₀).toEquiv, Subgroup.index_eq_card,
      Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hfH_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective fH hfH_surj)).toEquiv,
      hZP_Q_eq, Nat.card_zpowers, hz_bar_ord] at hmul
    exact hmul.symm
  let S₂_H₀_sub : Subgroup H₀ := (Subgroup.zpowers m₀).subgroupOf H₀
  let S₂_H₀ : Sylow 2 H₀ := Sylow.ofCard S₂_H₀_sub (by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_H₀).toEquiv, Nat.card_zpowers, hm₀_ord,
      hcard_H₀]
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hN₃_3
    rw [ha, show 3 ^ a * 2 = 3 ^ a * 2 ^ 1 by rw [pow_one],
      factor_two_of_three_pow_mul_two_pow a 1, pow_one])
  have hFrat := Sylow.normalizer_sup_eq_top S₂_H₀
  have hmap_S₂ : (S₂_H₀ : Subgroup H₀).map H₀.subtype = Subgroup.zpowers m₀ := by
    change S₂_H₀_sub.map H₀.subtype = Subgroup.zpowers m₀
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hZ_le_H₀]
  rw [hmap_S₂] at hFrat
  let C₀ : Subgroup G := Subgroup.centralizer ({m₀} : Set G)
  have hnorm_le_C₀ : Subgroup.normalizer (Subgroup.zpowers m₀ : Set G) ≤ C₀ := fun g hnorm ↦
    Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      have hmem : g * m₀ * g⁻¹ ∈ Subgroup.zpowers m₀ :=
        (Subgroup.mem_normalizer_iff.mp hnorm m₀).mp (Subgroup.mem_zpowers m₀)
      have hord2 : orderOf (g * m₀ * g⁻¹) = 2 :=
        ((MulAut.conj g).orderOf_eq m₀).trans hm₀_ord
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hr : m₀ ^ t = m₀ ^ ((t % 2).toNat) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg t (by decide)),
          ← zpow_mod_orderOf, hm₀_ord]; rfl
      rcases (by omega : (t % 2).toNat = 0 ∨ (t % 2).toNat = 1) with h0 | h1
      · rw [← ht, hr, h0, pow_zero, orderOf_one] at hord2; omega
      · have hm : g * m₀ * g⁻¹ = m₀ := by rw [← ht, hr, h1, pow_one]
        exact (mul_inv_eq_iff_eq_mul.mp hm).symm
  have hH₀_le : H₀ ≤ N₃ ⊔ Subgroup.zpowers m₀ := fun h hh ↦ by
    have hh_z : π h ∈ Subgroup.zpowers z_bar := hZP_Q_eq ▸ hh
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hh_z
    have hπm : π (m₀ ^ t) = z_bar ^ t := by rw [map_zpow, hm₀_eq]
    have hn_mem : h * (m₀ ^ t)⁻¹ ∈ N₃ := (QuotientGroup.eq_one_iff _).mp (by
      rw [← QuotientGroup.mk'_apply, map_mul, map_inv, hπm, ht, mul_inv_cancel])
    rw [show h = (h * (m₀ ^ t)⁻¹) * (m₀ ^ t) by group]
    exact Subgroup.mul_mem_sup hn_mem (Subgroup.mem_zpowers_iff.mpr ⟨t, rfl⟩)
  have hm₀_C₀ : Subgroup.zpowers m₀ ≤ C₀ := Subgroup.zpowers_le.mpr
    (Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx])
  have hsup_C₀ : C₀ ⊔ N₃ = ⊤ := top_unique <| by
    calc (⊤ : Subgroup G) = Subgroup.normalizer (Subgroup.zpowers m₀ : Set G) ⊔ H₀ := hFrat.symm
      _ ≤ C₀ ⊔ (N₃ ⊔ Subgroup.zpowers m₀) := sup_le_sup hnorm_le_C₀ hH₀_le
      _ = (C₀ ⊔ Subgroup.zpowers m₀) ⊔ N₃ := by ac_rfl
      _ = C₀ ⊔ N₃ := by rw [sup_eq_left.mpr hm₀_C₀]
  have hm₀_sq : m₀ ^ 2 = 1 := hm₀_ord ▸ pow_orderOf_eq_one m₀
  have hτ2 : (ψN m₀) ^ 2 = 1 := by rw [← map_pow, hm₀_sq, map_one]
  have _ : IsMulCommutative N₃ :=
    isMulCommutative_of_involution_inverting_frattini_quotient hN₃_3 hτ2 hfrat
  have hτ_inv : ∀ a : N₃, ψN m₀ a = a⁻¹ :=
    inv_of_involution_inverting_frattini_quotient hN₃_3 hτ2 hfrat
  have hC₀_inf : C₀ ⊓ N₃ = ⊥ := eq_bot_iff.mpr fun a ⟨haC, haN⟩ ↦ by
    have hcomm_m₀ : a * m₀ = m₀ * a := (Subgroup.mem_centralizer_iff.mp haC m₀ rfl).symm
    have hfix_a : ψN m₀ ⟨a, haN⟩ = ⟨a, haN⟩ := Subtype.ext (by
      change m₀ * a * m₀⁻¹ = a; rw [← hcomm_m₀, mul_inv_cancel_right])
    have ha_sq : (⟨a, haN⟩ : N₃) ^ 2 = 1 := by
      rw [sq, mul_eq_one_iff_eq_inv]; exact hfix_a.symm.trans (hτ_inv ⟨a, haN⟩)
    obtain ⟨r_a, hr_a⟩ := hN₃_3 ⟨a, haN⟩
    have hcop_a : Nat.Coprime 2 (3 ^ r_a) :=
      (Nat.coprime_primes Nat.prime_two (by decide)).mpr (by decide) |>.pow_right r_a
    have ha1 : (⟨a, haN⟩ : N₃) = 1 := orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes hcop_a (orderOf_dvd_of_pow_eq_one ha_sq)
        (orderOf_dvd_of_pow_eq_one hr_a))
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val ha1)
  have h3_C₀ : 3 ∣ Nat.card C₀ := by
    have hsurj_πC₀ : Function.Surjective (π.comp C₀.subtype) := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N₃ q
      have hg_top : g ∈ ((C₀ ⊔ N₃ : Subgroup G) : Set G) := hsup_C₀.symm ▸ Set.mem_univ g
      rw [Subgroup.mul_normal C₀ N₃] at hg_top
      obtain ⟨c, hc, n, hn, rfl⟩ := Set.mem_mul.mp hg_top
      refine ⟨⟨c, hc⟩, ?_⟩; change π c = π (c * n)
      have hn1 : π n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
      rw [map_mul, hn1, mul_one]
    have hcard_eq := Subgroup.card_mul_index (π.comp C₀.subtype).ker
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj_πC₀, Subgroup.card_top] at hcard_eq
    exact h3Q.trans ⟨Nat.card (π.comp C₀.subtype).ker, by linarith⟩
  obtain ⟨⟨x₃, hx₃C⟩, hx₃_ord⟩ := exists_prime_orderOf_dvd_card' (p := 3) h3_C₀
  have hx₃_ordG : orderOf x₃ = 3 := (Subgroup.orderOf_coe ⟨x₃, hx₃C⟩).trans hx₃_ord
  have hx₃_nN₃ : x₃ ∉ N₃ := fun hxN ↦ by
    have hbot : x₃ ∈ C₀ ⊓ N₃ := ⟨hx₃C, hxN⟩
    rw [hC₀_inf, Subgroup.mem_bot] at hbot; rw [hbot, orderOf_one] at hx₃_ordG; omega
  let H₃ : Subgroup G := Subgroup.zpowers x₃ ⊔ N₃
  have hZ_le_H₃' : Subgroup.zpowers x₃ ≤ H₃ := le_sup_left
  have hN_le_H₃' : N₃ ≤ H₃ := le_sup_right
  have hH₃_set : (H₃ : Set G) = (Subgroup.zpowers x₃ : Set G) * (N₃ : Set G) :=
    Subgroup.mul_normal (Subgroup.zpowers x₃) N₃
  have hZx_inf_N₃ : Subgroup.zpowers x₃ ⊓ N₃ = ⊥ := eq_bot_iff.mpr fun y hy ↦ by
    obtain ⟨hyZ, hyN⟩ : y ∈ Subgroup.zpowers x₃ ∧ y ∈ N₃ := hy
    obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hyZ
    by_contra hy1
    have hy_ne1 : x₃ ^ t ≠ 1 := fun h ↦ hy1 (Subgroup.mem_bot.mpr h)
    have hndvd : ¬ (3 : ℤ) ∣ t := fun hdvd ↦ hy_ne1 (by
      rw [← orderOf_dvd_iff_zpow_eq_one, hx₃_ordG]; exact_mod_cast hdvd)
    obtain ⟨u, v, huv⟩ := (Prime.coprime_iff_not_dvd Int.prime_three).mpr hndvd |>.symm
    have hx_pow : x₃ = (x₃ ^ t) ^ u * (x₃ ^ (3 : ℤ)) ^ v := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm t u, mul_comm 3 v, huv, zpow_one]
    have hx3_1 : x₃ ^ (3 : ℤ) = 1 := by exact_mod_cast (hx₃_ordG ▸ pow_orderOf_eq_one x₃)
    rw [hx3_1, one_zpow, mul_one] at hx_pow
    exact hx₃_nN₃ (hx_pow ▸ N₃.zpow_mem hyN u)
  have hcard_H₃ : Nat.card H₃ = Nat.card N₃ * 3 := by
    have hmul := (N₃.subgroupOf H₃).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN_le_H₃').toEquiv,
      Subgroup.index_eq_card] at hmul
    let qMap : Subgroup.zpowers x₃ →* H₃ ⧸ N₃.subgroupOf H₃ :=
      (QuotientGroup.mk' (N₃.subgroupOf H₃)).comp (Subgroup.inclusion hZ_le_H₃')
    have hq_surj : Function.Surjective qMap := fun q ↦ by
      obtain ⟨⟨h, hh⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
      have hh_mul : h ∈ (Subgroup.zpowers x₃ : Set G) * (N₃ : Set G) := hH₃_set ▸ hh
      obtain ⟨z, hz, n, hn, hzn⟩ := Set.mem_mul.mp hh_mul
      subst hzn
      refine ⟨⟨z, hz⟩, ?_⟩
      have hn_sub : (⟨n, hN_le_H₃' hn⟩ : H₃) ∈ N₃.subgroupOf H₃ := hn
      have hprod : (⟨z * n, hh⟩ : H₃) = ⟨z, hZ_le_H₃' hz⟩ * ⟨n, hN_le_H₃' hn⟩ := rfl
      change QuotientGroup.mk' (N₃.subgroupOf H₃) ⟨z, hZ_le_H₃' hz⟩ =
        QuotientGroup.mk' (N₃.subgroupOf H₃) ⟨z * n, hh⟩
      have hn1 : QuotientGroup.mk' (N₃.subgroupOf H₃) ⟨n, hN_le_H₃' hn⟩ = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hn_sub
      rw [hprod, map_mul, hn1, mul_one]
    have hq_ker : qMap.ker = ⊥ := eq_bot_iff.mpr fun ⟨z, hz⟩ hker ↦ by
      have hzN : z ∈ N₃ := (QuotientGroup.eq_one_iff (⟨z, hZ_le_H₃' hz⟩ : H₃)).mp hker
      have hz_bot : z ∈ Subgroup.zpowers x₃ ⊓ N₃ := ⟨hz, hzN⟩
      rw [hZx_inf_N₃, Subgroup.mem_bot] at hz_bot
      exact Subgroup.mem_bot.mpr (Subtype.ext hz_bot)
    have hcard_q : Nat.card (H₃ ⧸ N₃.subgroupOf H₃) = 3 := by
      rw [← Nat.card_congr ((QuotientGroup.quotientBot.symm.trans
        (QuotientGroup.quotientMulEquivOfEq hq_ker.symm)).trans
        (QuotientGroup.quotientKerEquivOfSurjective qMap hq_surj)).toEquiv,
        Nat.card_zpowers, hx₃_ordG]
    rw [hcard_q] at hmul; exact hmul.symm
  have hH₃_3 : IsPGroup 3 H₃ := by
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hN₃_3
    exact IsPGroup.iff_card.mpr ⟨a + 1, by rw [hcard_H₃, ha, pow_succ]⟩
  have _ : Group.IsMetacyclic H₃ :=
    (Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup hH₃_3).mp inferInstance
  let F_G : Subgroup G := (frattini N₃).map N₃.subtype
  have _ : F_G.Normal := ConjAct.normal_of_characteristic_of_normal
  have hF_le_N₃ : F_G ≤ N₃ := by rintro _ ⟨a, -, rfl⟩; exact a.2
  have hF_le_H₃ : F_G ≤ H₃ := hF_le_N₃.trans hN_le_H₃'
  let F₃ : Subgroup H₃ := F_G.subgroupOf H₃
  have _ : F₃.Normal := Subgroup.normal_subgroupOf
  let E₃ := H₃ ⧸ F₃
  have _ : Group.IsMetacyclic E₃ :=
    Group.IsMetacyclic.of_surjective (QuotientGroup.mk' F₃) (QuotientGroup.mk'_surjective F₃)
  have hcard_E₃ : Nat.card E₃ = 27 := by
    have hmulE := F₃.card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hF_le_H₃).toEquiv,
      Nat.card_congr ((frattini N₃).equivMapOfInjective N₃.subtype
        N₃.subtype_injective).toEquiv.symm, Subgroup.index_eq_card, hcard_H₃] at hmulE
    have hmulN := (frattini N₃).card_mul_index
    rw [Subgroup.index_eq_card, hN₃_3.natCard_quotient_frattini_eq_pow_rank, hr2] at hmulN
    change Nat.card (frattini N₃) * 9 = Nat.card N₃ at hmulN
    have hposF : 0 < Nat.card (frattini N₃) := Nat.card_pos; nlinarith
  have hexp3_E₃ : ∀ q : E₃, q ^ 3 = 1 := fun q ↦ by
    obtain ⟨⟨h, hh⟩, rfl⟩ := QuotientGroup.mk'_surjective F₃ q
    have hh_mul : h ∈ (Subgroup.zpowers x₃ : Set G) * (N₃ : Set G) := hH₃_set ▸ hh
    obtain ⟨z, hz, n, hn, hzn⟩ := Set.mem_mul.mp hh_mul
    subst hzn
    obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    have hcube_mem : ∀ y : G, y ^ 3 = 1 → (y * n) ^ 3 ∈ F_G := fun y hy3 ↦ by
      have hexpand : (y * n) ^ 3 =
          y ^ 3 * ((y ^ 2)⁻¹ * n * y ^ 2 * (y⁻¹ * n * y) * n) := by
        rw [pow_succ, sq, sq]; group
      rw [hexpand, hy3, one_mul]
      let a : N₃ := ⟨n, hn⟩
      have hprod_sub : (((ψN y⁻¹ ^ 2) a * ψN y⁻¹ a * a : N₃) : G) =
          (y ^ 2)⁻¹ * n * y ^ 2 * (y⁻¹ * n * y) * n := by
        change (y⁻¹ * (y⁻¹ * n * (y⁻¹)⁻¹) * (y⁻¹)⁻¹) * (y⁻¹ * n * (y⁻¹)⁻¹) * n = _
        rw [sq]; group
      rw [← hprod_sub]
      refine ⟨(ψN y⁻¹ ^ 2) a * ψN y⁻¹ a * a, ?_, rfl⟩
      have hy_inv3 : (ψ y⁻¹) ^ 3 = 1 := by rw [← map_pow, inv_pow, hy3, inv_one, map_one]
      have hsum := mulAut_frattini_quotient_order_three_prod_eq_one hN₃_3 hr2 hy_inv3
        (a : N₃ ⧸ frattini N₃)
      have h1 : (ψ y⁻¹) (a : N₃ ⧸ frattini N₃) = (ψN y⁻¹ a : N₃ ⧸ frattini N₃) :=
        MulAut.mapQuotient_mk (frattini N₃) (ψN y⁻¹) a
      have h2 : ((ψ y⁻¹) ^ 2) (a : N₃ ⧸ frattini N₃) =
          (((ψN y⁻¹) ^ 2) a : N₃ ⧸ frattini N₃) := by
        change ((MulAut.mapQuotient (frattini N₃)) (ψN y⁻¹) ^ 2) _ = _
        rw [← map_pow]; exact MulAut.mapQuotient_mk (frattini N₃) ((ψN y⁻¹) ^ 2) a
      rw [h1, h2] at hsum
      have _ : IsMulCommutative (N₃ ⧸ frattini N₃) := hN₃_3.isMulCommutative_quotient_frattini
      let u0 := (a : N₃ ⧸ frattini N₃); let u1 := (ψN y⁻¹ a : N₃ ⧸ frattini N₃)
      let u2 := (((ψN y⁻¹) ^ 2) a : N₃ ⧸ frattini N₃)
      have hcomm_sum : u2 * u1 * u0 = 1 := by
        calc u2 * u1 * u0 = u2 * (u0 * u1) := by rw [mul_assoc, mul_comm' u1 u0]
          _ = u0 * u1 * u2 := mul_comm' u2 (u0 * u1)
          _ = 1 := hsum
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul] at hcomm_sum
      exact (QuotientGroup.eq_one_iff _).mp hcomm_sum
    let r_mod : ℕ := (t % 3).toNat
    have hr : x₃ ^ t = x₃ ^ r_mod := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg t (by decide)),
        ← zpow_mod_orderOf, hx₃_ordG]; rfl
    rw [← map_pow]
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    change ((x₃ ^ t * n) ^ 3 : G) ∈ F_G
    rw [hr]
    have hx3_1 : x₃ ^ 3 = 1 := hx₃_ordG ▸ pow_orderOf_eq_one x₃
    rcases (by omega : r_mod = 0 ∨ r_mod = 1 ∨ r_mod = 2) with h0 | h1 | h2
    · rw [h0, pow_zero]; exact hcube_mem 1 (one_pow 3)
    · rw [h1, pow_one]; exact hcube_mem x₃ hx3_1
    · rw [h2]; exact hcube_mem (x₃ ^ 2) (by rw [← pow_mul, mul_comm 2 3, pow_mul, hx3_1, one_pow])
  have hle9 : Nat.card E₃ ≤ 9 :=
    natCard_le_sq_of_isMetacyclic_forall_pow_eq_one (by decide : 1 ≤ 3) hexp3_E₃
  omega

/-- **Decoupling of the normal `2`-core preimage**: for a finite solvable Sylow-metacyclic
`{2, 3}`-group `G` with `N₃ = O₃(G)` and `3 ∣ |G / N₃|`, there exists `M₂ ◸ G` disjoint from `N₃`
that maps onto `O₂(G / N₃)` and centralizes `N₃`. -/
theorem normal_twoCore_preimage_complement {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] [Group.HasMetacyclicSylowSubgroups G]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3)
    (hO3Q_eq : Subgroup.pCore 3 (G ⧸ Subgroup.pCore 3 G) = ⊥)
    (h3Q : 3 ∣ Nat.card (G ⧸ Subgroup.pCore 3 G)) :
    ∃ M₂ : Subgroup G, M₂.Normal ∧ M₂ ⊓ Subgroup.pCore 3 G = ⊥ ∧
      M₂.map (QuotientGroup.mk' (Subgroup.pCore 3 G)) =
        Subgroup.pCore 2 (G ⧸ Subgroup.pCore 3 G) ∧
      (∀ m ∈ M₂, ∀ n ∈ Subgroup.pCore 3 G, m * n * m⁻¹ = n) := by
  let N₃ := Subgroup.pCore 3 G
  let Q := G ⧸ N₃
  let π := QuotientGroup.mk' N₃
  let P := Subgroup.pCore 2 Q
  have _ : Group.HasMetacyclicSylowSubgroups Q := hasMetacyclicSylowSubgroups_quotient N₃
  have hQ_23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card Q → p = 2 ∨ p = 3 := two_three_of_quotient h23 N₃
  have hN₃_3 : IsPGroup 3 N₃ := Subgroup.isPGroup_pCore 3 G
  have _ : Group.IsMetacyclic N₃ :=
    (Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup hN₃_3).mp inferInstance
  have hP_2 : IsPGroup 2 P := Subgroup.isPGroup_pCore 2 Q
  have hP_norm : P.Normal := inferInstance
  have _ : Group.IsMetacyclic P :=
    (Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup hP_2).mp inferInstance
  have hcent : Subgroup.centralizer (P : Set Q) ≤ P :=
    centralizer_pCore_two_le_of_pCore_three_eq_bot hQ_23 hO3Q_eq
  obtain ⟨S₃Q⟩ : Nonempty (Sylow 3 Q) := inferInstance
  have hS₃Q_ne : (S₃Q : Subgroup Q) ≠ ⊥ := by
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    intro hbot
    have hcard1 : Nat.card S₃Q = 1 := by rw [hbot, Subgroup.card_bot]
    have hmul := (S₃Q : Subgroup Q).card_mul_index
    rw [hcard1, one_mul] at hmul
    exact S₃Q.not_dvd_index (hmul.symm ▸ h3Q)
  let φP : S₃Q →* MulAut P := MulAut.conjNormal.comp S₃Q.toSubgroup.subtype
  have hφP_nt : ∃ s₃ : S₃Q, φP s₃ ≠ 1 := by
    by_contra! hall
    obtain ⟨c, hcS, hc_ne1⟩ : ∃ c ∈ (S₃Q : Subgroup Q), c ≠ 1 := by
      by_contra! hall_c; exact hS₃Q_ne ((Subgroup.eq_bot_iff_forall _).mpr hall_c)
    have hc_cent : c ∈ Subgroup.centralizer (P : Set Q) :=
      Subgroup.mem_centralizer_iff.mpr fun p hp ↦ by
        have hconj : c * p * c⁻¹ = p :=
          congrArg Subtype.val (MulEquiv.congr_fun (hall ⟨c, hcS⟩) ⟨p, hp⟩)
        exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
    have hcP : c ∈ P := hcent hc_cent
    obtain ⟨a, ha⟩ := hP_2 ⟨c, hcP⟩; obtain ⟨b, hb⟩ := S₃Q.isPGroup ⟨c, hcS⟩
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
  obtain ⟨s₃, hs₃_ne⟩ := hφP_nt
  obtain ⟨k_ord, hk_ord⟩ : ∃ k_ord : ℕ, orderOf (φP s₃) = 3 ^ k_ord := by
    obtain ⟨r, hr⟩ := S₃Q.isPGroup s₃
    have hpow : (φP s₃) ^ (3 ^ r) = 1 := by rw [← map_pow, hr, map_one]
    obtain ⟨k_ord, -, hk_eq⟩ :=
      (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hpow)
    exact ⟨k_ord, hk_eq⟩
  have hk_pos : 1 ≤ k_ord := by
    by_contra hlt; have hk0 : k_ord = 0 := by omega
    rw [hk0, pow_zero] at hk_ord; exact hs₃_ne (orderOf_eq_one_iff.mp hk_ord)
  let c₃ : S₃Q := s₃ ^ (3 ^ (k_ord - 1))
  have hc₃_ord : orderOf (φP c₃) = 3 := by
    rw [map_pow, orderOf_pow, hk_ord, Nat.gcd_eq_right (Nat.pow_dvd_pow 3 (by omega)),
      show 3 ^ k_ord = 3 ^ (k_ord - 1) * 3 by
        rw [← pow_succ, show k_ord - 1 + 1 = k_ord by omega],
      Nat.mul_div_cancel_left _ (pow_pos (by decide) _)]
  have hP_gen : Subgroup.closure (Set.range fun x : P ↦ x * ((φP c₃) x)⁻¹) = ⊤ :=
    closure_commutators_eq_top_of_order_three hP_2 hPrank hc₃_ord
  let G₀ : Subgroup G := P.comap π
  have _ : G₀.Normal := inferInstance
  have hN₃_le_G₀ : N₃ ≤ G₀ := fun x hx ↦ by
    change π x ∈ P
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact P.one_mem
  let N₃_G₀ : Subgroup G₀ := N₃.subgroupOf G₀
  have _ : N₃_G₀.Normal := Subgroup.normal_subgroupOf
  let fG₀ : G₀ →* P := (π.comp G₀.subtype).codRestrict P fun x ↦ x.2
  have hfG₀_surj : Function.Surjective fG₀ := fun ⟨p, hp⟩ ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N₃ p; exact ⟨⟨g, hp⟩, rfl⟩
  have hfG₀_ker : fG₀.ker = N₃_G₀ := by
    ext x; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    exact ⟨fun h ↦ (QuotientGroup.eq_one_iff x.1).mp (congrArg Subtype.val h),
      fun h ↦ Subtype.ext ((QuotientGroup.eq_one_iff x.1).mpr h)⟩
  let eQ₀ : (G₀ ⧸ N₃_G₀) ≃* P :=
    (QuotientGroup.quotientMulEquivOfEq hfG₀_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective fG₀ hfG₀_surj)
  have hN₃_cop : Nat.Coprime (Nat.card N₃_G₀) N₃_G₀.index := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN₃_le_G₀).toEquiv,
      Subgroup.index_eq_card, Nat.card_congr eQ₀.toEquiv]
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩; have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hN₃_3; obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hP_2
    rw [ha, hb]; exact (Nat.coprime_primes (by decide) Nat.prime_two).mpr (by decide) |>.pow a b
  obtain ⟨M₂_G₀, hM₂_comp⟩ := Subgroup.exists_right_complement'_of_coprime hN₃_cop
  let M₂ : Subgroup G := M₂_G₀.map G₀.subtype
  have hM₂_card_G₀ : Nat.card M₂_G₀ = Nat.card P := by
    rw [← hM₂_comp.symm.index_eq_card, Subgroup.index_eq_card, Nat.card_congr eQ₀.toEquiv]
  have hM₂_card : Nat.card M₂ = Nat.card P := by
    rw [Nat.card_congr (M₂_G₀.equivMapOfInjective G₀.subtype G₀.subtype_injective).toEquiv.symm,
      hM₂_card_G₀]
  have hM₂_inf : M₂ ⊓ N₃ = ⊥ := eq_bot_iff.mpr fun x ⟨hxM, hxN⟩ ↦ by
    obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hxM
    have hm_in : m ∈ M₂_G₀ ⊓ N₃_G₀ := ⟨hm, hxN⟩
    rw [hM₂_comp.symm.disjoint.eq_bot] at hm_in
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hm_in))
  let πM₂ : M₂ →* P := (π.comp M₂.subtype).codRestrict P fun ⟨_, ⟨m, _, rfl⟩⟩ ↦ m.2
  have hπM₂_inj : Function.Injective πM₂ :=
    (MonoidHom.ker_eq_bot_iff πM₂).mp (eq_bot_iff.mpr fun ⟨x, hx⟩ hker ↦ by
      have hxN : x ∈ N₃ := (QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val hker)
      have hxbot : x ∈ M₂ ⊓ N₃ := ⟨hx, hxN⟩; rw [hM₂_inf] at hxbot
      exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hxbot)))
  have hπM₂_surj : Function.Surjective πM₂ := by
    let _ := Fintype.ofFinite M₂; let _ := Fintype.ofFinite P
    exact (Fintype.bijective_iff_injective_and_card πM₂).mpr
      ⟨hπM₂_inj, by simpa only [Nat.card_eq_fintype_card] using hM₂_card⟩ |>.2
  let eM₂P : M₂ ≃* P := MulEquiv.ofBijective πM₂ ⟨hπM₂_inj, hπM₂_surj⟩
  have hM₂_2 : IsPGroup 2 M₂ := hP_2.of_surjective eM₂P.symm.toMonoidHom eM₂P.symm.surjective
  have hM₂_map : M₂.map π = P := by
    ext y; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨_, ⟨m, _, rfl⟩, rfl⟩; exact m.2
    · obtain ⟨⟨m, hm⟩, hm_eq⟩ := hπM₂_surj ⟨y, hy⟩
      exact ⟨m, hm, congrArg Subtype.val hm_eq⟩
  let ψN : G →* MulAut N₃ := MulAut.conjNormal
  let ψ : G →* MulAut (N₃ ⧸ frattini N₃) := (MulAut.mapQuotient (frattini N₃)).comp ψN
  have hN₃_le_ker : N₃ ≤ ψ.ker := fun n hn ↦ by
    rw [MonoidHom.mem_ker]; refine MulEquiv.ext fun q ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini N₃) q
    change MulAut.mapQuotient (frattini N₃) (ψN n) (x : N₃ ⧸ frattini N₃) =
      (x : N₃ ⧸ frattini N₃)
    rw [MulAut.mapQuotient_mk]
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hcomm : (ψN n x)⁻¹ * x ∈ commutator N₃ := by
      have h1 : (ψN n x)⁻¹ * x = ⁅(⟨n, hn⟩ : N₃), x⁻¹⁆ := by
        ext; change (n * x.1 * n⁻¹)⁻¹ * x.1 = n * x.1⁻¹ * n⁻¹ * (x.1⁻¹)⁻¹; group
      rw [h1, _root_.commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact QuotientGroup.eq.mpr (hN₃_3.commutator_le_frattini hcomm)
  let ψQ : Q →* MulAut (N₃ ⧸ frattini N₃) := QuotientGroup.lift N₃ ψ hN₃_le_ker
  have hP_le_comm_P : ∀ p ∈ P, ψQ p ∈ commutator (MulAut (N₃ ⧸ frattini N₃)) := by
    have hsub : P ≤ (commutator (MulAut (N₃ ⧸ frattini N₃))).comap ψQ := by
      have heq_map : (Subgroup.closure (Set.range fun x : P ↦ x * ((φP c₃) x)⁻¹)).map P.subtype =
          P := by rw [hP_gen, Subgroup.map_top, Subgroup.range_subtype]
      rw [← heq_map, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      change ψQ (x.1 * (c₃.1 * x.1 * c₃.1⁻¹)⁻¹) ∈ commutator _
      have hcomm_eq : x.1 * (c₃.1 * x.1 * c₃.1⁻¹)⁻¹ = ⁅x.1, c₃.1⁆ := by group
      rw [hcomm_eq, map_commutatorElement, _root_.commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact hsub
  have htriv_P : ∀ p ∈ P, ψQ p = 1 := by
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hrank3 : Group.rank N₃ ≤ 2 := rank_le_two_of_metacyclic_pGroup (by decide) hN₃_3
    obtain ⟨eGL⟩ := hN₃_3.nonempty_mulAut_quotient_frattini_mulEquiv_gl
    rcases (by omega : Group.rank N₃ = 0 ∨ Group.rank N₃ = 1 ∨ Group.rank N₃ = 2) with
      hr0 | hr1 | hr2
    · have hcard1 : Nat.card (MulAut (N₃ ⧸ frattini N₃)) = 1 := by
        rw [Nat.card_congr eGL.toEquiv, hr0, Matrix.card_GL_field]; simp
      have _ : Subsingleton (MulAut (N₃ ⧸ frattini N₃)) :=
        (Nat.card_eq_one_iff_unique.mp hcard1).1
      intro _ _; exact Subsingleton.elim _ _
    · have hcard2 : Nat.card (MulAut (N₃ ⧸ frattini N₃)) = 2 := by
        rw [Nat.card_congr eGL.toEquiv, hr1, Matrix.card_GL_field]; decide
      have _ : IsMulCommutative (MulAut (N₃ ⧸ frattini N₃)) := by
        have _ : IsCyclic (MulAut (N₃ ⧸ frattini N₃)) := isCyclic_of_prime_card hcard2
        exact ⟨⟨(IsCyclic.commGroup (α := MulAut (N₃ ⧸ frattini N₃))).mul_comm⟩⟩
      have hcomm_bot : commutator (MulAut (N₃ ⧸ frattini N₃)) = ⊥ := commutator_eq_bot_of_comm
      exact fun p hp ↦ Subgroup.mem_bot.mp (hcomm_bot ▸ hP_le_comm_P p hp)
    · rw [hr2] at eGL
      let detHom : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* (ZMod 3)ˣ :=
        Matrix.GeneralLinearGroup.det
      let eSL : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) ≃* detHom.ker :=
        Matrix.SpecialLinearGroup.toGLKerEquiv
      have hcomm_le_det : commutator (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ≤ detHom.ker :=
        Group.Abelianization.commutator_le_ker detHom
      let ψP : P →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
        (eGL.toMonoidHom.comp ψQ).comp P.subtype
      have hψP_mem : ∀ x : P, ψP x ∈ detHom.ker := fun x ↦
        hcomm_le_det (by
          have h1 := Subgroup.mem_map_of_mem eGL.toMonoidHom (hP_le_comm_P x.1 x.2)
          rwa [map_commutator_surjective eGL.surjective] at h1)
      let ψSL : P →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
        eSL.symm.toMonoidHom.comp (ψP.codRestrict detHom.ker hψP_mem)
      have hψSL_val : ∀ x : P, (eSL (ψSL x)).1 = eGL (ψQ x.1) := fun x ↦
        congrArg Subtype.val (eSL.apply_symm_apply ⟨ψP x, hψP_mem x⟩)
      let αSL : S₃Q →* MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
        ((MulAut.congr eSL.symm).toMonoidHom.comp MulAut.conjNormal).comp
          ((eGL.toMonoidHom.comp ψQ).comp S₃Q.toSubgroup.subtype)
      have hSL_inv' : ∀ s : S₃Q, ψSL.range.map (αSL s).toMonoidHom = ψSL.range := fun s ↦ by
        apply Subgroup.eq_of_le_of_card_ge
        · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
          refine ⟨⟨s.1 * x.1 * s.1⁻¹, hP_norm.conj_mem x.1 x.2 s.1⟩, ?_⟩
          apply eSL.injective; ext1
          change (eSL (ψSL _)).1 = (eSL ((αSL s) (ψSL x))).1
          rw [hψSL_val]
          change eGL (ψQ (s.1 * x.1 * s.1⁻¹)) =
            (eSL (eSL.symm ((MulAut.conjNormal (eGL (ψQ s.1))) (eSL (ψSL x))))).1
          rw [eSL.apply_symm_apply]
          change _ = eGL (ψQ s.1) * (eSL (ψSL x)).1 * (eGL (ψQ s.1))⁻¹
          rw [hψSL_val, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
        · rw [Nat.card_congr
            (ψSL.range.equivMapOfInjective (αSL s).toMonoidHom (αSL s).injective).toEquiv]
      let conjSL_S₃Q : S₃Q →* MulAut ψSL.range := invariantSubgroupAut αSL ψSL.range hSL_inv'
      have hconj_spec : ∀ (s : S₃Q) (x : P),
          (conjSL_S₃Q s ⟨ψSL x, ⟨x, rfl⟩⟩).1 = ψSL (φP s x) := fun s x ↦ by
        apply eSL.injective; ext1
        change (eSL ((αSL s) (ψSL x))).1 = (eSL (ψSL (φP s x))).1
        rw [hψSL_val]
        change (eSL (eSL.symm ((MulAut.conjNormal (eGL (ψQ s.1))) (eSL (ψSL x))))).1 =
          eGL (ψQ (s.1 * x.1 * s.1⁻¹))
        rw [eSL.apply_symm_apply]
        change eGL (ψQ s.1) * (eSL (ψSL x)).1 * (eGL (ψQ s.1))⁻¹ = _
        rw [hψSL_val, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
      have hkill_if_comm : IsMulCommutative ψSL.range → ψP.range = ⊥ := fun hcomm_rng ↦ by
        have h2_rng : IsPGroup 2 ψSL.range := IsPGroup.of_surjective hP_2
          (MonoidHom.rangeRestrict ψSL) (MonoidHom.rangeRestrict_surjective ψSL)
        have _ : IsCyclic ψSL.range := isCyclic_of_comm_subgroup_sl_two_zmod_three _ h2_rng
        have hc₃_act1 : conjSL_S₃Q c₃ = 1 :=
          trivial_action_on_cyclic_two_group h2_rng conjSL_S₃Q hcop_S₃Q c₃
        have hψSL_triv : ∀ z : P, ψSL z = 1 := by
          have hsub : (⊤ : Subgroup P) ≤ ψSL.ker := by
            rw [← hP_gen, Subgroup.closure_le]
            rintro _ ⟨x, rfl⟩
            change ψSL (x * ((φP c₃) x)⁻¹) = 1
            rw [map_mul, map_inv, mul_inv_eq_one]
            have hfix : (conjSL_S₃Q c₃ ⟨ψSL x, ⟨x, rfl⟩⟩).1 = ψSL x :=
              congrArg Subtype.val (MulEquiv.congr_fun hc₃_act1 ⟨ψSL x, ⟨x, rfl⟩⟩)
            exact ((hconj_spec c₃ x).symm.trans hfix).symm
          exact fun z ↦ hsub (Subgroup.mem_top z)
        rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩
        have hx_sub : (⟨ψP x, hψP_mem x⟩ : detHom.ker) = 1 := by
          simpa [ψSL] using congrArg eSL (hψSL_triv x)
        exact Subgroup.mem_bot.mpr (congrArg Subtype.val hx_sub)
      have hψP_eq_bot : ψP.range = ⊥ := by
        rcases hP_cases with ⟨k, hk1, ⟨eP⟩⟩ | ⟨⟨eP⟩⟩
        · have _ : IsMulCommutative P :=
            ⟨⟨fun a b ↦ eP.injective (by rw [map_mul, map_mul, mul_comm' (eP a) (eP b)])⟩⟩
          refine hkill_if_comm ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
          obtain ⟨xa, hxa⟩ := a.2; obtain ⟨xb, hxb⟩ := b.2
          change a.1 * b.1 = b.1 * a.1
          rw [← hxa, ← hxb, ← map_mul, ← map_mul, mul_comm' xa xb]
        · by_contra hP_ne
          have hker_not_ge_Z : ¬ Subgroup.center P ≤ ψSL.ker := fun hle ↦ hP_ne (by
            refine hkill_if_comm ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
            obtain ⟨xa, hxa⟩ := a.2; obtain ⟨xb, hxb⟩ := b.2
            change a.1 * b.1 = b.1 * a.1; rw [← hxa, ← hxb]
            have hcomm_mem : ⁅xa, xb⁆ ∈ commutator P := by
              rw [_root_.commutator_def]
              exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
            have hD_le_Z : commutator P ≤ Subgroup.center P := fun d hd ↦ by
              have hd' : eP d ∈ commutator (QuaternionGroup 2) := by
                have h := Subgroup.mem_map_of_mem eP.toMonoidHom hd
                rwa [map_commutator_surjective eP.surjective] at h
              rw [QuaternionGroup.commutator_eq_zpowers_a_two] at hd'
              have hdZ : eP d ∈ Subgroup.center (QuaternionGroup 2) := by
                rw [QuaternionGroup.center_eq_zpowers_a (by decide : 2 ≤ 2)]; exact hd'
              exact Subgroup.mem_center_iff.mpr fun y ↦
                eP.injective (by rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp hdZ (eP y))
            have h1 : ψSL ⁅xa, xb⁆ = 1 := hle (hD_le_Z hcomm_mem)
            rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1)
          let zP : P := eP.symm (QuaternionGroup.a 2)
          have hzP_ord : orderOf zP = 2 := by
            rw [← MulEquiv.orderOf_eq eP zP, eP.apply_symm_apply]
            exact (QuaternionGroup.orderOf_eq_two_iff (by decide : 2 ≠ 0)).mpr rfl
          have hZP_eq : Subgroup.center P = Subgroup.zpowers zP := by
            ext x; rw [Subgroup.mem_center_iff]; constructor
            · intro hx
              have hx' : eP x ∈ Subgroup.center (QuaternionGroup 2) :=
                Subgroup.mem_center_iff.mpr fun q ↦ by
                  obtain ⟨y, rfl⟩ := eP.surjective q; rw [← map_mul, ← map_mul, hx y]
              rw [QuaternionGroup.center_eq_zpowers_a (by decide : 2 ≤ 2),
                Subgroup.mem_zpowers_iff] at hx'
              obtain ⟨m, hm⟩ := hx'
              exact Subgroup.mem_zpowers_iff.mpr ⟨m, eP.injective (by
                rw [map_zpow, show eP zP = QuaternionGroup.a 2 from eP.apply_symm_apply _]
                exact hm)⟩
            · rintro ⟨m, rfl⟩ y
              apply eP.injective
              rw [map_mul, map_mul, map_zpow,
                show eP zP = QuaternionGroup.a 2 from eP.apply_symm_apply _]
              have hmem : (QuaternionGroup.a (2 : ℕ) : QuaternionGroup 2) ^ m ∈
                  Subgroup.center (QuaternionGroup 2) := by
                rw [QuaternionGroup.center_eq_zpowers_a (by decide : 2 ≤ 2)]
                exact Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩
              exact Subgroup.mem_center_iff.mp hmem (eP y)
          have hzP_nker : zP ∉ ψSL.ker := fun hz ↦
            hker_not_ge_Z (hZP_eq ▸ Subgroup.zpowers_le.mpr hz)
          have hzP_sq : zP ^ 2 = 1 := hzP_ord ▸ pow_orderOf_eq_one zP
          have hψzP_sq : (ψSL zP) ^ 2 = 1 := by rw [← map_pow, hzP_sq, map_one]
          have hψzP_neg1 : ψSL zP = -1 :=
            (PaperLib.Matrix.SpecialLinearGroup.sq_eq_one_iff_zmod_three.mp
              hψzP_sq).resolve_left hzP_nker
          have hψP_zP : eGL (ψQ zP.1) = -1 := by
            rw [← hψSL_val zP, hψzP_neg1]
            ext i j; rfl
          obtain ⟨⟨m₀, hm₀M⟩, hm₀_sub⟩ := hπM₂_surj zP
          have hm₀_eq : π m₀ = zP.1 := congrArg Subtype.val hm₀_sub
          have hm₀_ord : orderOf m₀ = 2 := by
            rw [Subgroup.orderOf_coe ⟨m₀, hm₀M⟩, ← MulEquiv.orderOf_eq eM₂P ⟨m₀, hm₀M⟩,
              show eM₂P ⟨m₀, hm₀M⟩ = zP from hm₀_sub, hzP_ord]
          let ZP_Q : Subgroup Q := (Subgroup.center P).map P.subtype
          have _ : ZP_Q.Normal := by
            have _ : (Subgroup.center P).Characteristic := Subgroup.centerCharacteristic
            exact ConjAct.normal_of_characteristic_of_normal
          have hZP_Q_eq : ZP_Q = Subgroup.zpowers zP.1 := by
            change (Subgroup.center P).map P.subtype = Subgroup.zpowers (P.subtype zP)
            rw [hZP_eq, MonoidHom.map_zpowers]
          have hz_bar_ord : orderOf zP.1 = 2 := (Subgroup.orderOf_coe zP).trans hzP_ord
          exact False.elim (not_involution_inverting_rank_two_three_core N₃ hN₃_3 hr2 h3Q ZP_Q
            zP.1 hz_bar_ord hZP_Q_eq m₀ hm₀_ord hm₀_eq fun a ↦ by
              have heGL_m₀ : eGL (ψ m₀) = -1 := by
                have h1 : ψ m₀ = ψQ zP.1 := by
                  change ψ m₀ = QuotientGroup.lift N₃ ψ hN₃_le_ker zP.1; rw [← hm₀_eq]; rfl
                rw [h1]; exact hψP_zP
              exact (MulAut.mapQuotient_mk (frattini N₃) (ψN m₀) a).symm.trans
                (mulAut_frattini_quotient_neg_one_inv hN₃_3 eGL heGL_m₀ (a : N₃ ⧸ frattini N₃)))
      intro p hp
      have hp_mem : ψP ⟨p, hp⟩ ∈ ψP.range := ⟨⟨p, hp⟩, rfl⟩
      rw [hψP_eq_bot, Subgroup.mem_bot] at hp_mem
      exact eGL.injective (hp_mem.trans (map_one eGL).symm)
  have hM₂_cent_N₃ : ∀ m ∈ M₂, ∀ n ∈ N₃, m * n * m⁻¹ = n := fun m hm n hn ↦ by
    have hm_map : π m ∈ P := hM₂_map ▸ Subgroup.mem_map_of_mem π hm
    have hψNm_ker : ψN m ∈ (MulAut.mapQuotient (frattini N₃)).ker :=
      MonoidHom.mem_ker.mpr (htriv_P (π m) hm_map)
    have hm_cop : (orderOf (ψN m)).Coprime 3 := by
      obtain ⟨r, hr⟩ := hM₂_2 ⟨m, hm⟩
      have hψ_pow : (ψN m) ^ (2 ^ r) = 1 := by
        rw [← map_pow, show m ^ (2 ^ r) = 1 from congrArg Subtype.val hr, map_one]
      exact ((Nat.coprime_primes Nat.prime_two (by decide)).mpr (by decide) |>.pow_left r
        ).coprime_dvd_left (orderOf_dvd_of_pow_eq_one hψ_pow)
    have hψNm_1 : ψN m = 1 := by
      have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact hN₃_3.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime hψNm_ker hm_cop
    exact congrArg Subtype.val (MulEquiv.congr_fun hψNm_1 ⟨n, hn⟩)
  have hM₂_G₀_norm : M₂_G₀.Normal := ⟨fun m hm g₀ ↦ by
    obtain ⟨⟨n, m'⟩, rfl⟩ := hM₂_comp.2 g₀
    have hm'_mem : m'.1 * m * m'.1⁻¹ ∈ M₂_G₀ := mul_mem (mul_mem m'.2 hm) (inv_mem m'.2)
    have hcomm_nm' : n.1.1 * (m'.1.1 * m.1 * m'.1.1⁻¹) * n.1.1⁻¹ = m'.1.1 * m.1 * m'.1.1⁻¹ := by
      have h1 := hM₂_cent_N₃ (m'.1.1 * m.1 * m'.1.1⁻¹) ⟨m'.1 * m * m'.1⁻¹, hm'_mem, rfl⟩
        n.1.1⁻¹ (inv_mem n.2)
      have h2 := mul_inv_eq_iff_eq_mul.mp h1
      calc n.1.1 * (m'.1.1 * m.1 * m'.1.1⁻¹) * n.1.1⁻¹
          = n.1.1 * ((m'.1.1 * m.1 * m'.1.1⁻¹) * n.1.1⁻¹) := by group
        _ = n.1.1 * (n.1.1⁻¹ * (m'.1.1 * m.1 * m'.1.1⁻¹)) := by rw [h2]
        _ = m'.1.1 * m.1 * m'.1.1⁻¹ := by group
    have hsub_eq : (n.1 * m'.1) * m * (n.1 * m'.1)⁻¹ = m'.1 * m * m'.1⁻¹ := Subtype.ext (by
      change (n.1.1 * m'.1.1) * m.1 * (n.1.1 * m'.1.1)⁻¹ = m'.1.1 * m.1 * m'.1.1⁻¹
      calc (n.1.1 * m'.1.1) * m.1 * (n.1.1 * m'.1.1)⁻¹
          = n.1.1 * (m'.1.1 * m.1 * m'.1.1⁻¹) * n.1.1⁻¹ := by group
        _ = m'.1.1 * m.1 * m'.1.1⁻¹ := hcomm_nm')
    rw [hsub_eq]; exact hm'_mem⟩
  have _ : M₂_G₀.Characteristic := by
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let S₂_G₀ : Sylow 2 G₀ := Sylow.ofCard M₂_G₀ (by
      have hmul := N₃_G₀.card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN₃_le_G₀).toEquiv,
        Subgroup.index_eq_card, Nat.card_congr eQ₀.toEquiv] at hmul
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hN₃_3; obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hP_2
      rw [hM₂_card_G₀, ← hmul, ha, hb, factor_two_of_three_pow_mul_two_pow a b])
    exact S₂_G₀.characteristic_of_normal hM₂_G₀_norm
  have hM₂_norm : M₂.Normal := ConjAct.normal_of_characteristic_of_normal
  exact ⟨M₂, hM₂_norm, hM₂_inf, hM₂_map, hM₂_cent_N₃⟩

end TauCeti.Algebra.SchacherSonnProof
