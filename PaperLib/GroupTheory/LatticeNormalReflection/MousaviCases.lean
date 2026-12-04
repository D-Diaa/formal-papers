module

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.Finite.CoprimeActionReduction
import PaperLib.GroupTheory.Finite.NormalSylowComplement
import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.PGroup.Frattini
import TauCeti.GroupTheory.PGroup

/-!
# Case Analysis for Mousavi's Non-Nilpotent Theorem ($\gamma(G) = 2$)

This module proves the three structural cases of the non-nilpotent half of **Mousavi's
Theorem (1999)** for a finite group $G = M \rtimes P$ where $P$ is a non-normal Sylow
$p$-subgroup, $M \trianglelefteq G$ is the Hall $p'$-subgroup, and $K$ is the second non-normal
conjugacy class representative:

- `Group.mousavi_caseA`: $K \le M$ forces $G \simeq^* A_4$.
- `Group.mousavi_caseB`: $K < P$ forces $G \simeq^* \mathrm{SplitMetacyclicGroup}\ q\ (p^n)\ u\ hu$
  with $n \ge 2$ and $\mathrm{orderOf}\ u = p^2$.

Case C (and the full theorem assembly) lives in `MousaviNonnilpotent.lean`.

## Source correspondence

- Mousavi (1999), *On finite groups with few non-normal subgroups*, Comm. Algebra 27 (1999),
  3143–3151.
- Lazorec & Tărnăuceanu (2018), *Finite groups with two relative subgroup commutativity degrees*
  (`arXiv:1801.09133`), Theorem 2.2 (types (1)–(2)).
-/

@[expose] public section

open scoped Pointwise commutatorElement
open PaperLib.Subgroup PaperLib.Sylow PaperLib.Group

namespace Group

section CasesAB

variable {G : Type*} [Group G]

private lemma commute_of_normal_disjoint {M P₀ : Subgroup G} [hM : M.Normal] [hP₀ : P₀.Normal]
    (hinf : M ⊓ P₀ = ⊥) {x m : G} (hx : x ∈ P₀) (hm : m ∈ M) : Commute x m :=
  (Subgroup.commute_of_normal_of_disjoint M P₀ hM hP₀ (disjoint_iff.mpr hinf) m x hm hx).symm

/-- If every non-normal subgroup lies in the conjugacy orbit of `A` or `B`, then any subgroup whose
cardinality differs from both `Nat.card A` and `Nat.card B` is normal. -/
private lemma normal_of_card_ne_two_orbits {A B H : Subgroup G}
    (hall : ∀ U : Subgroup G, ¬ U.Normal →
      U ∈ MulAction.orbit (ConjAct G) A ∨ U ∈ MulAction.orbit (ConjAct G) B)
    (h1 : Nat.card H ≠ Nat.card A) (h2 : Nat.card H ≠ Nat.card B) : H.Normal := by
  by_contra hnn
  rcases hall H hnn with ho | ho
  · exact h1 (natCard_eq_of_mem_orbit ho)
  · exact h2 (natCard_eq_of_mem_orbit ho)

/-- Helper for Case A: under the hypotheses of `mousavi_caseA`, the normal Hall `p'`-subgroup `M`
is an elementary abelian `q`-group (`q ≠ p`) with no proper nontrivial `G`-normal subgroup. -/
private lemma mousavi_caseA_elemAbelian [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hP_nn : ¬ (P : Subgroup G).Normal) {M K : Subgroup G} [hM_norm : M.Normal]
    (hM_cop : Nat.Coprime (Nat.card M) p) (hM_inf_P : M ⊓ (P : Subgroup G) = ⊥)
    (hM_sup_P : M ⊔ (P : Subgroup G) = ⊤)
    (hG_card : Nat.card G = Nat.card M * Nat.card (P : Subgroup G))
    (hK_nn : ¬ K.Normal) (hK_le_M : K ≤ M)
    (hall : ∀ H : Subgroup G, ¬ H.Normal →
      H ∈ MulAction.orbit (ConjAct G) (P : Subgroup G) ∨
      H ∈ MulAction.orbit (ConjAct G) K)
    (hP_pos : 0 < (Nat.card G).factorization p)
    {b : G} {P₀ : Subgroup G} (hbP : b ∈ (P : Subgroup G))
    (hb_ord : orderOf b = p ^ (Nat.card G).factorization p)
    (hP_eq : (P : Subgroup G) = Subgroup.zpowers b)
    (hP₀_eq : P₀ = Subgroup.zpowers (b ^ p))
    (hP₀_lt : P₀ < (P : Subgroup G)) (hP₀_norm : P₀.Normal) :
    ∃ (q : ℕ), q.Prime ∧ q ≠ p ∧ IsPGroup q M ∧ IsMulCommutative M ∧
      (∀ L : Subgroup G, L.Normal → L ≤ M → L = ⊥ ∨ L = M) ∧
      ⁅M, (P : Subgroup G)⁆ ≠ ⊥ ∧
      ⁅M, (P : Subgroup G)⁆ ⊔ (M ⊓ Subgroup.centralizer {b}) = M ∧
      ⁅M, (P : Subgroup G)⁆ ⊓ (M ⊓ Subgroup.centralizer {b}) = ⊥ ∧
      frattini M = ⊥ ∧ (M ⊓ Subgroup.centralizer {b}).Normal := by
  have hp : p.Prime := Fact.out
  have hK_cop : Nat.Coprime (Nat.card K) p :=
    hM_cop.coprime_dvd_left (Subgroup.card_dvd_of_le hK_le_M)
  have hK_ne_bot : K ≠ ⊥ := fun h ↦ hK_nn (h ▸ Subgroup.normal_bot)
  have hK_gt : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK_ne_bot
  have hnorm_of_card_ne := fun H ↦ normal_of_card_ne_two_orbits (H := H) hall
  have hbp_comm_M : ∀ x ∈ M, Commute (b ^ p) x := fun x hx ↦
    commute_of_normal_disjoint (eq_bot_iff.mpr ((inf_le_inf_left M hP₀_lt.le).trans hM_inf_P.le))
      (hP₀_eq ▸ Subgroup.mem_zpowers (b ^ p)) hx
  -- Every proper subgroup of `K` is normal in `G`, so `K` is cyclic.
  have hK_lt_norm : ∀ H : Subgroup G, H < K → H.Normal := fun H hH ↦ by
    refine hnorm_of_card_ne H (fun hEq ↦ ?_) (card_lt_of_lt hH).ne
    have hH_cop : Nat.Coprime (Nat.card H) p :=
      hK_cop.coprime_dvd_left (Subgroup.card_dvd_of_le hH.le)
    rw [hEq, P.card_eq_multiplicity] at hH_cop
    exact hp.not_dvd_one (hH_cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p hP_pos.ne') dvd_rfl)
  have hK_cyc : IsCyclic K := isCyclic_of_forall_lt_normal hK_nn hK_lt_norm
  -- `M` must be a `q`-group for a single prime `q ≠ p`.
  obtain ⟨q, hq, hq_dvd_K⟩ := Nat.exists_prime_and_dvd hK_gt.ne'
  have : Fact q.Prime := ⟨hq⟩
  have hqp : q ≠ p := fun heq ↦
    hq.not_dvd_one (hK_cop.gcd_eq_one ▸ Nat.dvd_gcd hq_dvd_K (heq ▸ dvd_rfl))
  have hM_isPGroup : IsPGroup q M := by
    rw [IsPGroup.iff_card]
    by_contra hnot
    have hex_r : ∃ r : ℕ, r.Prime ∧ r ≠ q ∧ r ∣ Nat.card M := by
      by_contra hno
      push Not at hno
      apply hnot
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
    have hrp : r ≠ p := fun heq ↦
      hr.not_dvd_one (hM_cop.gcd_eq_one ▸ Nat.dvd_gcd hr_dvd_M (heq ▸ dvd_rfl))
    obtain R : Sylow r G := Classical.arbitrary ..
    have hR_ne_bot : (R : Subgroup G) ≠ ⊥ := by
      refine (Subgroup.one_lt_card_iff_ne_bot _).mp ?_
      rw [R.card_eq_multiplicity]
      have hr_dvd_G : r ∣ Nat.card G := hr_dvd_M.trans (hG_card ▸ dvd_mul_right _ _)
      exact one_lt_pow₀ hr.one_lt
        (Nat.Prime.factorization_pos_of_dvd hr Nat.card_pos.ne' hr_dvd_G).ne'
    have hR_norm : (R : Subgroup G).Normal :=
      normal_of_ne_of_two_nonnormal_orbits P hP_nn hall R hrp
    have hK_isPGroup : IsPGroup q K := by
      rw [IsPGroup.iff_card]
      obtain ⟨c, hc⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
      by_contra hK_not_q
      have hord_eq : Nat.card K = q ^ (Nat.card K).factorization q *
          (Nat.card K / q ^ (Nat.card K).factorization q) :=
        (Nat.mul_div_cancel' (Nat.ordProj_dvd (Nat.card K) q)).symm
      set qa := q ^ (Nat.card K).factorization q
      set t := Nat.card K / qa
      have hqa_pos : 1 < qa := one_lt_pow₀ hq.one_lt
        (Nat.Prime.factorization_pos_of_dvd hq Nat.card_pos.ne' hq_dvd_K).ne'
      have ht_gt : 1 < t := by
        have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd Nat.card_pos (Nat.ordProj_dvd _ q))
          (by omega)
        by_contra hle
        have ht1 : t = 1 := by omega
        rw [ht1, mul_one] at hord_eq
        exact hK_not_q ⟨(Nat.card K).factorization q, hord_eq⟩
      let K₁ : Subgroup G := Subgroup.zpowers ((c : G) ^ t)
      let K₂ : Subgroup G := Subgroup.zpowers ((c : G) ^ qa)
      have hK₁_le : K₁ ≤ K := Subgroup.zpowers_le.mpr (pow_mem c.2 t)
      have hK₂_le : K₂ ≤ K := Subgroup.zpowers_le.mpr (pow_mem c.2 qa)
      have hc_ord : orderOf (c : G) = Nat.card K := by rw [Subgroup.orderOf_coe, hc]
      have hK₁_card : Nat.card K₁ = qa := by
        rw [Nat.card_zpowers, orderOf_pow' (c : G) (by omega), hc_ord,
          Nat.gcd_eq_right ⟨qa, by rw [mul_comm]; exact hord_eq⟩, hord_eq,
          Nat.mul_div_cancel _ (by omega)]
      have hK₂_card : Nat.card K₂ = t := by
        rw [Nat.card_zpowers, orderOf_pow' (c : G) (by omega), hc_ord,
          Nat.gcd_eq_right ⟨t, hord_eq⟩, hord_eq, Nat.mul_div_cancel_left _ (by omega)]
      have hK₁_lt : K₁ < K := lt_of_le_of_ne hK₁_le fun heq ↦ by
        have : Nat.card K₁ = Nat.card K := by rw [heq]
        rw [hK₁_card] at this
        nlinarith
      have hK₂_lt : K₂ < K := lt_of_le_of_ne hK₂_le fun heq ↦ by
        have : Nat.card K₂ = Nat.card K := by rw [heq]
        rw [hK₂_card] at this
        nlinarith
      have hK₁_norm : K₁.Normal := hK_lt_norm K₁ hK₁_lt
      have hK₂_norm : K₂.Normal := hK_lt_norm K₂ hK₂_lt
      have hcop_qat : Nat.Coprime qa t := (Nat.coprime_ordCompl hq Nat.card_pos.ne').pow_left _
      have hK_eq_sup : K = K₁ ⊔ K₂ := by
        refine (Subgroup.eq_of_le_of_card_ge (sup_le hK₁_le hK₂_le) ?_).symm
        have hinf : K₁ ⊓ K₂ = ⊥ :=
          (Subgroup.eq_bot_iff_card _).mpr <| Nat.eq_one_of_dvd_coprimes hcop_qat
            (hK₁_card ▸ Subgroup.card_dvd_of_le inf_le_left)
            (hK₂_card ▸ Subgroup.card_dvd_of_le inf_le_right)
        have h1 := card_sup_mul_card_inf_of_normal K₁ K₂
        rw [hinf, Subgroup.card_bot, mul_one, hK₁_card, hK₂_card, ← hord_eq] at h1
        exact h1.ge
      exact hK_nn (hK_eq_sup ▸ Subgroup.sup_normal K₁ K₂)
    have hcop_KR : Nat.Coprime (Nat.card K) (Nat.card (R : Subgroup G)) := by
      obtain ⟨a, ha⟩ := hK_isPGroup.exists_card_eq
      obtain ⟨c, hc⟩ := R.isPGroup.exists_card_eq
      rw [ha, hc]
      exact ((hq.coprime_iff_not_dvd.mpr fun h ↦
        hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp h).symm).pow_left a).pow_right c
    have hK_inf_R : (R : Subgroup G) ⊓ K = ⊥ :=
      (Subgroup.eq_bot_iff_card _).mpr <| Nat.eq_one_of_dvd_coprimes hcop_KR.symm
        (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)
    have hRK_card : Nat.card ((R : Subgroup G) ⊔ K : Subgroup G) =
        Nat.card (R : Subgroup G) * Nat.card K := by
      have h1 := card_sup_mul_card_inf_of_normal (R : Subgroup G) K
      rwa [hK_inf_R, Subgroup.card_bot, mul_one] at h1
    have hRK_norm : ((R : Subgroup G) ⊔ K).Normal := by
      refine hnorm_of_card_ne _ (fun hEq ↦ ?_) (fun hEq ↦ ?_)
      · rw [hRK_card, P.card_eq_multiplicity] at hEq
        have hqdvd : q ∣ p ^ (Nat.card G).factorization p :=
          hEq ▸ dvd_mul_of_dvd_right hq_dvd_K _
        exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd))
      · rw [hRK_card] at hEq
        have hR_gt : 1 < Nat.card (R : Subgroup G) :=
          (Subgroup.one_lt_card_iff_ne_bot _).mpr hR_ne_bot
        have hK_pos : 0 < Nat.card K := Nat.card_pos
        nlinarith
    obtain Q : Sylow q G := Classical.arbitrary ..
    have hQ_norm : (Q : Subgroup G).Normal :=
      normal_of_ne_of_two_nonnormal_orbits P hP_nn hall Q hqp
    have hK_le_Q : K ≤ (Q : Subgroup G) := by
      obtain ⟨Q', hKQ'⟩ := hK_isPGroup.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q Q'
      have hQ'_eq : (Q' : Subgroup G) = (Q : Subgroup G) := by
        rw [← hg]
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hQ_norm.conj_mem y hy g
        · intro hx
          refine ⟨g⁻¹ * x * g, hQ_norm.conj_mem' x hx g, ?_⟩
          change g * (g⁻¹ * x * g) * g⁻¹ = x; group
      exact hQ'_eq ▸ hKQ'
    have hRK_inf_Q : ((R : Subgroup G) ⊔ K) ⊓ (Q : Subgroup G) = K := by
      refine (Subgroup.eq_of_le_of_card_ge (le_inf le_sup_right hK_le_Q) ?_).symm
      have hdvd1 : Nat.card (((R : Subgroup G) ⊔ K) ⊓ (Q : Subgroup G) : Subgroup G) ∣
          Nat.card (R : Subgroup G) * Nat.card K :=
        hRK_card ▸ Subgroup.card_dvd_of_le inf_le_left
      have hcop_inf_R : Nat.Coprime
          (Nat.card (((R : Subgroup G) ⊔ K) ⊓ (Q : Subgroup G) : Subgroup G))
          (Nat.card (R : Subgroup G)) := by
        obtain ⟨a, ha⟩ := Q.isPGroup.exists_card_eq
        obtain ⟨c, hc⟩ := R.isPGroup.exists_card_eq
        have hQR_cop : Nat.Coprime (Nat.card (Q : Subgroup G)) (Nat.card (R : Subgroup G)) := by
          rw [ha, hc]
          exact ((hq.coprime_iff_not_dvd.mpr fun h ↦
            hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp h).symm).pow_left a).pow_right c
        exact hQR_cop.coprime_dvd_left (Subgroup.card_dvd_of_le inf_le_right)
      exact Nat.le_of_dvd Nat.card_pos (hcop_inf_R.dvd_of_dvd_mul_left hdvd1)
    exact hK_nn (hRK_inf_Q ▸ Subgroup.normal_inf_normal _ _)
  -- `M` is a `q`-group; show `⁅M, P⁆ ≤ L` for every proper nontrivial `L ⊴ G`, `L < M`.
  have hcomm_ne : ⁅M, (P : Subgroup G)⁆ ≠ ⊥ :=
    commutator_ne_bot_of_not_normal hM_sup_P hP_nn
  have hcomm_le_of_norm : ∀ L : Subgroup G, L.Normal → L ≠ ⊥ → L < M →
      ⁅M, (P : Subgroup G)⁆ ≤ L := fun L hL_norm hL_ne hL_lt ↦ by
    have hLP_gt : (P : Subgroup G) < L ⊔ (P : Subgroup G) :=
      lt_sup_of_disjoint_ne_bot hM_inf_P hL_lt.le hL_ne
    have hLP_norm : (L ⊔ (P : Subgroup G)).Normal := by
      refine hnorm_of_card_ne _ (card_lt_of_lt hLP_gt).ne' fun hEq ↦ ?_
      have hP_dvd : p ^ (Nat.card G).factorization p ∣ Nat.card K := by
        rw [← P.card_eq_multiplicity, ← hEq]
        exact Subgroup.card_dvd_of_le le_sup_right
      have hP1 : p ^ (Nat.card G).factorization p = 1 :=
        Nat.eq_one_of_dvd_coprimes (hK_cop.symm.pow_left _) dvd_rfl hP_dvd
      have : 1 < p ^ (Nat.card G).factorization p := one_lt_pow₀ hp.one_lt hP_pos.ne'
      omega
    exact commutator_le_of_sup_normal hM_inf_P hL_lt.le hLP_norm
  -- Show `frattini M = ⊥` using `commutator_eq_bot_of_conj_mem_frattini`.
  have hfrat_bot : frattini M = ⊥ := by
    by_contra hfrat_ne
    let Φ : Subgroup G := (frattini M).map M.subtype
    have hΦ_le : Φ ≤ M := Subgroup.map_subtype_le _
    have hΦ_ne_bot : Φ ≠ ⊥ := fun hbot ↦ hfrat_ne <| by
      rw [eq_bot_iff]
      intro x hx
      have : (x : G) ∈ Φ := ⟨x, hx, rfl⟩
      rw [hbot, Subgroup.mem_bot] at this
      exact Subtype.ext this
    have hΦ_lt : Φ < M := lt_of_le_of_ne hΦ_le fun heq ↦ by
      have htop : frattini M = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hxΦ : (x : G) ∈ Φ := by rw [heq]; exact x.2
        rcases hxΦ with ⟨y, hy, hyx⟩
        exact (Subtype.ext hyx) ▸ hy
      have hM_ne : M ≠ ⊥ := fun hbot ↦ hK_ne_bot (eq_bot_iff.mpr (hbot ▸ hK_le_M))
      have hM_gt : 1 < Nat.card M := (Subgroup.one_lt_card_iff_ne_bot M).mpr hM_ne
      have hM_nontriv : Nontrivial M := Finite.one_lt_card_iff_nontrivial.mp hM_gt
      obtain ⟨U, hU, _⟩ :=
        (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup M)).resolve_left bot_ne_top
      exact hU.ne_top (eq_top_iff.mpr (htop ▸ frattini_le_coatom hU))
    have hΦ_norm : Φ.Normal := by
      refine ⟨fun x hx g ↦ ?_⟩
      rcases hx with ⟨y, hy, rfl⟩
      let σ : MulAut M :=
        { toFun := fun z ↦ ⟨g * (z : G) * g⁻¹, hM_norm.conj_mem _ z.2 g⟩
          invFun := fun z ↦ ⟨g⁻¹ * (z : G) * g, hM_norm.conj_mem' _ z.2 g⟩
          left_inv := fun z ↦ Subtype.ext (by group)
          right_inv := fun z ↦ Subtype.ext (by group)
          map_mul' := fun z₁ z₂ ↦ Subtype.ext (by simp [mul_assoc]) }
      have hchar : (frattini M).map σ.toMonoidHom = frattini M :=
        hM_isPGroup.map_frattini_eq_of_surjective σ.surjective
      exact ⟨σ y, hchar ▸ ⟨y, hy, rfl⟩, rfl⟩
    have hcomm_le_Φ : ⁅M, (P : Subgroup G)⁆ ≤ Φ :=
      hcomm_le_of_norm Φ hΦ_norm hΦ_ne_bot hΦ_lt
    apply hcomm_ne
    refine commutator_eq_bot_of_conj_mem_frattini hp hq hqp.symm hM_isPGroup hb_ord hP_eq
      fun m ↦ ?_
    have h1 : ⁅b, (m : G)⁆ ∈ Φ := by
      rw [← commutatorElement_inv]
      exact inv_mem (hcomm_le_Φ (Subgroup.commutator_mem_commutator m.2 hbP))
    rcases h1 with ⟨y, hy, hy_eq⟩
    have hmy : (⟨b * (m : G) * b⁻¹, hM_norm.conj_mem _ m.2 b⟩ : M) * m⁻¹ = y := by
      apply Subtype.ext
      change b * (m : G) * b⁻¹ * (m : G)⁻¹ = (y : G)
      rw [← commutatorElement_def]
      exact hy_eq.symm
    rwa [hmy]
  -- Thus `M` is elementary abelian: commutative and of exponent dividing `q`.
  obtain ⟨hM_comm, hM_exp_sub⟩ := hM_isPGroup.frattini_eq_bot_iff.mp hfrat_bot
  have hM_exp : ∀ x ∈ M, x ^ q = 1 := fun x hx ↦ congrArg Subtype.val (hM_exp_sub ⟨x, hx⟩)
  obtain ⟨hsplit_sup, hsplit_inf⟩ :=
    commutator_sup_centralizer_of_elemAbelian hp hq hqp.symm hM_exp hbP hP_eq hbp_comm_M
  -- Show `M ⊓ centralizer {b}` is normal in `G`.
  have hCM_norm : (M ⊓ Subgroup.centralizer {b}).Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hM_sup_P]
    refine sup_le ?_ ?_
    · intro m hm
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · rintro ⟨hxM, hxC⟩
        have hc : m * x = x * m :=
          congrArg Subtype.val (hM_comm.is_comm.comm ⟨m, hm⟩ ⟨x, hxM⟩)
        rw [hc, mul_inv_cancel_right]; exact ⟨hxM, hxC⟩
      · rintro ⟨hmxM, hmxC⟩
        have hxM : x ∈ M := by
          have := M.mul_mem (M.mul_mem (inv_mem hm) hmxM) hm
          simpa [mul_assoc] using this
        have hc : m * x = x * m :=
          congrArg Subtype.val (hM_comm.is_comm.comm ⟨m, hm⟩ ⟨x, hxM⟩)
        rw [hc, mul_inv_cancel_right] at hmxC
        exact ⟨hxM, hmxC⟩
    · intro h hh
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hP_eq ▸ hh)
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · rintro ⟨hxM, hxC⟩
        have hbx : Commute b x := hxC b (Set.mem_singleton b)
        rw [(hbx.zpow_left z).eq, mul_inv_cancel_right]
        exact ⟨hxM, hxC⟩
      · rintro ⟨hbxM, hbxC⟩
        have hbx : Commute b (b ^ z * x * (b ^ z)⁻¹) := hbxC b (Set.mem_singleton b)
        have hcomm :
            b ^ z * (b ^ z * x * (b ^ z)⁻¹) * (b ^ z)⁻¹ = b ^ z * x * (b ^ z)⁻¹ := by
          rw [(hbx.zpow_left z).eq, mul_inv_cancel_right]
        have hx_eq : b ^ z * x * (b ^ z)⁻¹ = x := by
          have := congrArg (fun y ↦ (b ^ z)⁻¹ * y * b ^ z) hcomm
          simpa [mul_assoc] using this
        rw [hx_eq] at hbxM hbxC
        exact ⟨hbxM, hbxC⟩
  -- `M` has NO proper nontrivial `G`-normal subgroup!
  have hcomm_le_M : ⁅M, (P : Subgroup G)⁆ ≤ M := le_trans le_sup_left hsplit_sup.le
  have hM_no_norm : ∀ L : Subgroup G, L.Normal → L ≤ M → L = ⊥ ∨ L = M := by
    intro L hL_norm hLM
    by_contra h
    push Not at h
    have hL_lt : L < M := lt_of_le_of_ne hLM h.2
    have hcomm_le_L : ⁅M, (P : Subgroup G)⁆ ≤ L := hcomm_le_of_norm L hL_norm h.1 hL_lt
    by_cases hCM_bot : M ⊓ Subgroup.centralizer {b} = ⊥
    · have hcomm_eq_M : ⁅M, (P : Subgroup G)⁆ = M := by
        simpa [hCM_bot] using hsplit_sup
      exact hL_lt.not_ge (hcomm_eq_M ▸ hcomm_le_L)
    · have hCM_lt : M ⊓ Subgroup.centralizer {b} < M := lt_of_le_of_ne inf_le_left fun heq ↦ by
        have h1 : ⁅M, (P : Subgroup G)⁆ ⊓ M = ⊥ := by
          calc ⁅M, (P : Subgroup G)⁆ ⊓ M
              = ⁅M, (P : Subgroup G)⁆ ⊓ (M ⊓ Subgroup.centralizer {b}) := by rw [heq]
            _ = ⊥ := hsplit_inf
        rw [inf_of_le_left hcomm_le_M] at h1
        exact hcomm_ne h1
      have hcomm_le_CM : ⁅M, (P : Subgroup G)⁆ ≤ M ⊓ Subgroup.centralizer {b} :=
        hcomm_le_of_norm _ hCM_norm hCM_bot hCM_lt
      exact hcomm_ne (eq_bot_iff.mpr (hsplit_inf ▸ le_inf le_rfl hcomm_le_CM))
  exact ⟨q, hq, hqp, hM_isPGroup, hM_comm, hM_no_norm, hcomm_ne, hsplit_sup, hsplit_inf,
    hfrat_bot, hCM_norm⟩

/-- **Case A of Mousavi's non-nilpotent theorem**: `G = M ⋊ P` where `P` is a non-normal Sylow
`p`-subgroup, `M ⊴ G` is the Hall `p'`-subgroup, and the second non-normal orbit representative
`K` lies inside `M`. Then `G ≃* alternatingGroup (Fin 4)`. -/
lemma mousavi_caseA [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hP_nn : ¬ (P : Subgroup G).Normal) {M K : Subgroup G} [hM_norm : M.Normal]
    (hM_cop : Nat.Coprime (Nat.card M) p) (hM_inf_P : M ⊓ (P : Subgroup G) = ⊥)
    (hM_sup_P : M ⊔ (P : Subgroup G) = ⊤)
    (hG_card : Nat.card G = Nat.card M * Nat.card (P : Subgroup G))
    (hK_nn : ¬ K.Normal) (hK_le_M : K ≤ M)
    (hall : ∀ H : Subgroup G, ¬ H.Normal →
      H ∈ MulAction.orbit (ConjAct G) (P : Subgroup G) ∨
      H ∈ MulAction.orbit (ConjAct G) K) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  have hp : p.Prime := Fact.out
  have hP_pos : 0 < (Nat.card G).factorization p := by
    by_contra h0
    have h0' : (Nat.card G).factorization p = 0 := by omega
    have hbot : (P : Subgroup G) = ⊥ :=
      (Subgroup.eq_bot_iff_card _).mpr (by rw [P.card_eq_multiplicity, h0', pow_zero])
    exact hP_nn (hbot ▸ Subgroup.normal_bot)
  have hK_cop : Nat.Coprime (Nat.card K) p :=
    hM_cop.coprime_dvd_left (Subgroup.card_dvd_of_le hK_le_M)
  have hK_ne_bot : K ≠ ⊥ := fun h ↦ hK_nn (h ▸ Subgroup.normal_bot)
  have hnorm_of_card_ne := fun H ↦ normal_of_card_ne_two_orbits (H := H) hall
  have hP_lt_norm : ∀ H : Subgroup G, H < (P : Subgroup G) → H.Normal := fun H hH ↦ by
    refine hnorm_of_card_ne H (card_lt_of_lt hH).ne fun hEq ↦ ?_
    have hH_dvd : Nat.card H ∣ p ^ (Nat.card G).factorization p :=
      P.card_eq_multiplicity ▸ Subgroup.card_dvd_of_le hH.le
    rw [hEq] at hH_dvd
    have hK1 : Nat.card K = 1 :=
      Nat.eq_one_of_dvd_coprimes (hK_cop.pow_right _) dvd_rfl hH_dvd
    have hK_gt : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK_ne_bot
    omega
  have hP_cyc : IsCyclic (P : Subgroup G) := isCyclic_of_forall_lt_normal hP_nn hP_lt_norm
  obtain ⟨b, P₀, hbP, hb_ord, hP_eq, hP₀_eq, hP₀_lt, hP₀_card, _⟩ :=
    exists_unique_maximal_of_isCyclic_prime_pow hp hP_pos hP_cyc P.card_eq_multiplicity
  have hP₀_norm : P₀.Normal := hP_lt_norm P₀ hP₀_lt
  obtain ⟨q, hq, hqp, hM_isPGroup, hM_comm, hM_no_norm, hcomm_ne, hsplit_sup, hsplit_inf,
      hfrat_bot, hCM_norm⟩ :=
    mousavi_caseA_elemAbelian P hP_nn hM_cop hM_inf_P hM_sup_P hG_card hK_nn hK_le_M hall
      hP_pos hbP hb_ord hP_eq hP₀_eq hP₀_lt hP₀_norm
  have : Fact q.Prime := ⟨hq⟩
  have hcomm_le_M : ⁅M, (P : Subgroup G)⁆ ≤ M := le_trans le_sup_left hsplit_sup.le
  -- Therefore EVERY proper nontrivial subgroup of `M` lies in `orbit K`!
  have hM_sub_card : ∀ S : Subgroup G, S ≠ ⊥ → S < M → Nat.card S = Nat.card K := by
    intro S hS_ne hS_lt
    have hS_nn : ¬ S.Normal := fun hN ↦ by
      rcases hM_no_norm S hN hS_lt.le with rfl | rfl
      · exact hS_ne rfl
      · exact hS_lt.ne rfl
    have hS_not_P : S ∉ MulAction.orbit (ConjAct G) (P : Subgroup G) := fun ho ↦ by
      have hEq := natCard_eq_of_mem_orbit ho
      have hS_cop : Nat.Coprime (Nat.card S) p :=
        hM_cop.coprime_dvd_left (Subgroup.card_dvd_of_le hS_lt.le)
      rw [hEq, P.card_eq_multiplicity] at hS_cop
      exact hp.not_dvd_one (hS_cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p hP_pos.ne') dvd_rfl)
    exact natCard_eq_of_mem_orbit ((hall S hS_nn).resolve_left hS_not_P)
  obtain ⟨d, hd_card⟩ := hM_isPGroup.exists_card_eq
  have hd_eq_two : d = 2 := by
    by_contra hd_ne
    by_cases hd_le1 : d ≤ 1
    · interval_cases d
      · rw [pow_zero] at hd_card
        have hM_bot : M = ⊥ := (Subgroup.eq_bot_iff_card M).mpr hd_card
        exact hK_ne_bot (eq_bot_iff.mpr (hM_bot ▸ hK_le_M))
      · rw [pow_one] at hd_card
        have hK_eq_M : K = M := by
          rcases (Nat.dvd_prime hq).mp (hd_card ▸ Subgroup.card_dvd_of_le hK_le_M) with h1 | hq'
          · exact absurd ((Subgroup.eq_bot_iff_card K).mpr h1) hK_ne_bot
          · exact Subgroup.eq_of_le_of_card_ge hK_le_M (by rw [hq', hd_card])
        exact hK_nn (hK_eq_M ▸ hM_norm)
    · have hd_ge3 : 3 ≤ d := by omega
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
      have hT₁_ne : T₁ ≠ ⊥ :=
        (Subgroup.one_lt_card_iff_ne_bot T₁).mp (hT₁_card ▸ hq.one_lt)
      have hT₂_ne : T₂ ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot T₂).mp <| by
        rw [hT₂_card]; exact one_lt_pow₀ hq.one_lt (by decide)
      have hT₁_lt : T₁ < M := lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦ by
        have h1 : Nat.card T₁ = Nat.card M := by rw [heq]
        rw [hT₁_card, hd_card] at h1
        have h1' : q ^ 1 = q ^ d := by simpa [pow_one] using h1
        have := Nat.pow_right_injective hq.two_le h1'
        omega
      have hT₂_lt : T₂ < M := lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦ by
        have h1 : Nat.card T₂ = Nat.card M := by rw [heq]
        rw [hT₂_card, hd_card] at h1
        have := Nat.pow_right_injective hq.two_le h1
        omega
      have hEq : q = q ^ 2 :=
        hT₁_card.symm.trans ((hM_sub_card T₁ hT₁_ne hT₁_lt).trans
          ((hM_sub_card T₂ hT₂_ne hT₂_lt).symm.trans hT₂_card))
      have : 1 < q := hq.one_lt
      nlinarith
  subst hd_eq_two
  have hM_rank : Group.rank M = 2 := by
    have h1 := hM_isPGroup.natCard_quotient_frattini_eq_pow_rank
    rw [hfrat_bot, Nat.card_congr (QuotientGroup.quotientBot (G := M)).toEquiv, hd_card] at h1
    exact (Nat.pow_right_injective hq.two_le h1).symm
  have hcoatoms_card : Nat.card {U : Subgroup M | IsCoatom U} = q + 1 := by
    rw [hM_isPGroup.natCard_isCoatom_eq_geom_sum, hM_rank]
    simp [Finset.sum_range_succ, add_comm]
  have hK_card : Nat.card K = q := by
    obtain ⟨S₁, hS₁_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := M) q (n := 1)
      (by rw [hd_card]; exact pow_dvd_pow q (by omega))
    let T₁ := S₁.map M.subtype
    have hT₁_card : Nat.card T₁ = q := by
      rw [Subgroup.card_map_of_injective M.subtype_injective, hS₁_card, pow_one]
    have hT₁_ne : T₁ ≠ ⊥ :=
      (Subgroup.one_lt_card_iff_ne_bot T₁).mp (hT₁_card ▸ hq.one_lt)
    have hT₁_lt : T₁ < M := lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦ by
      have h1 : Nat.card T₁ = Nat.card M := by rw [heq]
      rw [hT₁_card, hd_card] at h1; have : 1 < q := hq.one_lt; nlinarith
    exact (hM_sub_card T₁ hT₁_ne hT₁_lt).symm.trans hT₁_card
  have hMP₀_le_normK : M ⊔ P₀ ≤ Subgroup.normalizer K := by
    refine sup_le ?_ ?_
    · intro m hm
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        have hc : m * x = x * m :=
          congrArg Subtype.val (hM_comm.is_comm.comm ⟨m, hm⟩ ⟨x, hK_le_M hx⟩)
        rw [hc, mul_inv_cancel_right]; exact hx
      · intro hmx
        have hxM : x ∈ M := by
          have := M.mul_mem (M.mul_mem (inv_mem hm) (hK_le_M hmx)) hm
          simpa [mul_assoc] using this
        have hc : m * x = x * m :=
          congrArg Subtype.val (hM_comm.is_comm.comm ⟨m, hm⟩ ⟨x, hxM⟩)
        rwa [hc, mul_inv_cancel_right] at hmx
    · intro y hy
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        have hc := commute_of_normal_disjoint
          (eq_bot_iff.mpr ((inf_le_inf_left M hP₀_lt.le).trans hM_inf_P.le)) hy (hK_le_M hx)
        rw [hc.eq, mul_inv_cancel_right]; exact hx
      · intro hyx
        have hxM : x ∈ M := by
          have := hM_norm.conj_mem' _ (hK_le_M hyx) y
          simpa [mul_assoc] using this
        have hc := commute_of_normal_disjoint
          (eq_bot_iff.mpr ((inf_le_inf_left M hP₀_lt.le).trans hM_inf_P.le)) hy hxM
        rwa [hc.eq, mul_inv_cancel_right] at hyx
  have hMP₀_idx : (M ⊔ P₀).index = p := by
    set m := (Nat.card G).factorization p
    have hinf : M ⊓ P₀ = ⊥ :=
      eq_bot_iff.mpr ((inf_le_inf_left M hP₀_lt.le).trans hM_inf_P.le)
    have hcard_MP₀ : Nat.card (M ⊔ P₀ : Subgroup G) = Nat.card M * p ^ (m - 1) := by
      have h1 := card_sup_mul_card_inf_of_normal M P₀
      rwa [hinf, Subgroup.card_bot, mul_one, hP₀_card] at h1
    have hmul : (M ⊔ P₀).index * (Nat.card M * p ^ (m - 1)) = Nat.card M * p ^ m := by
      have h1 := (M ⊔ P₀).index_mul_card
      rw [hcard_MP₀, hG_card, P.card_eq_multiplicity] at h1
      exact h1
    have hpn : p ^ m = p ^ (m - 1) * p := by
      rw [← pow_succ]; congr 1; omega
    have hmul' : (M ⊔ P₀).index * (Nat.card M * p ^ (m - 1)) =
        p * (Nat.card M * p ^ (m - 1)) := by
      rw [hmul, hpn]; ring
    have hpos : 0 < Nat.card M * p ^ (m - 1) := mul_pos Nat.card_pos (pow_pos hp.pos _)
    exact Nat.mul_right_cancel hpos hmul'
  have hnormK_idx : (Subgroup.normalizer (K : Set G)).index = p := by
    have hdvd : (Subgroup.normalizer (K : Set G)).index ∣ p :=
      hMP₀_idx ▸ Subgroup.index_dvd_of_le hMP₀_le_normK
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
    · exact absurd (Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp h1)) hK_nn
    · exact hp_eq
  have horbK_card : Nat.card (MulAction.orbit (ConjAct G) K) = p := by
    let eOrb : MulAction.orbit (ConjAct G) K ≃ ConjAct G ⧸ MulAction.stabilizer (ConjAct G) K :=
      MulAction.orbitEquivQuotientStabilizer (ConjAct G) K
    rw [Nat.card_congr eOrb, ← Subgroup.index_eq_card]
    have hstab : MulAction.stabilizer (ConjAct G) K =
        (Subgroup.normalizer (K : Set G)).comap (ConjAct.ofConjAct (G := G)).toMonoidHom := by
      ext g
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_comap]
      change g • K = K ↔ ConjAct.ofConjAct g ∈ Subgroup.normalizer (K : Set G)
      rw [Subgroup.mem_normalizer_iff]
      constructor
      · intro hg x
        have h1 := SetLike.ext_iff.mp hg (ConjAct.ofConjAct g * x * (ConjAct.ofConjAct g)⁻¹)
        rw [← ConjAct.toConjAct_ofConjAct g, mem_toConjAct_smul_iff] at h1
        simpa [mul_assoc] using h1
      · intro ha
        ext x
        rw [← ConjAct.toConjAct_ofConjAct g, mem_toConjAct_smul_iff]
        have h1 := ha ((ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g)
        simpa [mul_assoc] using h1
    rw [hstab, Subgroup.index_comap_of_surjective _ ConjAct.ofConjAct.surjective, hnormK_idx]
  have hp_eq_q_add_one : p = q + 1 := by
    let f : {U : Subgroup M | IsCoatom U} → MulAction.orbit (ConjAct G) K := fun ⟨U, hU⟩ ↦
      ⟨U.map M.subtype, by
        have hU_card : Nat.card U = q := by
          have h1 := (hM_isPGroup.normal_and_index_eq_prime_of_isCoatom hU).2
          have h2 := U.index_mul_card
          rw [h1, hd_card, sq] at h2
          exact Nat.mul_left_cancel hq.pos h2
        have hUm_card : Nat.card (U.map M.subtype) = q := by
          rw [Subgroup.card_map_of_injective M.subtype_injective, hU_card]
        have hUm_ne : U.map M.subtype ≠ ⊥ :=
          (Subgroup.one_lt_card_iff_ne_bot _).mp (hUm_card ▸ hq.one_lt)
        have hUm_lt : U.map M.subtype < M :=
          lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦ by
            have : Nat.card (U.map M.subtype) = Nat.card M := by rw [heq]
            rw [hUm_card, hd_card] at this; have : 1 < q := hq.one_lt; nlinarith
        have hUm_nn : ¬ (U.map M.subtype).Normal := fun hN ↦ by
          rcases hM_no_norm _ hN hUm_lt.le with hbot | htop
          · exact hUm_ne hbot
          · exact hUm_lt.ne htop
        have hUm_not_P : U.map M.subtype ∉ MulAction.orbit (ConjAct G) (P : Subgroup G) :=
          fun ho ↦ by
            have hEq := natCard_eq_of_mem_orbit ho
            rw [hUm_card, P.card_eq_multiplicity] at hEq
            have hdvd : q ∣ p ^ (Nat.card G).factorization p := by rw [← hEq]
            exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))
        exact (hall _ hUm_nn).resolve_left hUm_not_P⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun ⟨U₁, _⟩ ⟨U₂, _⟩ hEq ↦ ?_, fun ⟨H, hH_orb⟩ ↦ ?_⟩
      · have h1 : U₁.map M.subtype = U₂.map M.subtype := congrArg Subtype.val hEq
        exact Subtype.ext (Subgroup.map_injective M.subtype_injective h1)
      · have hH_le_M : H ≤ M := by
          rcases hH_orb with ⟨g, rfl⟩
          intro x hx
          rw [← ConjAct.toConjAct_ofConjAct g, mem_toConjAct_smul_iff] at hx
          simpa [mul_assoc] using hM_norm.conj_mem _ (hK_le_M hx) (ConjAct.ofConjAct g)
        have hH_card : Nat.card H = q := (natCard_eq_of_mem_orbit hH_orb).trans hK_card
        let U : Subgroup M := H.subgroupOf M
        have hU_card : Nat.card U = q := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH_le_M).toEquiv, hH_card]
        have hU_idx : U.index = q := by
          have h1 := U.index_mul_card
          rw [hU_card, hd_card, sq] at h1
          exact Nat.mul_right_cancel hq.pos h1
        have hU_coat : IsCoatom U :=
          Subgroup.isCoatom_of_index_prime (by rw [hU_idx]; exact hq)
        refine ⟨⟨U, hU_coat⟩, Subtype.ext ?_⟩
        exact Subgroup.map_subgroupOf_eq_of_le hH_le_M
    rw [← horbK_card, ← hcoatoms_card]
    exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm
  have hq_eq_two : q = 2 := by
    rcases hq.eq_two_or_odd with rfl | hq_odd
    · rfl
    · exfalso
      have hp_even : 2 ∣ p := by omega
      have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hp_even).symm
      have : 2 ≤ q := hq.two_le
      omega
  have hp_eq_three : p = 3 := by omega
  have hn_eq_one : (Nat.card G).factorization p = 1 := by
    by_contra hn_ne
    have hn_ge2 : 2 ≤ (Nat.card G).factorization p := by omega
    have hP₀_ne_bot : P₀ ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot P₀).mp <| by
      rw [hP₀_card]; exact one_lt_pow₀ hp.one_lt (by omega)
    have hK_inf_P₀ : K ⊓ P₀ = ⊥ :=
      eq_bot_iff.mpr ((inf_le_inf hK_le_M hP₀_lt.le).trans hM_inf_P.le)
    have hKP₀_card : Nat.card (K ⊔ P₀ : Subgroup G) = Nat.card K * Nat.card P₀ := by
      have h1 := card_sup_mul_card_inf_of_normal P₀ K
      rw [sup_comm, inf_comm, hK_inf_P₀, Subgroup.card_bot, mul_one, mul_comm] at h1
      exact h1
    have hKP₀_norm : (K ⊔ P₀).Normal := by
      refine hnorm_of_card_ne _ (fun hEq ↦ ?_) (fun hEq ↦ ?_)
      · rw [hKP₀_card, hK_card, P.card_eq_multiplicity] at hEq
        have hqdvd : q ∣ p ^ (Nat.card G).factorization p := hEq ▸ dvd_mul_right q _
        exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd))
      · rw [hKP₀_card] at hEq
        have hP₀_gt : 1 < Nat.card P₀ := (Subgroup.one_lt_card_iff_ne_bot P₀).mpr hP₀_ne_bot
        have hK_pos : 0 < Nat.card K := Nat.card_pos
        nlinarith
    have hmod : M ⊓ (K ⊔ P₀) = K := by
      refine le_antisymm ?_ (le_inf hK_le_M le_sup_left)
      intro x ⟨hxM, hxKP₀⟩
      have hx_mul : x ∈ (K : Set G) * (P₀ : Set G) := by
        rw [← Subgroup.mul_normal K P₀]; exact hxKP₀
      rcases Set.mem_mul.mp hx_mul with ⟨k, hkK, y, hyP₀, rfl⟩
      have hyM : y ∈ M := by
        have := M.mul_mem (M.inv_mem (hK_le_M hkK)) hxM
        simpa [mul_assoc] using this
      have hy_bot : y ∈ M ⊓ P₀ := ⟨hyM, hyP₀⟩
      have hM_inf_P₀ : M ⊓ P₀ = ⊥ :=
        eq_bot_iff.mpr ((inf_le_inf_left M hP₀_lt.le).trans hM_inf_P.le)
      rw [hM_inf_P₀, Subgroup.mem_bot] at hy_bot
      simpa [hy_bot] using hkK
    exact hK_nn (hmod ▸ Subgroup.normal_inf_normal _ _)
  have hG_twelve : Nat.card G = 12 := by
    rw [hG_card, hd_card, P.card_eq_multiplicity, hn_eq_one, pow_one, hq_eq_two, hp_eq_three]
    norm_num
  have hnormP_eq_P : Subgroup.normalizer (P : Subgroup G) = (P : Subgroup G) := by
    have hM_inf_normP_le : M ⊓ Subgroup.normalizer (P : Subgroup G) ≤
        M ⊓ Subgroup.centralizer {b} := by
      intro x ⟨hxM, hxN⟩
      refine ⟨hxM, ?_⟩
      change x ∈ Subgroup.centralizer {b}
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy; subst hy
      have hcomm_mem : ⁅x, y⁆ ∈ M ⊓ (P : Subgroup G) := by
        refine ⟨?_, ?_⟩
        · have heq : ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹) := by rw [commutatorElement_def]; group
          exact heq ▸ M.mul_mem hxM (hM_norm.conj_mem _ (M.inv_mem hxM) y)
        · have heq : ⁅x, y⁆ = (x * y * x⁻¹) * y⁻¹ := by rw [commutatorElement_def]
          have hxb : x * y * x⁻¹ ∈ (P : Subgroup G) :=
            (Subgroup.mem_normalizer_iff.mp hxN y).mp hbP
          exact heq ▸ (P : Subgroup G).mul_mem hxb (inv_mem hbP)
      rw [hM_inf_P, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hcomm_mem
      exact hcomm_mem.symm.eq
    have hCM_bot : M ⊓ Subgroup.centralizer {b} = ⊥ := by
      rcases hM_no_norm _ hCM_norm inf_le_left with hbot | htop
      · exact hbot
      · exfalso
        have h1 : ⁅M, (P : Subgroup G)⁆ ⊓ M = ⊥ := by
          calc ⁅M, (P : Subgroup G)⁆ ⊓ M
              = ⁅M, (P : Subgroup G)⁆ ⊓ (M ⊓ Subgroup.centralizer {b}) := by rw [htop]
            _ = ⊥ := hsplit_inf
        rw [inf_of_le_left hcomm_le_M] at h1
        exact hcomm_ne h1
    have hinf_bot : M ⊓ Subgroup.normalizer (P : Subgroup G) = ⊥ :=
      eq_bot_iff.mpr (hCM_bot ▸ hM_inf_normP_le)
    refine le_antisymm ?_ Subgroup.le_normalizer
    intro x hxN
    have hx_mul : x ∈ ((P : Subgroup G) : Set G) * (M : Set G) := by
      rw [← Subgroup.mul_normal (P : Subgroup G) M, sup_comm, hM_sup_P]
      trivial
    rcases Set.mem_mul.mp hx_mul with ⟨y, hyP, m, hmM, rfl⟩
    have hyP' : y ∈ (P : Subgroup G) := hyP
    have hmN : m ∈ Subgroup.normalizer ((P : Subgroup G) : Set G) := by
      have hyN : y ∈ Subgroup.normalizer ((P : Subgroup G) : Set G) :=
        Subgroup.le_normalizer hyP'
      have hxN' : y * m ∈ Subgroup.normalizer ((P : Subgroup G) : Set G) := hxN
      have := (Subgroup.normalizer ((P : Subgroup G) : Set G)).mul_mem (inv_mem hyN) hxN'
      simpa [mul_assoc] using this
    have hm_bot : m ∈ M ⊓ Subgroup.normalizer (P : Subgroup G) := ⟨hmM, hmN⟩
    rw [hinf_bot, Subgroup.mem_bot] at hm_bot
    simpa [hm_bot] using hyP'
  subst hp_eq_three
  exact exists_mulEquiv_alternatingGroup_four hG_twelve P hnormP_eq_P

/-- **Case B of Mousavi's non-nilpotent theorem**: `G = M ⋊ P` where `P` is a non-normal Sylow
`p`-subgroup, `M ⊴ G` is the Hall `p'`-subgroup, and the second non-normal orbit representative
`K` is a proper subgroup of `P`. Then `G ≃* SplitMetacyclicGroup q (p ^ n) u hu` with `n ≥ 2`
and `orderOf u = p ^ 2`. -/
lemma mousavi_caseB [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hP_nn : ¬ (P : Subgroup G).Normal) {M K : Subgroup G} [hM_norm : M.Normal]
    (hM_cop : Nat.Coprime (Nat.card M) p) (hM_inf_P : M ⊓ (P : Subgroup G) = ⊥)
    (hM_sup_P : M ⊔ (P : Subgroup G) = ⊤)
    (hG_card : Nat.card G = Nat.card M * Nat.card (P : Subgroup G))
    (hK_nn : ¬ K.Normal) (hK_lt_P : K < (P : Subgroup G))
    (hall : ∀ H : Subgroup G, ¬ H.Normal →
      H ∈ MulAction.orbit (ConjAct G) (P : Subgroup G) ∨
      H ∈ MulAction.orbit (ConjAct G) K) :
    ∃ (q n : ℕ), q.Prime ∧ 2 ≤ n ∧ ∃ (u : (ZMod q)ˣ), orderOf u = p ^ 2 ∧
      ∃ (hu : u ^ (p ^ n) = 1), Nonempty (G ≃* SplitMetacyclicGroup q (p ^ n) u hu) := by
  have hp : p.Prime := Fact.out
  have hP_pos : 0 < (Nat.card G).factorization p := by
    by_contra h0
    have h0' : (Nat.card G).factorization p = 0 := by omega
    have hbot : (P : Subgroup G) = ⊥ :=
      (Subgroup.eq_bot_iff_card _).mpr (by rw [P.card_eq_multiplicity, h0', pow_zero])
    exact hP_nn (hbot ▸ Subgroup.normal_bot)
  have hnorm_of_card_ne := fun H ↦ normal_of_card_ne_two_orbits (H := H) hall
  -- `P` has at most one coatom (maximal subgroup).
  have hP_isP : IsPGroup p (P : Subgroup G) := P.isPGroup
  have : IsNilpotent (P : Subgroup G) := hP_isP.isNilpotent
  have hmax_unique :
      ∀ (U₁ U₂ : Subgroup P), IsCoatom U₁ → IsCoatom U₂ → U₁ = U₂ := by
    intro U₁ U₂ hU₁ hU₂
    by_contra hne
    have hconj_eq_of_normP : ∀ (A B : Subgroup P), A.Normal → B.Normal →
        B.map (P : Subgroup G).subtype ∈
          MulAction.orbit (ConjAct G) (A.map (P : Subgroup G).subtype) → A = B := by
      rintro A B hAn hBn ⟨g, hg⟩
      have hg' : g • (A.map (P : Subgroup G).subtype) = B.map (P : Subgroup G).subtype := hg
      have hg_mem' : ConjAct.ofConjAct g ∈ ((M : Set G) * ((P : Subgroup G) : Set G)) := by
        have h1 : ((M ⊔ (P : Subgroup G) : Subgroup G) : Set G) =
            (M : Set G) * ((P : Subgroup G) : Set G) := by
          rw [sup_comm, Subgroup.mul_normal (P : Subgroup G) M]
          ext z
          simp only [Set.mem_mul, SetLike.mem_coe]
          constructor
          · rintro ⟨y, hyP, m, hmM, rfl⟩
            exact ⟨y * m * y⁻¹, hM_norm.conj_mem m hmM y, y, hyP, by group⟩
          · rintro ⟨m, hmM, y, hyP, rfl⟩
            exact ⟨y, hyP, y⁻¹ * m * y, hM_norm.conj_mem' m hmM y, by group⟩
        rw [← h1, hM_sup_P]; exact Subgroup.mem_top _
      rcases Set.mem_mul.mp hg_mem' with ⟨m, hmM, y, hyP, hmy⟩
      have hAB : ∀ x : P, x ∈ A →
          (m * (x : G) * m⁻¹) ∈ B.map (P : Subgroup G).subtype := by
        intro x hxA
        have hx' : (⟨y⁻¹, inv_mem hyP⟩ * x * ⟨y, hyP⟩ : P) ∈ A :=
          hAn.conj_mem' x hxA ⟨y, hyP⟩
        have hmem_orb : ConjAct.ofConjAct g * (y⁻¹ * (x : G) * y) *
            (ConjAct.ofConjAct g)⁻¹ ∈
            ConjAct.toConjAct (ConjAct.ofConjAct g) • (A.map (P : Subgroup G).subtype) := by
          rw [mem_toConjAct_smul_iff]
          simpa [mul_assoc] using
            (⟨_, hx', rfl⟩ : y⁻¹ * (x : G) * y ∈ A.map (P : Subgroup G).subtype)
        rw [ConjAct.toConjAct_ofConjAct, hg'] at hmem_orb
        have hrew : ConjAct.ofConjAct g * (y⁻¹ * (x : G) * y) * (ConjAct.ofConjAct g)⁻¹ =
            m * (x : G) * m⁻¹ := by rw [← hmy]; group
        rwa [hrew] at hmem_orb
      have hA_le_B : A ≤ B := fun x hxA ↦ by
        have hmxB := hAB x hxA
        have hmxP : m * (x : G) * m⁻¹ ∈ (P : Subgroup G) := Subgroup.map_subtype_le _ hmxB
        have hcomm_mem : ⁅m, (x : G)⁆ ∈ M ⊓ (P : Subgroup G) := by
          refine ⟨?_, ?_⟩
          · have heq : ⁅m, (x : G)⁆ = m * ((x : G) * m⁻¹ * (x : G)⁻¹) := by
              rw [commutatorElement_def]; group
            exact heq ▸ M.mul_mem hmM (hM_norm.conj_mem _ (inv_mem hmM) (x : G))
          · have heq : ⁅m, (x : G)⁆ = (m * (x : G) * m⁻¹) * (x : G)⁻¹ := by
              rw [commutatorElement_def]
            exact heq ▸ (P : Subgroup G).mul_mem hmxP (inv_mem x.2)
        rw [hM_inf_P, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hcomm_mem
        have hmx_eq : m * (x : G) * m⁻¹ = (x : G) := by rw [hcomm_mem.eq, mul_inv_cancel_right]
        rw [hmx_eq] at hmxB
        rcases hmxB with ⟨z, hzB, hzx⟩
        exact (Subtype.ext hzx) ▸ hzB
      have hcard_eq : Nat.card A = Nat.card B := by
        have h1 := natCard_eq_of_mem_orbit (MulAction.mem_orbit (A.map (P : Subgroup G).subtype) g)
        rw [hg', Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective,
          Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective] at h1
        exact h1.symm
      exact Subgroup.eq_of_le_of_card_ge hA_le_B hcard_eq.ge
    have hrank_ge2 : 2 ≤ Group.rank (P : Subgroup G) := by
      by_contra hlt
      have hcyc : IsCyclic (P : Subgroup G) := Group.isCyclic_iff_rank_le_one.mpr (by omega)
      obtain ⟨_, P₀, _, _, _, _, _, hP₀_card, hmax'⟩ :=
        exists_unique_maximal_of_isCyclic_prime_pow hp hP_pos hcyc P.card_eq_multiplicity
      have hcoat_eq : ∀ U : Subgroup P, IsCoatom U → U.map (P : Subgroup G).subtype = P₀ := by
        intro U hU
        have hUm_lt : U.map (P : Subgroup G).subtype < (P : Subgroup G) :=
          lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦ by
            apply hU.ne_top
            rw [eq_top_iff]; intro x _
            have hx : (x : G) ∈ U.map (P : Subgroup G).subtype := by rw [heq]; exact x.2
            rcases hx with ⟨y, hy, hyx⟩
            exact (Subtype.ext hyx) ▸ hy
        have hcard_Um : Nat.card (U.map (P : Subgroup G).subtype) =
            p ^ ((Nat.card G).factorization p - 1) := by
          rw [Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective]
          have h1 := (hP_isP.normal_and_index_eq_prime_of_isCoatom hU).2
          have h2 := U.index_mul_card
          rw [h1, P.card_eq_multiplicity] at h2
          have hpn : p ^ (Nat.card G).factorization p =
              p * p ^ ((Nat.card G).factorization p - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [hpn] at h2
          exact Nat.mul_left_cancel hp.pos h2
        exact Subgroup.eq_of_le_of_card_ge (hmax' _ hUm_lt) (by rw [hcard_Um, hP₀_card])
      exact hne (Subgroup.map_injective (P : Subgroup G).subtype_injective
        ((hcoat_eq U₁ hU₁).trans (hcoat_eq U₂ hU₂).symm))
    have hcoat_ge3 : 3 ≤ Nat.card {U : Subgroup P | IsCoatom U} := by
      rw [hP_isP.natCard_isCoatom_eq_geom_sum]
      have hsub : Finset.range 2 ⊆ Finset.range (Group.rank (P : Subgroup G)) :=
        Finset.range_mono hrank_ge2
      have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ p ^ i) hsub
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hle
      have := hp.two_le
      omega
    classical
    let _ := Fintype.ofFinite {U : Subgroup P | IsCoatom U}
    have hnn_sub : ∀ (A B : {U : Subgroup P | IsCoatom U}),
        ¬ (A.1.map (P : Subgroup G).subtype).Normal →
        ¬ (B.1.map (P : Subgroup G).subtype).Normal → A = B := by
      intro A B hAn hBn
      have hnotP : ∀ U : {U : Subgroup P | IsCoatom U},
          U.1.map (P : Subgroup G).subtype ∉ MulAction.orbit (ConjAct G) (P : Subgroup G) :=
        fun U ho ↦ by
          have hEq := natCard_eq_of_mem_orbit ho
          rw [Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective] at hEq
          have hlt : U.1 < ⊤ := lt_top_iff_ne_top.mpr U.2.ne_top
          have hlt_card : Nat.card U.1 < Nat.card (P : Subgroup G) := by
            simpa only [Subgroup.card_top] using card_lt_of_lt hlt
          omega
      have hA_orb : A.1.map (P : Subgroup G).subtype ∈ MulAction.orbit (ConjAct G) K :=
        (hall _ hAn).resolve_left (hnotP A)
      have hB_orb : B.1.map (P : Subgroup G).subtype ∈ MulAction.orbit (ConjAct G) K :=
        (hall _ hBn).resolve_left (hnotP B)
      have hBA_orb : B.1.map (P : Subgroup G).subtype ∈
          MulAction.orbit (ConjAct G) (A.1.map (P : Subgroup G).subtype) :=
        (MulAction.orbit_eq_iff.mpr hA_orb).symm ▸ hB_orb
      exact Subtype.ext <| hconj_eq_of_normP A.1 B.1
        (hP_isP.normal_and_index_eq_prime_of_isCoatom A.2).1
        (hP_isP.normal_and_index_eq_prime_of_isCoatom B.2).1 hBA_orb
    let norms : Finset {U : Subgroup P | IsCoatom U} :=
      Finset.univ.filter fun U ↦ (U.1.map (P : Subgroup G).subtype).Normal
    let nonnorms : Finset {U : Subgroup P | IsCoatom U} :=
      Finset.univ.filter fun U ↦ ¬ (U.1.map (P : Subgroup G).subtype).Normal
    have hnn_le1 : nonnorms.card ≤ 1 := Finset.card_le_one.mpr fun A hA B hB ↦
      hnn_sub A B (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {U : Subgroup P | IsCoatom U}))
      (p := fun U ↦ (U.1.map (P : Subgroup G).subtype).Normal)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at htot
    have hnorm_ge2 : 1 < norms.card := by change norms.card + nonnorms.card = _ at htot; omega
    obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hnorm_ge2
    have hA_norm : (A.1.map (P : Subgroup G).subtype).Normal := (Finset.mem_filter.mp hA).2
    have hB_norm : (B.1.map (P : Subgroup G).subtype).Normal := (Finset.mem_filter.mp hB).2
    have hAB_ne : A.1 ≠ B.1 := fun h ↦ hAB (Subtype.ext h)
    have hsup_top : A.1 ⊔ B.1 = ⊤ := by
      rcases eq_or_lt_of_le (le_sup_left (a := A.1) (b := B.1)) with hEq | hlt
      · exfalso
        have hBA : B.1 ≤ A.1 := hEq ▸ le_sup_right
        rcases eq_or_lt_of_le hBA with hEq' | hB_lt_A
        · exact hAB_ne hEq'.symm
        · exact A.2.ne_top (B.2.2 A.1 hB_lt_A)
      · exact A.2.2 (A.1 ⊔ B.1) hlt
    have hsup_eq_P : A.1.map (P : Subgroup G).subtype ⊔ B.1.map (P : Subgroup G).subtype =
        (P : Subgroup G) := by
      have hm := congrArg (Subgroup.map (P : Subgroup G).subtype) hsup_top
      rwa [Subgroup.map_sup, Subgroup.map_top, Subgroup.range_subtype] at hm
    exact hP_nn (hsup_eq_P ▸ Subgroup.sup_normal _ _)
  have hP_cyc : IsCyclic (P : Subgroup G) := by
    rw [Group.isCyclic_iff_rank_le_one]
    by_contra hgt
    have hrank_ge2 : 2 ≤ Group.rank (P : Subgroup G) := by omega
    have hcoat_ge3 : 3 ≤ Nat.card {U : Subgroup P | IsCoatom U} := by
      rw [P.isPGroup.natCard_isCoatom_eq_geom_sum]
      have hsub : Finset.range 2 ⊆ Finset.range (Group.rank (P : Subgroup G)) :=
        Finset.range_mono hrank_ge2
      have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ p ^ i) hsub
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hle
      have := hp.two_le; omega
    have hsubsing : Subsingleton {U : Subgroup P | IsCoatom U} :=
      ⟨fun A B ↦ Subtype.ext (hmax_unique A.1 B.1 A.2 B.2)⟩
    have hle1 : Nat.card {U : Subgroup P | IsCoatom U} ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr hsubsing
    omega
  set n := (Nat.card G).factorization p with hn_def
  obtain ⟨b, P₀, hbP, hb_ord, hP_eq, hP₀_eq, hP₀_lt, hP₀_card, hP_max⟩ :=
    exists_unique_maximal_of_isCyclic_prime_pow hp hP_pos hP_cyc P.card_eq_multiplicity
  have hK_ne_bot : K ≠ ⊥ := fun h ↦ hK_nn (h ▸ Subgroup.normal_bot)
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    have hP₀_bot : P₀ = ⊥ :=
      (Subgroup.eq_bot_iff_card P₀).mpr (by rw [hP₀_card, hn1]; simp)
    exact hK_ne_bot (eq_bot_iff.mpr (hP₀_bot ▸ hP_max K hK_lt_P))
  have hK_dvd_P : Nat.card K ∣ p ^ n :=
    P.card_eq_multiplicity ▸ Subgroup.card_dvd_of_le hK_lt_P.le
  obtain ⟨m, _, hKm⟩ := (Nat.dvd_prime_pow hp).mp hK_dvd_P
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hKm
    exact hK_ne_bot ((Subgroup.eq_bot_iff_card K).mpr hKm)
  have hM_sub_norm : ∀ S : Subgroup G, S ≤ M → S.Normal := fun S hSM ↦ by
    refine hnorm_of_card_ne S (fun hEq ↦ ?_) (fun hEq ↦ ?_)
    · have hcop := hM_cop.coprime_dvd_left (Subgroup.card_dvd_of_le hSM)
      rw [hEq, P.card_eq_multiplicity] at hcop
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p hP_pos.ne') dvd_rfl)
    · have hcop := hM_cop.coprime_dvd_left (Subgroup.card_dvd_of_le hSM)
      rw [hEq, hKm] at hcop
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p hm_pos.ne') dvd_rfl)
  have hcomm_ne : ⁅M, (P : Subgroup G)⁆ ≠ ⊥ :=
    commutator_ne_bot_of_not_normal hM_sup_P hP_nn
  have hM_ne_bot : M ≠ ⊥ := fun hbot ↦ by
    rw [hbot, bot_sup_eq] at hM_sup_P; exact hP_nn (hM_sup_P ▸ Subgroup.normal_top)
  have hcomm_le : ∀ L : Subgroup G, L ≠ ⊥ → L < M → ⁅M, (P : Subgroup G)⁆ ≤ L := by
    intro L hL_ne hL_lt
    have hL_norm : L.Normal := hM_sub_norm L hL_lt.le
    have hLP_gt : (P : Subgroup G) < L ⊔ (P : Subgroup G) :=
      lt_sup_of_disjoint_ne_bot hM_inf_P hL_lt.le hL_ne
    have hK_lt_LP : Nat.card K < Nat.card (L ⊔ (P : Subgroup G) : Subgroup G) :=
      lt_trans (card_lt_of_lt hK_lt_P) (card_lt_of_lt hLP_gt)
    have hLP_norm : (L ⊔ (P : Subgroup G)).Normal :=
      hnorm_of_card_ne _ (card_lt_of_lt hLP_gt).ne' hK_lt_LP.ne'
    exact commutator_le_of_sup_normal hM_inf_P hL_lt.le hLP_norm
  obtain ⟨q, hq, _, hM_card⟩ :=
    card_eq_prime_of_commutator_le_all hp hM_cop hM_ne_bot hcomm_ne hbP hb_ord hP_eq hcomm_le
  have : Fact q.Prime := ⟨hq⟩
  have hM_cyc : IsCyclic M := isCyclic_of_prime_card hM_card
  have hG_card_eq : Nat.card G = q * p ^ n := by
    rw [hG_card, hM_card, P.card_eq_multiplicity]
  obtain ⟨a, u, hu_pn, haM, _, hM_eq, _, huk_iff, ⟨e⟩⟩ :=
    exists_splitMetacyclic_of_cyclic_base hq.pos hp hM_card hM_cyc hb_ord hP_eq hM_inf_P hG_card_eq
  have hK_eq_P₀ : K = P₀ := by
    have hK_le_P₀ : K ≤ P₀ := hP_max K hK_lt_P
    by_contra hne
    have hK_lt_P₀ : K < P₀ := lt_of_le_of_ne hK_le_P₀ hne
    have hP₀_norm : P₀.Normal :=
      hnorm_of_card_ne P₀ (card_lt_of_lt hP₀_lt).ne (card_lt_of_lt hK_lt_P₀).ne'
    have hP₀_le_Z : P₀ ≤ Subgroup.center G := by
      intro x hx
      rw [Subgroup.mem_center_iff]
      intro g
      have hg : g ∈ (((P : Subgroup G) ⊔ M : Subgroup G) : Set G) := by
        rw [sup_comm, hM_sup_P]; exact Subgroup.mem_top g
      rw [Subgroup.mul_normal (P : Subgroup G) M] at hg
      rcases Set.mem_mul.mp hg with ⟨y, hy, m, hm, rfl⟩
      have hcy : Commute x y := by
        obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hP_eq ▸ hP₀_lt.le hx)
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hP_eq ▸ hy)
        exact (Commute.refl b).zpow_left i |>.zpow_right j
      have hcm : Commute x m :=
        commute_of_normal_disjoint
          (eq_bot_iff.mpr ((inf_le_inf_left M hP₀_lt.le).trans hM_inf_P.le)) hx hm
      exact (hcy.mul_right hcm).symm.eq
    exact hK_nn (Subgroup.normal_of_le_center (hK_le_P₀.trans hP₀_le_Z))
  let P₁ : Subgroup G := Subgroup.zpowers (b ^ (p ^ 2))
  have hP₁_le_P₀ : P₁ ≤ P₀ := by
    rw [hP₀_eq, Subgroup.zpowers_le]
    have : b ^ (p ^ 2) = (b ^ p) ^ p := by rw [← pow_mul, sq]
    rw [this]; exact pow_mem (Subgroup.mem_zpowers _) p
  have hP₁_card : Nat.card P₁ = p ^ (n - 2) := by
    rw [Nat.card_zpowers, orderOf_pow' b (pow_pos hp.pos 2).ne', hb_ord,
      Nat.gcd_eq_right (pow_dvd_pow p hn_ge2)]
    calc p ^ n / p ^ 2 = (p ^ (n - 2) * p ^ 2) / p ^ 2 := by rw [← pow_add]; congr 2; omega
      _ = p ^ (n - 2) := Nat.mul_div_cancel _ (pow_pos hp.pos 2)
  have hP₁_lt_K : P₁ < K := lt_of_le_of_ne (hK_eq_P₀.symm ▸ hP₁_le_P₀) fun heq ↦ by
    have h1 : Nat.card P₁ = Nat.card K := by rw [heq]
    rw [hP₁_card, hK_eq_P₀, hP₀_card] at h1
    have h2 := Nat.pow_right_injective hp.two_le h1
    omega
  have hP₁_norm : P₁.Normal :=
    hnorm_of_card_ne P₁ (card_lt_of_lt (lt_trans hP₁_lt_K hK_lt_P)).ne
      (card_lt_of_lt hP₁_lt_K).ne
  have hup2 : u ^ (p ^ 2) = 1 :=
    (huk_iff (p ^ 2)).mpr <| commute_of_normal_disjoint
      (eq_bot_iff.mpr ((inf_le_inf_left M (lt_trans hP₁_lt_K hK_lt_P).le).trans hM_inf_P.le))
      (Subgroup.mem_zpowers _) haM
  have hup_ne : u ^ p ≠ 1 := fun h1 ↦ by
    have hcomm_a : Commute (b ^ p) a := (huk_iff p).mp h1
    have hP₀_le_Z : P₀ ≤ Subgroup.center G := by
      intro x hx
      rw [Subgroup.mem_center_iff]
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hP₀_eq ▸ hx)
      intro g
      have hg : g ∈ (((P : Subgroup G) ⊔ M : Subgroup G) : Set G) := by
        rw [sup_comm, hM_sup_P]; exact Subgroup.mem_top g
      rw [Subgroup.mul_normal (P : Subgroup G) M] at hg
      rcases Set.mem_mul.mp hg with ⟨y, hy, m, hm, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hP_eq ▸ hy)
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hM_eq ▸ hm)
      have hcy : Commute ((b ^ p) ^ i) (b ^ k) :=
        ((Commute.refl b).pow_left p |>.zpow_left i).zpow_right k
      have hcm : Commute ((b ^ p) ^ i) (a ^ j) := (hcomm_a.zpow_left i).zpow_right j
      exact (hcy.mul_right hcm).symm.eq
    exact hK_nn (hK_eq_P₀ ▸ Subgroup.normal_of_le_center hP₀_le_Z)
  have hu_ord : orderOf u = p ^ 2 := by
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hup2)
    interval_cases k
    · exfalso; rw [pow_zero] at hk_eq
      exact hup_ne (by rw [orderOf_eq_one_iff.mp hk_eq, one_pow])
    · exfalso; rw [pow_one] at hk_eq
      exact hup_ne (hk_eq ▸ pow_orderOf_eq_one u)
    · exact hk_eq
  exact ⟨q, n, hq, hn_ge2, u, hu_ord, hu_pn, ⟨e⟩⟩

end CasesAB

end Group
