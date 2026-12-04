module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SylowMetacyclic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import PaperLib.GroupTheory.Finite.Fitting
import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Goursat
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Group-Theoretic Structure of Finite Solvable Sylow-Metacyclic Groups

This module establishes the finite-group-theoretic classification of finite solvable groups with
metacyclic Sylow subgroups required for Sonn's rational admissibility theorem (1983).
-/

public section

namespace TauCeti.Algebra.SchacherSonnProof

/-! ### 1. Quotient permanence of `Group.HasMetacyclicSylowSubgroups` -/

/-- Any surjective homomorphic image of a finite group with metacyclic Sylow subgroups also has
metacyclic Sylow subgroups. -/
theorem hasMetacyclicSylowSubgroups_of_surjective {G H : Type*} [Group G] [Group H]
    [Finite G] [Group.HasMetacyclicSylowSubgroups G] (f : G →* H)
    (hf : Function.Surjective f) : Group.HasMetacyclicSylowSubgroups H := by
  refine ⟨fun p _ Q ↦ ?_⟩
  obtain ⟨P, rfl⟩ := Sylow.mapSurjective_surjective hf p Q
  have _ : Group.IsMetacyclic P := Group.HasMetacyclicSylowSubgroups.isMetacyclic_sylow p P
  exact Group.IsMetacyclic.of_surjective
    (f.subgroupMap P.toSubgroup) (f.subgroupMap_surjective P.toSubgroup)

/-- Every quotient of a finite group with metacyclic Sylow subgroups by a normal subgroup has
metacyclic Sylow subgroups. -/
theorem hasMetacyclicSylowSubgroups_quotient {G : Type*} [Group G] [Finite G]
    [Group.HasMetacyclicSylowSubgroups G] (N : Subgroup G) [N.Normal] :
    Group.HasMetacyclicSylowSubgroups (G ⧸ N) :=
  hasMetacyclicSylowSubgroups_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-! ### 2. Normal Sylow `p`-subgroups and Schur–Zassenhaus complements for `p ≥ 5` -/

private lemma not_dvd_natCard_gl_of_lt_of_five_le {q p d : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqp : q < p) (hp5 : 5 ≤ p) (hd : d ≤ 2) :
    ¬ p ∣ Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod q)) := by
  have _ : Fact q.Prime := ⟨hq⟩
  rw [Matrix.card_GL_field, ZMod.card q]
  interval_cases d
  · simp [hp.not_dvd_one]
  · simp only [Fin.prod_univ_one, Fin.val_zero, pow_one, pow_zero]
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hq.one_lt) (by omega)
  · rw [Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    have hfac : (q ^ 2 - 1) * (q ^ 2 - q) = (q - 1) * (q + 1) * q * (q - 1) := by
      have hq1 : 1 ≤ q ^ 2 := one_le_pow₀ hq.pos
      have hqq : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
      zify [hq.one_lt.le, hq1, hqq]; ring
    rw [hfac]
    intro hdvd
    have hnot_qm1 : ¬ p ∣ q - 1 :=
      Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hq.one_lt) (by omega)
    have hnot_q : ¬ p ∣ q := Nat.not_dvd_of_pos_of_lt hq.pos hqp
    have hnot_qp1 : ¬ p ∣ q + 1 := by
      intro h1
      have hle : p ≤ q + 1 := Nat.le_of_dvd (by omega) h1
      have heq : p = q + 1 := by omega
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · rcases hq.eq_two_or_odd with rfl | hqodd <;> omega
    rcases hp.dvd_mul.mp hdvd with h123 | h4
    · rcases hp.dvd_mul.mp h123 with h12 | h3
      · rcases hp.dvd_mul.mp h12 with h1 | h2
        · exact hnot_qm1 h1
        · exact hnot_qp1 h2
      · exact hnot_q h3
    · exact hnot_qm1 h4

private lemma sylow_normal_of_largest_prime_ge_five_aux :
    ∀ (n : ℕ) {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
      [Group.HasMetacyclicSylowSubgroups G],
      Nat.card G = n →
      ∀ {p : ℕ}, p.Prime → 5 ≤ p →
        (∀ q, q.Prime → q ∣ Nat.card G → q ≤ p) →
        ∀ P : Sylow p G, P.Normal := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ _ _ hcardG p hp hp5 hmax P
    have _ : Fact p.Prime := ⟨hp⟩
    by_cases hsub : Subsingleton G
    · have hbot : (P : Subgroup G) = ⊥ := Subsingleton.elim _ _
      rw [hbot]; infer_instance
    · have _ : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨M, hM, -⟩ :=
        (eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup G)).resolve_left top_ne_bot
      have hmin : PaperLib.Subgroup.IsMinimalNormal M.toSubgroup :=
        (PaperLib.NormalSubgroup.isAtom_iff M).mp hM
      let N : Subgroup G := M.toSubgroup
      have _ : N.Normal := hmin.normal
      obtain ⟨hNcomm, q, hq, hNq, hexp⟩ := hmin.exists_prime_isPGroup_exponent_of_isSolvable
      have _ : Fact q.Prime := ⟨hq⟩
      have hcardN_gt : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.mpr hmin.ne_bot
      have hcardQ_lt : Nat.card (G ⧸ N) < n := by
        rw [← hcardG, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
        exact lt_mul_of_one_lt_right Nat.card_pos hcardN_gt
      have _ : Group.HasMetacyclicSylowSubgroups (G ⧸ N) :=
        hasMetacyclicSylowSubgroups_quotient N
      have hmaxQ : ∀ r, r.Prime → r ∣ Nat.card (G ⧸ N) → r ≤ p := fun r hr hdvd ↦
        hmax r hr (hdvd.trans N.card_quotient_dvd_card)
      have hbar_norm : (P.mapSurjective (QuotientGroup.mk'_surjective N)).Normal :=
        ih (Nat.card (G ⧸ N)) hcardQ_lt rfl hp hp5 hmaxQ _
      have hNP_norm : (N ⊔ P.toSubgroup).Normal := by
        have hcomap : ((P.toSubgroup.map (QuotientGroup.mk' N)).comap
            (QuotientGroup.mk' N)).Normal := hbar_norm.comap (QuotientGroup.mk' N)
        rwa [QuotientGroup.comap_map_mk'] at hcomap
      by_cases hqp_eq : q = p
      · subst hqp_eq
        have hle : N ≤ P.toSubgroup := hNq.le_sylow_of_normal P
        rwa [sup_of_le_right hle] at hNP_norm
      · obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hNq
        have he0 : e ≠ 0 := by
          rintro rfl
          rw [pow_zero] at he
          exact hcardN_gt.ne' he
        have hqG : q ∣ Nat.card G :=
          (dvd_pow_self q he0).trans (he ▸ N.card_subgroup_dvd_card)
        have hqp : q < p := lt_of_le_of_ne (hmax q hq hqG) hqp_eq
        have _ : Group.IsMetacyclic N :=
          (Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup hNq).mp inferInstance
        have hdvd_sq : Nat.card N ∣ q ^ 2 :=
          Group.IsMetacyclic.natCard_dvd_sq_of_pow_prime_eq_one hq fun x ↦
            Subtype.ext (hexp x.1 x.2)
        have hfrat : frattini N = ⊥ :=
          hNq.frattini_eq_bot_iff.mpr ⟨hNcomm, fun x ↦ Subtype.ext (hexp x.1 x.2)⟩
        have hrank_pow : Nat.card N = q ^ Group.rank N := by
          have hidx := hNq.index_frattini_eq_pow_rank
          rwa [hfrat, Subgroup.index_bot] at hidx
        have hrank_le : Group.rank N ≤ 2 := by
          rw [hrank_pow] at hdvd_sq
          exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hdvd_sq
        have hnot_dvd_aut : ¬ p ∣ Nat.card (MulAut N) := by
          let eQ : N ≃* (N ⧸ frattini N) :=
            (QuotientGroup.quotientBot (G := N)).symm.trans
              (QuotientGroup.quotientMulEquivOfEq hfrat.symm)
          rw [Nat.card_congr (MulAut.congr eQ).toEquiv, hNq.natCard_mulAut_quotient_frattini]
          exact not_dvd_natCard_gl_of_lt_of_five_le hq hp hqp hp5 hrank_le
        let ρG : G →* MulAut N := MulAut.conjNormal
        let R : Subgroup (MulAut N) := P.toSubgroup.map ρG
        have hR_bot : R = ⊥ := by
          obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (P.isPGroup.map ρG)
          rcases eq_or_ne r 0 with rfl | hr0
          · exact (Subgroup.eq_bot_iff_card R).mpr hr
          · exfalso
            exact hnot_dvd_aut ((dvd_pow_self p hr0).trans (hr ▸ R.card_subgroup_dvd_card))
        have hcomm_np : ∀ n ∈ N, ∀ y ∈ (P : Subgroup G), n * y * n⁻¹ = y := by
          intro n hn y hy
          have hmem : ρG y ∈ R := Subgroup.mem_map_of_mem ρG hy
          rw [hR_bot, Subgroup.mem_bot] at hmem
          have hy' : (ρG y ⟨n, hn⟩ : G) = n := by rw [hmem]; rfl
          change y * n * y⁻¹ = n at hy'
          calc n * y * n⁻¹ = n * (y * n * y⁻¹)⁻¹ * y := by group
            _ = n * n⁻¹ * y := by rw [hy']
            _ = y := by group
        have hN_norm_P : N ≤ Subgroup.normalizer (P : Set G) := by
          intro n hn x
          refine ⟨fun hx ↦ (hcomm_np n hn x hx).symm ▸ hx, fun hx ↦ ?_⟩
          have h1 := hcomm_np n⁻¹ (N.inv_mem hn) (n * x * n⁻¹) hx
          have h2 : n⁻¹ * (n * x * n⁻¹) * (n⁻¹)⁻¹ = x := by group
          exact h2 ▸ h1.symm ▸ hx
        let H : Subgroup G := N ⊔ P.toSubgroup
        have hH_le_norm : H ≤ Subgroup.normalizer (P : Set G) :=
          sup_le hN_norm_P Subgroup.le_normalizer
        let P_H : Sylow p H := P.subtype (le_sup_right : (P : Subgroup G) ≤ H)
        have hPH_norm : (P_H : Subgroup H).Normal :=
          (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_right).mpr hH_le_norm
        have _ : (P_H : Subgroup H).Characteristic := P_H.characteristic_of_normal hPH_norm
        have hmap_norm : ((P_H : Subgroup H).map H.subtype).Normal :=
          ConjAct.normal_of_characteristic_of_normal
        rwa [Sylow.coe_subtype, Subgroup.map_subgroupOf_eq_of_le le_sup_right] at hmap_norm

/-- In any finite solvable group `G` with metacyclic Sylow subgroups whose prime divisors are at
most `p` (`p ≥ 5` prime), every Sylow `p`-subgroup of `G` is normal. -/
theorem sylow_normal_of_largest_prime_ge_five {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] [Group.HasMetacyclicSylowSubgroups G] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hmax : ∀ q, q.Prime → q ∣ Nat.card G → q ≤ p)
    (P : Sylow p G) : P.Normal :=
  sylow_normal_of_largest_prime_ge_five_aux (Nat.card G) rfl hp hp5 hmax P

/-- **Normal Sylow `p`-subgroup and Schur–Zassenhaus complement for `p ≥ 5`**: if `G` is a finite
solvable group with metacyclic Sylow subgroups and `p ≥ 5` is the largest prime dividing
`Nat.card G`, then every Sylow `p`-subgroup `P : Sylow p G` is normal and admits a complement
`K : Subgroup G` of strictly smaller cardinality coprime to `Nat.card P` whose prime divisors are
all strictly less than `p`. -/
theorem exists_normal_sylow_of_largest_prime_ge_five {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] [Group.HasMetacyclicSylowSubgroups G] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd : p ∣ Nat.card G)
    (hmax : ∀ q, q.Prime → q ∣ Nat.card G → q ≤ p) (P : Sylow p G) :
    P.Normal ∧ ∃ K : Subgroup G,
      P.toSubgroup.IsComplement' K ∧
        Nat.card K < Nat.card G ∧
        Nat.Coprime (Nat.card P) (Nat.card K) ∧
        ∀ q, q.Prime → q ∣ Nat.card K → q < p := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hPnorm : P.Normal := sylow_normal_of_largest_prime_ge_five hp hp5 hmax P
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime P.card_coprime_index
  have hcardK : Nat.card K = P.index := hK.symm.index_eq_card.symm
  have hcop : Nat.Coprime (Nat.card P) (Nat.card K) := hcardK ▸ P.card_coprime_index
  have hPgt1 : 1 < Nat.card P :=
    P.toSubgroup.one_lt_card_iff_ne_bot.mpr (P.ne_bot_of_dvd_card hdvd)
  have hlt : Nat.card K < Nat.card G := by
    rw [← P.toSubgroup.card_mul_index, ← hcardK]
    exact lt_mul_of_one_lt_left Nat.card_pos hPgt1
  refine ⟨hPnorm, K, hK, hlt, hcop, fun q hq hqK ↦ ?_⟩
  have hqG : q ∣ Nat.card G := hqK.trans K.card_subgroup_dvd_card
  refine lt_of_le_of_ne (hmax q hq hqG) ?_
  rintro rfl
  exact P.not_dvd_index (hcardK ▸ hqK)

/-! ### 3. Coprime automorphism structure of metacyclic `p`-groups -/

private lemma rank_le_two_of_isPGroup_isMetacyclic {P : Type*} [Group P] [Finite P] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p P) [Group.IsMetacyclic P] : Group.rank P ≤ 2 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hdvd : Nat.card (P ⧸ frattini P) ∣ p ^ 2 :=
    Group.IsMetacyclic.natCard_dvd_sq_of_pow_prime_eq_one hp hP.quotient_frattini_pow_eq_one
  rw [hP.natCard_quotient_frattini_eq_pow_rank] at hdvd
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd

private noncomputable def zmodTeichmullerHom {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (ZMod p)ˣ →* (ZMod (p ^ a))ˣ := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have hdvd : p ∣ p ^ a := dvd_pow_self p (by omega)
  let πu : (ZMod (p ^ a))ˣ →* (ZMod p)ˣ := Units.map (ZMod.castHom hdvd (ZMod p)).toMonoidHom
  let liftRaw : (ZMod p)ˣ → (ZMod (p ^ a))ˣ := fun u ↦
    ZMod.unitOfCoprime u.val.val ((ZMod.val_coe_unit_coprime u).pow_right a)
  have hπ_lift : ∀ u : (ZMod p)ˣ, πu (liftRaw u) = u := fun u ↦ by
    ext
    simp [πu, liftRaw]
  have hsurj : Function.Surjective πu := fun u ↦ ⟨liftRaw u, hπ_lift u⟩
  have hcard_ker : Nat.card πu.ker = p ^ (a - 1) := by
    have hmul := Subgroup.card_mul_index πu.ker
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units_eq_totient, Nat.totient_prime hp,
      Nat.card_eq_fintype_card (α := (ZMod (p ^ a))ˣ), ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (by omega)] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) hmul
  have huniq : ∀ x y : (ZMod (p ^ a))ˣ, πu x = πu y → x ^ (p ^ (a - 1)) = y ^ (p ^ (a - 1)) := by
    intro x y hxy
    have hmem : x * y⁻¹ ∈ πu.ker := by simp [MonoidHom.mem_ker, hxy]
    have hpow : (⟨x * y⁻¹, hmem⟩ : πu.ker) ^ (p ^ (a - 1)) = 1 :=
      hcard_ker ▸ pow_card_eq_one'
    have hval : (x * y⁻¹) ^ (p ^ (a - 1)) = 1 := congrArg Subtype.val hpow
    rwa [mul_pow, inv_pow, mul_inv_eq_one] at hval
  exact
    { toFun := fun u ↦ liftRaw u ^ (p ^ (a - 1))
      map_one' := by
        simpa only [one_pow] using huniq _ 1 ((hπ_lift 1).trans (map_one πu).symm)
      map_mul' := fun u v ↦ by
        rw [← mul_pow]
        exact huniq _ _ ((hπ_lift (u * v)).trans
          (by rw [map_mul, hπ_lift u, hπ_lift v])) }

private lemma unitsMap_zmodTeichmullerHom {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (u : (ZMod p)ˣ) :
    Units.map (ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)).toMonoidHom
      (zmodTeichmullerHom hp ha u) = u := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have hdvd : p ∣ p ^ a := dvd_pow_self p (by omega)
  let πu : (ZMod (p ^ a))ˣ →* (ZMod p)ˣ := Units.map (ZMod.castHom hdvd (ZMod p)).toMonoidHom
  change πu (ZMod.unitOfCoprime u.val.val ((ZMod.val_coe_unit_coprime u).pow_right a) ^
    (p ^ (a - 1))) = u
  rw [map_pow]
  have h1 : πu (ZMod.unitOfCoprime u.val.val ((ZMod.val_coe_unit_coprime u).pow_right a)) = u := by
    ext; simp [πu]
  rw [h1]
  have hupow : ∀ k : ℕ, u ^ (p ^ k) = u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih]
      ext
      simp [ZMod.pow_card]
  exact hupow (a - 1)

private lemma metacyclic_coprime_abelian_cases {P Γ : Type*} [Group P] [Group Γ] [Finite P]
    [Finite Γ] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P) [Group.IsMetacyclic P]
    [IsMulCommutative P] (φ : Γ →* MulAut P) (hcop : Nat.Coprime (Nat.card Γ) p) :
    IsCyclic P ∨
      (∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))) ∨
      (∃ A B : Subgroup P, IsCyclic A ∧ IsCyclic B ∧
        (∀ γ : Γ, A.map (φ γ).toMonoidHom = A) ∧
        (∀ γ : Γ, B.map (φ γ).toMonoidHom = B) ∧ A ⊓ B = ⊥ ∧ A ⊔ B = ⊤) := by
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup P := { ‹Group P› with mul_comm := IsMulCommutative.is_comm.comm }
  have hrank : Group.rank P ≤ 2 := rank_le_two_of_isPGroup_isMetacyclic hp hP
  rw [CommGroup.rank_eq_length_invariantFactors P] at hrank
  by_cases hle1 : (CommGroup.invariantFactors P).length ≤ 1
  · exact Or.inl (CommGroup.isCyclic_iff_length_invariantFactors_le_one.mpr hle1)
  · have hlen2 : (CommGroup.invariantFactors P).length = 2 := by omega
    have hchain := CommGroup.isInvariantFactorChain_invariantFactors P
    have hprod := CommGroup.prod_invariantFactors P
    rcases hd : CommGroup.invariantFactors P with _ | ⟨d₀, _ | ⟨d₁, _ | _⟩⟩
    · simp [hd] at hlen2
    · simp [hd] at hlen2
    swap
    · simp [hd] at hlen2
    rw [hd, AddCommGroup.isInvariantFactorChain_cons_cons_iff,
      AddCommGroup.isInvariantFactorChain_singleton_iff] at hchain
    rcases hchain with ⟨hd₀_gt, hdvd₀₁, hd₁_gt⟩
    rw [hd, List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at hprod
    obtain ⟨N, hcardP⟩ := IsPGroup.iff_card.mp hP
    have hd₀_dvd : d₀ ∣ p ^ N := ⟨d₁, hcardP.symm.trans (hprod.symm)⟩
    have hd₁_dvd : d₁ ∣ p ^ N := ⟨d₀, hcardP.symm.trans (mul_comm d₀ d₁ ▸ hprod.symm)⟩
    obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₀_dvd
    obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁_dvd
    have hb1 : 1 ≤ b := by
      rcases eq_or_ne b 0 with rfl | hb0
      · simp at hd₀_gt
      · omega
    have hba : b ≤ a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd₀₁
    obtain ⟨ePi2⟩ := (CommGroup.invariantFactors_eq_iff.mp hd).2
    let eSwap : (∀ i : Fin [p ^ b, p ^ a].length, Multiplicative (ZMod [p ^ b, p ^ a][i])) ≃*
        Multiplicative (ZMod (p ^ a) × ZMod (p ^ b)) :=
      { toFun := fun f ↦ Multiplicative.ofAdd ((f ⟨1, by simp⟩).toAdd, (f ⟨0, by simp⟩).toAdd)
        invFun := fun x i ↦ Fin.cases (Multiplicative.ofAdd x.toAdd.2)
          (fun j ↦ Fin.cases (Multiplicative.ofAdd x.toAdd.1) (fun k ↦ Fin.elim0 k) j) i
        left_inv := fun f ↦ by
          ext ⟨i, hi⟩
          simp only [List.length_cons, List.length_nil] at hi
          interval_cases i <;> rfl
        right_inv := fun x ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let eP : P ≃* Multiplicative (ZMod (p ^ a) × ZMod (p ^ b)) := ePi2.trans eSwap
    rcases eq_or_lt_of_le hba with rfl | hlt
    · exact Or.inr (Or.inl ⟨b, hb1, ⟨eP⟩⟩)
    · right; right
      let M := ZMod (p ^ a) × ZMod (p ^ b)
      have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
      have _ : NeZero (p ^ b) := ⟨(pow_pos hp.pos b).ne'⟩
      have _ : Fintype Γ := Fintype.ofFinite Γ
      have hpa_zero : ∀ m : M, (p ^ a) • m = 0 := by
        rintro ⟨z₁, z₂⟩
        have hba_dvd : p ^ b ∣ p ^ a := Nat.pow_dvd_pow p hba
        have hz₁ : (p ^ a) • z₁ = 0 := by simp [nsmul_eq_mul]
        have hz₂ : (p ^ a) • z₂ = 0 := by
          obtain ⟨c, hc⟩ := hba_dvd
          rw [nsmul_eq_mul, hc]
          simp
        exact Prod.ext hz₁ hz₂
      have hmod_smul : ∀ (k : ℕ) (m : M), (k % p ^ a) • m = k • m := fun k m ↦ by
        have hdiv : k = (k / p ^ a) * p ^ a + k % p ^ a := by
          rw [mul_comm]; exact (Nat.div_add_mod k (p ^ a)).symm
        conv_rhs => rw [hdiv, add_nsmul, mul_nsmul', hpa_zero, nsmul_zero, zero_add]
      let αAut (γ : Γ) : AddAut M := MulEquiv.toAdditive (eP.symm.trans ((φ γ).trans eP))
      have hα_one (m : M) : αAut 1 m = m := by
        change (eP (φ 1 (eP.symm (Multiplicative.ofAdd m)))).toAdd = m
        simp
      have hα_mul (γ₁ γ₂ : Γ) (m : M) : αAut (γ₁ * γ₂) m = αAut γ₁ (αAut γ₂ m) := by
        change (eP (φ (γ₁ * γ₂) (eP.symm (Multiplicative.ofAdd m)))).toAdd =
          (eP (φ γ₁ (eP.symm (eP (φ γ₂ (eP.symm (Multiplicative.ofAdd m))))))).toAdd
        simp [map_mul]
      have hdvd_pa : p ∣ p ^ a := dvd_pow_self p (by omega)
      let q : M →+ ZMod p :=
        (ZMod.castHom hdvd_pa (ZMod p)).toAddMonoidHom.comp (AddMonoidHom.fst _ _)
      have hker_q : ∀ m : M, q m = 0 ↔ (p ^ (a - 1)) • m = 0 := by
        rintro ⟨z₁, z₂⟩
        have hz₂ : (p ^ (a - 1)) • z₂ = 0 := by
          obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p (show b ≤ a - 1 by omega)
          rw [nsmul_eq_mul, hc]
          simp
        have hrhs : (p ^ (a - 1)) • ((z₁, z₂) : M) = 0 ↔ (p ^ (a - 1)) • z₁ = 0 := by
          rw [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, hz₂, Prod.fst_zero, Prod.snd_zero,
            and_iff_left rfl]
        rw [hrhs]
        change ZMod.castHom hdvd_pa (ZMod p) z₁ = 0 ↔ (p ^ (a - 1)) • z₁ = 0
        rw [← ZMod.natCast_zmod_val z₁, map_natCast, ZMod.natCast_eq_zero_iff,
          nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        have hdvd_iff : ∀ k : ℕ, p ∣ k ↔ p ^ a ∣ p ^ (a - 1) * k := fun k ↦ by
          have hpa_eq : p ^ a = p ^ (a - 1) * p := by
            rw [← pow_succ]; congr 1; omega
          rw [hpa_eq]
          exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (a - 1))).symm
        exact hdvd_iff z₁.val
      have hq_smul : ∀ (r : ZMod (p ^ a)) (m : M),
          q (r.val • m) = ZMod.castHom hdvd_pa (ZMod p) r * q m := by
        intro r m
        rw [map_nsmul, nsmul_eq_mul, ← ZMod.natCast_zmod_val r, map_natCast, ZMod.natCast_zmod_val]
      have hq10 : q (1, 0) = 1 := map_one (ZMod.castHom hdvd_pa (ZMod p))
      have hq_α : ∀ (γ : Γ) (m : M), q (αAut γ m) = q (αAut γ (1, 0)) * q m := by
        intro γ m
        have hm0 : q (m - (q m).val • ((1, 0) : M)) = 0 := by
          rw [map_sub, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, hq10, mul_one, sub_self]
        have hm1 : (p ^ (a - 1)) • αAut γ (m - (q m).val • ((1, 0) : M)) = 0 := by
          rw [← map_nsmul, (hker_q _).mp hm0, map_zero]
        have hm2 : q (αAut γ m - (q m).val • αAut γ (1, 0)) = 0 := by
          rw [← map_nsmul, ← map_sub]
          exact (hker_q _).mpr hm1
        rw [map_sub, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, sub_eq_zero] at hm2
        rw [hm2, mul_comm]
      let χ : Γ →* (ZMod p)ˣ :=
        { toFun := fun γ ↦ Units.mkOfMulEqOne (q (αAut γ (1, 0))) (q (αAut γ⁻¹ (1, 0))) (by
            have h1 : αAut γ (αAut γ⁻¹ (1, 0)) = (1, 0) := by
              rw [← hα_mul, mul_inv_cancel, hα_one]
            have h2 := hq_α γ (αAut γ⁻¹ (1, 0))
            rw [h1, hq10] at h2
            exact h2.symm)
          map_one' := by
            ext
            change q (αAut 1 (1, 0)) = 1
            rw [hα_one, hq10]
          map_mul' := fun γ₁ γ₂ ↦ by
            ext
            change q (αAut (γ₁ * γ₂) (1, 0)) = q (αAut γ₁ (1, 0)) * q (αAut γ₂ (1, 0))
            rw [hα_mul, hq_α, mul_comm] }
      let τ : Γ →* (ZMod (p ^ a))ˣ := (zmodTeichmullerHom hp (by omega)).comp χ
      have hcast_τ : ∀ γ : Γ, ZMod.castHom hdvd_pa (ZMod p) (τ γ : ZMod (p ^ a)) = χ γ := by
        intro γ
        simpa [τ] using congrArg Units.val (unitsMap_zmodTeichmullerHom hp (by omega) (χ γ))
      let uΓ : (ZMod (p ^ a))ˣ := ZMod.unitOfCoprime (Nat.card Γ) (hcop.pow_right a)
      let x₁ : M :=
        (↑uΓ⁻¹ : ZMod (p ^ a)).val • ∑ γ : Γ, (↑(τ γ)⁻¹ : ZMod (p ^ a)).val • αAut γ (1, 0)
      have hqx₁ : q x₁ = 1 := by
        change q ((↑uΓ⁻¹ : ZMod (p ^ a)).val •
          ∑ γ : Γ, (↑(τ γ)⁻¹ : ZMod (p ^ a)).val • αAut γ (1, 0)) = 1
        rw [hq_smul, map_sum]
        have hterm : ∀ γ : Γ, q ((↑(τ γ)⁻¹ : ZMod (p ^ a)).val • αAut γ (1, 0)) = 1 := by
          intro γ
          rw [hq_smul]
          change ZMod.castHom hdvd_pa (ZMod p) (↑(τ γ)⁻¹ : ZMod (p ^ a)) * (χ γ : ZMod p) = 1
          have hinv_τ : ZMod.castHom hdvd_pa (ZMod p) (↑(τ γ)⁻¹ : ZMod (p ^ a)) *
              ZMod.castHom hdvd_pa (ZMod p) (τ γ : ZMod (p ^ a)) = 1 := by
            rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
          rwa [hcast_τ γ] at hinv_τ
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
          ← map_natCast (ZMod.castHom hdvd_pa (ZMod p)),
          ← ZMod.coe_unitOfCoprime (Nat.card Γ) (hcop.pow_right a)]
        change ZMod.castHom hdvd_pa (ZMod p) (↑uΓ⁻¹ : ZMod (p ^ a)) *
          ZMod.castHom hdvd_pa (ZMod p) (uΓ : ZMod (p ^ a)) = 1
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      have hcop_x₁ : Nat.Coprime x₁.1.val (p ^ a) := by
        refine (hp.coprime_iff_not_dvd.mpr fun hdvd_x ↦ ?_).symm.pow_right a
        have h0 : q x₁ = 0 := by
          change ZMod.castHom hdvd_pa (ZMod p) x₁.1 = 0
          rw [← ZMod.natCast_zmod_val x₁.1, map_natCast, ZMod.natCast_eq_zero_iff]
          exact hdvd_x
        exact one_ne_zero (hqx₁.symm.trans h0)
      let ux₁ : (ZMod (p ^ a))ˣ := ZMod.unitOfCoprime x₁.1.val hcop_x₁
      have hux₁_val : (ux₁ : ZMod (p ^ a)) = x₁.1 := by
        rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
      have hα_x₁ : ∀ δ : Γ, αAut δ x₁ = (τ δ : ZMod (p ^ a)).val • x₁ := by
        intro δ
        change αAut δ ((↑uΓ⁻¹ : ZMod (p ^ a)).val •
          ∑ γ : Γ, (↑(τ γ)⁻¹ : ZMod (p ^ a)).val • αAut γ (1, 0)) =
          (τ δ : ZMod (p ^ a)).val • ((↑uΓ⁻¹ : ZMod (p ^ a)).val •
            ∑ γ : Γ, (↑(τ γ)⁻¹ : ZMod (p ^ a)).val • αAut γ (1, 0))
        rw [map_nsmul, map_sum, smul_comm]
        congr 1
        rw [Finset.smul_sum]
        refine (Fintype.sum_equiv (Equiv.mulLeft δ) _ _ fun γ ↦ ?_).trans rfl
        have hmul : (τ δ : ZMod (p ^ a)) * ↑(τ (δ * γ))⁻¹ = ↑(τ γ)⁻¹ := by
          have hu : τ δ * (τ (δ * γ))⁻¹ = (τ γ)⁻¹ := by
            rw [map_mul, mul_inv_rev, mul_comm (τ δ), mul_assoc, inv_mul_cancel, mul_one]
          exact_mod_cast hu
        change αAut δ ((↑(τ γ)⁻¹ : ZMod (p ^ a)).val • αAut γ (1, 0)) =
          (τ δ : ZMod (p ^ a)).val • ((↑(τ (δ * γ))⁻¹ : ZMod (p ^ a)).val • αAut (δ * γ) (1, 0))
        rw [map_nsmul, hα_mul, ← mul_nsmul', ← hmod_smul (_ * _), ← ZMod.val_mul, hmul]
      let AM : AddSubgroup M := AddSubgroup.zmultiples x₁
      have hAM_inv : ∀ δ : Γ, AM.map (αAut δ).toAddMonoidHom = AM := by
        have hle : ∀ δ : Γ, AM.map (αAut δ).toAddMonoidHom ≤ AM := by
          intro δ
          rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.zmultiples_le, AddSubgroup.mem_comap]
          change αAut δ x₁ ∈ AddSubgroup.zmultiples x₁
          rw [hα_x₁ δ]
          exact nsmul_mem (AddSubgroup.mem_zmultiples x₁) _
        intro δ
        refine le_antisymm (hle δ) fun m hm ↦ ?_
        refine ⟨(αAut δ⁻¹) m, hle δ⁻¹ ⟨m, hm, rfl⟩, ?_⟩
        change αAut δ (αAut δ⁻¹ m) = m
        rw [← hα_mul, mul_inv_cancel, hα_one]
      let ρ₀ : M →+ M :=
        { toFun := fun m ↦ ((↑ux₁⁻¹ : ZMod (p ^ a)) * m.1).val • x₁
          map_zero' := by simp
          map_add' := fun m₁ m₂ ↦ by
            rw [Prod.fst_add, mul_add, ZMod.val_add, hmod_smul, add_nsmul] }
      have hρ₀_mem : ∀ m : M, ρ₀ m ∈ AM := fun m ↦
        nsmul_mem (AddSubgroup.mem_zmultiples x₁) _
      have hρ₀_id : ∀ m ∈ AM, ρ₀ m = m := by
        intro m hm
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
        have hk : ∃ r : ZMod (p ^ a), k • x₁ = r.val • x₁ := by
          refine ⟨(k : ZMod (p ^ a)), ?_⟩
          have h1 : ((k : ZMod (p ^ a)).val : ℤ) • x₁ = k • x₁ := by
            have hsub : (k - ((k : ZMod (p ^ a)).val : ℤ)) • x₁ = 0 := by
              have hdvd_k : ((p ^ a : ℕ) : ℤ) ∣ k - ((k : ZMod (p ^ a)).val : ℤ) := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                simp
              obtain ⟨t, ht⟩ := hdvd_k
              rw [ht, mul_comm, mul_zsmul, natCast_zsmul, hpa_zero, zsmul_zero]
            rw [sub_zsmul, ← sub_eq_add_neg] at hsub
            exact (sub_eq_zero.mp hsub).symm
          rw [← h1, natCast_zsmul]
        obtain ⟨r, hr⟩ := hk
        rw [hr]
        change ((↑ux₁⁻¹ : ZMod (p ^ a)) * (r.val • x₁).1).val • x₁ = r.val • x₁
        have hf1 : (r.val • x₁).1 = r * x₁.1 := by
          rw [Prod.smul_fst, nsmul_eq_mul, ZMod.natCast_zmod_val]
        rw [hf1, ← hux₁_val, mul_left_comm, Units.inv_mul, mul_one]
      let ρ : M →+ M :=
        { toFun := fun m ↦ (↑uΓ⁻¹ : ZMod (p ^ a)).val • ∑ γ : Γ, αAut γ (ρ₀ (αAut γ⁻¹ m))
          map_zero' := by
            simp only [map_zero, Finset.sum_const_zero, smul_zero]
          map_add' := fun m₁ m₂ ↦ by
            simp only [map_add, Finset.sum_add_distrib, smul_add] }
      have hρ_mem : ∀ m : M, ρ m ∈ AM := fun m ↦
        nsmul_mem (sum_mem fun γ _ ↦ hAM_inv γ ▸ ⟨ρ₀ (αAut γ⁻¹ m), hρ₀_mem _, rfl⟩) _
      have hρ_id : ∀ m ∈ AM, ρ m = m := by
        intro m hm
        have hterm : ∀ γ : Γ, αAut γ (ρ₀ (αAut γ⁻¹ m)) = m := fun γ ↦ by
          have hm' : αAut γ⁻¹ m ∈ AM := hAM_inv γ⁻¹ ▸ ⟨m, hm, rfl⟩
          rw [hρ₀_id _ hm', ← hα_mul, mul_inv_cancel, hα_one]
        change (↑uΓ⁻¹ : ZMod (p ^ a)).val • ∑ γ : Γ, αAut γ (ρ₀ (αAut γ⁻¹ m)) = m
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← mul_nsmul',
          ← hmod_smul]
        have huΓ : (↑uΓ⁻¹ * ↑uΓ : ZMod (p ^ a)) = 1 := Units.inv_mul uΓ
        have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
        have hval_mul : ((↑uΓ⁻¹ : ZMod (p ^ a)).val * Nat.card Γ) % p ^ a = 1 % p ^ a := by
          have hc_val : (uΓ : ZMod (p ^ a)).val = Nat.card Γ % p ^ a := by
            change ((ZMod.unitOfCoprime (Nat.card Γ) (hcop.pow_right a) : ZMod (p ^ a))).val = _
            rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
          rw [Nat.mul_mod, ← hc_val, Nat.mod_eq_of_lt (ZMod.val_lt _), ← ZMod.val_mul, huΓ,
            ZMod.val_one'' hpa_gt1.ne', Nat.mod_eq_of_lt hpa_gt1]
        rw [hval_mul, hmod_smul, one_nsmul]
      have hρ_equiv : ∀ (δ : Γ) (m : M), ρ (αAut δ m) = αAut δ (ρ m) := by
        intro δ m
        simp only [ρ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_nsmul, map_sum]
        congr 1
        refine (Fintype.sum_equiv (Equiv.mulLeft δ) _ _ fun γ ↦ ?_).symm
        rw [Equiv.coe_mulLeft, mul_inv_rev]
        have h1 : αAut (γ⁻¹ * δ⁻¹) (αAut δ m) = αAut γ⁻¹ m := by
          rw [← hα_mul, mul_assoc, inv_mul_cancel, mul_one]
        have h2 : αAut (δ * γ) (ρ₀ (αAut γ⁻¹ m)) = αAut δ (αAut γ (ρ₀ (αAut γ⁻¹ m))) :=
          hα_mul δ γ _
        rw [h1, h2]
      let BM : AddSubgroup M := ρ.ker
      have hBM_inv : ∀ δ : Γ, BM.map (αAut δ).toAddMonoidHom = BM := by
        have hle : ∀ δ : Γ, BM.map (αAut δ).toAddMonoidHom ≤ BM := by
          rintro δ _ ⟨m, hm, rfl⟩
          change ρ (αAut δ m) = 0
          rw [hρ_equiv, AddMonoidHom.mem_ker.mp hm, map_zero]
        intro δ
        refine le_antisymm (hle δ) fun m hm ↦ ⟨αAut δ⁻¹ m, hle δ⁻¹ ⟨m, hm, rfl⟩, ?_⟩
        change αAut δ (αAut δ⁻¹ m) = m
        rw [← hα_mul, mul_inv_cancel, hα_one]
      let fPull : Multiplicative M ≃* P := eP.symm
      let A : Subgroup P := (AddSubgroup.toSubgroup AM).map fPull.toMonoidHom
      let B : Subgroup P := (AddSubgroup.toSubgroup BM).map fPull.toMonoidHom
      have hA_cyc : IsCyclic A := by
        have _ : IsCyclic (AddSubgroup.toSubgroup AM) :=
          isCyclic_iff_exists_zpowers_eq_top.mpr
            ⟨⟨Multiplicative.ofAdd x₁, AddSubgroup.mem_zmultiples x₁⟩, by
              rw [Subgroup.eq_top_iff']
              rintro ⟨y, hy⟩
              obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (show y.toAdd ∈ AM from hy)
              exact Subgroup.mem_zpowers_iff.mpr
                ⟨k, Subtype.ext (Multiplicative.toAdd.injective (by simpa [toAdd_zpow] using hk))⟩⟩
        exact isCyclic_of_surjective (fPull.toMonoidHom.subgroupMap _)
          (fPull.toMonoidHom.subgroupMap_surjective _)
      have hA_inv : ∀ γ : Γ, A.map (φ γ).toMonoidHom = A := by
        intro γ
        ext y
        simp only [A, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
        constructor
        · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
          refine ⟨Multiplicative.ofAdd (αAut γ m.toAdd), ?_, ?_⟩
          · exact hAM_inv γ ▸ ⟨m.toAdd, hm, rfl⟩
          · change eP.symm (eP (φ γ (eP.symm m))) = φ γ (eP.symm m)
            simp
        · rintro ⟨m, hm, rfl⟩
          have hm' : Multiplicative.toAdd m ∈ AM.map (αAut γ).toAddMonoidHom :=
            (hAM_inv γ).symm ▸ hm
          obtain ⟨m₀, hm₀, hm₀_eq⟩ := hm'
          refine ⟨fPull (Multiplicative.ofAdd m₀), ⟨Multiplicative.ofAdd m₀, hm₀, rfl⟩, ?_⟩
          change φ γ (eP.symm (Multiplicative.ofAdd m₀)) = eP.symm m
          have hm_eq : αAut γ m₀ = Multiplicative.toAdd m := hm₀_eq
          change (eP.symm.trans ((φ γ).trans eP)) (Multiplicative.ofAdd m₀) = m at hm_eq
          simpa using congrArg eP.symm hm_eq
      have hB_inv : ∀ γ : Γ, B.map (φ γ).toMonoidHom = B := by
        intro γ
        ext y
        simp only [B, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
        constructor
        · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
          refine ⟨Multiplicative.ofAdd (αAut γ m.toAdd), hBM_inv γ ▸ ⟨m.toAdd, hm, rfl⟩, ?_⟩
          change eP.symm (eP (φ γ (eP.symm m))) = φ γ (eP.symm m)
          simp
        · rintro ⟨m, hm, rfl⟩
          obtain ⟨m₀, hm₀, hm₀_eq⟩ := (hBM_inv γ).symm ▸ hm
          refine ⟨fPull (Multiplicative.ofAdd m₀), ⟨Multiplicative.ofAdd m₀, hm₀, rfl⟩, ?_⟩
          change φ γ (eP.symm (Multiplicative.ofAdd m₀)) = eP.symm m
          have hm_eq : αAut γ m₀ = Multiplicative.toAdd m := hm₀_eq
          change (eP.symm.trans ((φ γ).trans eP)) (Multiplicative.ofAdd m₀) = m at hm_eq
          simpa using congrArg eP.symm hm_eq
      have hinf : A ⊓ B = ⊥ := by
        rw [eq_bot_iff]
        rintro y ⟨⟨m₁, hm₁, rfl⟩, ⟨m₂, hm₂, heq⟩⟩
        have hm₁₂ : m₁ = m₂ := fPull.injective (by simpa using heq.symm)
        subst hm₁₂
        have h0 : Multiplicative.toAdd m₁ = 0 := (hρ_id _ hm₁).symm.trans hm₂
        change eP.symm (Multiplicative.ofAdd (Multiplicative.toAdd m₁)) = 1
        rw [h0]; simp
      have hsup : A ⊔ B = ⊤ := by
        rw [eq_top_iff]
        intro y _
        let m : M := (fPull.symm y).toAdd
        have hmA : fPull (Multiplicative.ofAdd (ρ m)) ∈ A := ⟨_, hρ_mem m, rfl⟩
        have hmB : fPull (Multiplicative.ofAdd (m - ρ m)) ∈ B := by
          refine ⟨_, ?_, rfl⟩
          change ρ (m - ρ m) = 0
          rw [map_sub, hρ_id (ρ m) (hρ_mem m), sub_self]
        have hprod : fPull (Multiplicative.ofAdd (ρ m)) *
            fPull (Multiplicative.ofAdd (m - ρ m)) = y := by
          rw [← map_mul, ← ofAdd_add, add_sub_cancel]
          exact fPull.apply_symm_apply y
        exact hprod ▸ Subgroup.mul_mem_sup hmA hmB
      have hB_cyc : IsCyclic B := by
        have hB_p : IsPGroup p B := hP.to_subgroup B
        have hA_p : IsPGroup p A := hP.to_subgroup A
        have hA_nontriv : Nontrivial A := by
          refine ⟨⟨1, ⟨fPull (Multiplicative.ofAdd x₁), ⟨_, AddSubgroup.mem_zmultiples x₁, rfl⟩⟩,
            fun h ↦ ?_⟩⟩
          have hx1 : fPull (Multiplicative.ofAdd x₁) = fPull (Multiplicative.ofAdd 0) := by
            simpa using (Subtype.ext_iff.mp h).symm
          have hx0 : x₁ = 0 := Multiplicative.ofAdd.injective (fPull.injective hx1)
          have hq0 : q x₁ = 0 := by rw [hx0, map_zero]
          exact one_ne_zero (hqx₁.symm.trans hq0)
        have hrankA : Group.rank A = 1 := Group.isCyclic_iff_rank_eq_one.mp hA_cyc
        let pA : P →* A :=
          { toFun := fun y ↦ ⟨fPull (Multiplicative.ofAdd (ρ (fPull.symm y).toAdd)),
              ⟨_, hρ_mem _, rfl⟩⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun y₁ y₂ ↦ Subtype.ext (by
              change fPull (Multiplicative.ofAdd (ρ (fPull.symm (y₁ * y₂)).toAdd)) =
                fPull (Multiplicative.ofAdd (ρ (fPull.symm y₁).toAdd)) *
                  fPull (Multiplicative.ofAdd (ρ (fPull.symm y₂).toAdd))
              rw [← map_mul, ← ofAdd_add, map_mul, toAdd_mul, map_add]) }
        let pB : P →* B :=
          { toFun := fun y ↦
              let m := (fPull.symm y).toAdd
              ⟨fPull (Multiplicative.ofAdd (m - ρ m)), ⟨_, by
                change ρ (m - ρ m) = 0
                rw [map_sub, hρ_id (ρ m) (hρ_mem m), sub_self], rfl⟩⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun y₁ y₂ ↦ Subtype.ext (by
              change fPull (Multiplicative.ofAdd
                  ((fPull.symm (y₁ * y₂)).toAdd - ρ (fPull.symm (y₁ * y₂)).toAdd)) =
                fPull (Multiplicative.ofAdd ((fPull.symm y₁).toAdd - ρ (fPull.symm y₁).toAdd)) *
                  fPull (Multiplicative.ofAdd ((fPull.symm y₂).toAdd - ρ (fPull.symm y₂).toAdd))
              rw [← map_mul, ← ofAdd_add, map_mul, toAdd_mul, map_add, sub_add_sub_comm]) }
        let πAB : P →* (A ⧸ frattini A) × (B ⧸ frattini B) :=
          ((QuotientGroup.mk' (frattini A)).comp pA).prod
            ((QuotientGroup.mk' (frattini B)).comp pB)
        have hπ_surj : Function.Surjective πAB := by
          rintro ⟨qa, qb⟩
          obtain ⟨⟨yA, ⟨mA, hmA, rfl⟩⟩, rfl⟩ := QuotientGroup.mk'_surjective (frattini A) qa
          obtain ⟨⟨yB, ⟨mB, hmB, rfl⟩⟩, rfl⟩ := QuotientGroup.mk'_surjective (frattini B) qb
          refine ⟨fPull (mA * mB), ?_⟩
          have hρA : ρ mA.toAdd = mA.toAdd := hρ_id _ hmA
          have hρB : ρ mB.toAdd = 0 := hmB
          have hpA_eq : pA (fPull (mA * mB)) = ⟨fPull mA, ⟨mA, hmA, rfl⟩⟩ := by
            apply Subtype.ext
            change fPull (Multiplicative.ofAdd (ρ (fPull.symm (fPull (mA * mB))).toAdd)) = fPull mA
            rw [fPull.symm_apply_apply, toAdd_mul, map_add, hρA, hρB, add_zero, ofAdd_toAdd]
          have hpB_eq : pB (fPull (mA * mB)) = ⟨fPull mB, ⟨mB, hmB, rfl⟩⟩ := by
            apply Subtype.ext
            change fPull (Multiplicative.ofAdd
              ((fPull.symm (fPull (mA * mB))).toAdd -
                ρ (fPull.symm (fPull (mA * mB))).toAdd)) = fPull mB
            rw [fPull.symm_apply_apply, toAdd_mul, map_add, hρA, hρB, add_zero,
              add_sub_cancel_left, ofAdd_toAdd]
          exact Prod.ext (congrArg (QuotientGroup.mk' (frattini A)) hpA_eq)
            (congrArg (QuotientGroup.mk' (frattini B)) hpB_eq)
        have _ : Group.IsMetacyclic ((A ⧸ frattini A) × (B ⧸ frattini B)) :=
          Group.IsMetacyclic.of_surjective πAB hπ_surj
        have hdvd_sq : Nat.card ((A ⧸ frattini A) × (B ⧸ frattini B)) ∣ p ^ 2 :=
          Group.IsMetacyclic.natCard_dvd_sq_of_pow_prime_eq_one hp fun ⟨qa, qb⟩ ↦
            Prod.ext (hA_p.quotient_frattini_pow_eq_one qa) (hB_p.quotient_frattini_pow_eq_one qb)
        rw [Nat.card_prod, hA_p.natCard_quotient_frattini_eq_pow_rank,
          hB_p.natCard_quotient_frattini_eq_pow_rank, hrankA, ← pow_add] at hdvd_sq
        have hle2 : 1 + Group.rank B ≤ 2 :=
          (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd_sq
        exact Group.isCyclic_iff_rank_le_one.mpr (by omega)
      exact ⟨A, B, hA_cyc, hB_cyc, hA_inv, hB_inv, hinf, hsup⟩

/-- Given a coprime operator action `φ : Γ →* MulAut P` preserving a normal commutative subgroup
`A ◁ P`, every coset in `P ⧸ A` fixed by `Γ` contains an element `b ∈ P` fixed by `Γ`. -/
theorem exists_fixed_lift_of_comm {P Γ : Type*} [Group P] [Group Γ] [Finite Γ]
    (φ : Γ →* MulAut P) (A : Subgroup P) [A.Normal] [IsMulCommutative A]
    (hA_inv : ∀ γ : Γ, A.map (φ γ).toMonoidHom = A)
    (hcop : Nat.Coprime (Nat.card Γ) (Nat.card A))
    (x₀ : P) (hx₀ : ∀ γ : Γ, (φ γ x₀ : P ⧸ A) = (x₀ : P ⧸ A)) :
    ∃ b : P, (b : P ⧸ A) = (x₀ : P ⧸ A) ∧ ∀ γ : Γ, φ γ b = b := by
  have _ : Fintype Γ := Fintype.ofFinite Γ
  let _ : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := IsMulCommutative.is_comm.comm }
  let c : Γ → A := fun γ ↦ ⟨x₀⁻¹ * φ γ x₀, QuotientGroup.eq.mp (hx₀ γ).symm⟩
  let α : Γ → A →* A := fun δ ↦
    { toFun := fun u ↦ ⟨φ δ u.1,
        SetLike.ext_iff.mp (hA_inv δ) _ |>.mp (Subgroup.mem_map_of_mem (φ δ).toMonoidHom u.2)⟩
      map_one' := Subtype.ext (map_one (φ δ))
      map_mul' := fun u v ↦ Subtype.ext (map_mul (φ δ) u.1 v.1) }
  have hα_c : ∀ δ γ : Γ, α δ (c γ) = (c δ)⁻¹ * c (δ * γ) := fun δ γ ↦ by
    ext
    change φ δ (x₀⁻¹ * φ γ x₀) = (x₀⁻¹ * φ δ x₀)⁻¹ * (x₀⁻¹ * φ (δ * γ) x₀)
    have hmul : φ (δ * γ) x₀ = φ δ (φ γ x₀) := by rw [map_mul]; rfl
    rw [map_mul, map_inv, hmul]; group
  let s : A := ∏ γ : Γ, c γ
  have hα_s : ∀ δ : Γ, α δ s = (c δ)⁻¹ ^ Nat.card Γ * s := fun δ ↦ by
    simp only [s, map_prod, hα_c, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    congr 1
    exact Fintype.prod_equiv (Equiv.mulLeft δ) _ _ fun _ ↦ rfl
  let u : A := (powCoprime hcop.symm).symm s
  have hu_pow : u ^ Nat.card Γ = s := (powCoprime hcop.symm).apply_symm_apply s
  have hα_u : ∀ δ : Γ, α δ u = (c δ)⁻¹ * u := fun δ ↦
    (powCoprime hcop.symm).injective <| by
      change (α δ u) ^ Nat.card Γ = ((c δ)⁻¹ * u) ^ Nat.card Γ
      rw [← map_pow, hu_pow, hα_s, mul_pow, hu_pow]
  refine ⟨x₀ * u.1, ?_, fun δ ↦ ?_⟩
  · rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u.1).mpr u.2, mul_one]
  · calc φ δ (x₀ * u.1) = φ δ x₀ * (α δ u).1 := map_mul (φ δ) x₀ u.1
      _ = x₀ * (c δ).1 * ((c δ)⁻¹ * u).1 := by
        have hc : φ δ x₀ = x₀ * (c δ).1 := by simp [c]
        rw [hc, hα_u]
      _ = x₀ * u.1 := by simp [mul_assoc]

private def zmodPowHom {G : Type*} [Group G] {k : ℕ} [NeZero k] (g : G) (hg : g ^ k = 1) :
    Multiplicative (ZMod k) →* G where
  toFun z := g ^ z.toAdd.val
  map_one' := by change g ^ (0 : ZMod k).val = 1; simp
  map_mul' x y := by
    have hmod : ∀ t : ℕ, g ^ (t % k) = g ^ t := fun t ↦ by
      conv_rhs => rw [← Nat.div_add_mod t k, pow_add, pow_mul, hg, one_pow, one_mul]
    change g ^ (x.toAdd + y.toAdd).val = g ^ x.toAdd.val * g ^ y.toAdd.val
    rw [ZMod.val_add, hmod, pow_add]

private lemma zmodPowHom_surjective_of_zpowers_eq_top {G : Type*} [Group G] {k : ℕ} [NeZero k]
    {g : G} (hg : g ^ k = 1) (hgen : Subgroup.zpowers g = ⊤) :
    Function.Surjective (zmodPowHom g hg) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.zpowers_le]
  refine ⟨Multiplicative.ofAdd (1 : ZMod k), ?_⟩
  change g ^ (1 : ZMod k).val = g
  have hmod : g ^ (1 % k) = g ^ 1 := by
    conv_rhs => rw [← Nat.div_add_mod 1 k, pow_add, pow_mul, hg, one_pow, one_mul]
  rw [ZMod.val_one_eq_one_mod, hmod, pow_one]

/-- If `P` is a finite `p`-group with a `Γ`-invariant cyclic normal subgroup `A ◁ P` (`|A| = p ^ m`)
and a `Γ`-fixed element `b ∈ P` whose coset generates `P ⧸ A` (`|P ⧸ A| = p ^ n`), then there is a
semidirect product `Multiplicative (ZMod (p ^ m)) ⋊[ψ] (Multiplicative (ZMod (p ^ (m + n))) × Γ)`
surjecting onto `P ⋊[φ] Γ` compatibly with projection onto `Γ`. -/
theorem semidirect_surjection_of_cyclic_normal_fixed_lift {P Γ : Type*} [Group P]
    [Group Γ] [Finite P] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P)
    (φ : Γ →* MulAut P) (A : Subgroup P) [A.Normal] (hA_cyc : IsCyclic A)
    (hA_inv : ∀ γ : Γ, A.map (φ γ).toMonoidHom = A)
    (b : P) (hb_fix : ∀ γ : Γ, φ γ b = b) (hb_gen : Subgroup.zpowers (b : P ⧸ A) = ⊤) :
    ∃ (m n : ℕ)
      (ψ : (Multiplicative (ZMod (p ^ (m + n))) × Γ) →* MulAut (Multiplicative (ZMod (p ^ m))))
      (π : Multiplicative (ZMod (p ^ m)) ⋊[ψ] (Multiplicative (ZMod (p ^ (m + n))) × Γ) →*
        P ⋊[φ] Γ),
      Function.Surjective π ∧
        SemidirectProduct.rightHom.comp π =
          (MonoidHom.snd (Multiplicative (ZMod (p ^ (m + n)))) Γ).comp
            SemidirectProduct.rightHom := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hP.to_subgroup A)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hP.to_quotient A)
  have _ : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have _ : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have _ : NeZero (p ^ (m + n)) := ⟨(pow_pos hp.pos (m + n)).ne'⟩
  obtain ⟨a, ha_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hA_cyc
  have ha_pow : a ^ (p ^ m) = 1 := hm ▸ pow_card_eq_one'
  have hfA_surj : Function.Surjective (zmodPowHom a ha_pow) :=
    zmodPowHom_surjective_of_zpowers_eq_top ha_pow ha_gen
  have hfA_bij : Function.Bijective (zmodPowHom a ha_pow) := by
    let _ := Fintype.ofFinite A
    have hcard : Fintype.card (Multiplicative (ZMod (p ^ m))) = Fintype.card A := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hm]
    exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hfA_surj, hcard⟩
  let eA : Multiplicative (ZMod (p ^ m)) ≃* A := MulEquiv.ofBijective (zmodPowHom a ha_pow) hfA_bij
  have hb_qn : (b : P ⧸ A) ^ (p ^ n) = 1 := hn ▸ pow_card_eq_one'
  have hb_memA : b ^ (p ^ n) ∈ A := (QuotientGroup.eq_one_iff _).mp hb_qn
  have hb_pow : b ^ (p ^ (m + n)) = 1 := by
    rw [add_comm, pow_add, pow_mul]
    exact congrArg Subtype.val (hm ▸ pow_card_eq_one' (x := (⟨b ^ (p ^ n), hb_memA⟩ : A)))
  let E := P ⋊[φ] Γ
  have hinl_pow : (SemidirectProduct.inl b : E) ^ (p ^ (m + n)) = 1 := by
    rw [← map_pow, hb_pow, map_one]
  let fb : Multiplicative (ZMod (p ^ (m + n))) →* E :=
    zmodPowHom (SemidirectProduct.inl b) hinl_pow
  have hcomm_fb_inr : ∀ (y : Multiplicative (ZMod (p ^ (m + n)))) (γ : Γ),
      Commute (fb y) (SemidirectProduct.inr γ) := by
    intro y γ
    have hc1 : Commute (SemidirectProduct.inr γ : E) (SemidirectProduct.inl b) := by
      rw [Commute, SemiconjBy]
      calc (SemidirectProduct.inr γ : E) * SemidirectProduct.inl b
          = (SemidirectProduct.inr γ * SemidirectProduct.inl b * (SemidirectProduct.inr γ)⁻¹) *
              SemidirectProduct.inr γ := by group
        _ = SemidirectProduct.inl (φ γ b) * SemidirectProduct.inr γ := by
            rw [← map_inv (SemidirectProduct.inr : Γ →* E), ← SemidirectProduct.inl_aut]
        _ = SemidirectProduct.inl b * SemidirectProduct.inr γ := by rw [hb_fix]
    exact hc1.symm.pow_left y.toAdd.val
  let fg : Multiplicative (ZMod (p ^ (m + n))) × Γ →* E :=
    fb.noncommCoprod SemidirectProduct.inr hcomm_fb_inr
  let AE : Subgroup E := A.map SemidirectProduct.inl
  have _ : AE.Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := hx
    have hg : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
      (SemidirectProduct.inl_left_mul_inr_right g).symm
    rw [hg]
    have h1 : (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right : E) *
        SemidirectProduct.inl u *
        (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right : E)⁻¹ =
        SemidirectProduct.inl (g.left * φ g.right u * g.left⁻¹) := by
      calc (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right : E) *
            SemidirectProduct.inl u *
            (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right : E)⁻¹
          = SemidirectProduct.inl g.left *
            ((SemidirectProduct.inr g.right : E) * SemidirectProduct.inl u *
              (SemidirectProduct.inr g.right : E)⁻¹) *
            (SemidirectProduct.inl g.left : E)⁻¹ := by group
        _ = SemidirectProduct.inl (g.left * φ g.right u * g.left⁻¹) := by
            rw [← map_inv (SemidirectProduct.inr : Γ →* E), ← SemidirectProduct.inl_aut,
              ← map_inv, ← map_mul, ← map_mul]
    rw [h1]
    have hmem : φ g.right u ∈ A := hA_inv g.right ▸ ⟨u, hu, rfl⟩
    exact ⟨g.left * φ g.right u * g.left⁻¹, ‹A.Normal›.conj_mem _ hmem g.left, rfl⟩
  let eZ : Multiplicative (ZMod (p ^ m)) ≃* AE :=
    eA.trans (A.equivMapOfInjective SemidirectProduct.inl SemidirectProduct.inl_injective)
  let ψ : (Multiplicative (ZMod (p ^ (m + n))) × Γ) →* MulAut (Multiplicative (ZMod (p ^ m))) :=
    ((MulAut.congr eZ.symm).toMonoidHom.comp MulAut.conjNormal).comp fg
  let fl : Multiplicative (ZMod (p ^ m)) →* E := AE.subtype.comp eZ.toMonoidHom
  let π : Multiplicative (ZMod (p ^ m)) ⋊[ψ] (Multiplicative (ZMod (p ^ (m + n))) × Γ) →* E :=
    SemidirectProduct.lift fl fg fun q ↦ by
      refine MonoidHom.ext fun z ↦ ?_
      change (eZ (eZ.symm (MulAut.conjNormal (fg q) (eZ z))) : E) = fg q * (eZ z : E) * (fg q)⁻¹
      rw [eZ.apply_symm_apply]; rfl
  refine ⟨m, n, ψ, π, ?_, ?_⟩
  · intro w
    obtain ⟨y₀, hy₀⟩ := zmodPowHom_surjective_of_zpowers_eq_top hb_qn hb_gen (w.left : P ⧸ A)
    let k : ℕ := y₀.toAdd.val
    have hk_lt : k < p ^ (m + n) :=
      lt_of_lt_of_le (ZMod.val_lt y₀.toAdd) (Nat.pow_le_pow_right hp.pos (Nat.le_add_left n m))
    have hbk_q : ((b ^ k : P) : P ⧸ A) = (w.left : P ⧸ A) := by simpa [zmodPowHom, k] using hy₀
    have hu_mem : w.left * (b ^ k)⁻¹ ∈ A := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hbk_q,
        mul_inv_cancel]
    let z : Multiplicative (ZMod (p ^ m)) := eA.symm ⟨w.left * (b ^ k)⁻¹, hu_mem⟩
    let y : Multiplicative (ZMod (p ^ (m + n))) := Multiplicative.ofAdd (k : ZMod (p ^ (m + n)))
    refine ⟨SemidirectProduct.inl z * SemidirectProduct.inr (y, w.right), ?_⟩
    rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
    have hfl : fl z = SemidirectProduct.inl (w.left * (b ^ k)⁻¹) := by
      change AE.subtype (A.equivMapOfInjective SemidirectProduct.inl SemidirectProduct.inl_injective
        (eA (eA.symm ⟨w.left * (b ^ k)⁻¹, hu_mem⟩))) = _
      rw [eA.apply_symm_apply]; rfl
    have hfg : fg (y, w.right) = SemidirectProduct.inl (b ^ k) * SemidirectProduct.inr w.right := by
      simp [fg, fb, zmodPowHom, y, ZMod.val_natCast_of_lt hk_lt]
    rw [hfl, hfg, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
    exact SemidirectProduct.inl_left_mul_inr_right w
  · refine SemidirectProduct.hom_ext (MonoidHom.ext fun z ↦ ?_) (MonoidHom.ext fun ⟨y, γ⟩ ↦ ?_)
    · simp only [MonoidHom.comp_apply, π, SemidirectProduct.lift_inl,
        SemidirectProduct.rightHom_inl, map_one]
      change (fl z).right = 1
      obtain ⟨_, ⟨u, _, rfl⟩⟩ := eZ z
      rfl
    · simp only [MonoidHom.comp_apply, π, SemidirectProduct.lift_inr]
      have hfg' : fg (y, γ) = fb y * SemidirectProduct.inr γ := by simp [fg]
      rw [hfg', map_mul, SemidirectProduct.rightHom_inr]
      have hfb_right : SemidirectProduct.rightHom (fb y) = 1 := by
        change SemidirectProduct.rightHom ((SemidirectProduct.inl b : E) ^ y.toAdd.val) = 1
        rw [map_pow, SemidirectProduct.rightHom_inl, one_pow]
      rw [hfb_right, one_mul]
      rfl

end TauCeti.Algebra.SchacherSonnProof
