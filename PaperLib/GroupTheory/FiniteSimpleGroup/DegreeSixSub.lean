module

public import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeSix
public import PaperLib.GroupTheory.FiniteSimpleGroup.PermFactorization

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow

/-!
# Degree 6 Substructure for Alternating Factorizations

Supporting lemmas for the degree 6 case of the Liebeck–Praeger–Saxl alternating factorization
theorem.

## Main declarations

- `Equiv.Perm.deg_six_K_structure`: structure of `K ≤ S_6` with `A_6 ≰ K`, `5 ∣ |K|`,
  stabilizing no subset of size `1, 2, 4, 5` (`K` transitive, `|K ⊓ A_6| = 60`,
  `K ⊓ A_6 ≃* A_5`).
- `Equiv.Perm.not_three_homogeneous_of_card_60_six`: no subgroup of `A_6` of order `60` is
  `3`-homogeneous.
- `Equiv.Perm.sylow_two_a5_props`: properties of Sylow `2`-subgroups of `A_5`.
- `Equiv.Perm.deg_six_intransitive_H`: intransitive factor `H` (stabilizing no subset of size
  `1, 2, 4, 5`) yields the homogeneous subfactor pair case.
-/

@[expose] public section

namespace Equiv.Perm

section DegreeSixSubHelpers

private lemma not_A6_index_le_five {L : Subgroup (alternatingGroup (Fin 6))}
    (hLne : L ≠ ⊤) (hidx : L.index ≤ 5) : False := by
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 6)) :=
    alternatingGroup.isSimpleGroup (by simp)
  let φ : alternatingGroup (Fin 6) →* Perm (alternatingGroup (Fin 6) ⧸ L) :=
    MulAction.toPermHom (alternatingGroup (Fin 6)) (alternatingGroup (Fin 6) ⧸ L)
  have hker_le : φ.ker ≤ L := fun g hg ↦ by
    let q1 : alternatingGroup (Fin 6) ⧸ L := QuotientGroup.mk (1 : alternatingGroup (Fin 6))
    have h1 := Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp hg) q1
    change g • q1 = q1 at h1
    have h2 : (QuotientGroup.mk g : alternatingGroup (Fin 6) ⧸ L) = QuotientGroup.mk 1 := by
      simpa [q1] using h1
    rw [QuotientGroup.eq, mul_one] at h2
    exact L.inv_mem_iff.mp h2
  have hker_ne_top : φ.ker ≠ ⊤ := fun htop ↦ hLne (top_le_iff.mp (htop ▸ hker_le))
  have hker_bot : φ.ker = ⊥ :=
    φ.normal_ker.eq_bot_or_eq_top.resolve_right hker_ne_top
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  have hd : Nat.card (alternatingGroup (Fin 6)) ∣ L.index.factorial := by
    have h1 := Subgroup.card_dvd_of_injective φ hinj
    rwa [Nat.card_perm, ← Subgroup.index_eq_card] at h1
  have hcard : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [card_alternatingGroup_fin (by decide)]; decide
  have hfac : L.index.factorial ≤ 120 :=
    (Nat.factorial_le hidx).trans (by decide)
  have hle360 : 360 ≤ L.index.factorial :=
    hcard ▸ Nat.le_of_dvd (Nat.factorial_pos _) hd
  omega

/-- If `K ≤ Perm (Fin 6)` does not contain `A_6`, satisfies `5 ∣ |K|`, and stabilizes no subset
of size `1, 2, 4, 5`, then `K` is transitive, `|K ⊓ A_6| = 60`, and `K ⊓ A_6 ≃* A_5`. -/
theorem deg_six_K_structure {K : Subgroup (Perm (Fin 6))}
    (hnoK : ¬ alternatingGroup (Fin 6) ≤ K) (h5K : 5 ∣ Nat.card K)
    (hno_stab : ∀ S : Finset (Fin 6),
      (S.card = 1 ∨ S.card = 2 ∨ S.card = 4 ∨ S.card = 5) →
      ¬ ∀ σ ∈ K, ∀ x : Fin 6, x ∈ S ↔ σ x ∈ S) :
    MulAction.IsPretransitive K (Fin 6) ∧
      Nat.card ↥(K ⊓ alternatingGroup (Fin 6)) = 60 ∧
      Nonempty (↥(K ⊓ alternatingGroup (Fin 6)) ≃* alternatingGroup (Fin 5)) := by
  classical
  have hKtr : MulAction.IsPretransitive K (Fin 6) := by
    by_contra hntr
    obtain ⟨S, hS1, hS6, hKstab⟩ := exists_stabilizes_of_not_isPretransitive hntr
    have hS3 : S.card = 3 := by
      have hc : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
      rcases hc with h | h | h | h | h
      · exact (hno_stab S (Or.inl h) hKstab).elim
      · exact (hno_stab S (Or.inr (Or.inl h)) hKstab).elim
      · exact h
      · exact (hno_stab S (Or.inr (Or.inr (Or.inl h))) hKstab).elim
      · exact (hno_stab S (Or.inr (Or.inr (Or.inr h))) hKstab).elim
    have hd := card_dvd_card_restrict_mul_factorial_compl hKstab
    have hSc : Sᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hdS : Nat.card (restrictStabHom S K hKstab).range ∣ 6 := by
      have h := Subgroup.card_subgroup_dvd_card (restrictStabHom S K hKstab).range
      rw [Nat.card_perm, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe, hS3] at h
      exact h
    have hd36 : Nat.card K ∣ 36 := by
      rw [hSc] at hd
      exact hd.trans (Nat.mul_dvd_mul_right hdS _)
    have h5_36 := h5K.trans hd36
    omega
  have : MulAction.IsPretransitive K (Fin 6) := hKtr
  have hKprim : MulAction.IsPreprimitive K (Fin 6) :=
    isPreprimitive_of_prime_dvd_card_gt_half (p := 5) Nat.prime_five (by decide) h5K
  let KA : Subgroup (Perm (Fin 6)) := K ⊓ alternatingGroup (Fin 6)
  have h5KA : 5 ∣ Nat.card KA := by
    rcases card_inf_alternating_eq_or_two_mul K with ⟨_, heq⟩ | ⟨_, h2⟩
    · rwa [heq]
    · have : 5 ∣ 2 * Nat.card KA := h2.symm ▸ h5K
      exact (Nat.Prime.dvd_mul Nat.prime_five).mp this |>.resolve_left (by decide)
  have hKA_tr : MulAction.IsPretransitive KA (Fin 6) := by
    have hnorm : (KA.subgroupOf K).Normal := by
      constructor; intro n hn g
      refine ⟨K.mul_mem (K.mul_mem g.2 hn.1) (K.inv_mem g.2), ?_⟩
      change g.1 * n.1 * g.1⁻¹ ∈ alternatingGroup (Fin 6)
      rw [mem_alternatingGroup]
      have hnA : Perm.sign n.1 = 1 := mem_alternatingGroup.mp hn.2
      simp [map_mul, hnA]
    have hnt : MulAction.fixedPoints (KA.subgroupOf K) (Fin 6) ≠ _root_.Set.univ := by
      intro hfix
      have hpos : 1 < Nat.card KA :=
        Nat.lt_of_lt_of_le (by decide) (Nat.le_of_dvd Nat.card_pos h5KA)
      have hne_bot : KA ≠ ⊥ := fun hbot ↦ by rw [hbot, Subgroup.card_bot] at hpos; omega
      obtain ⟨g, hgKA, hg1⟩ : ∃ g ∈ KA, g ≠ 1 := by
        by_contra hall; push Not at hall
        exact hne_bot (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx))
      apply hg1; apply Equiv.ext; intro a
      exact (hfix ▸ Set.mem_univ a : a ∈ MulAction.fixedPoints (KA.subgroupOf K) (Fin 6))
        ⟨⟨g, hgKA.1⟩, hgKA⟩
    have htr_sub := hKprim.isQuasiPreprimitive.isPretransitive_of_normal
      (N := KA.subgroupOf K) hnt
    constructor; intro x y
    obtain ⟨⟨⟨g, _⟩, hgKA⟩, hxy⟩ := htr_sub.exists_smul_eq x y
    exact ⟨⟨g, hgKA⟩, hxy⟩
  have h6KA : 6 ∣ Nat.card KA := by
    have : MulAction.IsPretransitive KA (Fin 6) := hKA_tr
    have hmul := Subgroup.card_mul_index (MulAction.stabilizer KA (0 : Fin 6))
    have hidx : (MulAction.stabilizer KA (0 : Fin 6)).index = 6 := by
      rw [Subgroup.index_eq_card,
        ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer KA (0 : Fin 6)),
        MulAction.orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
    rw [hidx] at hmul
    exact ⟨_, hmul.symm.trans (mul_comm _ _)⟩
  have h30KA : 30 ∣ Nat.card KA :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h5KA h6KA
  have hKA_dvd360 : Nat.card KA ∣ 360 := by
    have h1 := Subgroup.card_dvd_of_le (inf_le_right : KA ≤ alternatingGroup (Fin 6))
    rwa [card_alternatingGroup_fin (by decide)] at h1
  have hKA_ne360 : Nat.card KA ≠ 360 := fun h360 ↦ by
    have hA6 : Nat.card (alternatingGroup (Fin 6)) = 360 := by
      rw [card_alternatingGroup_fin (by decide)]; decide
    have heq : KA = alternatingGroup (Fin 6) :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
    exact hnoK (heq ▸ inf_le_left)
  have hKA_le60 : Nat.card KA ≤ 60 := by
    by_contra hgt
    let L : Subgroup (alternatingGroup (Fin 6)) := KA.subgroupOf (alternatingGroup (Fin 6))
    have hLcard : Nat.card L = Nat.card KA :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
    have hA6 : Nat.card (alternatingGroup (Fin 6)) = 360 := by
      rw [card_alternatingGroup_fin (by decide)]; decide
    have hmul := Subgroup.card_mul_index L
    rw [hLcard, hA6] at hmul
    have hLne : L ≠ ⊤ := fun htop ↦ by
      rw [htop, Subgroup.card_top, hA6] at hLcard; exact hKA_ne360 hLcard.symm
    have hidx5 : L.index ≤ 5 := by
      by_contra h6
      have hge : 61 * 6 ≤ Nat.card KA * L.index := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact not_A6_index_le_five hLne hidx5
  have hKA_ne30 : Nat.card KA ≠ 30 := fun h30 ↦ by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨P5⟩ := Sylow.nonempty (p := 5) (G := KA)
    obtain ⟨P3⟩ := Sylow.nonempty (p := 3) (G := KA)
    have hP5_all : ∀ P : Sylow 5 KA, Nat.card P = 5 := fun P ↦ by
      rw [P.card_eq_multiplicity, h30]
      exact pow_factorization_eq_of_dvd_of_not_dvd (k := 1) Nat.prime_five (by decide)
        (by decide) (by decide)
    have hP3_all : ∀ P : Sylow 3 KA, Nat.card P = 3 := fun P ↦ by
      rw [P.card_eq_multiplicity, h30]
      exact pow_factorization_eq_of_dvd_of_not_dvd (k := 1) Nat.prime_three (by decide)
        (by decide) (by decide)
    have hP5_card : Nat.card P5 = 5 := hP5_all P5
    have hP3_card : Nat.card P3 = 3 := hP3_all P3
    have hn5_dvd : Nat.card (Sylow 5 KA) ∣ 6 := by
      have hd := card_sylow_dvd_index' P5
      have hmul := Subgroup.card_mul_index P5.toSubgroup
      rw [hP5_card, h30] at hmul
      have hidx : P5.toSubgroup.index = 6 := by omega
      rwa [hidx] at hd
    have hn5_mod : Nat.card (Sylow 5 KA) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 KA
    have hn5_cases : Nat.card (Sylow 5 KA) = 1 ∨ Nat.card (Sylow 5 KA) = 6 := by
      have hle := Nat.le_of_dvd (by decide) hn5_dvd
      have hpos : 0 < Nat.card (Sylow 5 KA) := Nat.card_pos
      have hne4 : Nat.card (Sylow 5 KA) ≠ 4 := fun h ↦ by rw [h] at hn5_dvd; omega
      have hne5 : Nat.card (Sylow 5 KA) ≠ 5 := fun h ↦ by rw [h] at hn5_dvd; omega
      rcases (show Nat.card (Sylow 5 KA) = 1 ∨ Nat.card (Sylow 5 KA) = 2 ∨
          Nat.card (Sylow 5 KA) = 3 ∨ Nat.card (Sylow 5 KA) = 6 by omega) with h | h | h | h
      · exact Or.inl h
      · exfalso; rw [h] at hn5_mod; exact absurd hn5_mod (by decide)
      · exfalso; rw [h] at hn5_mod; exact absurd hn5_mod (by decide)
      · exact Or.inr h
    have hn3_dvd : Nat.card (Sylow 3 KA) ∣ 10 := by
      have hd := card_sylow_dvd_index' P3
      have hmul := Subgroup.card_mul_index P3.toSubgroup
      rw [hP3_card, h30] at hmul
      have hidx : P3.toSubgroup.index = 10 := by omega
      rwa [hidx] at hd
    have hn3_mod : Nat.card (Sylow 3 KA) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 KA
    have hn3_cases : Nat.card (Sylow 3 KA) = 1 ∨ Nat.card (Sylow 3 KA) = 10 := by
      have hle := Nat.le_of_dvd (by decide) hn3_dvd
      have hpos : 0 < Nat.card (Sylow 3 KA) := Nat.card_pos
      have hne3 : Nat.card (Sylow 3 KA) ≠ 3 := fun h ↦ by rw [h] at hn3_dvd; omega
      have hne4 : Nat.card (Sylow 3 KA) ≠ 4 := fun h ↦ by rw [h] at hn3_dvd; omega
      have hne6 : Nat.card (Sylow 3 KA) ≠ 6 := fun h ↦ by rw [h] at hn3_dvd; omega
      have hne7 : Nat.card (Sylow 3 KA) ≠ 7 := fun h ↦ by rw [h] at hn3_dvd; omega
      have hne8 : Nat.card (Sylow 3 KA) ≠ 8 := fun h ↦ by rw [h] at hn3_dvd; omega
      have hne9 : Nat.card (Sylow 3 KA) ≠ 9 := fun h ↦ by rw [h] at hn3_dvd; omega
      rcases (show Nat.card (Sylow 3 KA) = 1 ∨ Nat.card (Sylow 3 KA) = 2 ∨
          Nat.card (Sylow 3 KA) = 5 ∨ Nat.card (Sylow 3 KA) = 10 by omega) with h | h | h | h
      · exact Or.inl h
      · exfalso; rw [h] at hn3_mod; exact absurd hn3_mod (by decide)
      · exfalso; rw [h] at hn3_mod; exact absurd hn3_mod (by decide)
      · exact Or.inr h
    have h5_P5 : 5 ∣ Fintype.card P5 := by rw [← Nat.card_eq_fintype_card, hP5_card]
    obtain ⟨g5, hg5_ord⟩ := exists_prime_orderOf_dvd_card 5 h5_P5
    have hg5_ord' : orderOf g5.1.1 = 5 := by
      have h1 : orderOf g5.1 = 5 := by simpa [Subgroup.orderOf_coe] using hg5_ord
      simpa [Subgroup.orderOf_coe] using h1
    have hg5_cyc : g5.1.1.IsCycle ∧ g5.1.1.support.card = 5 := by
      obtain ⟨m, hm1, hms, hct⟩ :=
        cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_five hg5_ord'
      have hm1' : m = 1 := by
        have hle : g5.1.1.support.card ≤ 6 := by simpa using Finset.card_le_univ g5.1.1.support
        omega
      subst hm1'
      exact ⟨Perm.card_cycleType_eq_one.mp (by rw [hct]; rfl), by omega⟩
    have h3_P3 : 3 ∣ Fintype.card P3 := by rw [← Nat.card_eq_fintype_card, hP3_card]
    obtain ⟨g3, hg3_ord⟩ := exists_prime_orderOf_dvd_card 3 h3_P3
    have hg3_ord' : orderOf g3.1.1 = 3 := by
      have h1 : orderOf g3.1 = 3 := by simpa [Subgroup.orderOf_coe] using hg3_ord
      simpa [Subgroup.orderOf_coe] using h1
    rcases hn5_cases with hn5_1 | hn5_6
    · -- Unique Sylow 5 `P5 ◁ KA` fixes the unique fixed point of `g5`, contradicting `hKA_tr`.
      have : Subsingleton (Sylow 5 KA) := (Nat.card_eq_one_iff_unique.mp hn5_1).1
      have hP5_norm : P5.toSubgroup.Normal := P5.normal_of_subsingleton
      let g5' : KA := g5.1
      have hP5_eq : P5.toSubgroup = Subgroup.zpowers g5' := by
        refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g5.2) ?_).symm
        rw [Nat.card_zpowers, hP5_card]
        have : orderOf g5' = 5 := by simpa [g5', Subgroup.orderOf_coe] using hg5_ord
        exact le_of_eq this.symm
      have hcard5 : g5'.1.support.card = 5 := hg5_cyc.2
      have hcompl1 : g5'.1.supportᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, hcard5]
      obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcompl1
      have hx₀_fix : g5'.1 x₀ = x₀ := by
        have : x₀ ∈ g5'.1.supportᶜ := hx₀ ▸ Finset.mem_singleton_self x₀
        exact Perm.notMem_support.mp (Finset.mem_compl.mp this)
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < g5'.1.support.card)
      have hy₀_ne : g5'.1 y₀ ≠ y₀ := Perm.mem_support.mp hy₀
      obtain ⟨k, hk⟩ := hKA_tr.exists_smul_eq x₀ y₀
      have hconj : k * g5' * k⁻¹ ∈ Subgroup.zpowers g5' :=
        hP5_eq ▸ hP5_norm.conj_mem g5' g5.2 k
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hconj
      have hm' : g5'.1 ^ m = k.1 * g5'.1 * k.1⁻¹ := by
        have := congrArg Subtype.val hm; simpa using this
      have hky_fix : (g5'.1 ^ m) y₀ = y₀ := by
        rw [hm']; change k.1 (g5'.1 (k.1⁻¹ y₀)) = y₀
        have hk' : k.1 x₀ = y₀ := hk
        rw [← hk', Perm.inv_def, Equiv.symm_apply_apply, hx₀_fix]
      have hm_ne : g5'.1 ^ m ≠ 1 := fun h1 ↦ by
        have h1' : g5'.1 = 1 := by
          calc g5'.1 = k.1⁻¹ * (k.1 * g5'.1 * k.1⁻¹) * k.1 := by group
            _ = k.1⁻¹ * (g5'.1 ^ m) * k.1 := by rw [← hm']
            _ = 1 := by rw [h1]; group
        rw [h1'] at hy₀_ne; exact hy₀_ne rfl
      have hord_m : orderOf (g5'.1 ^ m) = 5 := by
        have hd : orderOf (g5'.1 ^ m) ∣ 5 := by
          have : (g5'.1 ^ m) ^ 5 = 1 := by
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
              ← hg5_ord', pow_orderOf_eq_one, one_zpow]
          exact orderOf_dvd_of_pow_eq_one this
        rcases Nat.prime_five.eq_one_or_self_of_dvd _ hd with h1 | h5
        · exact absurd (orderOf_eq_one_iff.mp h1) hm_ne
        · exact h5
      have hsupp_eq : (g5'.1 ^ m).support = g5'.1.support := by
        have hsub : (g5'.1 ^ m).support ⊆ g5'.1.support := fun z hz ↦ by
          by_contra hns
          have hz_fix : g5'.1 z = z := Perm.notMem_support.mp hns
          have hpow_fix : (g5'.1 ^ m) z = z := by
            have : ∀ n : ℕ, (g5'.1 ^ n) z = z := fun n ↦ by
              induction n with
              | zero => rfl
              | succ n ih => rw [pow_succ, Perm.mul_apply, hz_fix, ih]
            have hinv : g5'.1⁻¹ z = z := by
              have := congrArg (g5'.1⁻¹ : Perm (Fin 6)) hz_fix
              simpa [Perm.inv_def] using this.symm
            have hneg : ∀ n : ℕ, (g5'.1⁻¹ ^ n) z = z := fun n ↦ by
              induction n with
              | zero => rfl
              | succ n ih => rw [pow_succ, Perm.mul_apply, hinv, ih]
            rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
            · simpa using this k
            · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hneg k
          exact Perm.mem_support.mp hz hpow_fix
        obtain ⟨r, hr1, hrs, _⟩ :=
          cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_five hord_m
        have hge5 : 5 ≤ (g5'.1 ^ m).support.card := by omega
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard5]; exact hge5)
      exact Perm.mem_support.mp (hsupp_eq.symm ▸ hy₀) hky_fix
    · rcases hn3_cases with hn3_1 | hn3_10
      · have : Subsingleton (Sylow 3 KA) := (Nat.card_eq_one_iff_unique.mp hn3_1).1
        have hP3_norm : P3.toSubgroup.Normal := P3.normal_of_subsingleton
        let g3' : KA := g3.1
        have hP3_eq : P3.toSubgroup = Subgroup.zpowers g3' := by
          refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g3.2) ?_).symm
          rw [Nat.card_zpowers, hP3_card]
          have : orderOf g3' = 3 := by simpa [g3', Subgroup.orderOf_coe] using hg3_ord
          exact le_of_eq this.symm
        have hconj_mem : g5.1 * g3' * g5.1⁻¹ ∈ Subgroup.zpowers g3' :=
          hP3_eq ▸ hP3_norm.conj_mem g3' g3.2 g5.1
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
        have hg3_3 : g3' ^ (3 : ℤ) = 1 := by
          have : orderOf g3' = 3 := by simpa [g3', Subgroup.orderOf_coe] using hg3_ord
          exact_mod_cast (this ▸ pow_orderOf_eq_one g3')
        have hconj_eq : g5.1 * g3' * g5.1⁻¹ = g3' ∨ g5.1 * g3' * g5.1⁻¹ = g3'⁻¹ := by
          have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2
          · exfalso
            have hk_eq : k = 3 * (k / 3) := by omega
            rw [hk_eq, zpow_mul, hg3_3, one_zpow] at hk
            have hg3_1 : g3' = 1 := by
              calc g3' = g5.1⁻¹ * (g5.1 * g3' * g5.1⁻¹) * g5.1 := by group
                _ = g5.1⁻¹ * 1 * g5.1 := by rw [← hk]
                _ = 1 := by group
            have hord1 : orderOf g3.1.1 = 1 := by
              change orderOf g3'.1 = 1; rw [hg3_1]; simp
            omega
          · left
            have hk_eq : k = 3 * (k / 3) + 1 := by omega
            rw [hk_eq, zpow_add_one, zpow_mul, hg3_3, one_zpow, one_mul] at hk
            exact hk.symm
          · right
            have hk_eq : k = 3 * (k / 3) + 2 := by omega
            have hinv : g3' ^ (2 : ℤ) = g3'⁻¹ := by
              apply eq_inv_of_mul_eq_one_left; rw [← zpow_add_one]; exact hg3_3
            rw [hk_eq, zpow_add, zpow_mul, hg3_3, one_zpow, one_mul, hinv] at hk
            exact hk.symm
        have hcomm_sq : Commute (g5.1.1 ^ 2) g3'.1 := by
          have h1 : g5.1 ^ 2 * g3' * (g5.1 ^ 2)⁻¹ = g3' := by
            rcases hconj_eq with h | h
            · calc g5.1 ^ 2 * g3' * (g5.1 ^ 2)⁻¹
                  = g5.1 * (g5.1 * g3' * g5.1⁻¹) * g5.1⁻¹ := by simp only [sq]; group
                _ = g3' := by rw [h, h]
            · calc g5.1 ^ 2 * g3' * (g5.1 ^ 2)⁻¹
                  = g5.1 * (g5.1 * g3' * g5.1⁻¹) * g5.1⁻¹ := by simp only [sq]; group
                _ = g5.1 * g3'⁻¹ * g5.1⁻¹ := by rw [h]
                _ = (g5.1 * g3' * g5.1⁻¹)⁻¹ := by group
                _ = (g3'⁻¹)⁻¹ := by rw [h]
                _ = g3' := inv_inv g3'
          have h2 : g5.1 ^ 2 * g3' = g3' * g5.1 ^ 2 := by
            calc g5.1 ^ 2 * g3' = (g5.1 ^ 2 * g3' * (g5.1 ^ 2)⁻¹) * g5.1 ^ 2 := by group
              _ = g3' * g5.1 ^ 2 := by rw [h1]
          exact congrArg Subtype.val h2
        have hg5_sq_ord : orderOf (g5.1.1 ^ 2) = 5 := by
          rw [orderOf_pow, hg5_ord']; decide
        have hmem := mem_zpowers_of_commute_five_cycle_six hg5_sq_ord hcomm_sq
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
        have hd35 : 3 ∣ 5 := by
          rw [← hg3_ord', ← hm]
          have h5_1 : (g5.1.1 ^ 2) ^ 5 = 1 := by
            have h := pow_orderOf_eq_one (g5.1.1 ^ 2); rwa [hg5_sq_ord] at h
          have : ((g5.1.1 ^ 2) ^ m) ^ 5 = 1 := by
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h5_1, one_zpow]
          exact orderOf_dvd_of_pow_eq_one this
        omega
      · have h5_cnt := card_sylow_mul_pred_le_card_orderOf_eq (G := KA) (p := 5) hP5_all
        have h3_cnt := card_sylow_mul_pred_le_card_orderOf_eq (G := KA) (p := 3) hP3_all
        rw [hn5_6] at h5_cnt
        rw [hn3_10] at h3_cnt
        let S5 := Finset.univ.filter (fun g : KA ↦ orderOf g = 5)
        let S3 := Finset.univ.filter (fun g : KA ↦ orderOf g = 3)
        have h5s : 24 ≤ S5.card := by simpa [S5] using h5_cnt
        have h3s : 20 ≤ S3.card := by simpa [S3] using h3_cnt
        have hdisj : _root_.Disjoint S5 S3 := Finset.disjoint_filter.mpr fun g _ h5 h3 ↦ by omega
        have hle := Finset.card_le_univ (S5 ∪ S3)
        rw [Finset.card_union_of_disjoint hdisj, ← Nat.card_eq_fintype_card, h30] at hle
        omega
  have hKA_60 : Nat.card KA = 60 := by
    obtain ⟨m, hm⟩ := h30KA
    have hpos : 0 < Nat.card KA := Nat.card_pos
    have : m = 2 := by omega
    omega
  have hsimp := isSimpleGroup_of_isPretransitive_card_60_six hKA_tr hKA_60
  exact ⟨hKtr, hKA_60, mulEquiv_alternatingGroup_fin_five_of_simple_card_60 hKA_60⟩

/-- A subgroup `KA ≤ A_6` of order `60` is NOT 3-homogeneous on `Fin 6`. -/
theorem not_three_homogeneous_of_card_60_six {KA : Subgroup (Perm (Fin 6))}
    (hKA_A : KA ≤ alternatingGroup (Fin 6)) (hKA_60 : Nat.card KA = 60)
    (h3hom : ∀ s t : Finset (Fin 6), s.card = 3 → t.card = 3 →
      ∃ σ ∈ KA, s.image σ = t) :
    False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2KA : 2 ∣ Fintype.card KA := by rw [← Nat.card_eq_fintype_card, hKA_60]; decide
  obtain ⟨t, ht_ord⟩ := exists_prime_orderOf_dvd_card 2 h2KA
  have ht_ord' : orderOf t.1 = 2 := by simpa [Subgroup.orderOf_coe] using ht_ord
  have ht_sq : t.1 ^ 2 = 1 := ht_ord' ▸ pow_orderOf_eq_one t.1
  have ht_supp : t.1.support.card = 4 := by
    obtain ⟨m, hm1, hms, hct⟩ :=
      cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_two ht_ord'
    have hle : t.1.support.card ≤ 6 := by simpa using Finset.card_le_univ t.1.support
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    have hsign : Perm.sign t.1 = 1 := mem_alternatingGroup.mp (hKA_A t.2)
    rcases hm_cases with rfl | rfl | rfl
    · exfalso; rw [Perm.sign_of_cycleType, hct] at hsign; exact absurd hsign (by decide)
    · omega
    · exfalso; rw [Perm.sign_of_cycleType, hct] at hsign; exact absurd hsign (by decide)
  obtain ⟨a, ha⟩ : t.1.support.Nonempty := Finset.card_pos.mp (by omega)
  have hcompl_card : t.1.supportᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, ht_supp]
  obtain ⟨e, he⟩ : t.1.supportᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hta_ne : t.1 a ≠ a := Perm.mem_support.mp ha
  have hte_eq : t.1 e = e := by
    have : e ∉ t.1.support := Finset.mem_compl.mp he
    rwa [Perm.notMem_support] at this
  have htta : t.1 (t.1 a) = a := by
    have := Equiv.Perm.congr_fun ht_sq a
    simpa [sq] using this
  have hae : a ≠ e := fun h ↦ hta_ne (h ▸ hte_eq)
  have htae : t.1 a ≠ e := fun h ↦ hae (by rw [← htta, h, hte_eq])
  let S : Finset (Fin 6) := {a, t.1 a, e}
  have hS3 : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [htae]
    · simp [hta_ne.symm, hae]
  have ht_stab : S.image t.1 = S := by
    ext x
    simp only [S, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl htta
      · exact Or.inr (Or.inr hte_eq)
    · rintro (hx | hx | hx)
      · exact ⟨t.1 a, Or.inr (Or.inl rfl), hx ▸ htta⟩
      · exact ⟨a, Or.inl rfl, hx.symm⟩
      · exact ⟨e, Or.inr (Or.inr rfl), hx ▸ hte_eq⟩
  let stabS : Subgroup KA :=
    { carrier := {g : KA | S.image g.1 = S}
      one_mem' := by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        change S.image (g₁.1 * g₂.1) = S
        have hcomp : S.image (g₁.1 * g₂.1) = (S.image g₂.1).image g₁.1 := by
          ext x; simp [Finset.mem_image]
        rw [hcomp, h₂, h₁]
      inv_mem' := fun {g} hg ↦ by
        change S.image (g.1⁻¹ : Perm (Fin 6)) = S
        ext x; simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hy' : y ∈ S.image g.1 := hg.symm ▸ hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy'
          simpa [Perm.inv_def] using hz
        · intro hx
          refine ⟨g.1 x, hg ▸ Finset.mem_image_of_mem g.1 hx, ?_⟩
          simp [Perm.inv_def] }
  let X := {T : Finset (Fin 6) // T.card = 3}
  have hX_card : Nat.card X = 20 := by
    rw [Nat.card_eq_fintype_card]
    let eX : X ≃ Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) :=
      { toFun := fun T ↦ ⟨T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩⟩
        invFun := fun T ↦ ⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eX, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    decide
  let f : KA ⧸ stabS → X := Quotient.lift (fun g : KA ↦ ⟨S.image g.1, by
    rw [Finset.card_image_of_injective _ g.1.injective, hS3]⟩) fun g₁ g₂ hrel ↦ by
    apply Subtype.ext
    have hmem : g₁⁻¹ * g₂ ∈ stabS := QuotientGroup.leftRel_apply.mp hrel
    change S.image (g₁.1⁻¹ * g₂.1) = S at hmem
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ S.image (g₁.1⁻¹ * g₂.1) := hmem.symm ▸ hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy'
      exact ⟨z, hz, by simp [Perm.mul_apply, Perm.inv_def]⟩
    · rintro ⟨y, hy, rfl⟩
      have hgy : g₁.1⁻¹ (g₂.1 y) ∈ S :=
        hmem ▸ Finset.mem_image_of_mem (g₁.1⁻¹ * g₂.1) hy
      exact ⟨g₁.1⁻¹ (g₂.1 y), hgy, by simp [Perm.inv_def]⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with | h g₁ =>
      induction q₂ using Quotient.inductionOn with | h g₂ =>
      apply Quotient.sound
      change QuotientGroup.leftRel stabS g₁ g₂
      rw [QuotientGroup.leftRel_apply]
      change S.image (g₁.1⁻¹ * g₂.1) = S
      have heq : S.image g₁.1 = S.image g₂.1 := congrArg Subtype.val hq
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have h2 : g₂.1 y ∈ S.image g₁.1 := heq ▸ Finset.mem_image_of_mem g₂.1 hy
        obtain ⟨z, hz, hgz⟩ := Finset.mem_image.mp h2
        have : g₁.1⁻¹ (g₂.1 y) = z := by rw [← hgz, Perm.inv_def, Equiv.symm_apply_apply]
        simpa [Perm.mul_apply, this] using hz
      · intro hx
        have h1 : g₁.1 x ∈ S.image g₂.1 := heq.symm ▸ Finset.mem_image_of_mem g₁.1 hx
        obtain ⟨z, hz, hgz⟩ := Finset.mem_image.mp h1
        exact ⟨z, hz, by simp [Perm.mul_apply, hgz, Perm.inv_def]⟩
    · intro T
      obtain ⟨σ, hσ, himg⟩ := h3hom S T.1 hS3 T.2
      exact ⟨Quotient.mk _ ⟨σ, hσ⟩, Subtype.ext himg⟩
  have hidx20 : stabS.index = 20 := by
    rw [Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective f hf_bij), hX_card]
  have hstab3 : Nat.card stabS = 3 := by
    have hmul := Subgroup.card_mul_index stabS
    rw [hidx20, hKA_60] at hmul; omega
  have ht_stabS : t ∈ stabS := ht_stab
  have h2_3 : 2 ∣ 3 := by
    have hd : orderOf (⟨t, ht_stabS⟩ : stabS) ∣ Nat.card stabS := orderOf_dvd_natCard _
    have hord : orderOf (⟨t, ht_stabS⟩ : stabS) = 2 := by
      simpa [Subgroup.orderOf_coe] using ht_ord
    rwa [hord, hstab3] at hd
  omega

/-- Concrete Klein four-group `V4 ≤ A_5` with normalizer divisible by `12`. -/
private lemma exists_v4_a5 :
    ∃ V4 : Subgroup (alternatingGroup (Fin 5)),
      Nat.card V4 = 4 ∧ (∀ u ∈ V4, u ^ 2 = 1) ∧
      (∀ u ∈ V4, ∀ v ∈ V4, u * v = v * u) ∧
      12 ∣ Nat.card (Subgroup.normalizer (V4 : Set (alternatingGroup (Fin 5)))) := by
  let a : alternatingGroup (Fin 5) :=
    ⟨swap 0 1 * swap 2 3, mem_alternatingGroup.mpr (by
      rw [map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; decide)⟩
  let b : alternatingGroup (Fin 5) :=
    ⟨swap 0 2 * swap 1 3, mem_alternatingGroup.mpr (by
      rw [map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; decide)⟩
  let c : alternatingGroup (Fin 5) :=
    ⟨swap 0 1 * swap 1 2, mem_alternatingGroup.mpr (by
      rw [map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; decide)⟩
  let V4s : Finset (alternatingGroup (Fin 5)) := {1, a, b, a * b}
  have hV4_one : (1 : alternatingGroup (Fin 5)) ∈ V4s := by decide
  have hV4_mul : ∀ x ∈ V4s, ∀ y ∈ V4s, x * y ∈ V4s := by decide
  have hV4_inv : ∀ x ∈ V4s, x⁻¹ ∈ V4s := by decide
  have hV4_sq : ∀ x ∈ V4s, x ^ 2 = 1 := by decide
  have hV4_comm : ∀ x ∈ V4s, ∀ y ∈ V4s, x * y = y * x := by decide
  have hV4_card : V4s.card = 4 := by decide
  have hc_norm : ∀ x ∈ V4s, c * x * c⁻¹ ∈ V4s := by decide
  have hc_norm' : ∀ x ∈ V4s, c⁻¹ * x * c ∈ V4s := by decide
  have hc3 : c ^ 3 = 1 := by decide
  have hc1 : c ≠ 1 := by decide
  have hc_ord : orderOf c = 3 := by
    have hd : orderOf c ∣ 3 := orderOf_dvd_of_pow_eq_one hc3
    have hne1 : orderOf c ≠ 1 := fun h ↦ hc1 (orderOf_eq_one_iff.mp h)
    have hle := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < orderOf c := orderOf_pos c
    rcases (show orderOf c = 1 ∨ orderOf c = 2 ∨ orderOf c = 3 by omega) with h | h | h
    · exact absurd h hne1
    · exfalso; rw [h] at hd; omega
    · exact h
  let V4 : Subgroup (alternatingGroup (Fin 5)) :=
    { carrier := (V4s : Set (alternatingGroup (Fin 5)))
      one_mem' := hV4_one
      mul_mem' := fun hx hy ↦ hV4_mul _ hx _ hy
      inv_mem' := fun hx ↦ hV4_inv _ hx }
  have hV4_ncard : Nat.card V4 = 4 := by
    change Nat.card (V4s : Set (alternatingGroup (Fin 5))) = 4
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hV4_card]
  let N4 := Subgroup.normalizer (V4 : Set (alternatingGroup (Fin 5)))
  have h4N4 : 4 ∣ Nat.card N4 := hV4_ncard ▸ Subgroup.card_dvd_of_le Subgroup.le_normalizer
  have hcN4 : c ∈ N4 := by
    rw [Subgroup.mem_normalizer_iff]
    intro x; constructor
    · intro hx; exact hc_norm x hx
    · intro hx
      have h1 := hc_norm' (c * x * c⁻¹) hx
      have h2 : c⁻¹ * (c * x * c⁻¹) * c = x := by group
      rwa [h2] at h1
  have h3N4 : 3 ∣ Nat.card N4 := by
    have hd : orderOf (⟨c, hcN4⟩ : N4) ∣ Nat.card N4 := orderOf_dvd_natCard _
    have hord : orderOf (⟨c, hcN4⟩ : N4) = 3 := by simpa [Subgroup.orderOf_coe] using hc_ord
    rwa [hord] at hd
  exact ⟨V4, hV4_ncard, hV4_sq, hV4_comm,
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4N4 h3N4⟩

/-- Every subgroup `P2` of order `4` in a group isomorphic to `A_5` is elementary abelian
(`∀ u ∈ P2, u ^ 2 = 1`, commutative) and has normalizer of order divisible by `12`. -/
theorem sylow_two_a5_props {G : Type*} [Group G]
    (e : G ≃* alternatingGroup (Fin 5)) {P2 : Subgroup G} (hP2 : Nat.card P2 = 4) :
    (∀ u ∈ P2, u ^ 2 = 1) ∧ (∀ u ∈ P2, ∀ v ∈ P2, u * v = v * u) ∧
      12 ∣ Nat.card (Subgroup.normalizer (P2 : Set G)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA5_card : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [card_alternatingGroup_fin (by decide)]; decide
  obtain ⟨V4, hV4_ncard, hV4_sq, hV4_comm, h12N4⟩ := exists_v4_a5
  have hP2_map_card : Nat.card (P2.map e.toMonoidHom) = 4 := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective P2 e.toMonoidHom e.injective).toEquiv.symm,
      hP2]
  have h4_eq : 2 ^ (Nat.card (alternatingGroup (Fin 5))).factorization 2 = 4 := by
    rw [hA5_card]
    exact pow_factorization_eq_of_dvd_of_not_dvd (k := 2) Nat.prime_two (by decide)
      (by decide) (by decide)
  let Q1 : Sylow 2 (alternatingGroup (Fin 5)) := Sylow.ofCard V4 (by rw [hV4_ncard, h4_eq])
  let Q2 : Sylow 2 (alternatingGroup (Fin 5)) :=
    Sylow.ofCard (P2.map e.toMonoidHom) (by rw [hP2_map_card, h4_eq])
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin 5)) Q1 Q2
  let f : G ≃* alternatingGroup (Fin 5) := e.trans (MulAut.conj g⁻¹)
  have hf_img : ∀ u : G, u ∈ P2 ↔ f u ∈ V4 := fun u ↦ by
    have hQeq : (g • Q1 : Sylow 2 (alternatingGroup (Fin 5))).toSubgroup =
        P2.map e.toMonoidHom := congrArg Sylow.toSubgroup hg
    constructor
    · intro hu
      have heu : e u ∈ (g • Q1).toSubgroup := hQeq.symm ▸ ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hgv⟩ := heu
      change g⁻¹ * e u * g ∈ V4
      have hgv' : g * v * g⁻¹ = e u := hgv
      have heq : g⁻¹ * e u * g = v := by rw [← hgv']; group
      rw [heq]; exact hv
    · intro hfu
      have hmem : e u ∈ (g • Q1).toSubgroup := by
        refine ⟨f u, hfu, ?_⟩
        change g * (g⁻¹ * e u * g) * g⁻¹ = e u; group
      rw [hQeq] at hmem
      obtain ⟨v, hv, hve⟩ := hmem
      exact (e.injective hve) ▸ hv
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    apply f.injective; rw [map_pow, map_one]
    exact hV4_sq (f u) ((hf_img u).mp hu)
  · intro u hu v hv
    apply f.injective; rw [map_mul, map_mul]
    exact hV4_comm (f u) ((hf_img u).mp hu) (f v) ((hf_img v).mp hv)
  · let N4 := Subgroup.normalizer (V4 : Set (alternatingGroup (Fin 5)))
    have hcard_eq : Nat.card (Subgroup.normalizer (P2 : Set G)) = Nat.card N4 := by
      refine Nat.card_congr
        { toFun := fun x ↦ ⟨f x.1, by
            rw [Subgroup.mem_normalizer_iff]; intro y
            have hx := Subgroup.mem_normalizer_iff.mp x.2 (f.symm y)
            have h1 : f.symm y ∈ P2 ↔ y ∈ V4 := by rw [hf_img, f.apply_symm_apply]
            have h2 : x.1 * f.symm y * x.1⁻¹ ∈ P2 ↔ f x.1 * y * (f x.1)⁻¹ ∈ V4 := by
              rw [hf_img, map_mul, map_mul, map_inv, f.apply_symm_apply]
            exact h1.symm.trans (hx.trans h2)⟩
          invFun := fun y ↦ ⟨f.symm y.1, by
            rw [Subgroup.mem_normalizer_iff]; intro x
            have hy := Subgroup.mem_normalizer_iff.mp y.2 (f x)
            have h1 : x ∈ P2 ↔ f x ∈ V4 := hf_img x
            have h2 : f.symm y.1 * x * (f.symm y.1)⁻¹ ∈ P2 ↔
                y.1 * f x * y.1⁻¹ ∈ V4 := by
              rw [hf_img, map_mul, map_mul, map_inv, f.apply_symm_apply]
            exact h1.trans (hy.trans h2.symm)⟩
          left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1) }
    rwa [hcard_eq]

/-- If `H ≤ S_6` stabilizes a `3`-set `T`, contains an element `g3` of order `3`, and contains no
order-`3` element fixing `T` or `Tᶜ` pointwise, then `H` acts faithfully on `T`. -/
private lemma ker_restrictStabHom_eq_bot_three_six {H : Subgroup (Perm (Fin 6))}
    (T : Finset (Fin 6)) (hT3 : T.card = 3)
    (hTstab : ∀ σ ∈ H, ∀ x : Fin 6, x ∈ T ↔ σ x ∈ T)
    (g3 : H) (hg3_ord : orderOf g3 = 3)
    (hnoT : ¬ ∃ c ∈ H, orderOf c = 3 ∧ ∀ x ∈ T, c x = x)
    (hnoTC : ¬ ∃ c ∈ H, orderOf c = 3 ∧ ∀ x ∈ Tᶜ, c x = x) :
    (restrictStabHom T H hTstab).ker = ⊥ := by
  classical
  have hg3_ord' : orderOf g3.1 = 3 := by simpa [Subgroup.orderOf_coe] using hg3_ord
  let φT := restrictStabHom T H hTstab
  have hTc3 : Tᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hT3]
  have hTstabC : ∀ σ ∈ H, ∀ x : Fin 6, x ∈ Tᶜ ↔ σ x ∈ Tᶜ := fun σ hσ x ↦ by
    simp [hTstab σ hσ x]
  let φTC := restrictStabHom Tᶜ H hTstabC
  by_contra hne
  obtain ⟨τ, hτker, hτ1⟩ : ∃ τ ∈ φT.ker, τ ≠ 1 := by
    by_contra hall; push Not at hall
    exact hne (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx))
  have hτ_fixT : ∀ x ∈ T, τ.1 x = x := fun x hx ↦
    congrArg Subtype.val (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp hτker) ⟨x, hx⟩)
  have hτ_dvd6 : orderOf τ.1 ∣ 6 := by
    let ψ : φT.ker →* Perm ↥(Tᶜ) := φTC.comp φT.ker.subtype
    have hψ_inj : Function.Injective ψ := by
      intro a b hEq
      apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
      by_cases hx : x ∈ T
      · have ha := congrArg Subtype.val
          (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp a.2) ⟨x, hx⟩)
        have hb := congrArg Subtype.val
          (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp b.2) ⟨x, hx⟩)
        exact ha.trans hb.symm
      · exact congrArg (fun p : Perm ↥(Tᶜ) ↦ (p ⟨x, Finset.mem_compl.mpr hx⟩).1) hEq
    have hd := Subgroup.card_dvd_of_injective ψ hψ_inj
    have hTc_card : Nat.card ↥(Tᶜ) = 3 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hTc3]
    rw [Nat.card_perm, hTc_card] at hd
    have hord_dvd := orderOf_dvd_natCard (⟨τ, hτker⟩ : φT.ker)
    have hord_eq : orderOf (⟨τ, hτker⟩ : φT.ker) = orderOf τ.1 :=
      ((Subgroup.orderOf_coe τ).trans (Subgroup.orderOf_coe (⟨τ, hτker⟩ : φT.ker))).symm
    rw [hord_eq] at hord_dvd
    exact hord_dvd.trans hd
  have hτ_ord2 : orderOf τ.1 = 2 := by
    have hne1 : orderOf τ.1 ≠ 1 := fun h ↦ hτ1 (Subtype.ext (orderOf_eq_one_iff.mp h))
    have hne3 : orderOf τ.1 ≠ 3 := fun h ↦ hnoT ⟨τ.1, τ.2, h, hτ_fixT⟩
    have hne6 : orderOf τ.1 ≠ 6 := fun h ↦ by
      refine hnoT ⟨τ.1 ^ 2, H.pow_mem τ.2 2, ?_, fun x hx ↦ by
        simp [sq, hτ_fixT x hx]⟩
      rw [orderOf_pow, h]; decide
    have hle := Nat.le_of_dvd (by decide) hτ_dvd6
    have hpos : 0 < orderOf τ.1 := orderOf_pos τ.1
    have hne4 : orderOf τ.1 ≠ 4 := fun h4 ↦ by rw [h4] at hτ_dvd6; omega
    have hne5 : orderOf τ.1 ≠ 5 := fun h5 ↦ by rw [h5] at hτ_dvd6; omega
    rcases (show orderOf τ.1 = 1 ∨ orderOf τ.1 = 2 ∨ orderOf τ.1 = 3 ∨
        orderOf τ.1 = 6 by omega) with h | h | h | h
    · exact absurd h hne1
    · exact h
    · exact absurd h hne3
    · exact absurd h hne6
  have hg3_nfixC : ¬ ∀ x ∈ Tᶜ, g3.1 x = x := fun h ↦ hnoTC ⟨g3.1, g3.2, hg3_ord', h⟩
  have hg3_ordC : orderOf (φTC g3) = 3 := by
    have hd : orderOf (φTC g3) ∣ 3 := by
      rw [← hg3_ord]; exact orderOf_map_dvd φTC g3
    have hne1 : orderOf (φTC g3) ≠ 1 := fun h1 ↦ by
      have h1' : φTC g3 = 1 := orderOf_eq_one_iff.mp h1
      apply hg3_nfixC; intro x hx
      exact congrArg Subtype.val (Equiv.Perm.congr_fun h1' ⟨x, hx⟩)
    have hle := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < orderOf (φTC g3) := orderOf_pos _
    rcases (show orderOf (φTC g3) = 1 ∨ orderOf (φTC g3) = 2 ∨
        orderOf (φTC g3) = 3 by omega) with h | h | h
    · exact absurd h hne1
    · exfalso; rw [h] at hd; omega
    · exact h
  have hg3_nofix : ∀ x : ↥(Tᶜ), φTC g3 x ≠ x := fun x hx ↦ by
    have hsub : (φTC g3).support ⊆ Finset.univ.erase x := fun y hy ↦
      Finset.mem_erase.mpr
        ⟨fun hxy ↦ (Perm.mem_support.mp hy) (hxy ▸ hx), Finset.mem_univ y⟩
    have hle2 : (φTC g3).support.card ≤ 2 := by
      have h := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_coe,
        hTc3] at h
      exact h
    obtain ⟨m, hm1, hms, _⟩ :=
      cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_three hg3_ordC
    omega
  have hτ_ordC : orderOf (φTC τ) = 2 := by
    have hd : orderOf (φTC τ) ∣ 2 := by
      have hτ_o : orderOf τ = 2 := by simpa [Subgroup.orderOf_coe] using hτ_ord2
      rw [← hτ_o]; exact orderOf_map_dvd φTC τ
    have hne1 : orderOf (φTC τ) ≠ 1 := fun h1 ↦ by
      have h1' : φTC τ = 1 := orderOf_eq_one_iff.mp h1
      apply hτ1; apply Subtype.ext; apply Equiv.ext; intro x
      by_cases hx : x ∈ T
      · exact hτ_fixT x hx
      · exact congrArg Subtype.val (Equiv.Perm.congr_fun h1' ⟨x, Finset.mem_compl.mpr hx⟩)
    have hle := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < orderOf (φTC τ) := orderOf_pos _
    omega
  have hτ'_ker : g3 * τ * g3⁻¹ ∈ φT.ker := φT.normal_ker.conj_mem τ hτker g3
  have hτ'_ne : φTC (g3 * τ * g3⁻¹) ≠ φTC τ := by
    intro heq
    obtain ⟨m, hm1, hms, _⟩ :=
      cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_two hτ_ordC
    have hsupp2 : (φTC τ).support.card = 2 := by
      have hle : (φTC τ).support.card ≤ 3 := by
        have h := Finset.card_le_univ (φTC τ).support
        rwa [Fintype.card_coe, hTc3] at h
      omega
    have hfix_card : (φTC τ).supportᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_coe, hTc3, hsupp2]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hfix_card
    have hw_fix : φTC τ w = w := by
      have : w ∈ (φTC τ).supportᶜ := hw ▸ Finset.mem_singleton_self w
      exact Perm.notMem_support.mp (Finset.mem_compl.mp this)
    have hgw_fix : φTC τ (φTC g3 w) = φTC g3 w := by
      have h1 : φTC (g3 * τ * g3⁻¹) (φTC g3 w) = φTC g3 w := by
        rw [map_mul, map_mul, map_inv]
        simp [Perm.mul_apply, Perm.inv_def, hw_fix]
      rwa [heq] at h1
    have hgw_mem : φTC g3 w ∈ (φTC τ).supportᶜ :=
      Finset.mem_compl.mpr (Perm.notMem_support.mpr hgw_fix)
    rw [hw, Finset.mem_singleton] at hgw_mem
    exact hg3_nofix w hgw_mem
  let u : H := τ * (g3 * τ * g3⁻¹)
  have hu_ker : u ∈ φT.ker := φT.ker.mul_mem hτker hτ'_ker
  have hu_fixT : ∀ x ∈ T, u.1 x = x := fun x hx ↦
    congrArg Subtype.val (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp hu_ker) ⟨x, hx⟩)
  have hu_ne1 : φTC u ≠ 1 := by
    intro h1
    apply hτ'_ne
    have hsq : φTC τ * φTC τ = 1 := by
      rw [← sq, ← hτ_ordC, pow_orderOf_eq_one]
    have hm : φTC τ * φTC (g3 * τ * g3⁻¹) = 1 := by rwa [← map_mul]
    calc φTC (g3 * τ * g3⁻¹)
        = (φTC τ * φTC τ) * φTC (g3 * τ * g3⁻¹) := by rw [hsq, one_mul]
      _ = φTC τ * (φTC τ * φTC (g3 * τ * g3⁻¹)) := by rw [mul_assoc]
      _ = φTC τ := by rw [hm, mul_one]
  have hu_even : φTC u ∈ alternatingGroup ↥(Tᶜ) := by
    rw [mem_alternatingGroup]
    simp only [u, map_mul, map_inv]
    rcases Int.units_eq_one_or (Perm.sign (φTC τ)) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Perm.sign (φTC g3)) with h2 | h2 <;>
      simp [h1, h2]
  have hu_ordC : orderOf (φTC u) = 3 := by
    have hA3 : Nat.card (alternatingGroup ↥(Tᶜ)) = 3 := by
      have h1 : Nat.card ↥(Tᶜ) = 3 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, hTc3]
      have hmul := Subgroup.card_mul_index (alternatingGroup ↥(Tᶜ))
      have hnt : Nontrivial ↥(Tᶜ) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe, hTc3]; decide)
      rw [alternatingGroup.index_eq_two, Nat.card_perm, h1] at hmul
      have hfac : (3 : ℕ).factorial = 6 := by decide
      omega
    have hd : orderOf (⟨φTC u, hu_even⟩ : alternatingGroup ↥(Tᶜ)) ∣ 3 :=
      hA3 ▸ orderOf_dvd_natCard _
    have hord_eq :
        orderOf (⟨φTC u, hu_even⟩ : alternatingGroup ↥(Tᶜ)) = orderOf (φTC u) :=
      (Subgroup.orderOf_coe (⟨φTC u, hu_even⟩ : alternatingGroup ↥(Tᶜ))).symm
    rw [hord_eq] at hd
    have hne1 : orderOf (φTC u) ≠ 1 := fun h ↦ hu_ne1 (orderOf_eq_one_iff.mp h)
    have hle := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < orderOf (φTC u) := orderOf_pos _
    rcases (show orderOf (φTC u) = 1 ∨ orderOf (φTC u) = 2 ∨
        orderOf (φTC u) = 3 by omega) with h | h | h
    · exact absurd h hne1
    · exfalso; rw [h] at hd; omega
    · exact h
  have hu_ord3 : orderOf u.1 = 3 := by
    have hd1 : 3 ∣ orderOf u.1 := by
      rw [← hu_ordC]
      have h := orderOf_map_dvd φTC u
      simpa [Subgroup.orderOf_coe] using h
    have hu3 : u.1 ^ 3 = 1 := by
      apply Equiv.ext; intro x
      by_cases hx : x ∈ T
      · have : ∀ k : ℕ, (u.1 ^ k) x = x := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ, Perm.mul_apply, hu_fixT x hx, ih]
        exact this 3
      · have hxC : x ∈ Tᶜ := Finset.mem_compl.mpr hx
        have h3 : (φTC u) ^ 3 = 1 := hu_ordC ▸ pow_orderOf_eq_one _
        have hpow : ∀ k : ℕ, (((φTC u) ^ k) ⟨x, hxC⟩).1 = (u.1 ^ k) x := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
            change u.1 ((((φTC u) ^ k) ⟨x, hxC⟩).1) = u.1 ((u.1 ^ k) x)
            rw [ih]
        have h1 := congrArg (fun p : Perm ↥(Tᶜ) ↦ (p ⟨x, hxC⟩).1) h3
        rw [hpow 3] at h1
        exact h1
    have hd2 : orderOf u.1 ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    exact Nat.dvd_antisymm hd2 hd1
  exact hnoT ⟨u.1, u.2, hu_ord3, hu_fixT⟩

/-- Intransitive factor `H` (stabilizing no subset of size `1, 2, 4, 5`) at degree 6 yields
`HasHomogeneousSubfactorPair 6 H K`. -/
theorem deg_six_intransitive_H {G H K : Subgroup (Perm (Fin 6))}
    (hAG : alternatingGroup (Fin 6) ≤ G) (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hKA_60 : Nat.card ↥(K ⊓ alternatingGroup (Fin 6)) = 60)
    (hHntr : ¬ MulAction.IsPretransitive H (Fin 6))
    (hno_Hstab : ∀ S : Finset (Fin 6),
      (S.card = 1 ∨ S.card = 2 ∨ S.card = 4 ∨ S.card = 5) →
      ¬ ∀ σ ∈ H, ∀ x : Fin 6, x ∈ S ↔ σ x ∈ S) :
    HasHomogeneousSubfactorPair 6 H K := by
  classical
  obtain ⟨S, hS1, hS6, hHstab⟩ := exists_stabilizes_of_not_isPretransitive hHntr
  have hS3 : S.card = 3 := by
    have hc : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
    rcases hc with h | h | h | h | h
    · exact (hno_Hstab S (Or.inl h) hHstab).elim
    · exact (hno_Hstab S (Or.inr (Or.inl h)) hHstab).elim
    · exact h
    · exact (hno_Hstab S (Or.inr (Or.inr (Or.inl h))) hHstab).elim
    · exact (hno_Hstab S (Or.inr (Or.inr (Or.inr h))) hHstab).elim
  have hSc3 : Sᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have hHstabC : ∀ σ ∈ H, ∀ x : Fin 6, x ∈ Sᶜ ↔ σ x ∈ Sᶜ := fun σ hσ x ↦ by
    simp [hHstab σ hσ x]
  have hof_three_fix : ∀ (T : Finset (Fin 6)), T.card = 3 →
      (∀ σ ∈ H, ∀ x : Fin 6, x ∈ T ↔ σ x ∈ T) →
      (∃ c ∈ H, orderOf c = 3 ∧ ∀ x ∈ T, c x = x) →
      HasHomogeneousSubfactorPair 6 H K := by
    intro T hT3 hTstab ⟨c, hcH, hc_ord, hc_fix⟩
    refine hasHomogeneousSubfactorPair_of_fixer_left (by decide) hAG hFact
      (by omega) (by omega) hTstab ?_
    intro σ hσA hσfix
    let F : Subgroup (Perm (Fin 6)) :=
      { carrier := {g : Perm (Fin 6) | g ∈ alternatingGroup (Fin 6) ∧ ∀ x ∈ T, g x = x}
        one_mem' := ⟨(alternatingGroup (Fin 6)).one_mem, fun _ _ ↦ rfl⟩
        mul_mem' := fun {g₁ g₂} h₁ h₂ ↦
          ⟨(alternatingGroup (Fin 6)).mul_mem h₁.1 h₂.1, fun x hx ↦ by
            simp [Perm.mul_apply, h₂.2 x hx, h₁.2 x hx]⟩
        inv_mem' := fun {g} hg ↦
          ⟨(alternatingGroup (Fin 6)).inv_mem hg.1, fun x hx ↦ by
            have := congrArg (g⁻¹ : Perm (Fin 6)) (hg.2 x hx)
            simpa [Perm.inv_def] using this.symm⟩ }
    have hF_stabC : ∀ g ∈ F, ∀ x : Fin 6, x ∈ Tᶜ ↔ g x ∈ Tᶜ := fun g hg x ↦ by
      simp only [Finset.mem_compl, not_iff_not]
      constructor
      · intro hx; rwa [hg.2 x hx]
      · intro hgx
        have h1 : g x = x := g.injective (hg.2 (g x) hgx)
        exact h1 ▸ hgx
    let resF := restrictStabHom Tᶜ F hF_stabC
    have hresF_inj : Function.Injective resF := by
      intro g₁ g₂ hEq
      apply Subtype.ext; apply Equiv.ext; intro x
      by_cases hx : x ∈ T
      · rw [g₁.2.2 x hx, g₂.2.2 x hx]
      · exact congrArg (fun p : Perm ↥(Tᶜ) ↦ (p ⟨x, Finset.mem_compl.mpr hx⟩).1) hEq
    have hresF_A : ∀ g : F, resF g ∈ alternatingGroup ↥(Tᶜ) := fun g ↦ by
      rw [mem_alternatingGroup]
      have hof : Perm.ofSubtype (resF g) = g.1 := by
        apply Equiv.ext; intro x
        by_cases hx : x ∈ T
        · have hxC : x ∉ Tᶜ := fun h ↦ Finset.mem_compl.mp h hx
          rw [Perm.ofSubtype_apply_of_not_mem _ hxC, g.2.2 x hx]
        · exact Perm.ofSubtype_apply_of_mem _ (Finset.mem_compl.mpr hx)
      rw [← Perm.sign_ofSubtype, hof, mem_alternatingGroup.mp g.2.1]
    have hF_card_le : Nat.card F ≤ 3 := by
      let φA : F →* alternatingGroup ↥(Tᶜ) :=
        { toFun := fun g ↦ ⟨resF g, hresF_A g⟩
          map_one' := Subtype.ext (map_one resF)
          map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul resF g₁ g₂) }
      have hinjA : Function.Injective φA := fun g₁ g₂ h ↦ hresF_inj (congrArg Subtype.val h)
      have hd := Subgroup.card_dvd_of_injective φA hinjA
      have hTc3 : Tᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hT3]
      have hA3 : Nat.card (alternatingGroup ↥(Tᶜ)) = 3 := by
        have h1 : Nat.card ↥(Tᶜ) = 3 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe, hTc3]
        have hmul := Subgroup.card_mul_index (alternatingGroup ↥(Tᶜ))
        have hnt : Nontrivial ↥(Tᶜ) :=
          Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe, hTc3]; decide)
        rw [alternatingGroup.index_eq_two, Nat.card_perm, h1] at hmul
        have hfac : (3 : ℕ).factorial = 6 := by decide
        omega
      rw [hA3] at hd
      exact Nat.le_of_dvd (by decide) hd
    have hcA : c ∈ alternatingGroup (Fin 6) := by
      rw [mem_alternatingGroup]
      have h3 : (Perm.sign c) ^ 3 = 1 := by
        rw [← map_pow, ← hc_ord, pow_orderOf_eq_one, map_one]
      rcases Int.units_eq_one_or (Perm.sign c) with h | h
      · exact h
      · rw [h] at h3; exact absurd h3 (by decide)
    have hF_eq : Subgroup.zpowers c = F :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ⟨hcA, hc_fix⟩)
        (by rw [Nat.card_zpowers, hc_ord]; exact hF_card_le)
    exact Subgroup.zpowers_le.mpr hcH (hF_eq ▸ ⟨hσA, hσfix⟩)
  by_cases hfixS : ∃ c ∈ H, orderOf c = 3 ∧ ∀ x ∈ S, c x = x
  · exact hof_three_fix S hS3 hHstab hfixS
  by_cases hfixC : ∃ c ∈ H, orderOf c = 3 ∧ ∀ x ∈ Sᶜ, c x = x
  · exact hof_three_fix Sᶜ hSc3 hHstabC hfixC
  exfalso
  have h360_HK : 360 ∣ Nat.card H * Nat.card K := by
    have h := half_factorial_dvd_mul_card_of_factorization (by decide) hAG hHG hKG hFact
    have h6 : (6 : ℕ).factorial / 2 = 360 := by decide
    rwa [h6] at h
  have hK_120 : Nat.card K = 60 ∨ Nat.card K = 120 := by
    rcases card_inf_alternating_eq_or_two_mul K with ⟨_, heq⟩ | ⟨_, h2⟩
    · left; rw [← heq, hKA_60]
    · right; rw [← h2, hKA_60]
  have h3H : 3 ∣ Nat.card H := by
    obtain ⟨m, hm⟩ := h360_HK
    rcases hK_120 with hK | hK <;> rw [hK] at hm <;> omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fintype H := Fintype.ofFinite H
  obtain ⟨g3, hg3_ord⟩ :=
    exists_prime_orderOf_dvd_card 3 (G := H) (by rwa [← Nat.card_eq_fintype_card])
  have hkerS : (restrictStabHom S H hHstab).ker = ⊥ :=
    ker_restrictStabHom_eq_bot_three_six S hS3 hHstab g3 hg3_ord hfixS hfixC
  have hkerC : (restrictStabHom Sᶜ H hHstabC).ker = ⊥ :=
    ker_restrictStabHom_eq_bot_three_six Sᶜ hSc3 hHstabC g3 hg3_ord hfixC
      (by simpa [compl_compl] using hfixS)
  have hinjS : Function.Injective (restrictStabHom S H hHstab) :=
    (MonoidHom.ker_eq_bot_iff _).mp hkerS
  have hinjC : Function.Injective (restrictStabHom Sᶜ H hHstabC) :=
    (MonoidHom.ker_eq_bot_iff _).mp hkerC
  have hH_le_A : H ≤ alternatingGroup (Fin 6) := by
    intro h hhH
    rw [mem_alternatingGroup]
    have hd6 : orderOf (⟨h, hhH⟩ : H) ∣ 6 := by
      have hd := Subgroup.card_dvd_of_injective _ hinjS
      have hS_nc : Nat.card ↥S = 3 := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hS3]
      rw [Nat.card_perm, hS_nc] at hd
      exact (orderOf_dvd_natCard (⟨h, hhH⟩ : H)).trans hd
    have hord_eq : orderOf (⟨h, hhH⟩ : H) = orderOf h :=
      (Subgroup.orderOf_coe (⟨h, hhH⟩ : H)).symm
    rw [hord_eq] at hd6
    have hle := Nat.le_of_dvd (by decide) hd6
    have hpos : 0 < orderOf h := orderOf_pos h
    have hne4 : orderOf h ≠ 4 := fun h4 ↦ by rw [h4] at hd6; omega
    have hne5 : orderOf h ≠ 5 := fun h5 ↦ by rw [h5] at hd6; omega
    have hcases : orderOf h = 1 ∨ orderOf h = 2 ∨ orderOf h = 3 ∨ orderOf h = 6 := by omega
    rcases hcases with h1 | h2 | h3 | h6
    · rw [orderOf_eq_one_iff.mp h1, map_one]
    · have hordS : orderOf (restrictStabHom S H hHstab ⟨h, hhH⟩) = 2 := by
        rw [orderOf_injective _ hinjS, hord_eq, h2]
      have hordC : orderOf (restrictStabHom Sᶜ H hHstabC ⟨h, hhH⟩) = 2 := by
        rw [orderOf_injective _ hinjC, hord_eq, h2]
      have hsignS : Perm.sign (restrictStabHom S H hHstab ⟨h, hhH⟩) = -1 := by
        obtain ⟨m, hm1, hms, hct⟩ :=
          cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_two hordS
        have hle3 : (restrictStabHom S H hHstab ⟨h, hhH⟩).support.card ≤ 3 := by
          have hs := Finset.card_le_univ (restrictStabHom S H hHstab ⟨h, hhH⟩).support
          rwa [Fintype.card_coe, hS3] at hs
        have hm : m = 1 := by omega
        subst hm; rw [Perm.sign_of_cycleType, hct]; decide
      have hsignC : Perm.sign (restrictStabHom Sᶜ H hHstabC ⟨h, hhH⟩) = -1 := by
        obtain ⟨m, hm1, hms, hct⟩ :=
          cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_two hordC
        have hle3 : (restrictStabHom Sᶜ H hHstabC ⟨h, hhH⟩).support.card ≤ 3 := by
          have hs := Finset.card_le_univ (restrictStabHom Sᶜ H hHstabC ⟨h, hhH⟩).support
          rwa [Fintype.card_coe, hSc3] at hs
        have hm : m = 1 := by omega
        subst hm; rw [Perm.sign_of_cycleType, hct]; decide
      have hprod : h = Perm.ofSubtype (restrictStabHom S H hHstab ⟨h, hhH⟩) *
          Perm.ofSubtype (restrictStabHom Sᶜ H hHstabC ⟨h, hhH⟩) := by
        apply Equiv.ext; intro x
        rw [Perm.mul_apply]
        by_cases hx : x ∈ S
        · have hxC : x ∉ Sᶜ := fun hc ↦ Finset.mem_compl.mp hc hx
          rw [Perm.ofSubtype_apply_of_not_mem _ hxC, Perm.ofSubtype_apply_of_mem _ hx]; rfl
        · have hxC : x ∈ Sᶜ := Finset.mem_compl.mpr hx
          have hgx : h x ∉ S := fun hgxS ↦ hx ((hHstab h hhH x).mpr hgxS)
          rw [Perm.ofSubtype_apply_of_mem _ hxC]
          exact (Perm.ofSubtype_apply_of_not_mem _ hgx).symm
      rw [hprod, map_mul, Perm.sign_ofSubtype, Perm.sign_ofSubtype, hsignS, hsignC]; decide
    · have hp3 : (Perm.sign h) ^ 3 = 1 := by
        rw [← map_pow, ← h3, pow_orderOf_eq_one, map_one]
      rcases Int.units_eq_one_or (Perm.sign h) with hs | hs
      · exact hs
      · rw [hs] at hp3; exact absurd hp3 (by decide)
    · exfalso
      have hordS : orderOf (restrictStabHom S H hHstab ⟨h, hhH⟩) = 6 := by
        rw [orderOf_injective _ hinjS, hord_eq, h6]
      have hcard6 : Nat.card (Perm ↥S) = 6 := by
        rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe, hS3]; decide
      have htop : Subgroup.zpowers (restrictStabHom S H hHstab ⟨h, hhH⟩) = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hordS, hcard6])
      have hab : ∀ a b : Perm ↥S, a * b = b * a := fun a b ↦ by
        obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top a)
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top b)
        rw [← zpow_add, ← zpow_add, add_comm]
      obtain ⟨x, y, z, hxy, hxz, hyz, hSeq⟩ := Finset.card_eq_three.mp hS3
      let x' : ↥S := ⟨x, by simp [hSeq]⟩
      let y' : ↥S := ⟨y, by simp [hSeq]⟩
      let z' : ↥S := ⟨z, by simp [hSeq]⟩
      have hxy' : x' ≠ y' := fun heq ↦ hxy (congrArg Subtype.val heq)
      have hxz' : x' ≠ z' := fun heq ↦ hxz (congrArg Subtype.val heq)
      have hyz' : y' ≠ z' := fun heq ↦ hyz (congrArg Subtype.val heq)
      have hcomm := Equiv.Perm.congr_fun (hab (swap x' y') (swap y' z')) x'
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hxy' hxz', swap_apply_left] at hcomm
      exact hyz' hcomm
  let KA := K ⊓ alternatingGroup (Fin 6)
  have hFactA : (H.subgroupOf (alternatingGroup (Fin 6))).IsFactorization
      (KA.subgroupOf (alternatingGroup (Fin 6))) := by
    rw [Subgroup.isFactorization_iff_exists_mul_eq]
    intro a
    obtain ⟨h, hh, k, hk, hhk⟩ := hFact.exists_mul_eq ⟨a.1, hAG a.2⟩
    have hval : h.1 * k.1 = a.1 := congrArg Subtype.val hhk
    have hkA : k.1 ∈ alternatingGroup (Fin 6) := by
      have : k.1 = h.1⁻¹ * a.1 := by rw [← hval]; group
      rw [this]
      exact (alternatingGroup (Fin 6)).mul_mem ((alternatingGroup (Fin 6)).inv_mem (hH_le_A hh)) a.2
    exact ⟨⟨h.1, hH_le_A hh⟩, hh, ⟨k.1, hkA⟩, ⟨hk, hkA⟩, Subtype.ext hval⟩
  have hHimg : ∀ σ ∈ H, S.image σ = S := fun σ hσ ↦
    image_eq_self_of_mem_finsetStab ((mem_finsetStab_iff S σ).mpr (hHstab σ hσ))
  have h3hom := isKHomogeneous_of_stabilizes_of_factorization (by decide) le_rfl
    (Subgroup.isFactorization_comm.mp hFactA) hS3 hHimg
  exact not_three_homogeneous_of_card_60_six inf_le_right hKA_60 h3hom

end DegreeSixSubHelpers

end Equiv.Perm
