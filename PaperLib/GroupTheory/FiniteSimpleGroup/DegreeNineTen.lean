module

public import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeEightCase

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Degree-9 and Degree-10 Cases of the Liebeck–Praeger–Saxl Alternating Factorization Theorem

Proves the `n = 9` and `n = 10` cases of `Equiv.Perm.lps_alternating_factorization` along with
reusable subgroup bounds for degrees `9` and `2p`.

## Main declarations

- `Equiv.Perm.exists_three_cycle_mem_alternatingGroup`: every finite set of size `≥ 3` has a
  `3`-cycle in its alternating group.
- `Equiv.Perm.isCycle_ofSubtype_and_card`: extending a cycle via `Perm.ofSubtype` preserves
  cyclicity and support cardinality.
- `Equiv.Perm.not_five_dvd_of_isPretransitive_nine`: no transitive subgroup of `S_9` not
  containing `A_9` has order divisible by `5`.
- `Equiv.Perm.card_dvd_of_isPretransitive_solvable_two_mul_prime`: order bound for transitive
  solvable permutation groups of degree `2 * p` (`p` an odd prime).
- `Equiv.Perm.card_dvd_1512_of_transitive_nine_seven`: any transitive subgroup of `S_9` not
  containing `A_9` with order divisible by `7` has order dividing `1512`.
- `Equiv.Perm.lps_alternating_deg_nine`: the `n = 9` case of the Liebeck–Praeger–Saxl alternating
  factorization theorem.
- `Equiv.Perm.lps_alternating_deg_ten`: the `n = 10` case of the Liebeck–Praeger–Saxl alternating
  factorization theorem.
-/

@[expose] public section

open scoped Pointwise

namespace Equiv.Perm

section DegreeNineTen

private def permCongrMulEquiv9 {α β : Type*} (e : α ≃ β) : Perm α ≃* Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' σ τ := Equiv.permCongr_mul e σ τ

/-- Any finite type `α` with `3 ≤ Fintype.card α` admits a `3`-cycle in
`alternatingGroup α`. -/
theorem exists_three_cycle_mem_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) :
    ∃ σ ∈ alternatingGroup α, σ.IsCycle ∧ σ.support.card = 3 := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let a : α := e ⟨0, by omega⟩
  let b : α := e ⟨1, by omega⟩
  let c : α := e ⟨2, by omega⟩
  have hab : a ≠ b := fun h ↦ by
    have := e.injective h; simp at this
  have hbc : b ≠ c := fun h ↦ by
    have := e.injective h; simp at this
  have hac : a ≠ c := fun h ↦ by
    have := e.injective h; simp at this
  let σ : Perm α := Equiv.swap a b * Equiv.swap b c
  have hσa : σ a = b := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne hab hac]
  have hσb : σ b = c := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have hσc : σ c = a := by
    simp [σ]
  have hsupp : σ.support = {a, b, c} := by
    ext x
    simp only [Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_contra h
      push Not at h
      rcases h with ⟨hxa, hxb, hxc⟩
      apply hx
      simp [σ, Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    · rintro (rfl | rfl | rfl)
      · rw [hσa]; exact hab.symm
      · rw [hσb]; exact hbc.symm
      · rw [hσc]; exact hac
  have hscard : σ.support.card = 3 := by
    rw [hsupp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have hσA : σ ∈ alternatingGroup α := by
    rw [mem_alternatingGroup]
    simp [σ, Perm.sign_swap hab, Perm.sign_swap hbc]
  have hcyc : σ.IsCycle := by
    refine ⟨a, by rw [hσa]; exact hab.symm, fun y hy ↦ ?_⟩
    have hy' : y ∈ ({a, b, c} : Finset α) := hsupp ▸ Perm.mem_support.mpr hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
    rcases hy' with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [hσa]⟩
    · exact ⟨2, by change σ (σ a) = c; rw [hσa, hσb]⟩
  exact ⟨σ, hσA, hcyc, hscard⟩

/-- Extending a cycle on a `Finset` subtype via `Perm.ofSubtype` preserves cyclicity and
support cardinality. -/
theorem isCycle_ofSubtype_and_card {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} {σ : Perm S} {m : ℕ}
    (hcyc : σ.IsCycle) (hc : σ.support.card = m) :
    (Perm.ofSubtype σ).IsCycle ∧ (Perm.ofSubtype σ).support.card = m := by
  have hsupp : (Perm.ofSubtype σ).support =
      σ.support.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext x
    simp only [Perm.mem_support, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      have hpx : x ∈ S := by
        by_contra hnp
        exact hx (Perm.ofSubtype_apply_of_not_mem σ hnp)
      refine ⟨⟨x, hpx⟩, ?_, rfl⟩
      intro hfix
      apply hx
      rw [Perm.ofSubtype_apply_of_mem σ hpx]
      exact congrArg Subtype.val hfix
    · rintro ⟨y, hy, rfl⟩
      rw [Perm.ofSubtype_apply_of_mem σ y.2]
      exact fun h ↦ hy (Subtype.ext h)
  have hcard' : (Perm.ofSubtype σ).support.card = m := by
    rw [hsupp, Finset.card_map, hc]
  have hpow : ∀ (k : ℕ) (x : S),
      (Perm.ofSubtype σ ^ k) x.1 = ((σ ^ k) x).1 := fun k ↦ by
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', Perm.coe_mul, Function.comp_apply, ih x,
        Perm.ofSubtype_apply_of_mem σ ((σ ^ k) x).2]
      simp [pow_succ']
  obtain ⟨x, hx, hsame⟩ := hcyc
  refine ⟨⟨x.1, ?_, ?_⟩, hcard'⟩
  · rw [Perm.ofSubtype_apply_of_mem σ x.2]
    exact fun h ↦ hx (Subtype.ext h)
  · intro y hy
    have hpy : y ∈ S := by
      by_contra hnp
      exact hy (Perm.ofSubtype_apply_of_not_mem σ hnp)
    have hy' : σ ⟨y, hpy⟩ ≠ ⟨y, hpy⟩ := fun h ↦
      hy (by rw [Perm.ofSubtype_apply_of_mem σ hpy]; exact congrArg Subtype.val h)
    obtain ⟨k, _, _, hk⟩ := (hsame hy').exists_pow_eq
    exact ⟨(k : ℤ), by simpa [zpow_natCast, hpow k x] using congrArg Subtype.val hk⟩

/-- No transitive subgroup `K ≤ Perm α` (`|α| = 9`) with `¬ alternatingGroup α ≤ K`
has order divisible by `5`. -/
theorem not_five_dvd_of_isPretransitive_nine {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 9) {K : Subgroup (Perm α)}
    (hKtr : MulAction.IsPretransitive K α) (hnoK : ¬ alternatingGroup α ≤ K) :
    ¬ 5 ∣ Nat.card K := by
  classical
  intro h5K
  have : MulAction.IsPretransitive K α := hKtr
  by_cases hprim : MulAction.IsPreprimitive K α
  · exact hnoK (alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hprim
      Nat.prime_five (by omega) (by omega) h5K)
  · obtain ⟨B, hB, hnt⟩ :
        ∃ B : Set α, MulAction.IsBlock K B ∧ ¬ MulAction.IsTrivialBlock B := by
      by_contra hall; push Not at hall
      exact hprim ⟨fun hB ↦ hall _ hB⟩
    have hBne : B.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hnt (Or.inl (hempty ▸ Set.subsingleton_empty))
    have hmul9 : B.ncard * (MulAction.orbit K B).ncard = 9 := by
      have h := hB.ncard_block_mul_ncard_orbit_eq hBne
      rwa [Nat.card_eq_fintype_card, hcard] at h
    have hgt1 : 1 < B.ncard := by
      by_contra hle
      have h1 : B.ncard = 1 := by have := (Set.ncard_pos (s := B)).mpr hBne; omega
      obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp h1
      exact hnt (Or.inl Set.subsingleton_singleton)
    have hlt9 : B.ncard < 9 := by
      by_contra hge
      have h9 : B.ncard = 9 := by
        have hle := Set.ncard_le_ncard (Set.subset_univ B)
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard] at hle; omega
      have huniv : B = _root_.Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ B)
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard]; omega)
      exact hnt (Or.inr huniv)
    have hB3 : B.ncard = 3 := by
      have hdvd : B.ncard ∣ 9 := ⟨(MulAction.orbit K B).ncard, hmul9.symm⟩
      rcases (show B.ncard = 2 ∨ B.ncard = 3 ∨ B.ncard = 4 ∨ B.ncard = 5 ∨
          B.ncard = 6 ∨ B.ncard = 7 ∨ B.ncard = 8 by omega) with h | h | h | h | h | h | h
      · rw [h] at hdvd; exact absurd hdvd (by decide)
      · exact h
      · rw [h] at hdvd; exact absurd hdvd (by decide)
      · rw [h] at hdvd; exact absurd hdvd (by decide)
      · rw [h] at hdvd; exact absurd hdvd (by decide)
      · rw [h] at hdvd; exact absurd hdvd (by decide)
      · rw [h] at hdvd; exact absurd hdvd (by decide)
    have hOrb3 : (MulAction.orbit K B).ncard = 3 := by rw [hB3] at hmul9; omega
    have hd := card_dvd_wreath_of_nonempty (H := K) hBne
    rw [hB3, hOrb3] at hd
    exact absurd (h5K.trans hd) (by decide)

/-- Any transitive solvable permutation group `H ≤ Perm α` of degree `2 * p` (`p` an odd prime)
satisfies `|H| ∣ 2 ^ p * (p * (p - 1))` or `|H| ∣ 2 * (p * (p - 1)) ^ 2`. -/
theorem card_dvd_of_isPretransitive_solvable_two_mul_prime
    {α : Type*} [Fintype α] {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hcard : Fintype.card α = 2 * p) {H : Subgroup (Perm α)}
    (hHtr : MulAction.IsPretransitive H α) (hSolv : Group.IsSolvable H) :
    Nat.card H ∣ 2 ^ p * (p * (p - 1)) ∨ Nat.card H ∣ 2 * (p * (p - 1)) ^ 2 := by
  classical
  have : MulAction.IsPretransitive H α := hHtr
  have hnotprim : ¬ MulAction.IsPreprimitive H α := by
    intro hprim
    have : MulAction.IsPreprimitive H α := hprim
    obtain ⟨q, m, hq, hm1, _, _, hqm, _, _, _⟩ :=
      exists_affine_action_of_isPreprimitive_of_isSolvable (H := H) (by omega) hSolv
    have h2p : q ^ m = 2 * p := hqm.symm.trans hcard
    have h2dvd : 2 ∣ q ^ m := h2p.symm ▸ ⟨p, rfl⟩
    have h2q : q = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
        (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)).symm
    subst h2q
    have hpdvd : p ∣ 2 ^ m := h2p.symm ▸ ⟨2, mul_comm 2 p⟩
    have hp2 : p ∣ 2 := Nat.Prime.dvd_of_dvd_pow hp hpdvd
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega
  obtain ⟨B, hB, hnt⟩ :
      ∃ B : Set α, MulAction.IsBlock H B ∧ ¬ MulAction.IsTrivialBlock B := by
    by_contra hall; push Not at hall
    exact hnotprim ⟨fun hB ↦ hall _ hB⟩
  have hBne : B.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hnt (Or.inl (hempty ▸ Set.subsingleton_empty))
  have hmul : B.ncard * (MulAction.orbit H B).ncard = 2 * p := by
    have h := hB.ncard_block_mul_ncard_orbit_eq hBne
    rwa [Nat.card_eq_fintype_card, hcard] at h
  have hgt1 : 1 < B.ncard := by
    by_contra hle
    have h1 : B.ncard = 1 := by have := (Set.ncard_pos (s := B)).mpr hBne; omega
    obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp h1
    exact hnt (Or.inl Set.subsingleton_singleton)
  have hlt2p : B.ncard < 2 * p := by
    by_contra hge
    have h2p : B.ncard = 2 * p := by
      have hle := Set.ncard_le_ncard (Set.subset_univ B)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard] at hle; omega
    have huniv : B = _root_.Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ B)
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard]; omega)
    exact hnt (Or.inr huniv)
  let Orb := MulAction.orbit H B
  have hmul' : B.ncard * Orb.ncard = 2 * p := hmul
  have hmem_orb : ∀ (g : H) (C : Orb), g • C.1 ∈ Orb := fun g C ↦ by
    obtain ⟨h, hC⟩ := C.2
    dsimp only at hC
    exact ⟨g * h, by change (g * h) • B = g • C.1; rw [mul_smul, hC]⟩
  let toPermOrb : H →* Perm Orb :=
    { toFun := fun g ↦
        { toFun := fun C ↦ ⟨g • C.1, hmem_orb g C⟩
          invFun := fun C ↦ ⟨g⁻¹ • C.1, hmem_orb g⁻¹ C⟩
          left_inv := fun C ↦ Subtype.ext (inv_smul_smul g C.1)
          right_inv := fun C ↦ Subtype.ext (smul_inv_smul g C.1) }
      map_one' := Equiv.ext fun C ↦ Subtype.ext (one_smul H C.1)
      map_mul' := fun g₁ g₂ ↦ Equiv.ext fun C ↦ Subtype.ext (mul_smul g₁ g₂ C.1) }
  have hOrb_card : Nat.card Orb = Orb.ncard := (Set.ncard_eq_toFinset_card' Orb).symm ▸ by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  have hOrb_tr : MulAction.IsPretransitive toPermOrb.range Orb := by
    constructor; intro C1 C2
    obtain ⟨h1, hh1⟩ := C1.2
    obtain ⟨h2, hh2⟩ := C2.2
    refine ⟨⟨toPermOrb (h2 * h1⁻¹), ⟨h2 * h1⁻¹, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change (h2 * h1⁻¹) • C1.1 = C2.1
    rw [← hh1, ← hh2, mul_smul, inv_smul_smul]
  have hker_fix : ∀ (g : toPermOrb.ker) (C : Orb), g.1 • C.1 = C.1 := fun g C ↦
    congrArg (fun f : Perm Orb ↦ (f C).1) (MonoidHom.mem_ker.mp g.2)
  let restrictKer : toPermOrb.ker →* (∀ C : Orb, Perm C.1) :=
    { toFun := fun g C ↦
        { toFun := fun x ↦ ⟨g.1.1 x.1, by
            have hx : g.1 • x.1 ∈ g.1 • C.1 := Set.smul_mem_smul_set x.2
            rwa [hker_fix g C] at hx⟩
          invFun := fun x ↦ ⟨g.1.1⁻¹ x.1, by
            have hx : g.1⁻¹ • x.1 ∈ g.1⁻¹ • C.1 := Set.smul_mem_smul_set x.2
            have h1 : g.1⁻¹ • C.1 = C.1 := hker_fix g⁻¹ C
            rwa [h1] at hx⟩
          left_inv := fun x ↦ Subtype.ext (g.1.1.left_inv x.1)
          right_inv := fun x ↦ Subtype.ext (g.1.1.right_inv x.1) }
      map_one' := by ext C x; rfl
      map_mul' := fun g₁ g₂ ↦ by ext C x; rfl }
  have hker_inj : Function.Injective restrictKer := by
    intro g₁ g₂ hEq
    apply Subtype.ext; apply Subtype.ext; ext x
    obtain ⟨b₀, hb₀⟩ := hBne
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H b₀ x
    let C : Orb := ⟨h • B, ⟨h, rfl⟩⟩
    have hxC : x ∈ C.1 := hh ▸ Set.smul_mem_smul_set hb₀
    exact congrArg (fun f : ∀ C : Orb, Perm C.1 ↦ (f C ⟨x, hxC⟩).1) hEq
  have hH_card : Nat.card H = Nat.card toPermOrb.ker * Nat.card toPermOrb.range := by
    have hmulK := Subgroup.card_mul_index toPermOrb.ker
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange toPermOrb).toEquiv] at hmulK
    exact hmulK.symm
  have hB_or : B.ncard = 2 ∨ B.ncard = p := by
    have hdvd : B.ncard ∣ 2 * p := ⟨Orb.ncard, hmul'.symm⟩
    by_cases hpB : p ∣ B.ncard
    · right
      obtain ⟨k, hk⟩ := hpB
      have hk_pos : 0 < k := by
        have : 0 < B.ncard := by omega
        nlinarith
      have hk_lt2 : k < 2 := by nlinarith
      have hk1 : k = 1 := by omega
      subst hk1; simpa using hk
    · left
      have hcop : Nat.Coprime B.ncard p :=
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpB).symm
      have hB_dvd2 : B.ncard ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
      have hB_le2 : B.ncard ≤ 2 := Nat.le_of_dvd (by decide) hB_dvd2
      omega
  rcases hB_or with hB2 | hBp
  · left
    have hOrbp : Orb.ncard = p := by rw [hB2] at hmul'; omega
    have hran_solv : Group.IsSolvable toPermOrb.range :=
      Group.isSolvable_of_surjective toPermOrb.rangeRestrict_surjective
    have hran_dvd : Nat.card toPermOrb.range ∣ p * (p - 1) :=
      card_dvd_prime_mul_pred_of_isPretransitive_of_isSolvable hOrb_tr hran_solv hp
        (by rw [← Nat.card_eq_fintype_card, hOrb_card, hOrbp])
    have hker_dvd : Nat.card toPermOrb.ker ∣ 2 ^ p := by
      have hd := Subgroup.card_dvd_of_injective restrictKer hker_inj
      have hprod : Nat.card (∀ C : Orb, Perm C.1) = 2 ^ p := by
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]
        have hterm : ∀ C : Orb, Fintype.card (Perm C.1) = 2 := fun C ↦ by
          obtain ⟨h, hC⟩ := C.2
          rw [Fintype.card_perm]
          have hnc : C.1.ncard = 2 := by
            have himg : C.1 = h.1 '' B := hC.symm
            rw [himg, Set.ncard_image_of_injective B h.1.injective, hB2]
          have hfc : Fintype.card C.1 = 2 := by
            rw [← hnc, Set.ncard_eq_toFinset_card', Set.toFinset_card]
          rw [hfc]; decide
        simp only [hterm, Finset.prod_const, Finset.card_univ]
        rw [← Nat.card_eq_fintype_card, hOrb_card, hOrbp]
      rwa [hprod] at hd
    rw [hH_card]
    exact Nat.mul_dvd_mul hker_dvd hran_dvd
  · right
    have hOrb2 : Orb.ncard = 2 := by rw [hBp] at hmul'; nlinarith
    have hran_dvd : Nat.card toPermOrb.range ∣ 2 := by
      have hd := Subgroup.card_subgroup_dvd_card toPermOrb.range
      rw [Nat.card_perm, hOrb_card, hOrb2] at hd
      simpa using hd
    have : Group.IsSolvable H := hSolv
    let evalC : ∀ C : Orb, toPermOrb.ker →* Perm C.1 := fun C ↦
      (Pi.evalMonoidHom (fun D : Orb ↦ Perm D.1) C).comp restrictKer
    have hproj_dvd : ∀ C : Orb, Nat.card (evalC C).range ∣ p * (p - 1) := fun C ↦ by
      have hφC_solv : Group.IsSolvable (evalC C).range :=
        Group.isSolvable_of_surjective (evalC C).rangeRestrict_surjective
      have hC_card : Fintype.card C.1 = p := by
        obtain ⟨h, hC⟩ := C.2
        have hnc : C.1.ncard = p := by
          have himg : C.1 = h.1 '' B := hC.symm
          rw [himg, Set.ncard_image_of_injective B h.1.injective, hBp]
        rw [← hnc, Set.ncard_eq_toFinset_card', Set.toFinset_card]
      have hφC_tr : MulAction.IsPretransitive (evalC C).range C.1 := by
        constructor; intro x y
        obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x.1 y.1
        obtain ⟨g0, hg0⟩ := C.2
        have hCblk : MulAction.IsBlock H C.1 := by
          have : C.1 = g0 • B := hg0.symm
          rw [this]
          exact hB.translate g0
        have hhC : h • C.1 = C.1 := by
          by_contra hne
          have hdisj : _root_.Disjoint (h • C.1) ((1 : H) • C.1) :=
            hCblk (by simpa [one_smul] using hne)
          rw [one_smul] at hdisj
          exact Set.disjoint_iff.mp hdisj ⟨hh ▸ Set.smul_mem_smul_set x.2, y.2⟩
        have hh_ker : h ∈ toPermOrb.ker := by
          rw [MonoidHom.mem_ker]
          apply Equiv.ext; intro D
          change toPermOrb h D = D
          by_cases hDC : D = C
          · subst hDC; exact Subtype.ext hhC
          · have hneq : toPermOrb h D ≠ C := by
              intro hEq
              have hCfix : toPermOrb h C = C := Subtype.ext hhC
              exact hDC ((toPermOrb h).injective (hEq.trans hCfix.symm))
            have hOrb_fcard : Fintype.card Orb = 2 := by
              rw [← Nat.card_eq_fintype_card, hOrb_card, hOrb2]
            have hpair : ∀ Z : Orb, Z = C ∨ Z = D := by
              intro Z
              by_contra hneither; push Not at hneither
              have hsub : ({C, D, Z} : Finset Orb).card ≤ Fintype.card Orb :=
                Finset.card_le_univ _
              have h3 : ({C, D, Z} : Finset Orb).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · simp [hneither.2.symm]
                · simp [Ne.symm hDC, hneither.1.symm]
              omega
            rcases hpair (toPermOrb h D) with hEqC | hEqD
            · exact (hneq hEqC).elim
            · exact hEqD
        refine ⟨⟨evalC C ⟨h, hh_ker⟩, ⟨⟨h, hh_ker⟩, rfl⟩⟩, Subtype.ext hh⟩
      exact card_dvd_prime_mul_pred_of_isPretransitive_of_isSolvable hφC_tr hφC_solv hp hC_card
    let emb : toPermOrb.ker →* (∀ C : Orb, (evalC C).range) :=
      { toFun := fun g C ↦ ⟨restrictKer g C, ⟨g, rfl⟩⟩
        map_one' := by ext C; rfl
        map_mul' := fun g₁ g₂ ↦ by ext C; rfl }
    have hemb_inj : Function.Injective emb := fun g₁ g₂ hEq ↦
      hker_inj (funext fun C ↦ congrArg Subtype.val (congrFun hEq C))
    have hker_dvd : Nat.card toPermOrb.ker ∣ (p * (p - 1)) ^ 2 := by
      have hd := Subgroup.card_dvd_of_injective emb hemb_inj
      have hprod_dvd :
          Nat.card (∀ C : Orb, (evalC C).range) ∣ (p * (p - 1)) ^ 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]
        have h1 : (∏ C : Orb, Fintype.card (evalC C).range) ∣
            ∏ _C : Orb, (p * (p - 1)) :=
          Finset.prod_dvd_prod_of_dvd _ _ fun C _ ↦ by
            rw [← Nat.card_eq_fintype_card]; exact hproj_dvd C
        rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          hOrb_card, hOrb2] at h1
        exact h1
      exact hd.trans hprod_dvd
    rw [hH_card, mul_comm]
    exact Nat.mul_dvd_mul hran_dvd hker_dvd

private lemma not_sixteen_dvd_of_deg_nine_stabilizer_transitive
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 9)
    {K : Subgroup (Perm α)} (hKtr : MulAction.IsPretransitive K α)
    (hno_three_K : ∀ σ ∈ K, σ.IsCycle → σ.support.card = 3 → False)
    (hno_swap_K : ∀ σ ∈ K, σ.IsCycle → σ.support.card = 2 → False)
    (x₀ : α) (K0 : Subgroup (Perm α))
    (hK0_le_K : K0 ≤ K) (hK0_fix : ∀ g ∈ K0, g x₀ = x₀)
    (hK0_eq : ∀ g ∈ K, g x₀ = x₀ → g ∈ K0)
    (h7_K0 : 7 ∣ Nat.card K0)
    (hφtr : MulAction.IsPretransitive
      (restrictStabHom (({x₀} : Finset α)ᶜ) K0 fun g hg x ↦ by
        simp only [Finset.mem_compl, Finset.mem_singleton]
        exact ⟨fun hne h0 ↦ hne (g.injective (h0.trans (hK0_fix g hg).symm)),
               fun hne hx ↦ hne (hx ▸ hK0_fix g hg)⟩).range
      ↥(({x₀} : Finset α)ᶜ))
    (h336_or : Nat.card K0 ∣ 336 ∨ Nat.card K0 = 1344) :
    ¬ 16 ∣ Nat.card K0 := by
  classical
  have : MulAction.IsPretransitive K α := hKtr
  let S : Finset α := ({x₀} : Finset α)ᶜ
  have hS8 : S.card = 8 := by rw [Finset.card_compl, Finset.card_singleton, hcard]
  have hK0_stab : ∀ g ∈ K0, ∀ x : α, x ∈ S ↔ g x ∈ S := fun g hg x ↦ by
    simp only [S, Finset.mem_compl, Finset.mem_singleton]
    exact ⟨fun hne h0 ↦ hne (g.injective (h0.trans (hK0_fix g hg).symm)),
           fun hne hx ↦ hne (hx ▸ hK0_fix g hg)⟩
  let φ := restrictStabHom S K0 hK0_stab
  intro h16
  obtain ⟨x₁, hx₁S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hx₁_ne : x₁ ≠ x₀ := by simpa [S] using hx₁S
  let K01 : Subgroup (Perm α) := (MulAction.stabilizer K0 x₁).map K0.subtype
  have hK01_le_K0 : K01 ≤ K0 := by rintro _ ⟨g, _, rfl⟩; exact g.2
  have hK01_fix0 : ∀ g ∈ K01, g x₀ = x₀ := fun g hg ↦ hK0_fix g (hK01_le_K0 hg)
  have hK01_fix1 : ∀ g ∈ K01, g x₁ = x₁ := by rintro _ ⟨g, hg, rfl⟩; exact hg
  have hK01_card : Nat.card K0 = 8 * Nat.card K01 := by
    have hK0_orb : MulAction.orbit K0 x₁ = (S : Set α) := by
      ext y
      simp only [MulAction.mem_orbit_iff, Finset.mem_coe]
      constructor
      · rintro ⟨g, rfl⟩; exact (hK0_stab g.1 g.2 x₁).mp hx₁S
      · intro hyS
        have : MulAction.IsPretransitive φ.range S := hφtr
        obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ :=
          MulAction.exists_smul_eq φ.range (⟨x₁, hx₁S⟩ : S) (⟨y, hyS⟩ : S)
        exact ⟨g, congrArg Subtype.val hg⟩
    have hmul := Subgroup.card_mul_index (MulAction.stabilizer K0 x₁)
    have hidx : (MulAction.stabilizer K0 x₁).index = 8 := by
      rw [Subgroup.index_eq_card,
        ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer K0 x₁),
        hK0_orb, Nat.card_coe_set_eq, Set.ncard_coe_finset, hS8]
    have heq : Nat.card K01 = Nat.card (MulAction.stabilizer K0 x₁) := by
      let eqv : MulAction.stabilizer K0 x₁ ≃ K01 := Equiv.ofBijective
        (fun g ↦ ⟨g.1.1, ⟨g.1, g.2, rfl⟩⟩)
        ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : K01 ↦ z.1) h)),
         fun ⟨_, g, hg, hgy⟩ ↦ ⟨⟨g, hg⟩, Subtype.ext hgy⟩⟩
      exact (Nat.card_congr eqv).symm
    rw [hidx, ← heq] at hmul; omega
  have h2_K01 : 2 ∣ Nat.card K01 := by
    obtain ⟨c, hc⟩ := h16; exact ⟨c, by omega⟩
  have h7_K01 : 7 ∣ Nat.card K01 :=
    (show Nat.Coprime 7 8 by decide).dvd_of_dvd_mul_left (hK01_card ▸ h7_K0)
  -- Construct `τ ∈ K` swapping `x₀` and `x₁`
  obtain ⟨g1, hg1⟩ := MulAction.exists_smul_eq K x₀ x₁
  have hg1_inv_S : g1.1⁻¹ x₀ ∈ S := by
    simp only [S, Finset.mem_compl, Finset.mem_singleton]
    intro hEq
    have h1 : g1.1 x₀ = x₀ := by
      have := congrArg g1.1 hEq; simpa using this.symm
    exact hx₁_ne (hg1.symm.trans h1)
  have : MulAction.IsPretransitive φ.range S := hφtr
  let pt1 : S := ⟨x₁, hx₁S⟩
  let pt2 : S := ⟨g1.1⁻¹ x₀, hg1_inv_S⟩
  obtain ⟨⟨_, ⟨g2, rfl⟩⟩, hg2⟩ := MulAction.exists_smul_eq φ.range pt1 pt2
  let τ : Perm α := g1.1 * g2.1
  have hτK : τ ∈ K := K.mul_mem g1.2 (hK0_le_K g2.2)
  have hτ0 : τ x₀ = x₁ := by
    change g1.1 (g2.1 x₀) = x₁
    rw [hK0_fix g2.1 g2.2]; exact hg1
  have hτ1 : τ x₁ = x₀ := by
    change g1.1 (g2.1 x₁) = x₀
    have hg2' : g2.1 x₁ = g1.1⁻¹ x₀ := congrArg Subtype.val hg2
    rw [hg2']; simp
  let P : Finset α := {x₀, x₁}
  have hP2 : P.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hx₁_ne.symm]), Finset.card_singleton]
  let KP : Subgroup (Perm α) := K ⊓ finsetStab P
  have hτKP : τ ∈ KP := by
    refine ⟨hτK, (mem_finsetStab_iff P τ).mpr fun x ↦ ?_⟩
    simp only [P, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr hτ0
      · exact Or.inl hτ1
    · rintro (h | h)
      · exact Or.inr (τ.injective (h.trans hτ1.symm))
      · exact Or.inl (τ.injective (h.trans hτ0.symm))
  have hK01_le_KP : K01 ≤ KP := fun g hg ↦
    ⟨hK0_le_K (hK01_le_K0 hg), (mem_finsetStab_iff P g).mpr fun x ↦ by
      simp only [P, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl (hK01_fix0 g hg)
        · exact Or.inr (hK01_fix1 g hg)
      · rintro (h | h)
        · exact Or.inl (g.injective (h.trans (hK01_fix0 g hg).symm))
        · exact Or.inr (g.injective (h.trans (hK01_fix1 g hg).symm))⟩
  have hKP_card : Nat.card KP = 2 * Nat.card K01 := by
    let eqv : Bool × K01 ≃ KP :=
      { toFun := fun ⟨b, h⟩ ↦
          if b then ⟨τ * h.1, KP.mul_mem hτKP (hK01_le_KP h.2)⟩
          else ⟨h.1, hK01_le_KP h.2⟩
        invFun := fun g ↦
          if hg0 : g.1 x₀ = x₀ then
            (false, ⟨g.1, ⟨⟨g.1, hK0_eq g.1 g.2.1 hg0⟩, by
              have h1 : g.1 x₁ ∈ P :=
                ((mem_finsetStab_iff P g.1).mp g.2.2 x₁).mp (by simp [P])
              simp only [P, Finset.mem_insert, Finset.mem_singleton] at h1
              rcases h1 with h10 | h11
              · exact absurd (g.1.injective (h10.trans hg0.symm)) hx₁_ne
              · exact h11, rfl⟩⟩)
          else
            (true, ⟨τ⁻¹ * g.1, by
              have hg0_1 : g.1 x₀ = x₁ := by
                have h0 : g.1 x₀ ∈ P :=
                  ((mem_finsetStab_iff P g.1).mp g.2.2 x₀).mp (by simp [P])
                simp only [P, Finset.mem_insert, Finset.mem_singleton] at h0
                exact h0.resolve_left hg0
              have hg1_0 : g.1 x₁ = x₀ := by
                have h1 : g.1 x₁ ∈ P :=
                  ((mem_finsetStab_iff P g.1).mp g.2.2 x₁).mp (by simp [P])
                simp only [P, Finset.mem_insert, Finset.mem_singleton] at h1
                exact h1.resolve_right fun h ↦ hx₁_ne (g.1.injective (h.trans hg0_1.symm))
              have hτi1 : τ⁻¹ x₁ = x₀ := by rw [← hτ0]; simp
              have hτi0 : τ⁻¹ x₀ = x₁ := by rw [← hτ1]; simp
              have hmemK : τ⁻¹ * g.1 ∈ K := K.mul_mem (K.inv_mem hτK) g.2.1
              have hfix0 : (τ⁻¹ * g.1) x₀ = x₀ := by
                change τ⁻¹ (g.1 x₀) = x₀; rw [hg0_1, hτi1]
              have hfix1 : (τ⁻¹ * g.1) x₁ = x₁ := by
                change τ⁻¹ (g.1 x₁) = x₁; rw [hg1_0, hτi0]
              exact ⟨⟨τ⁻¹ * g.1, hK0_eq _ hmemK hfix0⟩, hfix1, rfl⟩⟩)
        left_inv := fun ⟨b, h⟩ ↦ by
          cases b
          · simp [hK01_fix0 h.1 h.2]
          · have hne : τ (h.1 x₀) ≠ x₀ := by
              rw [hK01_fix0 h.1 h.2, hτ0]; exact hx₁_ne
            simp [hne]
        right_inv := fun g ↦ by
          by_cases hg0 : g.1 x₀ = x₀
          · simp [hg0]
          · simp [hg0] }
    rw [← Nat.card_congr eqv, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool]
  let T : Finset α := Pᶜ
  have hT7 : T.card = 7 := by rw [Finset.card_compl, hP2, hcard]
  have hKP_stabT : ∀ g ∈ KP, ∀ x : α, x ∈ T ↔ g x ∈ T := fun g hg x ↦ by
    simp only [T, Finset.mem_compl]
    exact not_congr ((mem_finsetStab_iff P g).mp hg.2 x)
  let ψ := restrictStabHom T KP hKP_stabT
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hgne
    have hfixT : ∀ x ∈ T, g.1 x = x := fun x hx ↦
      congrArg Subtype.val (Equiv.Perm.congr_fun hg ⟨x, hx⟩)
    have hneq0 : g.1 x₀ ≠ x₀ := by
      intro h0
      have h1 : g.1 x₁ = x₁ := by
        have hp : g.1 x₁ ∈ P := ((mem_finsetStab_iff P g.1).mp g.2.2 x₁).mp (by simp [P])
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
        exact hp.resolve_left fun h ↦ hx₁_ne (g.1.injective (h.trans h0.symm))
      apply hgne; apply Subtype.ext; ext x
      by_cases hx : x ∈ T
      · exact hfixT x hx
      · have hxP : x ∈ P := by simpa [T] using hx
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP
        rcases hxP with rfl | rfl
        · exact h0
        · exact h1
    have h01 : g.1 x₀ = x₁ := by
      have hp : g.1 x₀ ∈ P := ((mem_finsetStab_iff P g.1).mp g.2.2 x₀).mp (by simp [P])
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      exact hp.resolve_left hneq0
    have h10 : g.1 x₁ = x₀ := by
      have hp : g.1 x₁ ∈ P := ((mem_finsetStab_iff P g.1).mp g.2.2 x₁).mp (by simp [P])
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      exact hp.resolve_right fun h ↦ hx₁_ne (g.1.injective (h.trans h01.symm))
    have hge_swap : g.1 = Equiv.swap x₀ x₁ := by
      ext x
      by_cases hx : x ∈ T
      · rw [hfixT x hx]
        have hxP : x ∉ P := Finset.mem_compl.mp hx
        simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hxP
        exact (Equiv.swap_apply_of_ne_of_ne hxP.1 hxP.2).symm
      · have hxP : x ∈ P := by simpa [T] using hx
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP
        rcases hxP with rfl | rfl
        · simp [h01]
        · simp [h10]
    exact hno_swap_K g.1 g.2.1 (hge_swap ▸ Perm.isCycle_swap hx₁_ne.symm)
      (hge_swap ▸ Perm.card_support_swap hx₁_ne.symm)
  have hψ_card : Nat.card ψ.range = 2 * Nat.card K01 := by
    let eqv : KP ≃ ψ.range := Equiv.ofBijective (fun g ↦ ⟨ψ g, ⟨g, rfl⟩⟩)
      ⟨fun a b h ↦ hψ_inj (congrArg Subtype.val h),
       fun ⟨_, g, hgy⟩ ↦ ⟨g, Subtype.ext hgy⟩⟩
    rw [← Nat.card_congr eqv, hKP_card]
  have h7_ψ : 7 ∣ Nat.card ψ.range := hψ_card ▸ h7_K01.mul_left 2
  obtain ⟨σ7, hσ7, hσ7cyc, hσ7supp⟩ :=
    exists_isCycle_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7)
      (by rw [Fintype.card_coe (s := T), hT7]; decide) h7_ψ
  have hψ_tr : MulAction.IsPretransitive ψ.range T :=
    isPretransitive_of_isCycle_support_card_eq hσ7 hσ7cyc
      (by rw [Fintype.card_coe, hT7]; exact hσ7supp)
  have hψ_noA7 : ¬ alternatingGroup T ≤ ψ.range := by
    intro hle
    obtain ⟨σ, hσA, hσcyc, hσ3⟩ :=
      exists_three_cycle_mem_alternatingGroup (α := ↥T)
        (by rw [Fintype.card_coe, hT7]; decide)
    obtain ⟨g, hg⟩ := hle hσA
    have hordσ : orderOf σ = 3 := by rw [hσcyc.orderOf, hσ3]
    have hσsq : σ ^ 2 = σ⁻¹ := by
      have h3 : σ ^ 3 = 1 := hordσ ▸ pow_orderOf_eq_one σ
      calc σ ^ 2 = σ ^ 2 * (σ * σ⁻¹) := by simp
        _ = σ ^ 3 * σ⁻¹ := by group
        _ = σ⁻¹ := by rw [h3, one_mul]
    have hg2_fixP : ∀ x ∈ P, (g.1 ^ 2) x = x := fun x hx ↦ by
      have hp1 : g.1 x ∈ P := ((mem_finsetStab_iff P g.1).mp g.2.2 x).mp hx
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx hp1
      change g.1 (g.1 x) = x
      rcases hx with rfl | rfl
      · rcases hp1 with h00 | h01
        · rw [h00, h00]
        · rw [h01]
          have hp2 : g.1 x₁ ∈ P := ((mem_finsetStab_iff P g.1).mp g.2.2 x₁).mp (by simp [P])
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp2
          exact hp2.resolve_right fun h ↦ hx₁_ne (g.1.injective (h.trans h01.symm))
      · rcases hp1 with h10 | h11
        · rw [h10]
          have hp2 : g.1 x₀ ∈ P := ((mem_finsetStab_iff P g.1).mp g.2.2 x₀).mp (by simp [P])
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp2
          exact hp2.resolve_left fun h ↦ hx₁_ne (g.1.injective (h10.trans h.symm))
        · rw [h11, h11]
    have hg2_eq : Perm.ofSubtype (σ⁻¹) = g.1 ^ 2 := by
      ext x
      by_cases hx : x ∈ T
      · rw [Perm.ofSubtype_apply_of_mem _ hx, ← hσsq, ← hg, ← map_pow]; rfl
      · have hxP : x ∈ P := by simpa [T] using hx
        rw [Perm.ofSubtype_apply_of_not_mem _ hx, hg2_fixP x hxP]
    have hcyc_inv : σ⁻¹.IsCycle := hσcyc.inv
    have hsupp_inv : σ⁻¹.support.card = 3 := by rw [Perm.support_inv, hσ3]
    obtain ⟨hcyc', hsupp'⟩ := isCycle_ofSubtype_and_card hcyc_inv hsupp_inv
    exact hno_three_K (g.1 ^ 2) (K.pow_mem g.2.1 2) (hg2_eq ▸ hcyc') (hg2_eq ▸ hsupp')
  rcases card_dvd_42_or_eq_168_of_transitive_seven (by rw [Fintype.card_coe, hT7])
      hψ_tr hψ_noA7 with ⟨h42, _⟩ | ⟨h168, _⟩
  · rw [hψ_card] at h42
    have h21 : Nat.card K01 ∣ 21 := by
      obtain ⟨c, hc⟩ := h42; exact ⟨c, by nlinarith⟩
    exact absurd (h2_K01.trans h21) (by decide)
  · rw [hψ_card] at h168
    have hK0_672 : Nat.card K0 = 672 := by omega
    rcases h336_or with h336 | h1344
    · rw [hK0_672] at h336; exact absurd h336 (by decide)
    · omega

/-- Every transitive subgroup `K ≤ Perm α` (`|α| = 9`) with `7 ∣ |K|` and
`¬ alternatingGroup α ≤ K` satisfies `Nat.card K ∣ 1512`. -/
theorem card_dvd_1512_of_transitive_nine_seven {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 9) {K : Subgroup (Perm α)}
    (hKtr : MulAction.IsPretransitive K α) (h7 : 7 ∣ Nat.card K)
    (hnoK : ¬ alternatingGroup α ≤ K) :
    Nat.card K ∣ 1512 := by
  classical
  have : MulAction.IsPretransitive K α := hKtr
  have hKprim : MulAction.IsPreprimitive K α :=
    isPreprimitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by omega) h7
  obtain ⟨x₀⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let K0 : Subgroup (Perm α) := (MulAction.stabilizer K x₀).map K.subtype
  have hK0_card_eq : Nat.card K0 = Nat.card (MulAction.stabilizer K x₀) := by
    let eqv : MulAction.stabilizer K x₀ ≃ K0 := Equiv.ofBijective
      (fun g ↦ ⟨g.1.1, ⟨g.1, g.2, rfl⟩⟩)
      ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : K0 ↦ z.1) h)),
       fun ⟨y, g, hg, hgy⟩ ↦ ⟨⟨g, hg⟩, Subtype.ext hgy⟩⟩
    exact (Nat.card_congr eqv).symm
  have hK_eq9 : Nat.card K = 9 * Nat.card K0 := by
    have hmul := Subgroup.card_mul_index (MulAction.stabilizer K x₀)
    have hidx : (MulAction.stabilizer K x₀).index = 9 := by
      rw [Subgroup.index_eq_card,
        ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer K x₀),
        MulAction.orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ,
        Nat.card_eq_fintype_card, hcard]
    rw [hidx, ← hK0_card_eq] at hmul; omega
  have h7_K0 : 7 ∣ Nat.card K0 :=
    (show Nat.Coprime 7 9 by decide).dvd_of_dvd_mul_left (hK_eq9 ▸ h7)
  have hK0_fix : ∀ g ∈ K0, g x₀ = x₀ := by rintro _ ⟨g, hg, rfl⟩; exact hg
  have hK0_le_K : K0 ≤ K := by rintro _ ⟨g, _, rfl⟩; exact g.2
  have hK0_eq : ∀ g ∈ K, g x₀ = x₀ → g ∈ K0 :=
    fun g hg hgx ↦ ⟨⟨g, hg⟩, hgx, rfl⟩
  let S : Finset α := ({x₀} : Finset α)ᶜ
  have hS8 : S.card = 8 := by rw [Finset.card_compl, Finset.card_singleton, hcard]
  have hK0_stab : ∀ g ∈ K0, ∀ x : α, x ∈ S ↔ g x ∈ S := fun g hg x ↦ by
    simp only [S, Finset.mem_compl, Finset.mem_singleton]
    exact ⟨fun hne h0 ↦ hne (g.injective (h0.trans (hK0_fix g hg).symm)),
           fun hne hx ↦ hne (hx ▸ hK0_fix g hg)⟩
  let φ := restrictStabHom S K0 hK0_stab
  have hφ_of : ∀ g : K0, Perm.ofSubtype (φ g) = g.1 := fun g ↦ by
    ext x
    by_cases hx : x ∈ S
    · rw [Perm.ofSubtype_apply_of_mem _ hx]; rfl
    · have hx0 : x = x₀ := by simpa [S] using hx
      subst hx0; rw [Perm.ofSubtype_apply_of_not_mem _ hx, hK0_fix g.1 g.2]
  have hφ_inj : Function.Injective φ := fun a b h ↦
    Subtype.ext (by rw [← hφ_of a, ← hφ_of b, h])
  have hφ_card : Nat.card φ.range = Nat.card K0 := by
    let eqv : K0 ≃ φ.range := Equiv.ofBijective (fun g ↦ ⟨φ g, ⟨g, rfl⟩⟩)
      ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h),
       fun ⟨_, g, hgy⟩ ↦ ⟨g, Subtype.ext hgy⟩⟩
    exact (Nat.card_congr eqv).symm
  have hno_three_K : ∀ σ ∈ K, σ.IsCycle → σ.support.card = 3 → False :=
    fun σ hσ hcyc h3 ↦ hnoK (TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hKprim
      Nat.prime_three (by rw [Nat.card_eq_fintype_card, hcard]; decide) hcyc h3 hσ)
  have hno_swap_K : ∀ σ ∈ K, σ.IsCycle → σ.support.card = 2 → False :=
    fun σ hσ hcyc h2 ↦ hnoK (TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hKprim
      Nat.prime_two (by rw [Nat.card_eq_fintype_card, hcard]; decide) hcyc h2 hσ)
  have hφ_noA8 : ¬ alternatingGroup S ≤ φ.range := by
    intro hle
    obtain ⟨σ, hσA, hσcyc, hσ3⟩ :=
      exists_three_cycle_mem_alternatingGroup (α := ↥S) (by rw [Fintype.card_coe, hS8]; decide)
    obtain ⟨g, hg⟩ := hle hσA
    have hg_eq : Perm.ofSubtype σ = g.1 := by rw [← hg, hφ_of g]
    obtain ⟨hcyc', hsupp'⟩ := isCycle_ofSubtype_and_card hσcyc hσ3
    exact hno_three_K g.1 (hK0_le_K g.2) (hg_eq ▸ hcyc') (hg_eq ▸ hsupp')
  have hK0_dvd168 : Nat.card K0 ∣ 168 := by
    by_cases hφtr : MulAction.IsPretransitive φ.range S
    · have h336_or : Nat.card K0 ∣ 336 ∨ Nat.card K0 = 1344 := by
        rcases card_dvd_336_or_eq_1344_of_transitive_eight (by rw [Fintype.card_coe, hS8])
            hφtr (hφ_card ▸ h7_K0) hφ_noA8 with ⟨h336, _⟩ | ⟨h1344, _⟩
        · exact Or.inl (hφ_card ▸ h336)
        · exact Or.inr (hφ_card ▸ h1344)
      have hnot16 : ¬ 16 ∣ Nat.card K0 :=
        not_sixteen_dvd_of_deg_nine_stabilizer_transitive hcard hKtr hno_three_K hno_swap_K
          x₀ K0 hK0_le_K hK0_fix hK0_eq h7_K0 hφtr h336_or
      rcases h336_or with h336 | h1344
      · obtain ⟨c, hc⟩ := h336
        have h2c : 2 ∣ c := by
          by_contra hodd
          have hcop : Nat.Coprime 16 c := by
            have h2nc : ¬ 2 ∣ c := hodd
            exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2nc |>.pow_left 4
          have h16_336 : 16 ∣ 336 := by decide
          rw [hc] at h16_336
          exact hnot16 (hcop.dvd_of_dvd_mul_right h16_336)
        obtain ⟨d, rfl⟩ := h2c
        exact ⟨d, by nlinarith⟩
      · exact absurd (by rw [h1344]; decide : 16 ∣ Nat.card K0) hnot16
    · obtain ⟨Δ, hΔstab, h7le, hΔprim, h7Δ⟩ :=
        exists_orbit_primitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7)
          (by rw [Fintype.card_coe (s := S), hS8]; decide) (hφ_card ▸ h7_K0)
      have hΔ_lt8 : Δ.card < 8 := by
        by_contra hge
        have h8 : Δ.card = 8 := by
          have := Finset.card_le_univ Δ; rw [Fintype.card_coe, hS8] at this; omega
        have huniv : Δ = Finset.univ :=
          Finset.eq_univ_of_card Δ (by rw [Fintype.card_coe, hS8]; exact h8)
        apply hφtr; constructor; intro x y
        have : MulAction.IsPretransitive (restrictStabHom Δ φ.range hΔstab).range Δ :=
          hΔprim.toIsPretransitive
        obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ :=
          MulAction.exists_smul_eq (restrictStabHom Δ φ.range hΔstab).range
            (⟨x, huniv ▸ Finset.mem_univ x⟩ : Δ)
            (⟨y, huniv ▸ Finset.mem_univ y⟩ : Δ)
        exact ⟨g, congrArg Subtype.val hg⟩
      have hΔ7 : Δ.card = 7 := by omega
      have hΔc1 : Δᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_coe, hS8, hΔ7]
      let ψ := restrictStabHom Δ φ.range hΔstab
      have hψ_card : Nat.card φ.range = Nat.card ψ.range := by
        have hd := card_dvd_card_restrict_mul_factorial_compl hΔstab
        rw [hΔc1] at hd
        have hle1 : Nat.card φ.range ≤ Nat.card ψ.range :=
          Nat.le_of_dvd Nat.card_pos (by simpa using hd)
        have hle2 : Nat.card ψ.range ≤ Nat.card φ.range := by
          have hmul := Subgroup.card_mul_index ψ.ker
          rw [Subgroup.index_eq_card,
            Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv] at hmul
          have hpos : 0 < Nat.card ψ.ker := Nat.card_pos
          nlinarith
        omega
      have hψ_noA7 : ¬ alternatingGroup Δ ≤ ψ.range := by
        intro hle
        obtain ⟨σ, hσA, hσcyc, hσ3⟩ :=
          exists_three_cycle_mem_alternatingGroup (α := ↥Δ)
            (by rw [Fintype.card_coe, hΔ7]; decide)
        obtain ⟨⟨g, ⟨k, rfl⟩⟩, hg⟩ := hle hσA
        have hfixC : ∀ x ∈ Δᶜ, φ k x = x := fun x hx ↦ by
          have hstabC : x ∈ Δᶜ ↔ φ k x ∈ Δᶜ := by simp [hΔstab (φ k) ⟨k, rfl⟩ x]
          have hmem : φ k x ∈ Δᶜ := hstabC.mp hx
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hΔc1
          have hx' : x = y := by simpa [hy] using hx
          have hgx' : φ k x = y := by simpa [hy] using hmem
          exact hgx'.trans hx'.symm
        have hof1 : Perm.ofSubtype σ = φ k := by
          ext x
          by_cases hx : x ∈ Δ
          · rw [Perm.ofSubtype_apply_of_mem _ hx, ← hg]; rfl
          · rw [Perm.ofSubtype_apply_of_not_mem _ hx, hfixC x (Finset.mem_compl.mpr hx)]
        obtain ⟨hcyc1, hsupp1⟩ := isCycle_ofSubtype_and_card hσcyc hσ3
        obtain ⟨hcyc2, hsupp2⟩ :=
          isCycle_ofSubtype_and_card (hof1 ▸ hcyc1) (hof1 ▸ hsupp1)
        exact hno_three_K k.1 (hK0_le_K k.2) (hφ_of k ▸ hcyc2) (hφ_of k ▸ hsupp2)
      have hψ_tr : MulAction.IsPretransitive ψ.range Δ := hΔprim.toIsPretransitive
      rcases card_dvd_42_or_eq_168_of_transitive_seven (by rw [Fintype.card_coe, hΔ7])
          hψ_tr hψ_noA7 with ⟨h42, _⟩ | ⟨h168, _⟩
      · rw [← hφ_card, hψ_card]; exact h42.trans (by decide)
      · rw [← hφ_card, hψ_card, h168]
  rw [hK_eq9]
  exact Nat.mul_dvd_mul_left 9 hK0_dvd168

/-- `alternatingGroup (Fin 4)` has no subgroup of cardinality `6`. -/
private lemma no_subgroup_card_six_alt_four {N : Subgroup (alternatingGroup (Fin 4))} :
    Nat.card N ≠ 6 := by
  intro h6
  have hA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [card_alternatingGroup_fin (by decide)]; decide
  have hidx2 : N.index = 2 := by
    have hmul := Subgroup.card_mul_index N
    rw [h6, hA4] at hmul; omega
  have hnorm : N.Normal := Subgroup.normal_of_index_eq_two hidx2
  have hsq_mem : ∀ g : alternatingGroup (Fin 4), g ^ 2 ∈ N := fun g ↦ by
    have : Fintype (alternatingGroup (Fin 4) ⧸ N) := Fintype.ofFinite _
    have hq_card : Fintype.card (alternatingGroup (Fin 4) ⧸ N) = 2 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx2]
    have hpow : (QuotientGroup.mk g : alternatingGroup (Fin 4) ⧸ N) ^ 2 = 1 := by
      rw [← hq_card, pow_card_eq_one]
    rw [← QuotientGroup.mk_pow] at hpow
    exact (QuotientGroup.eq_one_iff _).mp hpow
  let sqSet : Finset (alternatingGroup (Fin 4)) := Finset.univ.image (fun g ↦ g ^ 2)
  have h9 : 9 ≤ sqSet.card := by decide
  have hle6 : sqSet.card ≤ 6 := by
    classical
    have hsub : sqSet ⊆ N.carrier.toFinset := by
      intro x hx
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
      exact Set.mem_toFinset.mpr (hsq_mem g)
    calc sqSet.card ≤ N.carrier.toFinset.card := Finset.card_le_card hsub
      _ = Nat.card N := by
        rw [Set.toFinset_card, Nat.card_eq_fintype_card]; rfl
      _ = 6 := h6
  omega

/-- Degree-9 case of the Liebeck–Praeger–Saxl alternating factorization theorem. -/
theorem lps_alternating_deg_nine
    {G H K : Subgroup (Perm (Fin 9))} (hAG : alternatingGroup (Fin 9) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoH : ¬ alternatingGroup (Fin 9) ≤ H)
    (hnoK : ¬ alternatingGroup (Fin 9) ≤ K)
    (hSolv : Group.IsSolvable H) :
    HasHomogeneousSubfactorPair 9 H K := by
  classical
  have h181440 : 181440 ∣ Nat.card H * Nat.card K := by
    have h := half_factorial_dvd_mul_card_of_factorization (by decide) hAG hHG hKG hFact
    simpa [Nat.factorial] using h
  have h7_or : 7 ∣ Nat.card H ∨ 7 ∣ Nat.card K :=
    prime_dvd_card_or_of_factorization (by decide) hAG hHG hKG hFact (by decide) (by decide)
  rcases h7_or with h7H | h7K
  · -- Case 1: `7 ∣ |H|` → `H` intransitive and `5 ∤ |H|`, contradicting transitive `K`
    exfalso
    obtain ⟨Δ, hΔstab, hΔprim, h7Δ, hcases⟩ :=
      solvable_orbit_of_prime_gt_half hSolv (by decide : Nat.Prime 7) (by decide) (by decide) h7H
    have hΔ_lt9 : Δ.card < 9 := by
      rcases hcases with ⟨h7, _⟩ | ⟨m, _, hm, h2m, _⟩ <;> omega
    have hΔ_pos : 0 < Δ.card := by
      rcases hcases with ⟨h7, _⟩ | ⟨m, _, hm, h2m, _⟩ <;> omega
    have hH_ntr : ¬ MulAction.IsPretransitive H (Fin 9) := by
      intro htr
      have : MulAction.IsPretransitive H (Fin 9) := htr
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hΔ_pos
      have hΔc_pos : 0 < Δᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hΔc_pos
      obtain ⟨⟨g, hg⟩, hgx⟩ := MulAction.exists_smul_eq H x y
      exact (Finset.mem_compl.mp hy)
        ((hΔstab g hg x).mp hx |> fun h ↦ by rwa [show g x = y from hgx] at h)
    have hKtr : MulAction.IsPretransitive K (Fin 9) :=
      isPretransitive_of_not_isPretransitive_of_factorization (by decide) hAG
        (Subgroup.isFactorization_comm.mp hFact) hH_ntr
    have h5nH : ¬ 5 ∣ Nat.card H := by
      rcases hcases with ⟨hΔ7, hran42⟩ | ⟨m, _, hΔ2m, h2m8, _⟩
      · have hSc2 : Δᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hΔ7]
        have hH84 : Nat.card H ∣ 84 := by
          have hd := card_dvd_card_restrict_mul_factorial_compl hΔstab
          rw [hSc2] at hd
          exact hd.trans (Nat.mul_dvd_mul_right hran42 2)
        exact fun h5 ↦ absurd (h5.trans hH84) (by decide)
      · have hΔ8 : Δ.card = 8 := hΔ2m.trans h2m8
        have hSc1 : Δᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hΔ8]
        have hran_solv : Group.IsSolvable (restrictStabHom Δ H hΔstab).range :=
          Group.isSolvable_of_surjective (restrictStabHom Δ H hΔstab).rangeRestrict_surjective
        have hran168 := (card_dvd_168_and_le_alt_of_primitive_solvable_eight_seven
          (by rw [Fintype.card_coe, hΔ8]) hΔprim hran_solv h7Δ).1
        have hH168 : Nat.card H ∣ 168 := by
          have hd := card_dvd_card_restrict_mul_factorial_compl hΔstab
          rw [hSc1] at hd
          simpa using hd.trans (Nat.mul_dvd_mul_right hran168 1)
        exact fun h5 ↦ absurd (h5.trans hH168) (by decide)
    have h5K : 5 ∣ Nat.card K :=
      (Nat.Prime.dvd_mul Nat.prime_five).mp (dvd_trans (by decide : 5 ∣ 181440) h181440)
        |>.resolve_left h5nH
    exact not_five_dvd_of_isPretransitive_nine (by simp) hKtr hnoK h5K
  · -- Case 2: `7 ∣ |K|`
    by_cases hKtr : MulAction.IsPretransitive K (Fin 9)
    · -- `K` transitive → `|K| ∣ 1512`, `120 ∣ |H|`, `H` has 5-orbit `Δ`
      have hK1512 : Nat.card K ∣ 1512 :=
        card_dvd_1512_of_transitive_nine_seven (by simp) hKtr h7K hnoK
      have h120H : 120 ∣ Nat.card H := by
        obtain ⟨a, ha⟩ := h181440
        obtain ⟨b, hb⟩ := hK1512
        have h1 : 181440 * a * b = Nat.card H * 1512 := by
          calc 181440 * a * b = Nat.card H * Nat.card K * b := by rw [← ha]
            _ = Nat.card H * (Nat.card K * b) := by ring
            _ = Nat.card H * 1512 := by rw [← hb]
        exact ⟨a * b, by nlinarith⟩
      have h5H : 5 ∣ Nat.card H := dvd_trans (by decide : 5 ∣ 120) h120H
      obtain ⟨Δ, hΔstab, _, _, hcases⟩ :=
        solvable_orbit_of_prime_gt_half hSolv Nat.prime_five (by decide) (by decide) h5H
      have hΔ5_hran20 : Δ.card = 5 ∧ Nat.card (restrictStabHom Δ H hΔstab).range ∣ 20 := by
        rcases hcases with ⟨h5, h20⟩ | ⟨m, hm2, _, h2m6, _⟩
        · exact ⟨h5, h20⟩
        · exfalso
          by_cases h3 : 3 ≤ m
          · have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h3; omega
          · have : m = 2 := by omega
            subst this; omega
      obtain ⟨hΔ5, hran20⟩ := hΔ5_hran20
      have hΔc4 : Δᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hΔ5]
      have hΔcstab : ∀ g ∈ H, ∀ x : Fin 9, x ∈ Δᶜ ↔ g x ∈ Δᶜ := fun g hg x ↦ by
        simp only [Finset.mem_compl]; exact not_congr (hΔstab g hg x)
      let φΔ := restrictStabHom Δ H hΔstab
      let φC := restrictStabHom Δᶜ H hΔcstab
      let N := φΔ.ker
      have hH_mul : Nat.card H = Nat.card N * Nat.card φΔ.range := by
        have hmul := Subgroup.card_mul_index N
        rw [Subgroup.index_eq_card,
          Nat.card_congr (QuotientGroup.quotientKerEquivRange φΔ).toEquiv] at hmul
        exact hmul.symm
      have h6N : 6 ∣ Nat.card N := by
        obtain ⟨a, ha⟩ := h120H
        obtain ⟨b, hb⟩ := hran20
        have h1 : 120 * a * b = Nat.card N * 20 := by
          calc 120 * a * b = Nat.card H * b := by rw [← ha]
            _ = Nat.card N * Nat.card φΔ.range * b := by rw [hH_mul]
            _ = Nat.card N * (Nat.card φΔ.range * b) := by ring
            _ = Nat.card N * 20 := by rw [← hb]
        exact ⟨a * b, by nlinarith⟩
      let ψC : N →* Perm ↥(Δᶜ) := φC.comp N.subtype
      have hψC_of : ∀ g : N, Perm.ofSubtype (ψC g) = g.1.1 := fun g ↦ by
        apply Equiv.ext; intro x
        by_cases hx : x ∈ Δᶜ
        · rw [Perm.ofSubtype_apply_of_mem _ hx]; rfl
        · have hxΔ : x ∈ Δ := by simpa using hx
          rw [Perm.ofSubtype_apply_of_not_mem _ hx]
          have hker : g.1.1 x = x :=
            congrArg Subtype.val (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp g.2) ⟨x, hxΔ⟩)
          exact hker.symm
      have hψC_inj : Function.Injective ψC := fun a b h ↦
        Subtype.ext (Subtype.ext (by rw [← hψC_of a, ← hψC_of b, h]))
      have hψC_card : Nat.card ψC.range = Nat.card N := by
        let eqv : N ≃ ψC.range := Equiv.ofBijective (fun g ↦ ⟨ψC g, ⟨g, rfl⟩⟩)
          ⟨fun a b h ↦ hψC_inj (congrArg Subtype.val h),
           fun ⟨_, g, hgy⟩ ↦ ⟨g, Subtype.ext hgy⟩⟩
        exact (Nat.card_congr eqv).symm
      by_cases hA4 : alternatingGroup ↥(Δᶜ) ≤ ψC.range
      · -- `A_{Δᶜ} ≤ H` fixing `Δ` (`|Δ| = 5`), yielding `HasHomogeneousSubfactorPair 9 H K`
        refine hasHomogeneousSubfactorPair_of_fixer_left (by decide) hAG hFact
          (S := Δ) (by omega) (by omega) hΔstab fun σ hσA hσfix ↦ ?_
        have hσstab : ∀ x : Fin 9, x ∈ Δᶜ ↔ σ x ∈ Δᶜ := fun x ↦ by
          simp only [Finset.mem_compl]
          exact ⟨fun hne hΔ ↦ hne (by
                   have h1 : σ (σ x) = σ x := hσfix (σ x) hΔ
                   have h2 : σ x = x := σ.injective h1
                   exact h2 ▸ hΔ),
                 fun hne hx ↦ hne (by rwa [hσfix x hx])⟩
        let σC : Perm ↥(Δᶜ) :=
          { toFun := fun x ↦ ⟨σ x.1, (hσstab x.1).mp x.2⟩
            invFun := fun x ↦ ⟨σ⁻¹ x.1, (hσstab (σ⁻¹ x.1)).mpr (by simp [x.2])⟩
            left_inv := fun x ↦ Subtype.ext (σ.left_inv x.1)
            right_inv := fun x ↦ Subtype.ext (σ.right_inv x.1) }
        have hofσ : Perm.ofSubtype σC = σ := by
          ext x
          by_cases hx : x ∈ Δᶜ
          · rw [Perm.ofSubtype_apply_of_mem _ hx]; rfl
          · have hxΔ : x ∈ Δ := by simpa using hx
            rw [Perm.ofSubtype_apply_of_not_mem _ hx, hσfix x hxΔ]
        have hσCA : σC ∈ alternatingGroup ↥(Δᶜ) := by
          rw [mem_alternatingGroup, ← Perm.sign_ofSubtype, hofσ]
          exact mem_alternatingGroup.mp hσA
        obtain ⟨g, hg⟩ := hA4 hσCA
        have hEq : g.1.1 = σ := by rw [← hψC_of g, hg, hofσ]
        exact hEq ▸ g.1.2
      · -- `¬ A_4 ≤ ψC.range` → `|N| = 6`, `|H| ≤ 120`, contradiction for `A_9` and `S_9`
        exfalso
        let NA := ψC.range ⊓ alternatingGroup ↥(Δᶜ)
        have hA4_card : Nat.card (alternatingGroup ↥(Δᶜ)) = 12 := by
          have : Nontrivial ↥(Δᶜ) :=
            Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe, hΔc4]; decide)
          have hmul := Subgroup.card_mul_index (alternatingGroup ↥(Δᶜ))
          rw [alternatingGroup.index_eq_two, Nat.card_perm,
            Nat.card_eq_fintype_card (α := ↥(Δᶜ)), Fintype.card_coe, hΔc4] at hmul
          have h4f : (4 : ℕ).factorial = 24 := by decide
          rw [h4f] at hmul; omega
        have hNA_dvd12 : Nat.card NA ∣ 12 := by
          rw [← hA4_card]; exact Subgroup.card_dvd_of_le inf_le_right
        have hNA_ne12 : Nat.card NA ≠ 12 := by
          intro h12
          have hEq : NA = alternatingGroup ↥(Δᶜ) :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h12, hA4_card])
          exact hA4 (hEq ▸ inf_le_left)
        have hNA_ne6 : Nat.card NA ≠ 6 := by
          intro h6
          let e4 : ↥(Δᶜ) ≃ Fin 4 :=
            Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hΔc4])
          let φ4 := permCongrMulEquiv9 e4
          let NA4 : Subgroup (alternatingGroup (Fin 4)) :=
            (NA.map φ4.toMonoidHom).subgroupOf (alternatingGroup (Fin 4))
          have hleA4 : NA.map φ4.toMonoidHom ≤ alternatingGroup (Fin 4) := by
            rintro _ ⟨x, hx, rfl⟩
            change φ4 x ∈ alternatingGroup (Fin 4)
            rw [mem_alternatingGroup]
            change Perm.sign (Equiv.permCongr e4 x) = 1
            rw [Perm.sign_permCongr]
            exact mem_alternatingGroup.mp hx.2
          have hNA4_card : Nat.card NA4 = 6 := by
            have h1 : Nat.card NA4 = Nat.card (NA.map φ4.toMonoidHom) :=
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe hleA4).toEquiv
            have h2 : Nat.card (NA.map φ4.toMonoidHom) = Nat.card NA := by
              let eqv : NA ≃ NA.map φ4.toMonoidHom := Equiv.ofBijective
                (fun g ↦ ⟨φ4 g.1, ⟨g.1, g.2, rfl⟩⟩)
                ⟨fun a b h ↦ Subtype.ext (φ4.injective (congrArg Subtype.val h)),
                 fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
              exact (Nat.card_congr eqv).symm
            rw [h1, h2, h6]
          exact no_subgroup_card_six_alt_four hNA4_card
        have h3_NA : 3 ∣ Nat.card NA := by
          have h3_ψC : 3 ∣ Nat.card ψC.range :=
            dvd_trans (by decide : 3 ∣ 6) (hψC_card ▸ h6N)
          rcases card_inf_alternating_eq_or_two_mul ψC.range with ⟨_, h⟩ | ⟨_, h⟩
          · exact h ▸ h3_ψC
          · exact (show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left (h ▸ h3_ψC)
        have hNA_eq3 : Nat.card NA = 3 := by
          have hle12 : Nat.card NA ≤ 12 := Nat.le_of_dvd (by decide) hNA_dvd12
          obtain ⟨a, ha⟩ := h3_NA
          have hpos : 0 < a := by have : 0 < Nat.card NA := Nat.card_pos; omega
          rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 by omega) with rfl | rfl | rfl | rfl
          · omega
          · omega
          · rw [ha] at hNA_dvd12; exact absurd hNA_dvd12 (by decide)
          · omega
        have hN_eq6 : Nat.card N = 6 := by
          have hψ_le6 : Nat.card ψC.range ≤ 6 := by
            rcases card_inf_alternating_eq_or_two_mul ψC.range with ⟨_, h⟩ | ⟨_, h⟩
            · have h' : Nat.card NA = Nat.card ψC.range := h
              omega
            · have h' : 2 * Nat.card NA = Nat.card ψC.range := h
              omega
          have h6le : 6 ≤ Nat.card N := Nat.le_of_dvd Nat.card_pos h6N
          omega
        by_cases hGA : G = alternatingGroup (Fin 9)
        · have hψC_leA : ψC.range ≤ alternatingGroup ↥(Δᶜ) := by
            rintro _ ⟨g, rfl⟩
            rw [mem_alternatingGroup, ← Perm.sign_ofSubtype, hψC_of g]
            exact mem_alternatingGroup.mp (hGA ▸ hHG g.1.2)
          have hEq : NA = ψC.range := inf_eq_left.mpr hψC_leA
          have : Nat.card NA = 6 := by rw [hEq, hψC_card, hN_eq6]
          omega
        · have hG_card : Nat.card G = 362880 := by
            have hA9_card : Nat.card (alternatingGroup (Fin 9)) = 181440 := by
              rw [card_alternatingGroup_fin (by decide)]; decide
            have hS9_card : Nat.card (Perm (Fin 9)) = 362880 := by
              rw [Nat.card_perm, Nat.card_fin]; decide
            have hd1 : 181440 ∣ Nat.card G := hA9_card ▸ Subgroup.card_dvd_of_le hAG
            have hd2 : Nat.card G ∣ 362880 := hS9_card ▸ Subgroup.card_subgroup_dvd_card G
            have hne : Nat.card G ≠ 181440 := fun h ↦
              hGA (Subgroup.eq_of_le_of_card_ge hAG (by rw [h, hA9_card])).symm
            obtain ⟨c, hc⟩ := hd1
            have hc_dvd2 : c ∣ 2 := by
              obtain ⟨d, hd⟩ := hd2; exact ⟨d, by nlinarith⟩
            have hpos : 0 < c := by have : 0 < Nat.card G := Nat.card_pos; omega
            have hle2 : c ≤ 2 := Nat.le_of_dvd (by decide) hc_dvd2
            omega
          have hG_dvd := card_dvd_mul_card_of_factorization hHG hKG hFact
          rw [hG_card] at hG_dvd
          have hH_le120 : Nat.card H ≤ 120 := by
            have h20 : Nat.card φΔ.range ≤ 20 := Nat.le_of_dvd (by decide) hran20
            rw [hH_mul, hN_eq6]; omega
          have hK_le1512 : Nat.card K ≤ 1512 := Nat.le_of_dvd (by decide) hK1512
          have hle_prod : 362880 ≤ Nat.card H * Nat.card K :=
            Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos) hG_dvd
          nlinarith
    · -- `K` intransitive → `H` transitive (`5 ∤ |H|`, `5 ∣ |K|`), `Δ` of size `7` or `8`
      have hHtr : MulAction.IsPretransitive H (Fin 9) :=
        isPretransitive_of_not_isPretransitive_of_factorization (by decide) hAG hFact hKtr
      have h5nH : ¬ 5 ∣ Nat.card H := not_five_dvd_of_isPretransitive_nine (by simp) hHtr hnoH
      have h5K : 5 ∣ Nat.card K :=
        (Nat.Prime.dvd_mul Nat.prime_five).mp (dvd_trans (by decide : 5 ∣ 181440) h181440)
          |>.resolve_left h5nH
      obtain ⟨Δ, hΔstab, h7le, hΔprim, _⟩ :=
        exists_orbit_primitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7K
      have hΔ_lt9 : Δ.card < 9 := by
        by_contra hge
        have h9 : Δ.card = 9 := by
          have := Finset.card_le_univ Δ; rw [Fintype.card_fin] at this; omega
        have huniv : Δ = Finset.univ := Finset.eq_univ_of_card Δ (by simpa using h9)
        apply hKtr; constructor; intro x y
        have : MulAction.IsPretransitive (restrictStabHom Δ K hΔstab).range Δ :=
          hΔprim.toIsPretransitive
        obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ :=
          MulAction.exists_smul_eq (restrictStabHom Δ K hΔstab).range
            (⟨x, huniv ▸ Finset.mem_univ x⟩ : Δ)
            (⟨y, huniv ▸ Finset.mem_univ y⟩ : Δ)
        exact ⟨g, congrArg Subtype.val hg⟩
      have h5_ran : 5 ∣ Nat.card (restrictStabHom Δ K hΔstab).range := by
        have hd := card_dvd_card_restrict_mul_factorial_compl hΔstab
        have h5prod := h5K.trans hd
        have hcop : Nat.Coprime 5 Δᶜ.card.factorial := by
          have hc : Δᶜ.card ≤ 2 := by rw [Finset.card_compl, Fintype.card_fin]; omega
          rcases (show Δᶜ.card = 0 ∨ Δᶜ.card = 1 ∨ Δᶜ.card = 2 by omega) with h | h | h
          · rw [h]; decide
          · rw [h]; decide
          · rw [h]; decide
        exact hcop.dvd_of_dvd_mul_right h5prod
      have hAΔ : alternatingGroup Δ ≤ (restrictStabHom Δ K hΔstab).range := by
        have hΔ_cases : Δ.card = 7 ∨ Δ.card = 8 := by omega
        rcases hΔ_cases with h7 | h8
        · by_contra hnoA
          rcases card_dvd_42_or_eq_168_of_transitive_seven (by rw [Fintype.card_coe, h7])
              hΔprim.toIsPretransitive hnoA with ⟨h42, _⟩ | ⟨h168, _⟩
          · exact absurd (h5_ran.trans h42) (by decide)
          · rw [h168] at h5_ran; exact absurd h5_ran (by decide)
        · by_contra hnoA
          exact not_five_dvd_of_isPretransitive_eight (by rw [Fintype.card_coe, h8])
            hΔprim.toIsPretransitive hnoA h5_ran
      exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact hΔstab
        (by rw [Finset.card_compl, Fintype.card_fin]; omega)
        (by rw [Finset.card_compl, Fintype.card_fin]; omega)
        (by omega)
        (by rw [Finset.card_compl, Fintype.card_fin]; omega) hAΔ

/-- Degree-10 case of the Liebeck–Praeger–Saxl alternating factorization theorem. -/
theorem lps_alternating_deg_ten
    {G H K : Subgroup (Perm (Fin 10))} (hAG : alternatingGroup (Fin 10) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoK : ¬ alternatingGroup (Fin 10) ≤ K)
    (hSolv : Group.IsSolvable H) :
    HasHomogeneousSubfactorPair 10 H K := by
  classical
  have h1814400 : 1814400 ∣ Nat.card H * Nat.card K := by
    have h := half_factorial_dvd_mul_card_of_factorization (by decide) hAG hHG hKG hFact
    simpa [Nat.factorial] using h
  have h7_or : 7 ∣ Nat.card H ∨ 7 ∣ Nat.card K :=
    prime_dvd_card_or_of_factorization (by decide) hAG hHG hKG hFact (by decide) (by decide)
  rcases h7_or with h7H | h7K
  · -- Case 1: `7 ∣ |H|` → `H` stabilizes a `2`- or `3`-set and `5 ∤ |H|`, so `K` primitive
    exfalso
    obtain ⟨Δ, hΔstab, hΔprim, h7Δ, hcases⟩ :=
      solvable_orbit_of_prime_gt_half hSolv (by decide : Nat.Prime 7) (by decide) (by decide) h7H
    have hΔ_or :
        (Δ.card = 7 ∧ ¬ 5 ∣ Nat.card H) ∨ (Δ.card = 8 ∧ ¬ 5 ∣ Nat.card H) := by
      rcases hcases with ⟨h7, hran42⟩ | ⟨m, _, hm, h2m8, _⟩
      · left; refine ⟨h7, fun h5 ↦ ?_⟩
        have hSc3 : Δᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, h7]
        have hd := card_dvd_card_restrict_mul_factorial_compl hΔstab
        rw [hSc3] at hd
        exact absurd (h5.trans (hd.trans (Nat.mul_dvd_mul_right hran42 6))) (by decide)
      · right
        have h8 : Δ.card = 8 := hm.trans h2m8
        refine ⟨h8, fun h5 ↦ ?_⟩
        have hSc2 : Δᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, h8]
        have hran_solv : Group.IsSolvable (restrictStabHom Δ H hΔstab).range :=
          Group.isSolvable_of_surjective (restrictStabHom Δ H hΔstab).rangeRestrict_surjective
        have hran168 := (card_dvd_168_and_le_alt_of_primitive_solvable_eight_seven
          (by rw [Fintype.card_coe, h8]) hΔprim hran_solv h7Δ).1
        have hd := card_dvd_card_restrict_mul_factorial_compl hΔstab
        rw [hSc2] at hd
        exact absurd (h5.trans (hd.trans (Nat.mul_dvd_mul_right hran168 2))) (by decide)
    have hΔc_bounds : (2 ≤ Δᶜ.card ∧ Δᶜ.card ≤ 3) ∧ ¬ 5 ∣ Nat.card H := by
      rcases hΔ_or with ⟨h7, h5⟩ | ⟨h8, h5⟩
      · exact ⟨by rw [Finset.card_compl, Fintype.card_fin, h7]; omega, h5⟩
      · exact ⟨by rw [Finset.card_compl, Fintype.card_fin, h8]; omega, h5⟩
    have hH_img : ∀ σ ∈ H, Δᶜ.image σ = Δᶜ := fun σ hσ ↦
      image_eq_self_of_mem_finsetStab ((mem_finsetStab_iff Δᶜ σ).mpr fun x ↦ by
        simp only [Finset.mem_compl]; exact not_congr (hΔstab σ hσ x))
    have hKhom := isKHomogeneous_of_stabilizes_of_factorization (by decide) hAG
      (Subgroup.isFactorization_comm.mp hFact) rfl hH_img
    have hK2hom := isKHomogeneous_of_le hΔc_bounds.1.1
      (by rw [Fintype.card_fin]; omega) hKhom
    have hKprim : MulAction.IsPreprimitive K (Fin 10) :=
      isPreprimitive_of_isTwoHomogeneous (by decide) hK2hom
    have h25K : 5 * 5 ∣ Nat.card K := by
      have h25 : 25 ∣ Nat.card H * Nat.card K := dvd_trans (by decide : 25 ∣ 1814400) h1814400
      have hcop : Nat.Coprime 25 (Nat.card H) :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hΔc_bounds.2).pow_left 2
      exact hcop.dvd_of_dvd_mul_left h25
    exact hnoK (alternatingGroup_le_of_isPreprimitive_of_sq_prime_le_sub_three hKprim
      Nat.prime_five (by decide) (by decide) (by decide) h25K)
  · -- Case 2: `7 ∣ |K|`
    by_cases hKtr : MulAction.IsPretransitive K (Fin 10)
    · exfalso
      have : MulAction.IsPretransitive K (Fin 10) := hKtr
      have hKprim : MulAction.IsPreprimitive K (Fin 10) :=
        isPreprimitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7K
      exact hnoK (alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hKprim
        (by decide : Nat.Prime 7) (by decide) (by decide) h7K)
    · have hHtr : MulAction.IsPretransitive H (Fin 10) :=
        isPretransitive_of_not_isPretransitive_of_factorization (by decide) hAG hFact hKtr
      obtain ⟨Δ, hΔstab, h7le, hΔprim, h7Δ⟩ :=
        exists_orbit_primitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7K
      have hΔ_lt10 : Δ.card < 10 := by
        by_contra hge
        have h10 : Δ.card = 10 := by
          have := Finset.card_le_univ Δ; rw [Fintype.card_fin] at this; omega
        have huniv : Δ = Finset.univ := Finset.eq_univ_of_card Δ (by simpa using h10)
        apply hKtr; constructor; intro x y
        have : MulAction.IsPretransitive (restrictStabHom Δ K hΔstab).range Δ :=
          hΔprim.toIsPretransitive
        obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ :=
          MulAction.exists_smul_eq (restrictStabHom Δ K hΔstab).range
            (⟨x, huniv ▸ Finset.mem_univ x⟩ : Δ)
            (⟨y, huniv ▸ Finset.mem_univ y⟩ : Δ)
        exact ⟨g, congrArg Subtype.val hg⟩
      have hK_img : ∀ σ ∈ K, Δᶜ.image σ = Δᶜ := fun σ hσ ↦
        image_eq_self_of_mem_finsetStab ((mem_finsetStab_iff Δᶜ σ).mpr fun x ↦ by
          simp only [Finset.mem_compl]; exact not_congr (hΔstab σ hσ x))
      have hHhom := isKHomogeneous_of_stabilizes_of_factorization (by decide) hAG hFact rfl hK_img
      have hΔc_le3 : 2 * Δᶜ.card ≤ Fintype.card (Fin 10) := by
        rw [Finset.card_compl, Fintype.card_fin]; omega
      have hHhom_res := k_le_of_isSolvable_isKHomogeneous hSolv hΔc_le3 hHhom
      have hΔc1 : Δᶜ.card = 1 := by
        by_contra hne
        have hge2 : 2 ≤ Δᶜ.card := by
          rw [Finset.card_compl, Fintype.card_fin] at hne ⊢; omega
        obtain ⟨q, m, hq, hm1, h10qm⟩ := hHhom_res.2.1 hge2
        rw [Fintype.card_fin] at h10qm
        have h2dvd : 2 ∣ q ^ m := h10qm ▸ (by decide : 2 ∣ 10)
        have hq2 : q = 2 :=
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
            (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)).symm
        subst hq2
        have h5dvd : 5 ∣ 2 ^ m := h10qm ▸ (by decide : 5 ∣ 10)
        have h52 : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5dvd
        exact absurd h52 (by decide)
      have hΔ9 : Δ.card = 9 := by rw [Finset.card_compl, Fintype.card_fin] at hΔc1; omega
      have h3nH : ¬ 3 ∣ Nat.card H := by
        rcases card_dvd_of_isPretransitive_solvable_two_mul_prime Nat.prime_five (by decide)
            (by decide) hHtr hSolv with h640 | h800
        · exact fun h3 ↦ absurd (h3.trans h640) (by decide)
        · exact fun h3 ↦ absurd (h3.trans h800) (by decide)
      have h81K : 81 ∣ Nat.card K := by
        have h81 : 81 ∣ Nat.card H * Nat.card K := dvd_trans (by decide : 81 ∣ 1814400) h1814400
        have hcop : Nat.Coprime 81 (Nat.card H) :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3nH).pow_left 4
        exact hcop.dvd_of_dvd_mul_left h81
      have h81_ran : 81 ∣ Nat.card (restrictStabHom Δ K hΔstab).range := by
        have hd := card_dvd_card_restrict_mul_factorial_compl hΔstab
        rw [hΔc1] at hd
        simpa using h81K.trans hd
      have hAΔ : alternatingGroup Δ ≤ (restrictStabHom Δ K hΔstab).range := by
        by_contra hnoA
        have h1512 := card_dvd_1512_of_transitive_nine_seven (by rw [Fintype.card_coe, hΔ9])
          hΔprim.toIsPretransitive h7Δ hnoA
        exact absurd (h81_ran.trans h1512) (by decide)
      exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact hΔstab
        (by omega) (by omega) (by omega) (by omega) hAΔ

end DegreeNineTen

end Equiv.Perm
