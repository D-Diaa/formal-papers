/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.CoreFree
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import PaperLib.GroupTheory.FiniteSimpleGroup.DoublyTransitive
import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.MinimalIndexBounds
import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Projective
import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.SymplecticTwo
import PaperLib.GroupTheory.FiniteSimpleGroup.OutAutBounds.MinimalIndexTools
import PaperLib.Meta.Megatheorem

/-!
# Exclusion of Index-$28$ Subgroups and Degree-$28$ Actions for $D_4(3)$

This module rules out faithful $2$-pretransitive permutation actions of degree $28$ and maximal
subgroups of index $28$ for any finite nonabelian simple group of order
$|D_4(3)| = 4{,}952{,}179{,}814{,}400$, and deduces that the finite simple group $D_4(3)$ has no
subgroup of index $28$ and satisfies $m(D_4(3)) \ne 28$.

While the alternating-group order exclusion, stabilizer-orbit $3$-adic valuation splitting, and the
maximality deduction from Legendre's bound proceed under standard Lean axioms, the four public
theorems carry `@[megatheorem_corollary]` via the Cameron–Praeger $2$-transitive classification,
the Burness–Guralnick odd-prime fixed-point-ratio bound, and the CFSG order and simplicity
identifications for $D_4(3)$.

## Main results

- `PaperLib.GroupTheory.FiniteSimpleGroup.not_isMultiplyPretransitive_two_of_natCard_eq_D4_3`:
  a finite nonabelian simple group of order $4{,}952{,}179{,}814{,}400$ cannot act faithfully and
  $2$-pretransitively on a finite set of cardinality $28$.
- `PaperLib.GroupTheory.FiniteSimpleGroup.index_ne_28_of_isCoatom_of_natCard_eq_D4_3`:
  no maximal subgroup of a finite nonabelian simple group of order $4{,}952{,}179{,}814{,}400$ has
  index $28$.
- `PaperLib.GroupTheory.FiniteSimpleGroup.index_ne_28_D4_3`:
  every subgroup of $D_4(3)$ has index different from $28$.
- `PaperLib.GroupTheory.FiniteSimpleGroup.minimalProperIndex_D4_3_ne_28`:
  $D_4(3)$ satisfies `Group.minimalProperIndex D_4(3) ≠ 28`.

## References

- T. C. Burness and R. M. Guralnick, *Fixed point ratios for finite primitive groups and
  applications*, Adv. Math. **411** (2022), 108778, `doi:10.1016/j.aim.2022.108778`.
- P. J. Cameron, *Finite permutation groups and finite simple groups*, Bull. London Math. Soc.
  **13** (1981), 1–22, `doi:10.1112/blms/13.1.1`.

## Tags

finite simple groups, D4(3), minimal proper index, fixed point ratio, doubly transitive groups
-/

public section

namespace PaperLib.GroupTheory.FiniteSimpleGroup

section D43Index28Exclusion

/-- A finite nonabelian simple group of order $|D_4(3)| = 4{,}952{,}179{,}814{,}400$ cannot act
faithfully and $2$-pretransitively on a finite set of cardinality $28$. -/
@[megatheorem_corollary]
theorem not_isMultiplyPretransitive_two_of_natCard_eq_D4_3
    {S Ω : Type*} [Group S] [Finite S] [MulAction S Ω] [FaithfulSMul S Ω] [Finite Ω]
    [Group.IsNonabelianSimple S] (hcardS : Nat.card S = 4952179814400)
    (hcardΩ : Nat.card Ω = 28) :
    ¬ MulAction.IsMultiplyPretransitive S Ω 2 := by
  intro h2tr
  have hsocS : Nat.card (Subgroup.socle S) = 4952179814400 := by
    have htop : Subgroup.socle S = ⊤ :=
      (Subgroup.isAlmostSimpleSocle_top_of_isNonabelianSimple S).socle_eq
    rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hcardS]
  rcases MulAction.cameronPraeger_doublyTransitiveAction (by omega : 2 ≤ Nat.card Ω) h2tr with
    hAff | hAS
  · obtain ⟨p, d, _, hp, _, hpow, _⟩ := hAff
    rw [hcardΩ] at hpow
    have h2dvd : 2 ∣ p ^ d := ⟨14, by omega⟩
    have h2p : p = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)).symm
    subst h2p
    have h7 : 7 ∣ 2 ^ d := ⟨4, by omega⟩
    exact absurd ((Nat.prime_dvd_prime_iff_eq (by decide) Nat.prime_two).mp
      (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 7) h7)) (by decide)
  · rw [MulAction.isAlmostSimpleTwoTransitiveAction_iff] at hAS
    obtain ⟨_, _, _, _, hfam⟩ := hAS
    rcases hfam with ⟨_, halt⟩ | ⟨h15, _⟩ | ⟨d, q, hd2, _, K, hPSL, hIso⟩ | ⟨h11, _⟩ |
      ⟨_, ⟨e8⟩, _⟩ | ⟨m, ε, _, hIso⟩ | ⟨q, hq3, hΩq, ⟨eU⟩⟩ | ⟨m, _, hΩm, _⟩ |
      ⟨m, _, hΩm, _⟩ | ⟨s, hs, _⟩
    · have : Fintype Ω := Fintype.ofFinite Ω
      classical
      have hle : Nat.card (alternatingGroup Ω) ≤ Nat.card S := by
        have h1 : Nat.card (alternatingGroup Ω) ≤ Nat.card (MulAction.toPermHom S Ω).range :=
          Subgroup.card_le_of_le halt
        have h2 : Nat.card (MulAction.toPermHom S Ω).range = Nat.card S := by
          have hinj : Function.Injective (MulAction.toPermHom S Ω) :=
            fun _ _ h ↦ MulAction.toPerm_injective h
          exact (Nat.card_congr (MulEquiv.ofBijective (MulAction.toPermHom S Ω).rangeRestrict
            ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
              (MulAction.toPermHom S Ω).rangeRestrict_surjective⟩).toEquiv).symm
        omega
      have : Nontrivial Ω := (Finite.one_lt_card_iff_nontrivial (α := Ω)).mp (by omega)
      rw [nat_card_alternatingGroup, hcardΩ, hcardS] at hle
      have h28 : 28 * 27 * 26 * 25 * 24 * 23 * 22 * 21 * 20 * 19 ≤ Nat.factorial 28 := by
        have h18 : 1 ≤ Nat.factorial 18 := Nat.factorial_pos 18
        have hfac : Nat.factorial 28 = 28 * 27 * 26 * 25 * 24 * 23 * 22 * 21 * 20 * 19 *
            Nat.factorial 18 := by
          simp only [Nat.factorial]
        rw [hfac]
        nlinarith
      omega
    · omega
    · have : Fact q.p.Prime := ⟨q.prime_p⟩
      have hcardF : Nat.card (GaloisField q.p q.exponent) = q.card := by
        rw [GaloisField.card q.p q.exponent q.exponent_pos.ne', TauCeti.PrimePower.card_def]
      have hmul := Projectivization.natCard_fin_mul_sub_one (GaloisField q.p q.exponent) d
      rw [← hIso.natCard_carrier_eq, hcardΩ, hcardF] at hmul
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      rcases eq_or_lt_of_le hd2 with rfl | hd3_lt
      · have hq27 : q.card = 27 := by
          have hsq : q.card ^ 2 - 1 = (q.card + 1) * (q.card - 1) := by
            zify [show 1 ≤ q.card by omega, Nat.one_le_pow 2 q.card (by omega)]
            ring
          rw [hsq] at hmul
          have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q.card - 1) hmul
          omega
        obtain ⟨φ, _, _⟩ := hIso
        have hsocK := Matrix.ProjectiveGammaLinearGroup.socle_of_psl_le_projectiveGamma_finTwo
          (K := GaloisField q.p q.exponent) (by omega) K hPSL
        obtain ⟨_, ⟨eK⟩⟩ := hsocK
        have eSoc : Subgroup.socle S ≃* Subgroup.socle K :=
          { toFun := fun g ↦ ⟨φ g.val, by
              have hmem : φ g.val ∈ (Subgroup.socle S).map (φ : S →* K) := ⟨g.val, g.property, rfl⟩
              rwa [φ.map_socle] at hmem⟩
            invFun := fun k ↦ ⟨φ.symm k.val, by
              have hmem : φ.symm k.val ∈ (Subgroup.socle K).map (φ.symm : K →* S) :=
                ⟨k.val, k.property, rfl⟩
              rwa [φ.symm.map_socle] at hmem⟩
            left_inv := fun g ↦ Subtype.ext (φ.symm_apply_apply g.val)
            right_inv := fun k ↦ Subtype.ext (φ.apply_symm_apply k.val)
            map_mul' := fun _ _ ↦ Subtype.ext (map_mul φ _ _) }
        have hcardPSL : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2)
            (GaloisField q.p q.exponent)) = 4952179814400 := by
          rw [← Nat.card_congr (eSoc.trans eK).toEquiv, hsocS]
        have hleSL : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2)
            (GaloisField q.p q.exponent)) ≤
            Nat.card (Matrix.SpecialLinearGroup (Fin 2) (GaloisField q.p q.exponent)) := by
          have hlag := Subgroup.card_mul_index
            (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField q.p q.exponent)))
          rw [Subgroup.index_eq_card] at hlag
          have hpos : 0 < Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2)
              (GaloisField q.p q.exponent))) := Nat.card_pos
          nlinarith
        have hleMat : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (GaloisField q.p q.exponent)) ≤
            27 ^ 4 := by
          have h1 : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (GaloisField q.p q.exponent)) ≤
              Nat.card (Matrix (Fin 2) (Fin 2) (GaloisField q.p q.exponent)) :=
            Nat.card_le_card_of_injective (fun g ↦ g.val) (fun _ _ h ↦ Subtype.ext h)
          have hmat : Nat.card (Matrix (Fin 2) (Fin 2) (GaloisField q.p q.exponent)) = 27 ^ 4 := by
            have : Fintype (GaloisField q.p q.exponent) := Fintype.ofFinite _
            change Nat.card (Fin 2 → Fin 2 → GaloisField q.p q.exponent) = 27 ^ 4
            rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
              ← Nat.card_eq_fintype_card, hcardF, hq27]
            norm_num
          omega
        omega
      · have hd3 : 3 ≤ d := hd3_lt
        rcases eq_or_lt_of_le hd3 with rfl | hd4
        · have hcube : q.card ^ 3 - 1 = (q.card ^ 2 + q.card + 1) * (q.card - 1) := by
            zify [show 1 ≤ q.card by omega, Nat.one_le_pow 3 q.card (by omega)]
            ring
          rw [hcube] at hmul
          have h28 : q.card ^ 2 + q.card + 1 = 28 :=
            (Nat.eq_of_mul_eq_mul_right (by omega : 0 < q.card - 1) hmul).symm
          have hle5 : q.card ≤ 5 := by nlinarith
          set c := q.card
          interval_cases c <;> omega
        · by_cases hq3 : 3 ≤ q.card
          · have h4 : q.card ^ 4 ≤ q.card ^ d := Nat.pow_le_pow_right (by omega) hd4
            have hfact : q.card ^ 4 - 1 =
                (q.card ^ 3 + q.card ^ 2 + q.card + 1) * (q.card - 1) := by
              zify [show 1 ≤ q.card by omega, Nat.one_le_pow 4 q.card (by omega)]
              ring
            have h40 : 40 * (q.card - 1) ≤ q.card ^ 4 - 1 := by
              rw [hfact]
              have hq3_3 : 27 ≤ q.card ^ 3 := Nat.pow_le_pow_left hq3 3
              have hq3_2 : 9 ≤ q.card ^ 2 := Nat.pow_le_pow_left hq3 2
              have hge40 : 40 ≤ q.card ^ 3 + q.card ^ 2 + q.card + 1 := by omega
              exact Nat.mul_le_mul_right _ hge40
            have hle28 : 40 * (q.card - 1) ≤ 28 * (q.card - 1) := by omega
            have hqpos : 0 < q.card - 1 := by omega
            nlinarith
          · have hqeq : q.card = 2 := by omega
            rw [hqeq] at hmul
            have h2d : 2 ^ d = 29 := by omega
            have h5 : 2 ^ 5 ≤ 2 ^ d := by
              by_cases hd4' : d = 4
              · subst hd4'
                omega
              · exact Nat.pow_le_pow_right (by decide) (by omega)
            omega
    · omega
    · have h504 : Nat.card PaperLib.ValidLieTypeIndex.pslTwoEight.Group = 504 := by
        rw [(TauCeti.CFSGIndex.lie
          PaperLib.ValidLieTypeIndex.pslTwoEight).natCard_group_eq_expectedOrder]
        simp [TauCeti.CFSGIndex.expectedOrder_lie, TauCeti.ValidLieTypeIndex.expectedOrder_def,
          TauCeti.ValidLieTypeIndex.chevalleyOrder_def, TauCeti.ValidLieTypeIndex.centerOrder_def,
          PaperLib.ValidLieTypeIndex.pslTwoEight_val, TauCeti.LieTypeIndex.chevalleyOrder_A,
          TauCeti.LieTypeIndex.centerOrder_A, TauCeti.PrimePower.card_def]
      have h504' := (Nat.card_congr e8.toEquiv).trans h504
      omega
    · have hdeg := Matrix.SymplecticGroup.symplectic_quotient_natCard ε (by omega : 1 ≤ m)
      rw [← hIso.natCard_carrier_eq, hcardΩ] at hdeg
      have hm_eq : m = 3 := by
        by_contra hne
        have hm4 : 4 ≤ m := by omega
        have h1 : 8 ≤ 2 ^ (m - 1) :=
          le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : 16 ≤ 2 ^ m :=
          le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hm4)
        cases ε
        · simp only [Bool.false_eq_true, ↓reduceIte] at hdeg
          have hmul8 : 8 * 15 ≤ 2 ^ (m - 1) * (2 ^ m - 1) := Nat.mul_le_mul h1 (by omega)
          omega
        · simp only [↓reduceIte] at hdeg
          have hmul8 : 8 * 17 ≤ 2 ^ (m - 1) * (2 ^ m + 1) := Nat.mul_le_mul h1 (by omega)
          omega
      subst hm_eq
      obtain ⟨φ, _, _⟩ := hIso
      have hcardSp : Nat.card (Matrix.symplecticGroup (Fin 3) (ZMod 2)) = 4952179814400 := by
        rw [← Nat.card_congr φ.toEquiv, hcardS]
      have hleMat : Nat.card (Matrix.symplecticGroup (Fin 3) (ZMod 2)) ≤ 2 ^ 36 := by
        have h1 : Nat.card (Matrix.symplecticGroup (Fin 3) (ZMod 2)) ≤
            Nat.card (Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2)) :=
          Nat.card_le_card_of_injective (fun g ↦ g.val) (fun _ _ h ↦ Subtype.ext h)
        have hmat : Nat.card (Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2)) = 2 ^ 36 := by
          change Nat.card ((Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → ZMod 2) = 2 ^ 36
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_sum,
            Fintype.card_fin, ZMod.card 2]
          norm_num
        omega
      omega
    · rw [hcardΩ] at hΩq
      have hqeq : q.card = 3 := by
        have hle3 : q.card ≤ 3 := by
          by_contra hgt
          have hpow3 : 4 ^ 3 ≤ q.card ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        omega
      have hcardU : Nat.card (PaperLib.ValidLieTypeIndex.psuThree q hq3).Group = 6048 := by
        rw [(TauCeti.CFSGIndex.lie
          (PaperLib.ValidLieTypeIndex.psuThree q hq3)).natCard_group_eq_expectedOrder]
        simp only [TauCeti.CFSGIndex.expectedOrder_lie, TauCeti.ValidLieTypeIndex.expectedOrder_def,
          TauCeti.ValidLieTypeIndex.chevalleyOrder_def, TauCeti.ValidLieTypeIndex.centerOrder_def,
          PaperLib.ValidLieTypeIndex.psuThree_val, TauCeti.LieTypeIndex.chevalleyOrder_twistedA,
          TauCeti.LieTypeIndex.centerOrder_twistedA, hqeq,
          Finset.prod_Icc_succ_top (by decide : 2 ≤ 3), show ¬ Even 3 by decide, ↓reduceIte]
        norm_num
      have hcardU' := (Nat.card_congr eU.toEquiv).trans hcardU
      omega
    · rw [hcardΩ] at hΩm
      have h8 : 8 ≤ 2 ^ (2 * m + 1) :=
        le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      have hsq : 64 ≤ (2 ^ (2 * m + 1)) ^ 2 := by nlinarith
      omega
    · rw [hcardΩ] at hΩm
      have h27 : 27 ≤ 3 ^ (2 * m + 1) :=
        le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      have hcu : 27 ^ 3 ≤ (3 ^ (2 * m + 1)) ^ 3 := Nat.pow_le_pow_left h27 3
      omega
    · rcases hs with ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private lemma not_mulEquiv_alternating_of_natCard_eq_D4_3 {S : Type*} [Group S]
    (hcard : Nat.card S = 4952179814400) (M : ℕ) (hM : 5 ≤ M) :
    IsEmpty (S ≃* alternatingGroup (Fin M)) := by
  refine ⟨fun φ ↦ ?_⟩
  have : Nontrivial (Fin M) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hcardA : Nat.card S = M.factorial / 2 := by
    rw [Nat.card_congr φ.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
  by_cases hM15 : M ≤ 15
  · have hle : M.factorial ≤ Nat.factorial 15 := Nat.factorial_le hM15
    have hlt15 : Nat.factorial 15 / 2 < 4952179814400 := by decide
    omega
  · have hge16 : 16 ≤ M := by omega
    have hle : Nat.factorial 16 ≤ M.factorial := Nat.factorial_le hge16
    have hlt16 : 4952179814400 < Nat.factorial 16 / 2 := by decide
    omega

/-- No maximal subgroup (`IsCoatom`) of a finite nonabelian simple group of order
$|D_4(3)| = 4{,}952{,}179{,}814{,}400$ has index $28$. -/
@[megatheorem_corollary]
theorem index_ne_28_of_isCoatom_of_natCard_eq_D4_3
    {S : Type*} [Group S] [Finite S] [Group.IsNonabelianSimple S]
    (hcard : Nat.card S = 4952179814400) {H : Subgroup S} (hH : IsCoatom H) :
    H.index ≠ 28 := by
  intro hH28
  have hHlt : H < ⊤ := lt_top_iff_ne_top.mpr hH.ne_top
  have hnotAlt : ∀ M : ℕ, 5 ≤ M → IsEmpty (S ≃* alternatingGroup (Fin M)) :=
    not_mulEquiv_alternating_of_natCard_eq_D4_3 hcard
  have hcardH : Nat.card H = 176863564800 := by
    have hlag := Subgroup.card_mul_index H
    rw [hH28, hcard] at hlag
    omega
  let Ω := S ⧸ H
  have : FaithfulSMul S Ω := faithfulSMul_quotient_of_isSimpleGroup hHlt
  have hcardΩ : Nat.card Ω = 28 := by rw [← Subgroup.index_eq_card, hH28]
  let ω₀ : Ω := QuotientGroup.mk (1 : S)
  have hHfix : ∀ h : H, h.val • ω₀ = ω₀ := fun h ↦ by
    change (QuotientGroup.mk (h.val * 1) : S ⧸ H) = QuotientGroup.mk (1 : S)
    rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]
    exact h.property
  have hHstab : MulAction.stabilizer S ω₀ = H := by
    ext g
    change (QuotientGroup.mk (g * 1) : S ⧸ H) = QuotientGroup.mk (1 : S) ↔ g ∈ H
    rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]
  let Ω' := {ω : Ω // ω ≠ ω₀}
  have hcardΩ' : Nat.card Ω' = 27 := by
    classical
    have : Fintype Ω := Fintype.ofFinite Ω
    have h1 : Fintype.card Ω' = Fintype.card Ω - 1 := by simp [Ω']
    rw [Nat.card_eq_fintype_card, h1, ← Nat.card_eq_fintype_card, hcardΩ]
  by_cases htr : ∀ a b : Ω', ∃ h : H, h.val • a.val = b.val
  · have h2tr : MulAction.IsMultiplyPretransitive S Ω 2 :=
      isMultiplyPretransitive_two_of_stabilizer_pretransitive ω₀ fun a b ↦ by
        obtain ⟨h, hh⟩ := htr a b
        exact ⟨⟨h.val, hHstab.symm ▸ h.property⟩, hh⟩
    exact not_isMultiplyPretransitive_two_of_natCard_eq_D4_3 hcard hcardΩ h2tr
  · push Not at htr
    obtain ⟨a₀, b₀, hno⟩ := htr
    classical
    have : Fintype Ω := Fintype.ofFinite Ω
    have : Fintype Ω' := Fintype.ofFinite Ω'
    have : Fintype H := Fintype.ofFinite H
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    obtain ⟨x, hx13⟩ := exists_prime_orderOf_dvd_card (G := H) 13
      (by rw [← Nat.card_eq_fintype_card, hcardH]; decide)
    have hxS13 : orderOf (x.val : S) = 13 := by
      rw [← Subgroup.orderOf_coe] at hx13
      exact hx13
    have hfix_le := burnessGuralnick_card_fixedBy_le_of_isCoatom hnotAlt hH
      (by decide : Nat.Prime 13) (by decide) (Or.inl (by omega)) hxS13
    rw [hH28] at hfix_le
    let A : Finset Ω' := Finset.univ.filter (fun b : Ω' ↦ ∃ h : H, h.val • a₀.val = b.val)
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨a₀, by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨1, one_smul _ _⟩⟩
    have hA_lt : A.card < 27 := by
      have hb_not : b₀ ∉ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
        exact hno
      have hss : A ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun h ↦ hb_not (h ▸ Finset.mem_univ _)
      have hlt := Finset.card_lt_card hss
      rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, hcardΩ'] at hlt
    have hH_pres : ∀ (h : H) (ω : Ω'), h.val • ω.val ≠ ω₀ := fun h ω heq ↦
      ω.property ((MulAction.injective h.val) (heq.trans (hHfix h).symm))
    let actH : MulAction H Ω' :=
      { smul := fun h ω ↦ ⟨h.val • ω.val, hH_pres h ω⟩
        one_smul := fun ω ↦ Subtype.ext (one_smul _ _)
        mul_smul := fun h₁ h₂ ω ↦ Subtype.ext (mul_smul _ _ _) }
    have hA_inv : ∀ (h : H) (ω : Ω'), ω ∈ A → actH.smul h ω ∈ A := by
      intro h ω hω
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      obtain ⟨g, hg⟩ := hω
      exact ⟨h * g, by change (h.val * g.val) • a₀.val = h.val • ω.val; rw [mul_smul, hg]⟩
    let actA : MulAction H A :=
      { smul := fun h ω ↦ ⟨actH.smul h ω.val, hA_inv h ω.val ω.property⟩
        one_smul := fun ω ↦ Subtype.ext (actH.one_smul ω.val)
        mul_smul := fun h₁ h₂ ω ↦ Subtype.ext (actH.mul_smul h₁ h₂ ω.val) }
    have hfixA_le : @Nat.card (@MulAction.fixedBy H A _ actA x) ≤ 1 := by
      let emb : Option (@MulAction.fixedBy H A _ actA x) → MulAction.fixedBy Ω (x.val : S) :=
        fun o ↦ match o with
        | none => ⟨ω₀, hHfix x⟩
        | some ⟨⟨ω, _⟩, hω⟩ => ⟨ω.val, congrArg (fun z : A ↦ z.val.val) hω⟩
      have hemb_inj : Function.Injective emb := by
        intro o₁ o₂ h
        cases o₁ with
        | none =>
          cases o₂ with
          | none => rfl
          | some w => exact absurd (congrArg Subtype.val h).symm w.val.val.property
        | some w₁ =>
          cases o₂ with
          | none => exact absurd (congrArg Subtype.val h) w₁.val.val.property
          | some w₂ =>
            have hv : w₁.val.val.val = w₂.val.val.val :=
              congrArg (fun z : MulAction.fixedBy Ω (x.val : S) ↦ z.val) h
            exact congrArg some (Subtype.ext (Subtype.ext (Subtype.ext hv)))
      have hcard_opt := Nat.card_le_card_of_injective emb hemb_inj
      rw [Finite.card_option] at hcard_opt
      change 13 * Nat.card (MulAction.fixedBy Ω (x.val : S)) ≤ 28 at hfix_le
      omega
    have hmodA : A.card % 13 ≤ 1 := by
      have hdvd := @card_sub_fixedBy_dvd_of_prime_order H A _ actA _ x 13 (by decide) hx13
      have hcardA : Nat.card A = A.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [hcardA] at hdvd
      have hleA : @Nat.card (@MulAction.fixedBy H A _ actA x) ≤ A.card := by
        rw [← hcardA]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      obtain ⟨k, hk⟩ := hdvd
      have hAeq : A.card = @Nat.card (@MulAction.fixedBy H A _ actA x) + 13 * k := by omega
      rw [hAeq, Nat.add_mul_mod_self_left]
      exact (Nat.mod_le _ _).trans hfixA_le
    have hAc_inv : ∀ (h : H) (ω : Ω'), ω ∈ Aᶜ → actH.smul h ω ∈ Aᶜ := by
      intro h ω hω
      rw [Finset.mem_compl] at hω ⊢
      intro hmem
      apply hω
      have hmem' := hA_inv h⁻¹ _ hmem
      have heq : actH.smul h⁻¹ (actH.smul h ω) = ω :=
        Subtype.ext (inv_smul_smul (h : S) ω.val)
      rwa [heq] at hmem'
    let actAc : MulAction H (Aᶜ : Finset Ω') :=
      { smul := fun h ω ↦ ⟨actH.smul h ω.val, hAc_inv h ω.val ω.property⟩
        one_smul := fun ω ↦ Subtype.ext (actH.one_smul ω.val)
        mul_smul := fun h₁ h₂ ω ↦ Subtype.ext (actH.mul_smul h₁ h₂ ω.val) }
    let ψ : H →* Equiv.Perm A × Equiv.Perm (Aᶜ : Finset Ω') :=
      (@MulAction.toPermHom H A _ actA).prod (@MulAction.toPermHom H (Aᶜ : Finset Ω') _ actAc)
    have hψ_inj : Function.Injective ψ := by
      intro h₁ h₂ h
      apply Subtype.ext
      apply MulAction.toPerm_injective (α := S) (β := Ω)
      ext ω
      by_cases hω0 : ω = ω₀
      · subst hω0
        exact (hHfix h₁).trans (hHfix h₂).symm
      · let ω' : Ω' := ⟨ω, hω0⟩
        by_cases hA : ω' ∈ A
        · exact congrArg (fun p : Equiv.Perm A × Equiv.Perm (Aᶜ : Finset Ω') ↦
            (p.fst ⟨ω', hA⟩).val.val) h
        · have hAc : ω' ∈ (Aᶜ : Finset Ω') := Finset.mem_compl.mpr hA
          exact congrArg (fun p : Equiv.Perm A × Equiv.Perm (Aᶜ : Finset Ω') ↦
            (p.snd ⟨ω', hAc⟩).val.val) h
    have hHdvd : Nat.card H ∣ A.card.factorial * (27 - A.card).factorial := by
      have hrange := Nat.card_congr (MulEquiv.ofBijective ψ.rangeRestrict
        ⟨fun _ _ h ↦ hψ_inj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩).toEquiv
      have hdvd_prod := Subgroup.card_subgroup_dvd_card ψ.range
      rw [← hrange] at hdvd_prod
      have hcard_prod : Nat.card (Equiv.Perm A × Equiv.Perm (Aᶜ : Finset Ω')) =
          A.card.factorial * (27 - A.card).factorial := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe,
          Finset.card_compl, ← Nat.card_eq_fintype_card, hcardΩ']
      rwa [hcard_prod] at hdvd_prod
    have h3_12 : 3 ^ 12 ∣ A.card.factorial * (27 - A.card).factorial :=
      (by rw [hcardH]; decide : 3 ^ 12 ∣ Nat.card H).trans hHdvd
    have hk_cases : A.card = 1 ∨ A.card = 13 ∨ A.card = 14 ∨ A.card = 26 := by omega
    rcases hk_cases with h | h | h | h <;> rw [h] at h3_12 <;>
      exact absurd h3_12 (by decide)

@[megatheorem_corollary]
private lemma d4_3_finite_simple_and_card (q : TauCeti.PrimePower) (hp : q.p = 3)
    (hf : q.exponent = 1) (hv : (TauCeti.LieTypeIndex.D 4 q).Valid) :
    Finite (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩) ∧
      Group.IsNonabelianSimple
        (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩) ∧
      Nat.card (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩) =
        4952179814400 := by
  let d : TauCeti.ValidLieTypeIndex := ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩
  let i : TauCeti.CFSGIndex := .lie d
  refine ⟨i.finite_group, i.isNonabelianSimple_iff_not_isCyclicFamily.mpr (by simp [i]), ?_⟩
  have hq : q.card = 3 := by rw [TauCeti.PrimePower.card_def, hp, hf]; decide
  rw [show d.Group = i.Group from rfl, i.natCard_group_eq_expectedOrder]
  simp only [i, d, TauCeti.CFSGIndex.expectedOrder_lie,
    TauCeti.ValidLieTypeIndex.expectedOrder_mk, TauCeti.LieTypeIndex.chevalleyOrder_D,
    TauCeti.LieTypeIndex.centerOrder_D, hq, show 4 - 1 = 3 by rfl,
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 2)]
  norm_num

/-- Every subgroup $H \le D_4(3)$ has index different from $28$. -/
@[megatheorem_corollary]
theorem index_ne_28_D4_3 (q : TauCeti.PrimePower) (hp : q.p = 3) (hf : q.exponent = 1)
    (hv : (TauCeti.LieTypeIndex.D 4 q).Valid)
    (H : Subgroup (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩)) :
    H.index ≠ 28 := by
  obtain ⟨hfin, hsimp, hcard⟩ := d4_3_finite_simple_and_card q hp hf hv
  have hm25 : 25 ≤ Group.minimalProperIndex
      (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩) := by
    have h3 : (3 - 1) * 12 + 1 ≤ Group.minimalProperIndex
        (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩) :=
      legendre_le_minimalProperIndex_of_prime_pow_dvd Nat.prime_three
        (by rw [hcard]; decide : 3 ^ 12 ∣ Nat.card _)
    omega
  intro hH28
  have hHne : H ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hH28
    omega
  have hHcoat : IsCoatom H := by
    refine ⟨hHne, fun K hHK ↦ ?_⟩
    by_contra hKtop
    have hKlt : K < ⊤ := lt_top_iff_ne_top.mpr hKtop
    have hm_le : Group.minimalProperIndex
        (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩) ≤ K.index :=
      Group.minimalProperIndex_le_index hKlt
    have hmul : H.relIndex K * K.index = H.index := Subgroup.relIndex_mul_index hHK.le
    have hrel_gt1 : 1 < H.relIndex K := by
      by_contra hle
      have hpos : 0 < H.relIndex K := by
        rw [Subgroup.relIndex]
        exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
      have h1 : H.relIndex K = 1 := by omega
      exact hHK.not_ge (Subgroup.relIndex_eq_one.mp h1)
    have hKpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
    have hle28 : 2 * K.index ≤ H.index := by nlinarith
    omega
  exact index_ne_28_of_isCoatom_of_natCard_eq_D4_3 hcard hHcoat hH28

private lemma minimalProperIndex_ne_of_forall_index_ne {G : Type*} [Group G] [Finite G]
    [Nontrivial G] {n : ℕ} (h : ∀ H : Subgroup G, H.index ≠ n) :
    Group.minimalProperIndex G ≠ n := by
  obtain ⟨H, _, hHidx⟩ := Group.exists_lt_top_index_eq_minimalProperIndex G
  exact fun hm ↦ h H (hHidx.trans hm)

/-- The finite simple group $D_4(3)$ satisfies `Group.minimalProperIndex D_4(3) ≠ 28`. -/
@[megatheorem_corollary]
theorem minimalProperIndex_D4_3_ne_28 (q : TauCeti.PrimePower) (hp : q.p = 3)
    (hf : q.exponent = 1) (hv : (TauCeti.LieTypeIndex.D 4 q).Valid) :
    Group.minimalProperIndex
      (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩) ≠ 28 := by
  obtain ⟨hfin, hsimp, _⟩ := d4_3_finite_simple_and_card q hp hf hv
  exact minimalProperIndex_ne_of_forall_index_ne (index_ne_28_D4_3 q hp hf hv)

end D43Index28Exclusion

end PaperLib.GroupTheory.FiniteSimpleGroup
