module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.Elementary
public import TauCeti.RepresentationTheory.CharacterTable.Table

import TauCeti.RepresentationTheory.Induction.Brauer.Characterization
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Characters of `p`-Defect Zero and Prime-Pair Divisibility in Simple Groups

Let `G` be a finite group and `p` a prime. An irreducible complex character `χ` of `G` has
**`p`-defect zero** when `p ∤ |G| / χ(1)` (equivalently, the `p`-part `|G|_p = p^{v_p(|G|)}` of
the group order divides `χ(1)`). **Isaacs' Theorem 8.17** asserts that every complex irreducible
character of `p`-defect zero vanishes on all `p`-singular elements (`p ∣ orderOf g`).

The proof combines **Brauer's characterization of characters**
(`TauCeti.mem_virtualCharacters_iff_forall_comp_subtype_isElementary`) with the integrality of
central characters:

1. Every finite nilpotent group `E` — hence every finite elementary group (`TauCeti.IsElementary E`)
   — admits a normal Hall `p'`-subgroup `H ◁ E` of index `|E|_p` consisting of `{x | ¬ p ∣ ord x}`.
2. Inducing `χ|_H` back to `E` and scaling by `|G|_p / [E : H]` shows that `|G|_p • θ` restricts
   to a virtual character on every elementary `E ≤ G`, where `θ` is `χ` truncated to `p`-regular
   elements. Brauer's characterization gives `|G|_p • θ ∈ R(G)`, so `|G|_p · ⟨θ, χ⟩ ∈ ℤ`.
3. Expressing `(|G| / χ(1)) · ⟨θ, χ⟩` as a sum over `p`-regular classes of `ω_χ(K_C) χ(g_C⁻¹)`
   shows it is a rational algebraic integer, hence in `ℤ`. Bézout then gives `⟨θ, χ⟩ ∈ ℤ`.
4. Writing `⟨θ, χ⟩ = |G|⁻¹ ∑_{p ∤ ord x} ‖χ(x)‖²` yields `0 < ⟨θ, χ⟩ ≤ 1`, forcing `⟨θ, χ⟩ = 1`
   and hence `∑_{p ∣ ord x} ‖χ(x)‖² = 0`.

Combining this with column orthogonality gives Qian–Wang–Wei Lemma 2.3: for a finite nonabelian
simple group `G` and distinct primes `p, q ∣ |G|`, some nonlinear `χ` satisfies `p * q ∣ |G|/χ(1)`.

## Main declarations

* `Group.IsNilpotent.exists_normal_subgroup_not_dvd_orderOf`,
  `TauCeti.IsElementary.exists_normal_subgroup_not_dvd_orderOf`: existence of the normal Hall
  `p'`-subgroup `{x | ¬ p ∣ orderOf x}` of index `p ^ (Nat.card E).factorization p`.
* `Representation.character_eq_zero_of_not_dvd_card_div_finrank`,
  `Representation.character_eq_zero_of_ordProj_dvd_finrank`,
  `FDRep.character_eq_zero_of_not_dvd_card_div_finrank`,
  `CharacterTable.irreducibleCharacter_eq_zero_of_not_dvd_card_div_degree`,
  `CharacterTable.irreducibleCharacter_eq_zero_of_ordProj_dvd_degree`: vanishing of complex
  irreducible characters of `p`-defect zero on `p`-singular elements.
* `CharacterTable.exists_irreducibleCharacter_prime_mul_prime_dvd_card_div_degree`: for a finite
  nonabelian simple group `G` and distinct primes `p, q ∣ |G|`, existence of an irreducible
  complex character of degree `> 1` with `p * q ∣ |G| / χ(1)`.
* `CharacterTable.exists_defectZero_two_irreducibleCharacter_dihedralGroup_three`,
  `Representation.exists_not_character_eq_zero_of_dvd_card_div_finrank`,
  `CharacterTable.not_exists_irreducibleCharacter_two_mul_three_dvd_dihedralGroup_three`,
  `CharacterTable.exists_irreducibleCharacter_six_dvd_card_div_degree_alternating_five`:
  concrete base witnesses and sharpness counterexamples under standard Lean axioms on
  `DihedralGroup 3`, `Multiplicative (ZMod 2)`, and `alternatingGroup (Fin 5)`.
-/

public section

universe u v

/-! ### 1. Normal Hall `p'`-Subgroups of Finite Nilpotent and Elementary Groups -/

namespace Group

namespace IsNilpotent

/-- In any finite nilpotent group `E` and for any prime `p`, the `p`-regular elements
`{x : E | ¬ p ∣ orderOf x}` form a normal Hall `p'`-subgroup `H ◁ E` of index
`p ^ (Nat.card E).factorization p`. -/
theorem exists_normal_subgroup_not_dvd_orderOf {E : Type u} [Group E] [Finite E]
    [Group.IsNilpotent E] {p : ℕ} (hp : p.Prime) :
    ∃ H : Subgroup E, H.Normal ∧ H.index = p ^ (Nat.card E).factorization p ∧
      ∀ x : E, x ∈ H ↔ ¬ p ∣ orderOf x := by
  obtain ⟨H, hind, hH⟩ :=
    Group.IsNilpotent.exists_normal_index_eq_of_dvd_card (G := E) (Nat.ordProj_dvd (Nat.card E) p)
  have hcardH : Nat.card H = ordCompl[p] (Nat.card E) := by
    have hmul : Nat.card H * H.index = Nat.card E := H.card_mul_index
    have hord : p ^ (Nat.card E).factorization p * ordCompl[p] (Nat.card E) = Nat.card E :=
      Nat.ordProj_mul_ordCompl_eq_self (Nat.card E) p
    rw [hind] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _)
      ((mul_comm _ _).trans (hmul.trans hord.symm))
  have hpH : ¬ p ∣ Nat.card H := by
    rw [hcardH]
    exact Nat.not_dvd_ordCompl hp Nat.card_pos.ne'
  refine ⟨H, hH, hind, fun x ↦ ⟨fun hx hpx ↦ ?_, fun hpx ↦ ?_⟩⟩
  · have hdvd : orderOf x ∣ Nat.card H := by
      rw [← Subgroup.orderOf_mk x hx]
      exact orderOf_dvd_natCard (⟨x, hx⟩ : H)
    exact hpH (hpx.trans hdvd)
  · have hq1 : orderOf (QuotientGroup.mk' H x) ∣ orderOf x :=
      orderOf_map_dvd (QuotientGroup.mk' H) x
    have hq2 : orderOf (QuotientGroup.mk' H x) ∣ p ^ (Nat.card E).factorization p := by
      have hd := orderOf_dvd_natCard (QuotientGroup.mk' H x)
      rwa [← Subgroup.index_eq_card, hind] at hd
    have hcop : Nat.Coprime (orderOf x) (p ^ (Nat.card E).factorization p) :=
      ((hp.coprime_iff_not_dvd.mpr hpx).symm).pow_right _
    have hord1 : orderOf (QuotientGroup.mk' H x) = 1 :=
      Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hq1 hq2)
    have hmk1 : QuotientGroup.mk' H x = 1 := orderOf_eq_one_iff.mp hord1
    rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hmk1

end IsNilpotent

end Group

namespace TauCeti.IsElementary

/-- In any finite elementary group `E` and for any prime `p`, the `p`-regular elements
`{x : E | ¬ p ∣ orderOf x}` form a normal Hall `p'`-subgroup `H ◁ E` of index
`p ^ (Nat.card E).factorization p`. -/
theorem exists_normal_subgroup_not_dvd_orderOf {E : Type u} [Group E] [Finite E]
    (hE : TauCeti.IsElementary E) {p : ℕ} (hp : p.Prime) :
    ∃ H : Subgroup E, H.Normal ∧ H.index = p ^ (Nat.card E).factorization p ∧
      ∀ x : E, x ∈ H ↔ ¬ p ∣ orderOf x :=
  have := hE.isNilpotent
  Group.IsNilpotent.exists_normal_subgroup_not_dvd_orderOf hp

end TauCeti.IsElementary

/-! ### 2. `p`-Defect-Zero Character Vanishing -/

section DefectZeroHelpers

open TauCeti

private lemma ordProj_dvd_iff_not_dvd_div {N d p : ℕ} (hp : p.Prime) (hN : N ≠ 0)
    (hd : d ∣ N) : p ^ N.factorization p ∣ d ↔ ¬ p ∣ N / d := by
  have hd0 : d ≠ 0 := fun h0 ↦ hN (by simpa [h0] using hd)
  have hq0 : N / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd)
    (Nat.pos_of_ne_zero hd0)).ne'
  have hfac : N.factorization p = d.factorization p + (N / d).factorization p := by
    have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd
    conv_lhs => rw [← hmul]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply]
  rw [hp.pow_dvd_iff_le_factorization hd0, hp.dvd_iff_one_le_factorization hq0]
  omega

end DefectZeroHelpers

namespace Representation

open Module (finrank)
open TauCeti

section DefectZero

variable {G : Type u} {V : Type v} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Finite G] [FiniteDimensional ℂ V] in
private lemma truncPRegular_mem_classFunction (ρ : Representation ℂ G V) (p : ℕ) :
    (fun x : G ↦ if ¬ p ∣ orderOf x then ρ.character x else 0) ∈ ClassFunction ℂ G := by
  refine ClassFunction.mem_iff.mpr fun g h ↦ ?_
  have hord : orderOf (h * g * h⁻¹) = orderOf g :=
    (SemiconjBy.orderOf_eq h (by simp [SemiconjBy])).symm
  rw [hord, ρ.char_conj]

/-- Scaling the `p`-regular truncation of an irreducible complex character by
`|G|_p = p ^ (Nat.card G).factorization p` yields a virtual character. -/
private lemma ordProj_nsmul_truncPRegular_mem_virtualCharacters (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] {p : ℕ} (hp : p.Prime) :
    (p ^ (Nat.card G).factorization p) •
      (fun x : G ↦ if ¬ p ∣ orderOf x then ρ.character x else 0) ∈ virtualCharacters ℂ G := by
  classical
  let θ : G → ℂ := fun x ↦ if ¬ p ∣ orderOf x then ρ.character x else 0
  let P : ℕ := p ^ (Nat.card G).factorization p
  have hPθ_cf : P • θ ∈ ClassFunction ℂ G := by
    rw [← Nat.cast_smul_eq_nsmul ℂ P θ]
    exact (ClassFunction ℂ G).smul_mem (P : ℂ) (truncPRegular_mem_classFunction ρ p)
  have hρ_virt : ρ.character ∈ virtualCharacters ℂ G := by
    obtain ⟨W, hW⟩ := irreducibleCharacters_subset_range (character_mem_irreducibleCharacters ρ)
    exact hW ▸ character_mem_virtualCharacters W
  refine (mem_virtualCharacters_iff_forall_comp_subtype_isElementary hPθ_cf).mpr fun E hE ↦ ?_
  obtain ⟨H, hH, hH_idx, hH_mem⟩ := hE.exists_normal_subgroup_not_dvd_orderOf hp
  have hind_virt : Subgroup.indClassFun H (fun h : H ↦ ρ.character ((h : E) : G)) ∈
      virtualCharacters ℂ E :=
    Subgroup.indClassFun_mem_virtualCharacters H
      (comp_mem_virtualCharacters (E.subtype.comp H.subtype) hρ_virt)
  have hind_eq : Subgroup.indClassFun H (fun h : H ↦ ρ.character ((h : E) : G)) =
      H.index • (fun e : E ↦ θ e) := by
    funext e
    let _ : Fintype (E ⧸ H) := Fintype.ofFinite (E ⧸ H)
    have hcard_q : Fintype.card (E ⧸ H) = H.index := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    have hmem_iff : e ∈ H ↔ ¬ p ∣ orderOf (e : G) := by rw [hH_mem e, Subgroup.orderOf_coe]
    rw [Subgroup.indClassFun_apply, Pi.smul_apply]
    by_cases he : e ∈ H
    · have hterm : ∀ t : E ⧸ H,
          (if h : (Quotient.out t)⁻¹ * e * Quotient.out t ∈ H then
            ρ.character (((⟨(Quotient.out t)⁻¹ * e * Quotient.out t, h⟩ : H) : E) : G)
          else 0) = ρ.character (e : G) := fun t ↦ by
        have hconj : (Quotient.out t)⁻¹ * e * Quotient.out t ∈ H := by
          simpa using hH.conj_mem e he (Quotient.out t)⁻¹
        rw [dite_eq_left hconj]
        have hcoe : (((⟨(Quotient.out t)⁻¹ * e * Quotient.out t, hconj⟩ : H) : E) : G) =
            ((Quotient.out t : E) : G)⁻¹ * (e : G) * (((Quotient.out t : E) : G)⁻¹)⁻¹ := by simp
        rw [hcoe, ρ.char_conj]
      simp only [hterm, Finset.sum_const, Finset.card_univ, hcard_q, θ,
        ite_eq_left (hmem_iff.mp he)]
    · have hterm : ∀ t : E ⧸ H,
          (if h : (Quotient.out t)⁻¹ * e * Quotient.out t ∈ H then
            ρ.character (((⟨(Quotient.out t)⁻¹ * e * Quotient.out t, h⟩ : H) : E) : G)
          else 0) = 0 := fun t ↦ by
        have hnot : (Quotient.out t)⁻¹ * e * Quotient.out t ∉ H := fun hmem ↦
          he (by simpa [mul_assoc] using hH.conj_mem _ hmem (Quotient.out t))
        rw [dite_eq_right hnot]
      simp only [hterm, Finset.sum_const_zero, θ, ite_eq_right (mt hmem_iff.mpr he), smul_zero]
  have hfac_le : (Nat.card E).factorization p ≤ (Nat.card G).factorization p :=
    (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
      (Subgroup.card_subgroup_dvd_card E) p
  obtain ⟨q, hq⟩ : H.index ∣ P := hH_idx.symm ▸ Nat.pow_dvd_pow p hfac_le
  have hfun : (fun e : E ↦ (P • θ) e) =
      q • Subgroup.indClassFun H (fun h : H ↦ ρ.character ((h : E) : G)) := by
    funext e
    rw [hind_eq, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hq, mul_comm, mul_smul]
  exact hfun ▸ AddSubgroup.nsmul_mem _ hind_virt q

omit [Finite G] in
/-- The normalized pairing of the `p`-regular truncation `θ` against `ρ.character`, scaled by
`|G| / finrank ℂ V`, is an algebraic integer. -/
private lemma isIntegral_card_div_finrank_mul_characterPairing_truncPRegular [Fintype G]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (p : ℕ) :
    IsIntegral ℤ
      (((Nat.card G / finrank ℂ V : ℕ) : ℂ) *
        ClassFunction.characterPairing
          ⟨fun x : G ↦ if ¬ p ∣ orderOf x then ρ.character x else 0,
            truncPRegular_mem_classFunction ρ p⟩
          (ClassFunction.ofCharacter ρ)) := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let θ : G → ℂ := fun x ↦ if ¬ p ∣ orderOf x then ρ.character x else 0
  let f : G → ℂ := fun x ↦ θ x * ρ.character x⁻¹
  have hf : f ∈ ClassFunction ℂ G := by
    refine ClassFunction.mem_iff.mpr fun g h ↦ ?_
    have hθ : θ (h * g * h⁻¹) = θ g :=
      ClassFunction.mem_iff.mp (truncPRegular_mem_classFunction ρ p) g h
    have hinv : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
    change θ (h * g * h⁻¹) * ρ.character (h * g * h⁻¹)⁻¹ = θ g * ρ.character g⁻¹
    rw [hθ, hinv, ρ.char_conj]
  let d : ℕ := finrank ℂ V
  let m : ℕ := Nat.card G / d
  let s : ℂ := ∑ C : ConjClasses G,
    if ∀ y ∈ C.carrier, ¬ p ∣ orderOf y then
      TauCeti.Representation.centralCharacter ρ (classSumCenter C) *
        ClassFunction.toConjClasses (ClassFunction.ofCharacter ρ.dual) C
    else 0
  have hd_ne : (d : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Representation.IsIrreducible.finrank_pos ‹ρ.IsIrreducible›).ne'
  have hmd : m * d = Nat.card G := Nat.div_mul_cancel (_root_.Representation.finrank_dvd_card ρ)
  have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hdm_a : (d : ℂ) * ((m : ℂ) *
      ClassFunction.characterPairing ⟨θ, truncPRegular_mem_classFunction ρ p⟩
        (ClassFunction.ofCharacter ρ)) = ∑ x : G, f x := by
    rw [ClassFunction.characterPairing_apply, ← mul_assoc, ← mul_assoc, mul_comm (d : ℂ) (m : ℂ),
      ← Nat.cast_mul, hmd, mul_inv_cancel₀ hG_ne, one_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [ClassFunction.ofCharacter_apply]
  have hds : (d : ℂ) * s = ∑ x : G, f x := by
    rw [ClassFunction.sum_eq_sum_conjClasses (⟨f, hf⟩ : ClassFunction ℂ G), Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    have hreg_iff : (∀ y ∈ (ConjClasses.mk g).carrier, ¬ p ∣ orderOf y) ↔ ¬ p ∣ orderOf g := by
      refine ⟨fun h ↦ h g (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl), fun hg y hy ↦ ?_⟩
      obtain ⟨c, hc⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hy)
      rwa [hc.orderOf_eq]
    by_cases hg : ¬ p ∣ orderOf g
    · rw [ite_eq_left (hreg_iff.mpr hg), ClassFunction.toConjClasses_mk,
        ClassFunction.toConjClasses_mk, ClassFunction.ofCharacter_apply, ρ.char_dual]
      have hω := TauCeti.Representation.centralCharacter_classSumCenter_mul_character_one ρ
        (rfl : ConjClasses.mk g = _)
      rw [ρ.char_one] at hω
      simp only [f, θ, ite_eq_left hg]
      calc (d : ℂ) * (TauCeti.Representation.centralCharacter ρ
              (classSumCenter (ConjClasses.mk g)) * ρ.character g⁻¹)
          = (TauCeti.Representation.centralCharacter ρ (classSumCenter (ConjClasses.mk g)) *
              (d : ℂ)) * ρ.character g⁻¹ := by ring
        _ = ((Nat.card (ConjClasses.mk g).carrier : ℂ) * ρ.character g) *
              ρ.character g⁻¹ := by rw [hω]
        _ = (Nat.card (ConjClasses.mk g).carrier : ℂ) * (ρ.character g * ρ.character g⁻¹) := by
              ring
    · rw [ite_eq_right (mt hreg_iff.mp hg), mul_zero, ClassFunction.toConjClasses_mk]
      simp [f, θ, hg]
  rw [mul_left_cancel₀ hd_ne (hdm_a.trans hds.symm)]
  refine IsIntegral.sum _ fun C _ ↦ ?_
  split_ifs
  · refine IsIntegral.mul (TauCeti.Representation.isIntegral_centralCharacter_classSumCenter ρ C) ?_
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    rw [ClassFunction.toConjClasses_mk, ClassFunction.ofCharacter_apply]
    exact ρ.dual.isIntegral_char (isOfFinOrder_of_finite g).orderOf_pos.ne' (pow_orderOf_eq_one g)
  · exact isIntegral_zero

/-- **Vanishing of complex irreducible characters of `p`-defect zero.** If `ρ` is an irreducible
complex representation of a finite group `G` and `p` is a prime not dividing `|G| / finrank ℂ V`,
then `ρ.character g = 0` for every element `g : G` with `p ∣ orderOf g`. -/
theorem character_eq_zero_of_not_dvd_card_div_finrank (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    {p : ℕ} (hp : p.Prime) (hdef : ¬ p ∣ Nat.card G / finrank ℂ V) {g : G} (hg : p ∣ orderOf g) :
    ρ.character g = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let θ : G → ℂ := fun x ↦ if ¬ p ∣ orderOf x then ρ.character x else 0
  let θcf : ClassFunction ℂ G := ⟨θ, truncPRegular_mem_classFunction ρ p⟩
  let P : ℕ := p ^ (Nat.card G).factorization p
  let m : ℕ := Nat.card G / finrank ℂ V
  let a : ℂ := ClassFunction.characterPairing θcf (ClassFunction.ofCharacter ρ)
  -- Step 1: `P * a ∈ ℤ` from Brauer's characterization of characters.
  have hρ_virt : (ClassFunction.ofCharacter ρ : G → ℂ) ∈ virtualCharacters ℂ G := by
    have heq : (ClassFunction.ofCharacter ρ : G → ℂ) = ρ.character :=
      funext fun x ↦ ClassFunction.ofCharacter_apply ρ x
    obtain ⟨W, hW⟩ := irreducibleCharacters_subset_range (character_mem_irreducibleCharacters ρ)
    exact heq ▸ hW ▸ character_mem_virtualCharacters W
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℤ, (P : ℂ) * a = (z₁ : ℂ) := by
    obtain ⟨z₁, hz₁⟩ := exists_characterPairing_eq_intCast
      (f₁ := P • θcf) (f₂ := ClassFunction.ofCharacter ρ)
      (ordProj_nsmul_truncPRegular_mem_virtualCharacters ρ hp) hρ_virt
    exact ⟨z₁, by
      rw [← hz₁, ← Nat.cast_smul_eq_nsmul ℂ P θcf, map_smul, LinearMap.smul_apply, smul_eq_mul]⟩
  -- Step 2: `m * a ∈ ℤ` since `m * a` is a rational algebraic integer.
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : ℤ, (m : ℂ) * a = (z₂ : ℂ) := by
    have hP_ne : (P : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hP_neC : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hdiv_eq : algebraMap ℤ ℂ ((m : ℤ) * z₁) / algebraMap ℤ ℂ (P : ℤ) = (m : ℂ) * a := by
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, ← hz₁]
      field_simp [hP_neC]
    obtain ⟨z₂, hz₂⟩ : (P : ℤ) ∣ (m : ℤ) * z₁ :=
      dvd_of_isIntegral_div hP_ne
        (hdiv_eq.symm ▸ isIntegral_card_div_finrank_mul_characterPairing_truncPRegular ρ p)
    refine ⟨z₂, mul_left_cancel₀ hP_neC ?_⟩
    have hz₂C : (m : ℂ) * (z₁ : ℂ) = (P : ℂ) * (z₂ : ℂ) := by exact_mod_cast hz₂
    calc (P : ℂ) * ((m : ℂ) * a) = (m : ℂ) * ((P : ℂ) * a) := by ring
      _ = (m : ℂ) * (z₁ : ℂ) := by rw [hz₁]
      _ = (P : ℂ) * (z₂ : ℂ) := hz₂C
  -- Step 3: Bézout on `Nat.Coprime m P` yields `a ∈ ℤ`.
  obtain ⟨z, hz⟩ : ∃ z : ℤ, a = (z : ℂ) := by
    obtain ⟨u, v, huv⟩ :=
      Nat.isCoprime_iff_coprime.mpr (((hp.coprime_iff_not_dvd.mpr hdef).symm).pow_right _)
    have huvC : (u : ℂ) * (m : ℂ) + (v : ℂ) * (P : ℂ) = 1 := by exact_mod_cast huv
    refine ⟨u * z₂ + v * z₁, ?_⟩
    push_cast
    calc a = ((u : ℂ) * (m : ℂ) + (v : ℂ) * (P : ℂ)) * a := by rw [huvC, one_mul]
      _ = (u : ℂ) * ((m : ℂ) * a) + (v : ℂ) * ((P : ℂ) * a) := by ring
      _ = (u : ℂ) * (z₂ : ℂ) + (v : ℂ) * (z₁ : ℂ) := by rw [hz₂, hz₁]
  -- Step 4: Real norm-squared sum forces `z = 1` and vanishing on `p`-singular elements.
  have hmul_conj : ∀ x : G, ρ.character x * ρ.character x⁻¹ = ((‖ρ.character x‖ ^ 2 : ℝ) : ℂ) :=
    fun x ↦ by
      rw [← _root_.Representation.conj_char ρ x, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ha_eq : a = (Nat.card G : ℂ)⁻¹ * ∑ x : G, θ x * ρ.character x⁻¹ := by
    change ClassFunction.characterPairing θcf (ClassFunction.ofCharacter ρ) = _
    rw [ClassFunction.characterPairing_apply]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by rw [ClassFunction.ofCharacter_apply]
  have hz_real : (z : ℝ) =
      (Nat.card G : ℝ)⁻¹ * ∑ x : G, if ¬ p ∣ orderOf x then ‖ρ.character x‖ ^ 2 else 0 := by
    refine Complex.ofReal_injective ?_
    push_cast
    rw [← hz, ha_eq]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : ¬ p ∣ orderOf x <;> simp [θ, hx, hmul_conj x]
  have hfull_real : (Nat.card G : ℝ)⁻¹ * ∑ x : G, ‖ρ.character x‖ ^ 2 = 1 := by
    refine Complex.ofReal_injective ?_
    push_cast
    have horth := ClassFunction.characterPairing_ofCharacter_self (k := ℂ) ρ
    rw [ClassFunction.characterPairing_ofCharacter] at horth
    simpa only [hmul_conj, Complex.ofReal_pow] using horth
  have hsplit : (1 : ℝ) = (z : ℝ) +
      (Nat.card G : ℝ)⁻¹ * ∑ x : G, if p ∣ orderOf x then ‖ρ.character x‖ ^ 2 else 0 := by
    rw [hz_real, ← mul_add, ← Finset.sum_add_distrib]
    have hadd : ∀ x : G, (if ¬ p ∣ orderOf x then ‖ρ.character x‖ ^ 2 else 0) +
        (if p ∣ orderOf x then ‖ρ.character x‖ ^ 2 else 0) = ‖ρ.character x‖ ^ 2 := fun x ↦ by
      by_cases hx : p ∣ orderOf x <;> simp [hx]
    simp only [hadd, hfull_real]
  have hsing_nonneg : 0 ≤ ∑ x : G, if p ∣ orderOf x then ‖ρ.character x‖ ^ 2 else 0 :=
    Finset.sum_nonneg fun x _ ↦ by split_ifs <;> positivity
  have hz_le_one : (z : ℝ) ≤ 1 := by
    have : 0 ≤ (Nat.card G : ℝ)⁻¹ *
        ∑ x : G, if p ∣ orderOf x then ‖ρ.character x‖ ^ 2 else 0 := by positivity
    linarith
  have hz_pos : 0 < (z : ℝ) := by
    rw [hz_real]
    have h1_reg : ¬ p ∣ orderOf (1 : G) := by rw [orderOf_one]; exact hp.not_dvd_one
    have hd_pos : 0 < finrank ℂ V := Representation.IsIrreducible.finrank_pos ‹ρ.IsIrreducible›
    have h1_pos : (0 : ℝ) < if ¬ p ∣ orderOf (1 : G) then ‖ρ.character 1‖ ^ 2 else 0 := by
      rw [ite_eq_left h1_reg, ρ.char_one, Complex.norm_natCast]
      positivity
    have hsum_pos : 0 < ∑ x : G, if ¬ p ∣ orderOf x then ‖ρ.character x‖ ^ 2 else 0 :=
      lt_of_lt_of_le h1_pos (Finset.single_le_sum (f := fun x : G ↦
        if ¬ p ∣ orderOf x then ‖ρ.character x‖ ^ 2 else 0)
        (fun x _ ↦ by split_ifs <;> positivity) (Finset.mem_univ (1 : G)))
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)) hsum_pos
  have hz_eq_one : z = 1 := by
    have hz1 : 0 < z := Int.cast_pos.mp hz_pos
    have hz2 : z ≤ 1 := by exact_mod_cast hz_le_one
    omega
  have hsing_sum_zero : ∑ x : G, (if p ∣ orderOf x then ‖ρ.character x‖ ^ 2 else 0) = 0 := by
    rw [hz_eq_one, Int.cast_one] at hsplit
    have hmul0 : (Nat.card G : ℝ)⁻¹ *
        ∑ x : G, (if p ∣ orderOf x then ‖ρ.character x‖ ^ 2 else 0) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  have hg_term : (if p ∣ orderOf g then ‖ρ.character g‖ ^ 2 else 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by split_ifs <;> positivity).mp
      hsing_sum_zero g (Finset.mem_univ g)
  rw [ite_eq_left hg] at hg_term
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hg_term)

/-- **Vanishing of complex irreducible characters of `p`-defect zero**, stated via divisibility of
the degree by the `p`-part `p ^ (Nat.card G).factorization p` of `|G|`. -/
theorem character_eq_zero_of_ordProj_dvd_finrank (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    {p : ℕ} (hp : p.Prime) (hdef : p ^ (Nat.card G).factorization p ∣ finrank ℂ V)
    {g : G} (hg : p ∣ orderOf g) : ρ.character g = 0 :=
  character_eq_zero_of_not_dvd_card_div_finrank ρ hp
    ((ordProj_dvd_iff_not_dvd_div hp Nat.card_pos.ne'
      (_root_.Representation.finrank_dvd_card ρ)).mp hdef) hg

end DefectZero

end Representation

namespace FDRep

variable {G : Type u} [Group G] [Finite G]

/-- **Vanishing of complex irreducible characters of `p`-defect zero**, for a bundled
finite-dimensional complex representation. -/
theorem character_eq_zero_of_not_dvd_card_div_finrank (X : FDRep ℂ G)
    [Representation.IsIrreducible X.ρ] {p : ℕ} (hp : p.Prime)
    (hdef : ¬ p ∣ Nat.card G / Module.finrank ℂ X) {g : G} (hg : p ∣ orderOf g) :
    X.character g = 0 :=
  Representation.character_eq_zero_of_not_dvd_card_div_finrank X.ρ hp hdef hg

end FDRep

namespace CharacterTable

open TauCeti

section DefectZeroTable

variable {G : Type u} [Group G] [Finite G]

/-- **Vanishing of complex irreducible characters of `p`-defect zero**, for an enumerated row of
`TauCeti.characterTable ℂ G`. -/
theorem irreducibleCharacter_eq_zero_of_not_dvd_card_div_degree
    (i : Fin (Nat.card (ConjClasses G))) {p : ℕ} (hp : p.Prime)
    (hdef : ¬ p ∣ Nat.card G / characterDegree ℂ i) {g : G} (hg : p ∣ orderOf g) :
    irreducibleCharacter ℂ i g = 0 := by
  rw [← character_irreducibleRepresentation ℂ i]
  refine Representation.character_eq_zero_of_not_dvd_card_div_finrank
    (irreducibleRepresentation ℂ i) hp ?_ hg
  simpa using hdef

/-- **Vanishing of complex irreducible characters of `p`-defect zero**, for an enumerated row of
`TauCeti.characterTable ℂ G` whose degree is divisible by the `p`-part
`p ^ (Nat.card G).factorization p` of `|G|`. -/
theorem irreducibleCharacter_eq_zero_of_ordProj_dvd_degree
    (i : Fin (Nat.card (ConjClasses G))) {p : ℕ} (hp : p.Prime)
    (hdef : p ^ (Nat.card G).factorization p ∣ characterDegree ℂ i) {g : G} (hg : p ∣ orderOf g) :
    irreducibleCharacter ℂ i g = 0 :=
  irreducibleCharacter_eq_zero_of_not_dvd_card_div_degree i hp
    ((ordProj_dvd_iff_not_dvd_div hp Nat.card_pos.ne' (characterDegree_dvd_card ℂ i)).mp hdef) hg

end DefectZeroTable

/-! ### 3. Prime-Pair Divisibility of `|G| / χ(1)` in Finite Nonabelian Simple Groups -/

section SimpleGroup

variable {G : Type u} [Group G] [Finite G]

/-- In a finite nonabelian simple group `G`, every non-principal complex irreducible character has
degree strictly greater than `1`. -/
private lemma one_lt_characterDegree_of_ne_trivial [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G)
    {i₀ i : Fin (Nat.card (ConjClasses G))} (hi₀ : irreducibleCharacter ℂ i₀ = fun _ : G ↦ (1 : ℂ))
    (hne : i ≠ i₀) : 1 < characterDegree ℂ i := by
  have hpos : 0 < characterDegree ℂ i := characterDegree_pos ℂ i
  by_contra hle
  have hd1 : characterDegree ℂ i = 1 := by omega
  let ρ := irreducibleRepresentation ℂ i
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker with hker | hker
  · have hinj : Function.Injective ρ := (MonoidHom.ker_eq_bot_iff ρ).mp hker
    refine hnc ⟨⟨fun a b ↦ hinj ?_⟩⟩
    rw [map_mul, map_mul]
    let j₀ : Fin (characterDegree ℂ i) := ⟨0, by omega⟩
    let e : Fin (characterDegree ℂ i) → ℂ := Pi.single j₀ 1
    have huniq : ∀ j : Fin (characterDegree ℂ i), j = j₀ := fun j ↦ Fin.ext (by omega)
    have hvec : ∀ v : Fin (characterDegree ℂ i) → ℂ, v = v j₀ • e := fun v ↦ by
      ext j
      rw [huniq j]
      simp [e]
    refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
    have hfg : ∀ f g : Module.End ℂ (Fin (characterDegree ℂ i) → ℂ),
        (f * g) v j = (f e j₀ * g e j₀) * v j₀ := fun f g ↦ by
      calc (f * g) v j = f (g (v j₀ • e)) j := by rw [mul_apply_eq_comp, ← hvec v]
        _ = f (v j₀ • (g e j₀ • e)) j := by rw [map_smul, ← hvec (g e)]
        _ = (f e j₀ * g e j₀) * v j₀ := by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, huniq j]
          ring
    rw [hfg (ρ a) (ρ b), hfg (ρ b) (ρ a)]
    ring
  · obtain ⟨h, hh⟩ := exists_irreducibleCharacter_ne_characterDegree hi₀ hne
    rw [← character_irreducibleRepresentation ℂ i] at hh
    have hρh : ρ h = 1 := MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top h)
    exact hh (by
      change LinearMap.trace ℂ (Fin (characterDegree ℂ i) → ℂ) (ρ h) = _
      rw [hρh, Module.End.one_eq_id, LinearMap.trace_id, Module.finrank_fin_fun])

/-- **Prime-pair divisibility of `|G| / χ(1)` in finite nonabelian simple groups.** If `G` is a
finite nonabelian simple group and `p ≠ q` are distinct primes dividing `|G|`, then there exists a
nonlinear irreducible complex character `χ` of `G` such that `p * q ∣ |G| / χ(1)`. -/
theorem exists_irreducibleCharacter_prime_mul_prime_dvd_card_div_degree [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpG : p ∣ Nat.card G) (hqG : q ∣ Nat.card G) :
    ∃ i : Fin (Nat.card (ConjClasses G)),
      1 < characterDegree ℂ i ∧ p * q ∣ Nat.card G / characterDegree ℂ i := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpG
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q hqG
  have hmk_ne : ConjClasses.mk x ≠ ConjClasses.mk y := fun h ↦ by
    obtain ⟨c, hc⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp h
    exact hpq (by rw [← hx, ← hy, hc.orderOf_eq])
  have horth : ∑ i : Fin (Nat.card (ConjClasses G)),
      irreducibleCharacter ℂ i x * irreducibleCharacter ℂ i y⁻¹ = 0 := by
    have h := sum_characterTable_mul_characterTable_inv_of_ne (k := ℂ) hmk_ne
    simpa only [ConjClasses.inv_mk, characterTable_apply] using h
  obtain ⟨i₀, hi₀⟩ := exists_irreducibleCharacter_eq_one ℂ G
  by_contra hno
  push Not at hno
  have hzero : ∀ i ∈ Finset.univ.erase i₀,
      irreducibleCharacter ℂ i x * irreducibleCharacter ℂ i y⁻¹ = 0 := fun i hi ↦ by
    have hdeg := one_lt_characterDegree_of_ne_trivial hnc hi₀ (Finset.mem_erase.mp hi).1
    have hnot_pq := hno i hdeg
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    by_cases hp_dvd : p ∣ Nat.card G / characterDegree ℂ i
    · have hq_not : ¬ q ∣ Nat.card G / characterDegree ℂ i :=
        fun hq_dvd ↦ hnot_pq (hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd)
      have hqy : q ∣ orderOf y⁻¹ := by rw [orderOf_inv, hy]
      rw [irreducibleCharacter_eq_zero_of_not_dvd_card_div_degree i hq hq_not hqy, mul_zero]
    · have hpx : p ∣ orderOf x := by rw [hx]
      rw [irreducibleCharacter_eq_zero_of_not_dvd_card_div_degree i hp hp_dvd hpx, zero_mul]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin (Nat.card (ConjClasses G)) ↦
      irreducibleCharacter ℂ i x * irreducibleCharacter ℂ i y⁻¹)
    (Finset.mem_univ i₀)
  rw [horth, Finset.sum_eq_zero hzero, add_zero, hi₀, mul_one] at hsplit
  exact one_ne_zero hsplit

end SimpleGroup

end CharacterTable

/-! ### 4. Base Witnesses and Sharpness Counterexamples -/

namespace CharacterTable

open TauCeti

section Witnesses

private lemma dihedralGroup_three_degree_eq_one_or_two
    (i : Fin (Nat.card (ConjClasses (DihedralGroup 3)))) :
    characterDegree ℂ i = 1 ∨ characterDegree ℂ i = 2 := by
  have hsum : ∑ j : Fin (Nat.card (ConjClasses (DihedralGroup 3))),
      characterDegree ℂ j ^ 2 = 6 := by
    rw [sum_characterDegree_sq_eq_card (k := ℂ) (G := DihedralGroup 3), DihedralGroup.nat_card]
  have hle : characterDegree ℂ i ^ 2 ≤ 6 :=
    hsum ▸ Finset.single_le_sum (f := fun j ↦ characterDegree ℂ j ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hpos : 0 < characterDegree ℂ i := characterDegree_pos ℂ i
  have : characterDegree ℂ i ≤ 2 := by nlinarith
  omega

/-- Concrete base witness on `DihedralGroup 3`: the nonabelian group `D₃` of order `6` has a
complex irreducible character of degree `2` (hence of `2`-defect zero, since `2 ∤ 6 / 2 = 3`), and
that character vanishes on every reflection `DihedralGroup.sr j`. -/
theorem exists_defectZero_two_irreducibleCharacter_dihedralGroup_three :
    ∃ i : Fin (Nat.card (ConjClasses (DihedralGroup 3))),
      characterDegree ℂ i = 2 ∧
        ¬ 2 ∣ Nat.card (DihedralGroup 3) / characterDegree ℂ i ∧
        ∀ j : ZMod 3, irreducibleCharacter ℂ i (DihedralGroup.sr j) = 0 := by
  classical
  let _ : Fintype (ConjClasses (DihedralGroup 3)) := Fintype.ofFinite _
  have hcard : Nat.card (DihedralGroup 3) = 6 := DihedralGroup.nat_card
  have hsum : ∑ i : Fin (Nat.card (ConjClasses (DihedralGroup 3))),
      characterDegree ℂ i ^ 2 = 6 := by
    rw [sum_characterDegree_sq_eq_card (k := ℂ) (G := DihedralGroup 3), hcard]
  have hnot_inj : ¬ Function.Injective (ConjClasses.mk : DihedralGroup 3 → _) := fun hinj ↦ by
    have hconj : IsConj (DihedralGroup.sr (0 : ZMod 3)) (DihedralGroup.sr (1 : ZMod 3)) := by
      refine isConj_iff.mpr ⟨DihedralGroup.r 1, ?_⟩
      have hinv : (DihedralGroup.r (1 : ZMod 3))⁻¹ = DihedralGroup.r (-1) := rfl
      rw [hinv, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
      congr 1
    exact absurd (DihedralGroup.sr.inj (hinj (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj)))
      (by decide)
  obtain ⟨i, hi⟩ : ∃ i : Fin (Nat.card (ConjClasses (DihedralGroup 3))),
      characterDegree ℂ i = 2 := by
    by_contra hall
    push Not at hall
    have hall1 : ∀ i, characterDegree ℂ i = 1 := fun i ↦
      (dihedralGroup_three_degree_eq_one_or_two i).resolve_right (hall i)
    have hcl : Nat.card (ConjClasses (DihedralGroup 3)) = 6 := by simpa [hall1] using hsum
    exact hnot_inj ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨ConjClasses.mk_surjective, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hcl]⟩).1
  have hdef : ¬ 2 ∣ Nat.card (DihedralGroup 3) / characterDegree ℂ i := by rw [hi, hcard]; decide
  refine ⟨i, hi, hdef, fun j ↦
    irreducibleCharacter_eq_zero_of_not_dvd_card_div_degree i Nat.prime_two hdef
      (by rw [DihedralGroup.orderOf_sr])⟩

/-- Sharpness counterexample for
`CharacterTable.exists_irreducibleCharacter_prime_mul_prime_dvd_card_div_degree` on the non-simple
nonabelian group `DihedralGroup 3` of order `6 = 2 * 3`: both `2` and `3` divide `|D₃|`, yet every
nonlinear complex irreducible character of `D₃` has degree `2`, so `2 * 3 ∤ 6 / 2 = 3`. -/
theorem not_exists_irreducibleCharacter_two_mul_three_dvd_dihedralGroup_three :
    ¬ IsMulCommutative (DihedralGroup 3) ∧
      2 ∣ Nat.card (DihedralGroup 3) ∧
      3 ∣ Nat.card (DihedralGroup 3) ∧
      ¬ ∃ i : Fin (Nat.card (ConjClasses (DihedralGroup 3))),
        1 < characterDegree ℂ i ∧ 2 * 3 ∣ Nat.card (DihedralGroup 3) / characterDegree ℂ i := by
  have hcard : Nat.card (DihedralGroup 3) = 6 := DihedralGroup.nat_card
  have hnc : ¬ IsMulCommutative (DihedralGroup 3) := fun hc ↦ by
    have hcomm := hc.is_comm.comm (DihedralGroup.r (1 : ZMod 3)) (DihedralGroup.sr (0 : ZMod 3))
    rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hcomm
    exact absurd (DihedralGroup.sr.inj hcomm) (by decide)
  refine ⟨hnc, by rw [hcard]; decide, by rw [hcard]; decide, ?_⟩
  rintro ⟨i, hgt, hdvd⟩
  rcases dihedralGroup_three_degree_eq_one_or_two i with h1 | h2
  · omega
  · rw [h2, hcard] at hdvd
    exact absurd hdvd (by decide)

/-- Non-vacuity witness for
`CharacterTable.exists_irreducibleCharacter_prime_mul_prime_dvd_card_div_degree` on the finite
nonabelian simple group `alternatingGroup (Fin 5)` of order `60`: there exists a nonlinear complex
irreducible character `χ` of `A₅` with `2 * 3 ∣ |A₅| / χ(1)`. -/
theorem exists_irreducibleCharacter_six_dvd_card_div_degree_alternating_five :
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
      ¬ IsMulCommutative (alternatingGroup (Fin 5)) ∧
      ∃ i : Fin (Nat.card (ConjClasses (alternatingGroup (Fin 5)))),
        1 < characterDegree ℂ i ∧
          2 * 3 ∣ Nat.card (alternatingGroup (Fin 5)) / characterDegree ℂ i := by
  have hsimp : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hnc : ¬ IsMulCommutative (alternatingGroup (Fin 5)) := fun hc ↦ by
    let a : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
    let b : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 3
    have ha : a ∈ alternatingGroup (Fin 5) := by simp [a, Equiv.Perm.mem_alternatingGroup]
    have hb : b ∈ alternatingGroup (Fin 5) := by simp [b, Equiv.Perm.mem_alternatingGroup]
    have hcomm := congrArg Subtype.val (hc.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
    have h0 : (((Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2) *
        (Equiv.swap 0 1 * Equiv.swap 1 3) : Equiv.Perm (Fin 5)) 0) =
        (((Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 3) *
          (Equiv.swap 0 1 * Equiv.swap 1 2) : Equiv.Perm (Fin 5)) 0) :=
      congrArg (fun σ : Equiv.Perm (Fin 5) ↦ σ 0) hcomm
    exact absurd h0 (by decide)
  refine ⟨hsimp, hnc, exists_irreducibleCharacter_prime_mul_prime_dvd_card_div_degree hnc
    Nat.prime_two Nat.prime_three (by decide) (by rw [hcard]; decide) (by rw [hcard]; decide)⟩

end Witnesses

end CharacterTable

namespace Representation

/-- Sharpness counterexample for `p`-defect-zero vanishing on `Multiplicative (ZMod 2)`: the
trivial representation is irreducible and the generator `g` has order `2`, yet `2 ∣ |G| / 1 = 2`
and the character takes value `1 ≠ 0` at `g`. -/
theorem exists_not_character_eq_zero_of_dvd_card_div_finrank :
    ∃ (ρ : Representation ℂ (Multiplicative (ZMod 2)) ℂ) (g : Multiplicative (ZMod 2)),
      ρ.IsIrreducible ∧ 2 ∣ orderOf g ∧
        2 ∣ Nat.card (Multiplicative (ZMod 2)) / Module.finrank ℂ ℂ ∧
        ρ.character g ≠ 0 := by
  let G := Multiplicative (ZMod 2)
  let ρ : Representation ℂ G ℂ := Representation.trivial ℂ G ℂ
  let g : G := Multiplicative.ofAdd (1 : ZMod 2)
  refine ⟨ρ, g, inferInstance, ?_, ?_, ?_⟩
  · have hord : orderOf g = 2 := by
      rw [orderOf_eq_iff (by decide)]
      refine ⟨by change Multiplicative.ofAdd (2 • (1 : ZMod 2)) = Multiplicative.ofAdd 0; decide,
        fun m hm hm0 ↦ ?_⟩
      have hm1 : m = 1 := by omega
      subst hm1
      change Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd (0 : ZMod 2)
      decide
    rw [hord]
  · rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, Module.finrank_self]
  · rw [show ρ.character g = (Module.finrank ℂ ℂ : ℂ) from Representation.char_trivial g]
    simp

end Representation
