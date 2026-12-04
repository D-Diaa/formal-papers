module

public import PaperLib.LinearAlgebra.QuadraticForm.FiniteFieldCounting
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Tactic.LinearCombination

/-!
# Hamming-Weight Enumeration of Quadratic Forms over Finite Fields

Characteristic-free exact Hamming-weight distribution of quadratic forms
`Q : QuadraticForm F (Fin m → F)` over an arbitrary finite field `F` (`q = Fintype.card F`,
covering both `char F = 2` and odd characteristic), together with explicit weight distributions
on `Fin 2 → ZMod 2` and `Fin 2 → ZMod 3`.

## Main declarations

- `QuadraticForm.card_quadraticForm_hammingNorm_eq`: complete Hamming-weight distribution of
  `QuadraticForm F (Fin m → F)` over any finite field `F`, partitioning forms into zero (`1`),
  midpoint `q ^ m - q ^ (m - 1)` (`quadFormMidpointCount q m`), and signed off-midpoint weights
  `q ^ m - q ^ (m - 1) ∓ (q - 1) * q ^ (m - j - 1)` (`quadFormOffMidpointCount q m j (±1)`).
- `QuadraticForm.card_quadraticForm_hammingNorm_zmod_two`,
  `QuadraticForm.card_quadraticForm_hammingNorm_zmod_three`: explicit weight distributions on
  `Fin 2 → ZMod 2` and `Fin 2 → ZMod 3`.
-/

public section

open Finset

namespace QuadraticForm

private lemma isEvenSignedForm_pos {F : Type*} [Field F] [Fintype F] {m j : ℕ} {τ : ℤ}
    {Q : QuadraticForm F (Fin m → F)} (h : IsEvenSignedForm τ j Q) : 1 ≤ j :=
  ((isEvenSignedForm_iff τ j Q).mp h).1

private lemma isEvenSignedForm_sgn {F : Type*} [Field F] [Fintype F] {m j : ℕ} {τ : ℤ}
    {Q : QuadraticForm F (Fin m → F)} (h : IsEvenSignedForm τ j Q) : τ = 1 ∨ τ = -1 :=
  ((isEvenSignedForm_iff τ j Q).mp h).2.1

private lemma hammingNorm_eq_zero_iff_quadForm_eq_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (Q : QuadraticForm F (Fin m → F)) :
    hammingNorm (Q : (Fin m → F) → F) = 0 ↔ Q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [hammingNorm]⟩
  ext x
  by_contra hne
  have hpos : 0 < hammingNorm (Q : (Fin m → F) → F) :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  omega

private lemma signed_weight_shift_lt {q m j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (h2j : 2 * j ≤ m) :
    (q - 1) * q ^ (m - j - 1) < q ^ (m - 1) := by
  have hm2 : 2 ≤ m := by omega
  have hle : m - j - 1 ≤ m - 2 := by omega
  have h1 : (q - 1) * q ^ (m - j - 1) ≤ (q - 1) * q ^ (m - 2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hle)
  have h2 : (q - 1) * q ^ (m - 2) = q ^ (m - 1) - q ^ (m - 2) := by
    rw [Nat.sub_mul, one_mul, ← pow_succ', show m - 2 + 1 = m - 1 by omega]
  have hpos : 0 < q ^ (m - 2) := pow_pos (by omega) _
  have hle2 : q ^ (m - 2) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private lemma hammingNorm_eq_midpoint_of_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m ℓ : ℕ} {Q : QuadraticForm F (Fin m → F)} (hr : quadRank Q = 2 * ℓ + 1) :
    hammingNorm (Q : (Fin m → F) → F) = Fintype.card F ^ m - Fintype.card F ^ (m - 1) := by
  have hz := natCard_zero_eq_of_quadRank_odd hr
  have hadd := hammingNorm_add_natCard_zero Q
  rw [hz] at hadd; omega

private lemma hammingNorm_eq_of_isEvenSignedForm {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m j : ℕ} {τ : ℤ} {Q : QuadraticForm F (Fin m → F)} (hE : IsEvenSignedForm τ j Q) :
    hammingNorm (Q : (Fin m → F) → F) =
      if τ = 1 then
        Fintype.card F ^ m - Fintype.card F ^ (m - 1) -
          (Fintype.card F - 1) * Fintype.card F ^ (m - j - 1)
      else
        Fintype.card F ^ m - Fintype.card F ^ (m - 1) +
          (Fintype.card F - 1) * Fintype.card F ^ (m - j - 1) := by
  obtain ⟨hj1, hτ, hr, hz, _⟩ := (isEvenSignedForm_iff τ j Q).mp hE
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h2j : 2 * j ≤ m := by
    have := quadRank_le_finrank Q; rw [Module.finrank_fin_fun, hr] at this; exact this
  have hadd : (hammingNorm (Q : (Fin m → F) → F) : ℤ) +
      (Nat.card {x : Fin m → F // Q x = 0} : ℤ) = (Fintype.card F : ℤ) ^ m := by
    exact_mod_cast hammingNorm_add_natCard_zero Q
  have hm1 : 1 ≤ m := by omega
  have hpow_le1 : Fintype.card F ^ (m - 1) ≤ Fintype.card F ^ m :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hshift := signed_weight_shift_lt hq hj1 h2j
  have hpow_le2 : (Fintype.card F - 1) * Fintype.card F ^ (m - j - 1) ≤
      Fintype.card F ^ m - Fintype.card F ^ (m - 1) := by
    have hmul : Fintype.card F ^ (m - 1) ≤ Fintype.card F ^ m - Fintype.card F ^ (m - 1) := by
      have : 2 * Fintype.card F ^ (m - 1) ≤ Fintype.card F * Fintype.card F ^ (m - 1) :=
        Nat.mul_le_mul_right _ hq
      rw [← pow_succ', Nat.sub_add_cancel hm1] at this; omega
    omega
  rcases hτ with rfl | rfl
  · simp only [↓reduceIte]
    have hZ : (hammingNorm (Q : (Fin m → F) → F) : ℤ) =
        ((Fintype.card F ^ m - Fintype.card F ^ (m - 1) -
          (Fintype.card F - 1) * Fintype.card F ^ (m - j - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hpow_le2, Nat.cast_sub hpow_le1, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; linear_combination hadd - hz
    exact_mod_cast hZ
  · simp only [show ((-1 : ℤ) = 1) ↔ False by decide, ↓reduceIte]
    have hZ : (hammingNorm (Q : (Fin m → F) → F) : ℤ) =
        ((Fintype.card F ^ m - Fintype.card F ^ (m - 1) +
          (Fintype.card F - 1) * Fintype.card F ^ (m - j - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hpow_le1, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; linear_combination hadd - hz
    exact_mod_cast hZ

private lemma offMidpoint_weights_inj {q m j₁ j₂ : ℕ} (hq : 2 ≤ q) (hj₁ : 1 ≤ j₁)
    (h2j₁ : 2 * j₁ ≤ m) (hj₂ : 1 ≤ j₂) (h2j₂ : 2 * j₂ ≤ m) :
    let mid := q ^ m - q ^ (m - 1)
    let d := fun j ↦ (q - 1) * q ^ (m - j - 1)
    0 < mid - d j₁ ∧ mid - d j₁ < mid ∧ mid < mid + d j₁ ∧
      (mid - d j₁ = mid - d j₂ → j₁ = j₂) ∧ (mid + d j₁ = mid + d j₂ → j₁ = j₂) ∧
      mid - d j₁ ≠ mid + d j₂ := by
  intro mid d
  have hm1 : 1 ≤ m := by omega
  have h1 : d j₁ < q ^ (m - 1) := signed_weight_shift_lt hq hj₁ h2j₁
  have h2 : d j₂ < q ^ (m - 1) := signed_weight_shift_lt hq hj₂ h2j₂
  have hmid_ge : q ^ (m - 1) ≤ mid := by
    have : 2 * q ^ (m - 1) ≤ q * q ^ (m - 1) := Nat.mul_le_mul_right _ hq
    rw [← pow_succ', Nat.sub_add_cancel hm1] at this; dsimp [mid]; omega
  have hd1_pos : 0 < d j₁ := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hd2_pos : 0 < d j₂ := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hd_inj : d j₁ = d j₂ → j₁ = j₂ := fun heq ↦ by
    have hp : q ^ (m - j₁ - 1) = q ^ (m - j₂ - 1) :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) heq
    have hexp : m - j₁ - 1 = m - j₂ - 1 := Nat.pow_right_injective hq hp
    omega
  refine ⟨by omega, by omega, by omega, fun heq ↦ hd_inj (by omega),
    fun heq ↦ hd_inj (by omega), by omega⟩

/-- Complete Hamming-weight distribution of `QuadraticForm F (Fin m → F)` over an arbitrary finite
field `F` (`q = Fintype.card F`), partitioning all forms into zero (`1`), midpoint
`q ^ m - q ^ (m - 1)` (`quadFormMidpointCount q m`), and signed off-midpoint weights
`q ^ m - q ^ (m - 1) ∓ (q - 1) * q ^ (m - j - 1)` (`quadFormOffMidpointCount q m j (±1)`). -/
theorem card_quadraticForm_hammingNorm_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m w : ℕ) :
    let q := Fintype.card F
    Nat.card {Q : QuadraticForm F (Fin m → F) // hammingNorm (Q : (Fin m → F) → F) = w} =
      if w = 0 then 1
      else if 1 ≤ m ∧ w = q ^ m - q ^ (m - 1) then quadFormMidpointCount q m
      else ∑ j ∈ Finset.Icc 1 (m / 2),
        ((if w = q ^ m - q ^ (m - 1) - (q - 1) * q ^ (m - j - 1) then
            quadFormOffMidpointCount q m j 1 else 0) +
         (if w = q ^ m - q ^ (m - 1) + (q - 1) * q ^ (m - j - 1) then
            quadFormOffMidpointCount q m j (-1) else 0)) := by
  classical
  intro q
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hclass := quadraticForm_finiteField_trichotomy F m
  by_cases hw0 : w = 0
  · subst hw0
    have heq : {Q : QuadraticForm F (Fin m → F) // hammingNorm (Q : (Fin m → F) → F) = 0} ≃
        {Q : QuadraticForm F (Fin m → F) // Q = 0} :=
      Equiv.subtypeEquivRight fun Q ↦ hammingNorm_eq_zero_iff_quadForm_eq_zero Q
    have _ : Unique {Q : QuadraticForm F (Fin m → F) // Q = 0} :=
      { default := ⟨0, rfl⟩
        uniq := fun ⟨_, h⟩ ↦ Subtype.ext h }
    rw [Nat.card_congr heq, Nat.card_unique]
    simp
  · simp only [hw0, ↓reduceIte]
    by_cases hmid : 1 ≤ m ∧ w = q ^ m - q ^ (m - 1)
    · rw [ite_eq_left hmid]
      have hset : (Finset.univ.filter fun Q : QuadraticForm F (Fin m → F) ↦
            hammingNorm (Q : (Fin m → F) → F) = w) =
          (Finset.range ((m + 1) / 2)).biUnion fun ℓ ↦
            Finset.univ.filter fun Q : QuadraticForm F (Fin m → F) ↦ quadRank Q = 2 * ℓ + 1 := by
        ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
        refine ⟨fun hwQ ↦ ?_, fun ⟨ℓ, _, hr⟩ ↦ hmid.2 ▸ hammingNorm_eq_midpoint_of_odd hr⟩
        rcases hclass Q with rfl | ⟨ℓ, hℓm, hr, _⟩ | ⟨τ, j, h2j, hE⟩
        · simp [hammingNorm] at hwQ; exact absurd hwQ.symm hw0
        · exact ⟨ℓ, by omega, hr⟩
        · have hw' := hammingNorm_eq_of_isEvenSignedForm hE
          have hj1 := isEvenSignedForm_pos hE
          have hinj := offMidpoint_weights_inj (m := m) hq hj1 h2j hj1 h2j
          dsimp only [q] at hmid hinj
          rcases isEvenSignedForm_sgn hE with rfl | rfl <;> simp only [↓reduceIte,
            show ((-1 : ℤ) = 1) ↔ False by decide] at hw' <;> omega
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, Finset.card_biUnion
        (fun ℓ₁ _ ℓ₂ _ hne ↦ Finset.disjoint_left.mpr fun Q h1 h2 ↦ hne (by
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega)), quadFormMidpointCount_def]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_quadraticForm_quadRank_odd_eq F m ℓ
    · rw [ite_eq_right hmid]
      by_cases hex1 : ∃ j ∈ Finset.Icc 1 (m / 2),
          w = q ^ m - q ^ (m - 1) - (q - 1) * q ^ (m - j - 1)
      · obtain ⟨j₀, hj₀, rfl⟩ := hex1
        obtain ⟨hj₀1, hj₀m⟩ := Finset.mem_Icc.mp hj₀
        have heq : {Q : QuadraticForm F (Fin m → F) //
            hammingNorm (Q : (Fin m → F) → F) =
              q ^ m - q ^ (m - 1) - (q - 1) * q ^ (m - j₀ - 1)} ≃
            {Q : QuadraticForm F (Fin m → F) // IsEvenSignedForm 1 j₀ Q} :=
          Equiv.subtypeEquivRight fun Q ↦ by
            refine ⟨fun hwQ ↦ ?_, fun hE ↦ by simpa using hammingNorm_eq_of_isEvenSignedForm hE⟩
            rcases hclass Q with rfl | ⟨ℓ, hℓm, hr, _⟩ | ⟨τ, j, h2j, hE⟩
            · simp [hammingNorm] at hwQ; exact absurd hwQ.symm hw0
            · rw [hammingNorm_eq_midpoint_of_odd hr] at hwQ
              have hlt := (offMidpoint_weights_inj (m := m) hq hj₀1 (by omega) hj₀1 (by omega)).2.1
              dsimp only [q] at hwQ hlt; omega
            · have hw' := hammingNorm_eq_of_isEvenSignedForm hE
              have hinj :=
                offMidpoint_weights_inj (m := m) hq hj₀1 (by omega) (isEvenSignedForm_pos hE) h2j
              rcases isEvenSignedForm_sgn hE with rfl | rfl
              · simp only [↓reduceIte] at hw'
                obtain rfl := hinj.2.2.2.1 (hwQ.symm.trans hw'); exact hE
              · simp only [show ((-1 : ℤ) = 1) ↔ False by decide, ↓reduceIte] at hw'
                exact absurd (hwQ.symm.trans hw') hinj.2.2.2.2.2
        rw [Nat.card_congr heq, card_quadraticForm_isEvenSignedForm_eq F m j₀ (Or.inl rfl)]
        rw [Finset.sum_eq_single j₀]
        · have hinj := offMidpoint_weights_inj (m := m) hq hj₀1 (by omega) hj₀1 (by omega)
          simp [hinj.2.2.2.2.2, q]
        · intro j hj hne
          obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
          have hinj := offMidpoint_weights_inj (m := m) hq hj₀1 (by omega) hj1 (by omega)
          have hne_sub : q ^ m - q ^ (m - 1) - (q - 1) * q ^ (m - j₀ - 1) ≠
              q ^ m - q ^ (m - 1) - (q - 1) * q ^ (m - j - 1) :=
            fun h ↦ hne (hinj.2.2.2.1 h).symm
          rw [ite_eq_right hne_sub, ite_eq_right hinj.2.2.2.2.2, add_zero]
        · intro hnot; exact absurd hj₀ hnot
      · by_cases hex2 : ∃ j ∈ Finset.Icc 1 (m / 2),
            w = q ^ m - q ^ (m - 1) + (q - 1) * q ^ (m - j - 1)
        · obtain ⟨j₀, hj₀, rfl⟩ := hex2
          obtain ⟨hj₀1, hj₀m⟩ := Finset.mem_Icc.mp hj₀
          have heq : {Q : QuadraticForm F (Fin m → F) //
              hammingNorm (Q : (Fin m → F) → F) =
                q ^ m - q ^ (m - 1) + (q - 1) * q ^ (m - j₀ - 1)} ≃
              {Q : QuadraticForm F (Fin m → F) // IsEvenSignedForm (-1) j₀ Q} :=
            Equiv.subtypeEquivRight fun Q ↦ by
              refine ⟨fun hwQ ↦ ?_,
                fun hE ↦ by simpa using hammingNorm_eq_of_isEvenSignedForm hE⟩
              rcases hclass Q with rfl | ⟨ℓ, hℓm, hr, _⟩ | ⟨τ, j, h2j, hE⟩
              · simp [hammingNorm] at hwQ; exact absurd hwQ.symm hw0
              · rw [hammingNorm_eq_midpoint_of_odd hr] at hwQ
                have hlt :=
                  (offMidpoint_weights_inj (m := m) hq hj₀1 (by omega) hj₀1 (by omega)).2.2.1
                dsimp only [q] at hwQ hlt; omega
              · have hw' := hammingNorm_eq_of_isEvenSignedForm hE
                have hinj :=
                  offMidpoint_weights_inj (m := m) hq (isEvenSignedForm_pos hE) h2j hj₀1 (by omega)
                rcases isEvenSignedForm_sgn hE with rfl | rfl
                · simp only [↓reduceIte] at hw'
                  exact absurd (hw'.symm.trans hwQ) hinj.2.2.2.2.2
                · simp only [show ((-1 : ℤ) = 1) ↔ False by decide, ↓reduceIte] at hw'
                  obtain rfl := hinj.2.2.2.2.1 (hw'.symm.trans hwQ); exact hE
          rw [Nat.card_congr heq, card_quadraticForm_isEvenSignedForm_eq F m j₀ (Or.inr rfl)]
          rw [Finset.sum_eq_single j₀]
          · have hinj := offMidpoint_weights_inj (m := m) hq hj₀1 (by omega) hj₀1 (by omega)
            simp [hinj.2.2.2.2.2.symm, q]
          · intro j hj hne
            obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
            have hinj := offMidpoint_weights_inj (m := m) hq hj1 (by omega) hj₀1 (by omega)
            have hne_add : q ^ m - q ^ (m - 1) + (q - 1) * q ^ (m - j₀ - 1) ≠
                q ^ m - q ^ (m - 1) + (q - 1) * q ^ (m - j - 1) :=
              fun h ↦ hne (hinj.2.2.2.2.1 h.symm)
            rw [ite_eq_right hinj.2.2.2.2.2.symm, ite_eq_right hne_add, add_zero]
          · intro hnot; exact absurd hj₀ hnot
        · push Not at hex1 hex2
          have h0 : IsEmpty {Q : QuadraticForm F (Fin m → F) //
              hammingNorm (Q : (Fin m → F) → F) = w} := ⟨fun ⟨Q, hwQ⟩ ↦ by
            rcases hclass Q with rfl | ⟨ℓ, hℓm, hr, _⟩ | ⟨τ, j, h2j, hE⟩
            · exact hw0 (by simpa [hammingNorm] using hwQ.symm)
            · exact hmid ⟨by omega, hwQ.symm.trans (hammingNorm_eq_midpoint_of_odd hr)⟩
            · have hw' := hwQ.symm.trans (hammingNorm_eq_of_isEvenSignedForm hE)
              have hjmem : j ∈ Finset.Icc 1 (m / 2) :=
                Finset.mem_Icc.mpr ⟨isEvenSignedForm_pos hE, by omega⟩
              rcases isEvenSignedForm_sgn hE with rfl | rfl
              · exact hex1 j hjmem (by simpa using hw')
              · exact hex2 j hjmem (by simpa [show ((-1 : ℤ) = 1) ↔ False by decide] using hw')⟩
          rw [Nat.card_eq_zero.mpr (Or.inl h0)]
          symm; refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [hex1 j hj, hex2 j hj, ↓reduceIte, add_zero]

/-- Explicit Hamming-weight distribution of quadratic forms on `Fin 2 → ZMod 2`: counts
`(1, 3, 3, 1)` at weights `(0, 1, 2, 3)`, summing to `8 = 2 ^ 3`. -/
theorem card_quadraticForm_hammingNorm_zmod_two :
    Nat.card {Q : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) //
        hammingNorm (Q : (Fin 2 → ZMod 2) → ZMod 2) = 0} = 1 ∧
      Nat.card {Q : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) //
        hammingNorm (Q : (Fin 2 → ZMod 2) → ZMod 2) = 1} = 3 ∧
      Nat.card {Q : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) //
        hammingNorm (Q : (Fin 2 → ZMod 2) → ZMod 2) = 2} = 3 ∧
      Nat.card {Q : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) //
        hammingNorm (Q : (Fin 2 → ZMod 2) → ZMod 2) = 3} = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_quadraticForm_hammingNorm_eq (ZMod 2) 2]
    norm_num [ZMod.card, quadFormMidpointCount_def, quadFormOddRankCount_def,
      quadFormOffMidpointCount_def]
  · rw [card_quadraticForm_hammingNorm_eq (ZMod 2) 2]
    norm_num [ZMod.card, quadFormMidpointCount_def, quadFormOddRankCount_def,
      quadFormOffMidpointCount_def]
    decide
  · rw [card_quadraticForm_hammingNorm_eq (ZMod 2) 2]
    norm_num [ZMod.card, quadFormMidpointCount_def, quadFormOddRankCount_def,
      quadFormOffMidpointCount_def]
  · rw [card_quadraticForm_hammingNorm_eq (ZMod 2) 2]
    norm_num [ZMod.card, quadFormMidpointCount_def, quadFormOddRankCount_def,
      quadFormOffMidpointCount_def]
    decide

/-- Explicit Hamming-weight distribution of quadratic forms on `Fin 2 → ZMod 3`: counts
`(1, 12, 8, 6)` at weights `(0, 4, 6, 8)`, summing to `27 = 3 ^ 3`. -/
theorem card_quadraticForm_hammingNorm_zmod_three :
    Nat.card {Q : QuadraticForm (ZMod 3) (Fin 2 → ZMod 3) //
        hammingNorm (Q : (Fin 2 → ZMod 3) → ZMod 3) = 0} = 1 ∧
      Nat.card {Q : QuadraticForm (ZMod 3) (Fin 2 → ZMod 3) //
        hammingNorm (Q : (Fin 2 → ZMod 3) → ZMod 3) = 4} = 12 ∧
      Nat.card {Q : QuadraticForm (ZMod 3) (Fin 2 → ZMod 3) //
        hammingNorm (Q : (Fin 2 → ZMod 3) → ZMod 3) = 6} = 8 ∧
      Nat.card {Q : QuadraticForm (ZMod 3) (Fin 2 → ZMod 3) //
        hammingNorm (Q : (Fin 2 → ZMod 3) → ZMod 3) = 8} = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_quadraticForm_hammingNorm_eq (ZMod 3) 2]
    norm_num [ZMod.card, quadFormMidpointCount_def, quadFormOddRankCount_def,
      quadFormOffMidpointCount_def]
  · rw [card_quadraticForm_hammingNorm_eq (ZMod 3) 2]
    norm_num [ZMod.card, quadFormMidpointCount_def, quadFormOddRankCount_def,
      quadFormOffMidpointCount_def]
    decide
  · rw [card_quadraticForm_hammingNorm_eq (ZMod 3) 2]
    norm_num [ZMod.card, quadFormMidpointCount_def, quadFormOddRankCount_def,
      quadFormOffMidpointCount_def]
  · rw [card_quadraticForm_hammingNorm_eq (ZMod 3) 2]
    norm_num [ZMod.card, quadFormMidpointCount_def, quadFormOddRankCount_def,
      quadFormOffMidpointCount_def]
    decide

end QuadraticForm
