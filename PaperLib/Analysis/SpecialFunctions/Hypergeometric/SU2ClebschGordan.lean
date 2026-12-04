/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ThomaeClebschGordan

/-!
# Doubled-Spin `SU(2)` Clebsch–Gordan Coefficients, Hypergeometric Forms, and Three-Term Recurrences

This module develops the classical `SU(2)` Clebsch–Gordan coupling coefficients
`Hypergeometric.su2ClebschGordan` indexed by doubled integers `(ta, tb, tc, tal, tbe, tga) =
(2a, 2b, 2c, 2α, 2β, 2γ)` so integer and half-integer spins are unified without fractional indices:

1. **Definition, selection-rule vanishing, and swap-negation symmetry** (`ValidSU2ClebschGordan`,
   `su2ClebschGordan`, `su2ClebschGordanStep`, `su2ClebschGordan_eq_zero_of_not_valid`,
   `su2ClebschGordan_swap_neg`).
2. **Terminating `₃F₂(1)` representations** (`su2ClebschGordan_eq_terminatingGeneralized` and
   Thomae-dual `su2ClebschGordan_eq_terminatingGeneralized_thomae`).
3. **Unconditional ladder, Kibler `(tα, tβ)`, and coupled-spin `(tc ± 2)` three-term recurrences**
   (`su2ClebschGordan_ladder_minus`, `su2ClebschGordan_ladder_plus`,
   `su2ClebschGordan_kibler_threeTerm`, `su2ClebschGordan_cStep_threeTerm`) and **spin-`1/2` singlet
   witness** (`su2ClebschGordan_singlet_witness`).

## Main declarations

* `Hypergeometric.ValidSU2ClebschGordan`, `Hypergeometric.su2ClebschGordan`,
  `Hypergeometric.su2ClebschGordanStep`.
* `Hypergeometric.su2ClebschGordan_eq_zero_of_not_valid`,
  `Hypergeometric.su2ClebschGordan_swap_neg`,
  `Hypergeometric.su2ClebschGordan_eq_terminatingGeneralized`,
  `Hypergeometric.su2ClebschGordan_eq_terminatingGeneralized_thomae`.
* `Hypergeometric.su2ClebschGordan_ladder_minus`, `Hypergeometric.su2ClebschGordan_ladder_plus`,
  `Hypergeometric.su2ClebschGordan_kibler_threeTerm`,
  `Hypergeometric.su2ClebschGordan_cStep_threeTerm`,
  `Hypergeometric.su2ClebschGordan_singlet_witness`.
-/

@[expose] public section
noncomputable section

namespace Hypergeometric

open Finset Polynomial
open scoped Nat

/-! ### 1. Definition, Selection Rules, and Swap-Negation Symmetry -/

/-- Selection rules and triangle/projection inequalities for doubled-spin `SU(2)` Clebsch–Gordan
parameters `(ta, tb, tc, tal, tbe, tga) = (2a, 2b, 2c, 2α, 2β, 2γ)`. -/
def ValidSU2ClebschGordan (ta tb tc tal tbe tga : ℤ) : Prop :=
  0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
    Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧
    tal + tbe = tga ∧
    |tal| ≤ ta ∧ |tbe| ≤ tb ∧ |tga| ≤ tc ∧
    tc ≤ ta + tb ∧ tb ≤ ta + tc ∧ ta ≤ tb + tc

/-- Real `SU(2)` Clebsch–Gordan coupling coefficient `C^{c, γ}_{a, α; b, β}` indexed by doubled
integers `(ta, tb, tc, tal, tbe, tga) = (2a, 2b, 2c, 2α, 2β, 2γ)` via Racah's closed formula. -/
def su2ClebschGordan (ta tb tc tal tbe tga : ℤ) : ℝ :=
  if 0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
      Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧
      tal + tbe = tga then
    let A := (ta + tb - tc) / 2
    let B := (ta - tal) / 2
    let C := (tb + tbe) / 2
    let D := (tc - tb + tal) / 2
    let E := (tc - ta - tbe) / 2
    Real.sqrt ((((tc + 1 : ℝ) * (A.toNat ! : ℝ) * ((B + D).toNat ! : ℝ) *
          ((C + E).toNat ! : ℝ)) / ((A + B + C + D + E + 1).toNat ! : ℝ)) *
        ((A + D).toNat ! : ℝ) * (B.toNat ! : ℝ) * (C.toNat ! : ℝ) *
        ((A + E).toNat ! : ℝ) * ((C + D).toNat ! : ℝ) * ((B + E).toNat ! : ℝ)) *
      racahSum A B C D E
  else 0

/-- Definitional expansion of `Hypergeometric.su2ClebschGordan`. -/
theorem su2ClebschGordan_def (ta tb tc tal tbe tga : ℤ) :
    su2ClebschGordan ta tb tc tal tbe tga =
      if 0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
          Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧
          tal + tbe = tga then
        let A := (ta + tb - tc) / 2
        let B := (ta - tal) / 2
        let C := (tb + tbe) / 2
        let D := (tc - tb + tal) / 2
        let E := (tc - ta - tbe) / 2
        Real.sqrt ((((tc + 1 : ℝ) * (A.toNat ! : ℝ) * ((B + D).toNat ! : ℝ) *
              ((C + E).toNat ! : ℝ)) / ((A + B + C + D + E + 1).toNat ! : ℝ)) *
            ((A + D).toNat ! : ℝ) * (B.toNat ! : ℝ) * (C.toNat ! : ℝ) *
            ((A + E).toNat ! : ℝ) * ((C + D).toNat ! : ℝ) * ((B + E).toNat ! : ℝ)) *
          racahSum A B C D E
      else 0 :=
  rfl

/-- Coupled-spin off-diagonal step weight `S(t)` for the `(tc ± 2)` three-term recurrence of
`Hypergeometric.su2ClebschGordan`. -/
def su2ClebschGordanStep (ta tb tga t : ℤ) : ℝ :=
  if t ≤ 1 then 0
  else Real.sqrt ((((t ^ 2 - (ta - tb) ^ 2) * ((ta + tb + 2) ^ 2 - t ^ 2) *
    (t ^ 2 - tga ^ 2) : ℤ) : ℝ) / ((4 * (t ^ 2 - 1) : ℤ) : ℝ))

/-- Definitional expansion of `Hypergeometric.su2ClebschGordanStep`. -/
theorem su2ClebschGordanStep_def (ta tb tga t : ℤ) :
    su2ClebschGordanStep ta tb tga t =
      if t ≤ 1 then 0
      else Real.sqrt ((((t ^ 2 - (ta - tb) ^ 2) * ((ta + tb + 2) ^ 2 - t ^ 2) *
        (t ^ 2 - tga ^ 2) : ℤ) : ℝ) / ((4 * (t ^ 2 - 1) : ℤ) : ℝ)) :=
  rfl

@[simp]
theorem validSU2ClebschGordan_zeros : ValidSU2ClebschGordan 0 0 0 0 0 0 := by
  simp [ValidSU2ClebschGordan]

@[simp]
theorem su2ClebschGordanStep_zero_right (ta tb tga : ℤ) :
    su2ClebschGordanStep ta tb tga 0 = 0 := by
  simp [su2ClebschGordanStep]

@[simp]
theorem su2ClebschGordanStep_one_right (ta tb tga : ℤ) :
    su2ClebschGordanStep ta tb tga 1 = 0 := by
  simp [su2ClebschGordanStep]

private lemma ite_pos {α : Type*} {c : Prop} [Decidable c] (hc : c) {t e : α} :
    (if c then t else e) = t := by
  simp [hc]

private lemma ite_neg {α : Type*} {c : Prop} [Decidable c] (hc : ¬ c) {t e : α} :
    (if c then t else e) = e := by
  simp [hc]

private def factNat (k : ℤ) : ℝ := ((k.toNat)! : ℝ)

private lemma factNat_pos (k : ℤ) : 0 < factNat k :=
  Nat.cast_pos.mpr (Nat.factorial_pos _)

private lemma factNat_nonneg (k : ℤ) : 0 ≤ factNat k :=
  (factNat_pos k).le

private lemma mul_factNat_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    ((k + 1 : ℤ) : ℝ) * factNat k = factNat (k + 1) := by
  have h1 : (k + 1).toNat = k.toNat + 1 := by omega
  have h2 : ((k + 1 : ℤ) : ℝ) = ((k.toNat + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k + 1 = (k.toNat + 1 : ℕ) by omega)
  rw [factNat, factNat, h1, h2, Nat.factorial_succ]
  push_cast
  ring

private def cgNormSq (tc A B C D E : ℤ) : ℝ :=
  (((tc + 1 : ℝ) * factNat A * factNat (B + D) * factNat (C + E)) /
      factNat (A + B + C + D + E + 1)) *
    factNat (A + D) * factNat B * factNat C * factNat (A + E) * factNat (C + D) * factNat (B + E)

private lemma cgNormSq_nonneg {tc : ℤ} (htc : 0 ≤ tc) (A B C D E : ℤ) :
    0 ≤ cgNormSq tc A B C D E := by
  have : 0 ≤ (tc + 1 : ℝ) := by exact_mod_cast (show 0 ≤ tc + 1 by omega)
  dsimp only [cgNormSq, factNat]
  positivity

private lemma even_add_two_mul (x y : ℤ) : Even (x + 2 * y) ↔ Even x :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k - y, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + y, by omega⟩⟩

private lemma parity_div_rels {ta tb tc tal tbe tga : ℤ}
    (hea : Even (ta + tal)) (heb : Even (tb + tbe)) (hec : Even (tc + tga))
    (hsum : tal + tbe = tga) :
    let A := (ta + tb - tc) / 2
    let B := (ta - tal) / 2
    let C := (tb + tbe) / 2
    let D := (tc - tb + tal) / 2
    let E := (tc - ta - tbe) / 2
    2 * A = ta + tb - tc ∧ 2 * B = ta - tal ∧ 2 * C = tb + tbe ∧
      2 * D = tc - tb + tal ∧ 2 * E = tc - ta - tbe := by
  obtain ⟨ka, hka⟩ := hea
  obtain ⟨kb, hkb⟩ := heb
  obtain ⟨kc, hkc⟩ := hec
  dsimp only
  omega

/-- Vanishing of `Hypergeometric.su2ClebschGordan` outside `ValidSU2ClebschGordan`. -/
theorem su2ClebschGordan_eq_zero_of_not_valid {ta tb tc tal tbe tga : ℤ}
    (h : ¬ ValidSU2ClebschGordan ta tb tc tal tbe tga) :
    su2ClebschGordan ta tb tc tal tbe tga = 0 := by
  rw [su2ClebschGordan_def]
  split_ifs with hp
  · rcases hp with ⟨hta, htb, htc, hea, heb, hec, hsum⟩
    have hdiv := parity_div_rels hea heb hec hsum
    dsimp only at hdiv ⊢
    rcases hdiv with ⟨hA, hB, hC, hD, hE⟩
    have hinv : (ta + tb - tc) / 2 < 0 ∨ (ta - tal) / 2 < 0 ∨ (tb + tbe) / 2 < 0 ∨
        (ta + tb - tc) / 2 + (tc - tb + tal) / 2 < 0 ∨
        (ta + tb - tc) / 2 + (tc - ta - tbe) / 2 < 0 ∨
        (ta - tal) / 2 + (tc - tb + tal) / 2 < 0 ∨
        (tb + tbe) / 2 + (tc - ta - tbe) / 2 < 0 ∨
        (tb + tbe) / 2 + (tc - tb + tal) / 2 < 0 ∨
        (ta - tal) / 2 + (tc - ta - tbe) / 2 < 0 := by
      by_contra hnone
      push Not at hnone
      exact h ⟨hta, htb, htc, hea, heb, hec, hsum,
        abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩,
        abs_le.mpr ⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    rw [racahSum_eq_zero_of_invalid _ _ _ _ _ hinv, mul_zero]
  · rfl

/-- Simultaneous `(a, b)` swap and `(α, β, γ)` negation symmetry of
`Hypergeometric.su2ClebschGordan`. -/
theorem su2ClebschGordan_swap_neg (ta tb tc tal tbe tga : ℤ) :
    su2ClebschGordan tb ta tc (-tbe) (-tal) (-tga) =
      su2ClebschGordan ta tb tc tal tbe tga := by
  rw [su2ClebschGordan_def, su2ClebschGordan_def]
  have hp_iff : (0 ≤ tb ∧ 0 ≤ ta ∧ 0 ≤ tc ∧
      Even (tb + -tbe) ∧ Even (ta + -tal) ∧ Even (tc + -tga) ∧ -tbe + -tal = -tga) ↔
      (0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
        Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧ tal + tbe = tga) := by
    have he1 : Even (tb + -tbe) ↔ Even (tb + tbe) := by
      rw [show tb + -tbe = (tb + tbe) + 2 * (-tbe) by ring]; exact even_add_two_mul _ _
    have he2 : Even (ta + -tal) ↔ Even (ta + tal) := by
      rw [show ta + -tal = (ta + tal) + 2 * (-tal) by ring]; exact even_add_two_mul _ _
    have he3 : Even (tc + -tga) ↔ Even (tc + tga) := by
      rw [show tc + -tga = (tc + tga) + 2 * (-tga) by ring]; exact even_add_two_mul _ _
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · exact ⟨h2, h1, h3, he2.mp h5, he1.mp h4, he3.mp h6, by omega⟩
    · exact ⟨h2, h1, h3, he1.mpr h5, he2.mpr h4, he3.mpr h6, by omega⟩
  by_cases hp : 0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
      Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧ tal + tbe = tga
  · rw [ite_pos (hp_iff.mpr hp), ite_pos hp]
    dsimp only
    have hA : (tb + ta - tc) / 2 = (ta + tb - tc) / 2 := by omega
    have hB : (tb - -tbe) / 2 = (tb + tbe) / 2 := by omega
    have hC : (ta + -tal) / 2 = (ta - tal) / 2 := by omega
    have hD : (tc - ta + -tbe) / 2 = (tc - ta - tbe) / 2 := by omega
    have hE : (tc - tb - -tal) / 2 = (tc - tb + tal) / 2 := by omega
    rw [hA, hB, hC, hD, hE, racahSum_symm_BC_DE]
    congr 2
    have hs2 : (ta + tb - tc) / 2 + (tb + tbe) / 2 + (ta - tal) / 2 +
        (tc - ta - tbe) / 2 + (tc - tb + tal) / 2 + 1 =
        (ta + tb - tc) / 2 + (ta - tal) / 2 + (tb + tbe) / 2 +
          (tc - tb + tal) / 2 + (tc - ta - tbe) / 2 + 1 := by ring
    rw [hs2]
    ring_nf
  · rw [ite_neg (mt hp_iff.mp hp), ite_neg hp]

/-! ### 2. Terminating `₃F₂(1)` Representations -/

/-- **Terminating `₃F₂(1)` representation of `Hypergeometric.su2ClebschGordan`** under
`ValidSU2ClebschGordan` and `ta - tga ≤ tb` (`b - a + γ ≥ 0`). -/
theorem su2ClebschGordan_eq_terminatingGeneralized {ta tb tc tal tbe tga : ℤ}
    (hv : ValidSU2ClebschGordan ta tb tc tal tbe tga) (hba : ta - tga ≤ tb) :
    let u₁ := ((ta + tb - tc) / 2).toNat
    let u₂ := ((ta - tb + tc) / 2).toNat
    let u₃ := ((-ta + tb + tc) / 2).toNat
    let u₄ := ((ta + tb + tc) / 2 + 1).toNat
    let p₁ := ((ta + tal) / 2).toNat
    let q₁ := ((ta - tal) / 2).toNat
    let p₂ := ((tb + tbe) / 2).toNat
    let q₂ := ((tb - tbe) / 2).toNat
    let p₃ := ((tc + tga) / 2).toNat
    let q₃ := ((tc - tga) / 2).toNat
    su2ClebschGordan ta tb tc tal tbe tga =
      (-1 : ℝ) ^ q₁ *
        Real.sqrt ((((tc + 1 : ℝ) * (u₃ ! : ℝ) * (p₁ ! : ℝ) * (p₂ ! : ℝ) * (p₃ ! : ℝ)) /
          ((q₂ ! : ℝ) * (q₃ ! : ℝ) * (u₁ ! : ℝ) * (u₂ ! : ℝ) * (u₄ ! : ℝ)))) /
        Real.sqrt (q₁ ! : ℝ) *
        (((q₁ + q₂)! : ℝ) / (((p₂ - q₁ : ℕ)! : ℝ))) *
        terminatingGeneralized q₁
          ![-(q₁ : ℝ), ((p₃ + 1 : ℕ) : ℝ), -(q₃ : ℝ)]
          ![-((q₁ + q₂ : ℕ) : ℝ), (((p₂ - q₁) + 1 : ℕ) : ℝ)] 1 := by
  dsimp only
  rcases hv with ⟨hta, htb, htc, hea, heb, hec, hsum, htal, htbe, htga, htri1, htri2, htri3⟩
  rw [abs_le] at htal htbe htga
  have hp : 0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
      Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧ tal + tbe = tga :=
    ⟨hta, htb, htc, hea, heb, hec, hsum⟩
  rw [su2ClebschGordan_def, ite_pos hp]
  dsimp only
  set A := (ta + tb - tc) / 2
  set B := (ta - tal) / 2
  set C := (tb + tbe) / 2
  set D := (tc - tb + tal) / 2
  set E := (tc - ta - tbe) / 2
  obtain ⟨h2A, h2B, h2C, h2D, h2E⟩ := parity_div_rels hea heb hec hsum
  have hA0 : 0 ≤ A := by omega
  have hB0 : 0 ≤ B := by omega
  have hBC : B ≤ C := by omega
  have hBD0 : 0 ≤ B + D := by omega
  have hCE0 : 0 ≤ C + E := by omega
  have hAD0 : 0 ≤ A + D := by omega
  have hAE0 : 0 ≤ A + E := by omega
  have hCD0 : 0 ≤ C + D := by omega
  have hBE0 : 0 ≤ B + E := by omega
  rw [racahSum_eq_terminatingGeneralized hA0 hB0 hBC hBD0 hAE0 hBE0]
  have hu2 : ((ta - tb + tc) / 2).toNat = (B + D).toNat := by omega
  have hu3 : ((-ta + tb + tc) / 2).toNat = (C + E).toNat := by omega
  have hu4 : ((ta + tb + tc) / 2 + 1).toNat = (A + B + C + D + E + 1).toNat := by omega
  have hp1 : ((ta + tal) / 2).toNat = (A + D).toNat := by omega
  have hq2 : ((tb - tbe) / 2).toNat = (A + E).toNat := by omega
  have hp3 : ((tc + tga) / 2).toNat = (C + D).toNat := by omega
  have hq3 : ((tc - tga) / 2).toNat = (B + E).toNat := by omega
  have hcb : C.toNat - B.toNat = (C - B).toNat := by omega
  have hab : B.toNat + (A + E).toNat = (A + B + E).toNat := by omega
  have hp3_cast : (((C + D).toNat + 1 : ℕ) : ℝ) = ((C + D + 1 : ℤ) : ℝ) := by
    exact_mod_cast (show ((C + D).toNat + 1 : ℤ) = C + D + 1 by omega)
  rw [hu2, hu3, hu4, hp1, hq2, hp3, hq3, hcb, hab, hp3_cast]
  set fA : ℝ := (A.toNat ! : ℝ)
  set fB : ℝ := (B.toNat ! : ℝ)
  set fC : ℝ := (C.toNat ! : ℝ)
  set fBD : ℝ := ((B + D).toNat ! : ℝ)
  set fCE : ℝ := ((C + E).toNat ! : ℝ)
  set fU4 : ℝ := ((A + B + C + D + E + 1).toNat ! : ℝ)
  set fAD : ℝ := ((A + D).toNat ! : ℝ)
  set fAE : ℝ := ((A + E).toNat ! : ℝ)
  set fCD : ℝ := ((C + D).toNat ! : ℝ)
  set fBE : ℝ := ((B + E).toNat ! : ℝ)
  set fABE : ℝ := ((A + B + E).toNat ! : ℝ)
  set fCB : ℝ := ((C - B).toNat ! : ℝ)
  have hfA : 0 < fA := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfB : 0 < fB := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfC : 0 < fC := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfBD : 0 < fBD := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfCE : 0 < fCE := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfU4 : 0 < fU4 := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfAD : 0 < fAD := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfAE : 0 < fAE := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfCD : 0 < fCD := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfBE : 0 < fBE := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfCB : fCB ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have htc1 : 0 ≤ (tc + 1 : ℝ) := by exact_mod_cast (show 0 ≤ tc + 1 by omega)
  have hsq_rel :
      Real.sqrt (((tc + 1 : ℝ) * fA * fBD * fCE / fU4) * fAD * fB * fC * fAE * fCD * fBE) /
          (fA * fB * fBD * fAE * fBE * fCB) =
        Real.sqrt (((tc + 1 : ℝ) * fCE * fAD * fC * fCD) / (fAE * fBE * fA * fBD * fU4)) /
          (Real.sqrt fB * fCB) := by
    have hden1_pos : 0 < fA * fB * fBD * fAE * fBE := by positivity
    have hden2_pos : 0 < Real.sqrt fB := Real.sqrt_pos.mpr hfB
    have hsq1 : Real.sqrt (((tc + 1 : ℝ) * fA * fBD * fCE / fU4) *
          fAD * fB * fC * fAE * fCD * fBE) / (fA * fB * fBD * fAE * fBE) =
        Real.sqrt (((tc + 1 : ℝ) * fCE * fAD * fC * fCD) / (fAE * fBE * fA * fBD * fU4)) /
          Real.sqrt fB := by
      rw [← Real.sqrt_sq hden1_pos.le, ← Real.sqrt_div (by positivity),
        ← Real.sqrt_div (by positivity)]
      congr 1
      field_simp [hfA.ne', hfB.ne', hfBD.ne', hfAE.ne', hfBE.ne', hfU4.ne']
    calc Real.sqrt (((tc + 1 : ℝ) * fA * fBD * fCE / fU4) * fAD * fB * fC * fAE * fCD * fBE) /
            (fA * fB * fBD * fAE * fBE * fCB)
        = (Real.sqrt (((tc + 1 : ℝ) * fA * fBD * fCE / fU4) * fAD * fB * fC * fAE * fCD * fBE) /
            (fA * fB * fBD * fAE * fBE)) / fCB := by rw [div_div]
      _ = (Real.sqrt (((tc + 1 : ℝ) * fCE * fAD * fC * fCD) / (fAE * fBE * fA * fBD * fU4)) /
            Real.sqrt fB) / fCB := by rw [hsq1]
      _ = Real.sqrt (((tc + 1 : ℝ) * fCE * fAD * fC * fCD) / (fAE * fBE * fA * fBD * fU4)) /
            (Real.sqrt fB * fCB) := by rw [div_div]
  let F32 := terminatingGeneralized B.toNat
    ![-(B.toNat : ℝ), ((C + D + 1 : ℤ) : ℝ), -((B + E).toNat : ℝ)]
    ![-((A + B + E).toNat : ℝ), (((C - B).toNat + 1 : ℕ) : ℝ)] 1
  calc Real.sqrt (((tc + 1 : ℝ) * fA * fBD * fCE / fU4) * fAD * fB * fC * fAE * fCD * fBE) *
          ((-1 : ℝ) ^ B.toNat * fABE / (fA * fB * fBD * fAE * fBE * fCB) * F32)
      = (-1 : ℝ) ^ B.toNat * fABE *
          (Real.sqrt (((tc + 1 : ℝ) * fA * fBD * fCE / fU4) * fAD * fB * fC * fAE * fCD * fBE) /
            (fA * fB * fBD * fAE * fBE * fCB)) * F32 := by ring
    _ = (-1 : ℝ) ^ B.toNat * fABE *
          (Real.sqrt (((tc + 1 : ℝ) * fCE * fAD * fC * fCD) / (fAE * fBE * fA * fBD * fU4)) /
            (Real.sqrt fB * fCB)) * F32 := by rw [hsq_rel]
    _ = (-1 : ℝ) ^ B.toNat *
          Real.sqrt (((tc + 1 : ℝ) * fCE * fAD * fC * fCD) / (fAE * fBE * fA * fBD * fU4)) /
          Real.sqrt fB * (fABE / fCB) * F32 := by ring

private lemma factorial_mul_ascPochhammer_succ (m k : ℕ) :
    (m ! : ℝ) * (ascPochhammer ℝ k).eval ((m + 1 : ℕ) : ℝ) = ((m + k)! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih,
      show m + (k + 1) = (m + k) + 1 by omega, Nat.factorial_succ]
    push_cast; ring

/-- **Thomae-dual terminating `₃F₂(1)` representation of `Hypergeometric.su2ClebschGordan`** under
`ValidSU2ClebschGordan` and `ta - tga ≤ tb`. -/
theorem su2ClebschGordan_eq_terminatingGeneralized_thomae {ta tb tc tal tbe tga : ℤ}
    (hv : ValidSU2ClebschGordan ta tb tc tal tbe tga) (hba : ta - tga ≤ tb) :
    let u₁ := ((ta + tb - tc) / 2).toNat
    let u₂ := ((ta - tb + tc) / 2).toNat
    let u₃ := ((-ta + tb + tc) / 2).toNat
    let u₄ := ((ta + tb + tc) / 2 + 1).toNat
    let p₁ := ((ta + tal) / 2).toNat
    let q₁ := ((ta - tal) / 2).toNat
    let p₂ := ((tb + tbe) / 2).toNat
    let q₂ := ((tb - tbe) / 2).toNat
    let p₃ := ((tc + tga) / 2).toNat
    let q₃ := ((tc - tga) / 2).toNat
    su2ClebschGordan ta tb tc tal tbe tga =
      (-1 : ℝ) ^ q₁ *
        Real.sqrt ((((tc + 1 : ℝ) * (p₁ ! : ℝ) * (p₃ ! : ℝ)) /
          ((q₁ ! : ℝ) * (q₃ ! : ℝ) * (u₄ ! : ℝ) * (u₁ ! : ℝ) * (u₂ ! : ℝ) *
            (u₃ ! : ℝ) * (q₂ ! : ℝ) * (p₂ ! : ℝ)))) *
        (((q₁ + q₂)! : ℝ) * ((p₂ + q₃)! : ℝ)) *
        terminatingGeneralized q₁
          ![-(u₄ : ℝ), -(q₁ : ℝ), -(q₃ : ℝ)]
          ![-((q₁ + q₂ : ℕ) : ℝ), -((p₂ + q₃ : ℕ) : ℝ)] 1 := by
  dsimp only
  rw [su2ClebschGordan_eq_terminatingGeneralized hv hba]
  have hrels :
      ((ta - tal) / 2).toNat ≤ ((tb + tbe) / 2).toNat ∧
        ((-ta + tb + tc) / 2).toNat + ((ta - tal) / 2).toNat =
          ((tb + tbe) / 2).toNat + ((tc - tga) / 2).toNat ∧
        ((ta + tb + tc) / 2 + 1).toNat =
          ((ta - tal) / 2).toNat + ((tb - tbe) / 2).toNat + ((tc + tga) / 2).toNat + 1 := by
    rcases hv with ⟨hta, htb, htc, ⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨kc, hkc⟩, hsum,
      htal, htbe, htga, htri1, htri2, htri3⟩
    rw [abs_le] at htal htbe htga
    have h1 : (((ta - tal) / 2).toNat : ℤ) = (ta - tal) / 2 := Int.toNat_of_nonneg (by omega)
    have h2 : (((tb + tbe) / 2).toNat : ℤ) = (tb + tbe) / 2 := Int.toNat_of_nonneg (by omega)
    have h3 : (((-ta + tb + tc) / 2).toNat : ℤ) = (-ta + tb + tc) / 2 :=
      Int.toNat_of_nonneg (by omega)
    have h4 : (((tc - tga) / 2).toNat : ℤ) = (tc - tga) / 2 := Int.toNat_of_nonneg (by omega)
    have h5 : (((ta + tb + tc) / 2 + 1).toNat : ℤ) = (ta + tb + tc) / 2 + 1 :=
      Int.toNat_of_nonneg (by omega)
    have h6 : (((tb - tbe) / 2).toNat : ℤ) = (tb - tbe) / 2 := Int.toNat_of_nonneg (by omega)
    have h7 : (((tc + tga) / 2).toNat : ℤ) = (tc + tga) / 2 := Int.toNat_of_nonneg (by omega)
    have r1 : (((ta - tal) / 2).toNat : ℤ) ≤ ((tb + tbe) / 2).toNat := by
      rw [h1, h2]; omega
    have r2 : (((-ta + tb + tc) / 2).toNat : ℤ) + ((ta - tal) / 2).toNat =
        ((tb + tbe) / 2).toNat + ((tc - tga) / 2).toNat := by
      rw [h3, h1, h2, h4]; omega
    have r3 : (((ta + tb + tc) / 2 + 1).toNat : ℤ) =
        ((ta - tal) / 2).toNat + ((tb - tbe) / 2).toNat + ((tc + tga) / 2).toNat + 1 := by
      rw [h5, h1, h6, h7]; omega
    exact ⟨by exact_mod_cast r1, by exact_mod_cast r2, by exact_mod_cast r3⟩
  rcases hrels with ⟨hqp, hu3_rel, hu4_rel⟩
  have htc1 : 0 ≤ (tc + 1 : ℝ) := by
    exact_mod_cast (show 0 ≤ tc + 1 by linarith [hv.2.2.1])
  generalize ((ta + tb - tc) / 2).toNat = u₁ at *
  generalize ((ta - tb + tc) / 2).toNat = u₂ at *
  generalize ((-ta + tb + tc) / 2).toNat = u₃ at *
  generalize ((ta + tb + tc) / 2 + 1).toNat = u₄ at *
  generalize ((ta + tal) / 2).toNat = p₁ at *
  generalize ((ta - tal) / 2).toNat = q₁ at *
  generalize ((tb + tbe) / 2).toNat = p₂ at *
  generalize ((tb - tbe) / 2).toNat = q₂ at *
  generalize ((tc + tga) / 2).toNat = p₃ at *
  generalize ((tc - tga) / 2).toNat = q₃ at *
  -- Apply Thomae's transformation with N = q₁, s = -q₃, s' = -u₄, t = u₃ + 1, t' = -(q₁ + q₂):
  have ht_poch := factorial_mul_ascPochhammer_succ u₃ q₁
  have hts_poch := factorial_mul_ascPochhammer_succ (p₂ - q₁) q₁
  rw [hu3_rel] at ht_poch
  rw [Nat.sub_add_cancel hqp] at hts_poch
  have ht_ne : (ascPochhammer ℝ q₁).eval ((u₃ + 1 : ℕ) : ℝ) ≠ 0 :=
    right_ne_zero_of_mul (ht_poch.symm ▸ Nat.cast_ne_zero.mpr (p₂ + q₃).factorial_ne_zero)
  have hts_eq_arg : ((u₃ + 1 : ℕ) : ℝ) + -(q₃ : ℝ) = (((p₂ - q₁) + 1 : ℕ) : ℝ) := by
    have h1 : (u₃ : ℝ) + (q₁ : ℝ) = (p₂ : ℝ) + (q₃ : ℝ) := by exact_mod_cast hu3_rel
    have h2 : ((p₂ - q₁ : ℕ) : ℝ) = (p₂ : ℝ) - (q₁ : ℝ) := Nat.cast_sub hqp
    push_cast [h2]; linarith
  have hts_ne : (ascPochhammer ℝ q₁).eval (((u₃ + 1 : ℕ) : ℝ) + -(q₃ : ℝ)) ≠ 0 := by
    rw [hts_eq_arg]
    exact right_ne_zero_of_mul (hts_poch.symm ▸ Nat.cast_ne_zero.mpr p₂.factorial_ne_zero)
  have ht'_ne : (ascPochhammer ℝ q₁).eval (-((q₁ + q₂ : ℕ) : ℝ)) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, hm, hm0⟩
    have : -((q₁ + q₂ : ℕ) : ℝ) + m < 0 := by
      have : (m : ℝ) < (q₁ : ℝ) := by exact_mod_cast hm
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) q₂]
    linarith
  have hthom := terminatingGeneralized_thomae_one q₁ (-(q₃ : ℝ)) (-(u₄ : ℝ))
    (((u₃ + 1 : ℕ) : ℝ)) (-((q₁ + q₂ : ℕ) : ℝ)) ht_ne ht'_ne hts_ne
  have harg_1nt : 1 - (q₁ : ℝ) - ((u₃ + 1 : ℕ) : ℝ) = -((p₂ + q₃ : ℕ) : ℝ) := by
    have h1 : (u₃ : ℝ) + (q₁ : ℝ) = (p₂ : ℝ) + (q₃ : ℝ) := by exact_mod_cast hu3_rel
    push_cast; linarith
  have harg_ts' : -((q₁ + q₂ : ℕ) : ℝ) - -(u₄ : ℝ) = ((p₃ + 1 : ℕ) : ℝ) := by
    have h1 : (u₄ : ℝ) = (q₁ : ℝ) + (q₂ : ℝ) + (p₃ : ℝ) + 1 := by exact_mod_cast hu4_rel
    push_cast; linarith
  rw [harg_1nt, harg_ts', hts_eq_arg] at hthom
  -- Permute upper parameters:
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hp_rhs : (![-(q₁ : ℝ), -(q₃ : ℝ), ((p₃ + 1 : ℕ) : ℝ)] : Fin 3 → ℝ) ∘ σ₁ =
      ![-(q₁ : ℝ), ((p₃ + 1 : ℕ) : ℝ), -(q₃ : ℝ)] := by
    ext i; fin_cases i <;> simp [σ₁, Equiv.swap_apply_def]
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have hp_lhs : (![-(q₁ : ℝ), -(q₃ : ℝ), -(u₄ : ℝ)] : Fin 3 → ℝ) ∘ σ₂ =
      ![-(u₄ : ℝ), -(q₁ : ℝ), -(q₃ : ℝ)] := by
    ext i; fin_cases i <;> simp [σ₂, Equiv.swap_apply_def]
  rw [← hp_rhs, terminatingGeneralized_comp_perm_upper,
    ← hp_lhs, terminatingGeneralized_comp_perm_upper]
  have hpoch1 : (ascPochhammer ℝ q₁).eval ((u₃ + 1 : ℕ) : ℝ) =
      ((p₂ + q₃)! : ℝ) / (u₃ ! : ℝ) := by
    rw [← ht_poch, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr u₃.factorial_ne_zero)]
  have hpoch2 : (ascPochhammer ℝ q₁).eval (((p₂ - q₁) + 1 : ℕ) : ℝ) =
      (p₂ ! : ℝ) / (((p₂ - q₁)!) : ℝ) := by
    rw [← hts_poch, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (p₂ - q₁).factorial_ne_zero)]
  have h3f2_eq : terminatingGeneralized q₁
      ![-(q₁ : ℝ), -(q₃ : ℝ), ((p₃ + 1 : ℕ) : ℝ)]
      ![-((q₁ + q₂ : ℕ) : ℝ), (((p₂ - q₁) + 1 : ℕ) : ℝ)] 1 =
      (((p₂ + q₃)! : ℝ) * (((p₂ - q₁)!) : ℝ) / ((u₃ ! : ℝ) * (p₂ ! : ℝ))) *
        terminatingGeneralized q₁
          ![-(q₁ : ℝ), -(q₃ : ℝ), -(u₄ : ℝ)]
          ![-((q₁ + q₂ : ℕ) : ℝ), -((p₂ + q₃ : ℕ) : ℝ)] 1 := by
    rw [hthom, hpoch1, hpoch2]
    have hfu3 : (u₃ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr u₃.factorial_ne_zero
    have hfp2 : (p₂ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p₂.factorial_ne_zero
    have hfpq : (((p₂ - q₁)!) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p₂ - q₁).factorial_ne_zero
    have hfp2q3 : ((p₂ + q₃)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p₂ + q₃).factorial_ne_zero
    field_simp [hfu3, hfp2, hfpq, hfp2q3]
  rw [h3f2_eq]
  -- Simplify square-root ratio:
  have hfu3_pos : 0 < (u₃ ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfp2_pos : 0 < (p₂ ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfq1_pos : 0 < (q₁ ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfq2_ne : (q₂ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.factorial_ne_zero
  have hfq3_ne : (q₃ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q₃.factorial_ne_zero
  have hfu1_ne : (u₁ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr u₁.factorial_ne_zero
  have hfu2_ne : (u₂ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr u₂.factorial_ne_zero
  have hfu4_ne : (u₄ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr u₄.factorial_ne_zero
  have hfpq_ne : (((p₂ - q₁)!) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p₂ - q₁).factorial_ne_zero
  have hsqrt_id :
      Real.sqrt (((tc + 1 : ℝ) * (u₃ ! : ℝ) * (p₁ ! : ℝ) * (p₂ ! : ℝ) * (p₃ ! : ℝ)) /
          ((q₂ ! : ℝ) * (q₃ ! : ℝ) * (u₁ ! : ℝ) * (u₂ ! : ℝ) * (u₄ ! : ℝ))) /
        (Real.sqrt (q₁ ! : ℝ) * (u₃ ! : ℝ) * (p₂ ! : ℝ)) =
      Real.sqrt (((tc + 1 : ℝ) * (p₁ ! : ℝ) * (p₃ ! : ℝ)) /
        ((q₁ ! : ℝ) * (q₃ ! : ℝ) * (u₄ ! : ℝ) * (u₁ ! : ℝ) * (u₂ ! : ℝ) *
          (u₃ ! : ℝ) * (q₂ ! : ℝ) * (p₂ ! : ℝ))) := by
    have hprod_pos : 0 < (u₃ ! : ℝ) * (p₂ ! : ℝ) := mul_pos hfu3_pos hfp2_pos
    rw [mul_assoc (Real.sqrt (q₁ ! : ℝ)), ← Real.sqrt_sq hprod_pos.le,
      ← Real.sqrt_mul hfq1_pos.le, ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hfq1_pos.ne', hfu3_pos.ne', hfp2_pos.ne', hfq2_ne, hfq3_ne,
      hfu1_ne, hfu2_ne, hfu4_ne]
  set F32t := terminatingGeneralized q₁
    ![-(q₁ : ℝ), -(q₃ : ℝ), -(u₄ : ℝ)]
    ![-((q₁ + q₂ : ℕ) : ℝ), -((p₂ + q₃ : ℕ) : ℝ)] 1
  calc (-1 : ℝ) ^ q₁ *
          Real.sqrt (((tc + 1 : ℝ) * (u₃ ! : ℝ) * (p₁ ! : ℝ) * (p₂ ! : ℝ) * (p₃ ! : ℝ)) /
            ((q₂ ! : ℝ) * (q₃ ! : ℝ) * (u₁ ! : ℝ) * (u₂ ! : ℝ) * (u₄ ! : ℝ))) /
          Real.sqrt (q₁ ! : ℝ) * (((q₁ + q₂)! : ℝ) / (((p₂ - q₁)!) : ℝ)) *
          ((((p₂ + q₃)! : ℝ) * (((p₂ - q₁)!) : ℝ) / ((u₃ ! : ℝ) * (p₂ ! : ℝ))) * F32t)
      = (-1 : ℝ) ^ q₁ *
          (Real.sqrt (((tc + 1 : ℝ) * (u₃ ! : ℝ) * (p₁ ! : ℝ) * (p₂ ! : ℝ) * (p₃ ! : ℝ)) /
              ((q₂ ! : ℝ) * (q₃ ! : ℝ) * (u₁ ! : ℝ) * (u₂ ! : ℝ) * (u₄ ! : ℝ))) /
            (Real.sqrt (q₁ ! : ℝ) * (u₃ ! : ℝ) * (p₂ ! : ℝ))) *
          (((q₁ + q₂)! : ℝ) * ((p₂ + q₃)! : ℝ)) *
          ((((p₂ - q₁)!) : ℝ) / (((p₂ - q₁)!) : ℝ)) * F32t := by ring
    _ = (-1 : ℝ) ^ q₁ *
          Real.sqrt (((tc + 1 : ℝ) * (p₁ ! : ℝ) * (p₃ ! : ℝ)) /
            ((q₁ ! : ℝ) * (q₃ ! : ℝ) * (u₄ ! : ℝ) * (u₁ ! : ℝ) * (u₂ ! : ℝ) *
              (u₃ ! : ℝ) * (q₂ ! : ℝ) * (p₂ ! : ℝ))) *
          (((q₁ + q₂)! : ℝ) * ((p₂ + q₃)! : ℝ)) * F32t := by
        rw [hsqrt_id, div_self hfpq_ne, mul_one]

/-! ### 3. Ladder, Kibler, and Coupled-Spin Three-Term Recurrences -/

private lemma mul_sqrt_eq_mul_sqrt {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 * x = b ^ 2 * y) :
    a * Real.sqrt x = b * Real.sqrt y := by
  rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hb, ← Real.sqrt_mul (sq_nonneg a),
    ← Real.sqrt_mul (sq_nonneg b), h]

/-- **Unconditional lowering `𝔰𝔲(2)` ladder recurrence** for `Hypergeometric.su2ClebschGordan`. -/
theorem su2ClebschGordan_ladder_minus (ta tb tc tal tbe tga : ℤ) :
    Real.sqrt (((tc + tga) * (tc - tga + 2) : ℤ) : ℝ) *
        su2ClebschGordan ta tb tc tal tbe (tga - 2) =
      Real.sqrt (((ta - tal) * (ta + tal + 2) : ℤ) : ℝ) *
          su2ClebschGordan ta tb tc (tal + 2) tbe tga +
        Real.sqrt (((tb - tbe) * (tb + tbe + 2) : ℤ) : ℝ) *
          su2ClebschGordan ta tb tc tal (tbe + 2) tga := by
  have hp0_iff : (0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
      Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + (tga - 2)) ∧ tal + tbe = tga - 2) ↔
      (0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
        Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧ tal + tbe + 2 = tga) := by
    have he : Even (tc + (tga - 2)) ↔ Even (tc + tga) := by
      rw [show tc + (tga - 2) = (tc + tga) + 2 * (-1) by ring]; exact even_add_two_mul _ _
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · exact ⟨h1, h2, h3, h4, h5, he.mp h6, by omega⟩
    · exact ⟨h1, h2, h3, h4, h5, he.mpr h6, by omega⟩
  have hp1_iff : (0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
      Even (ta + (tal + 2)) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧ (tal + 2) + tbe = tga) ↔
      (0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
        Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧ tal + tbe + 2 = tga) := by
    have he : Even (ta + (tal + 2)) ↔ Even (ta + tal) := by
      rw [show ta + (tal + 2) = (ta + tal) + 2 * 1 by ring]; exact even_add_two_mul _ _
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · exact ⟨h1, h2, h3, he.mp h4, h5, h6, by omega⟩
    · exact ⟨h1, h2, h3, he.mpr h4, h5, h6, by omega⟩
  have hp2_iff : (0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
      Even (ta + tal) ∧ Even (tb + (tbe + 2)) ∧ Even (tc + tga) ∧ tal + (tbe + 2) = tga) ↔
      (0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
        Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧ tal + tbe + 2 = tga) := by
    have he : Even (tb + (tbe + 2)) ↔ Even (tb + tbe) := by
      rw [show tb + (tbe + 2) = (tb + tbe) + 2 * 1 by ring]; exact even_add_two_mul _ _
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · exact ⟨h1, h2, h3, h4, he.mp h5, h6, by omega⟩
    · exact ⟨h1, h2, h3, h4, he.mpr h5, h6, by omega⟩
  rw [su2ClebschGordan_def, su2ClebschGordan_def, su2ClebschGordan_def]
  by_cases hp : 0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
      Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧ tal + tbe + 2 = tga
  · rw [ite_pos (hp0_iff.mpr hp), ite_pos (hp1_iff.mpr hp), ite_pos (hp2_iff.mpr hp)]
    rcases hp with ⟨hta, htb, htc, hea, heb, hec, hsum⟩
    have hec' : Even (tc + (tga - 2)) := by
      rw [show tc + (tga - 2) = (tc + tga) + 2 * (-1) by ring]
      exact (even_add_two_mul _ _).mpr hec
    have hdiv := parity_div_rels hea heb hec' (by omega)
    dsimp only at hdiv ⊢
    obtain ⟨A, hA_def⟩ : ∃ x : ℤ, (ta + tb - tc) / 2 = x := ⟨_, rfl⟩
    obtain ⟨B, hB_def⟩ : ∃ x : ℤ, (ta - tal) / 2 = x := ⟨_, rfl⟩
    obtain ⟨C, hC_def⟩ : ∃ x : ℤ, (tb + tbe) / 2 = x := ⟨_, rfl⟩
    obtain ⟨D, hD_def⟩ : ∃ x : ℤ, (tc - tb + tal) / 2 = x := ⟨_, rfl⟩
    obtain ⟨E, hE_def⟩ : ∃ x : ℤ, (tc - ta - tbe) / 2 = x := ⟨_, rfl⟩
    rw [hA_def, hB_def, hC_def, hD_def, hE_def] at hdiv
    rcases hdiv with ⟨h2A, h2B, h2C, h2D, h2E⟩
    have hshB : (ta - (tal + 2)) / 2 = B - 1 := by omega
    have hshD : (tc - tb + (tal + 2)) / 2 = D + 1 := by omega
    have hshC : (tb + (tbe + 2)) / 2 = C + 1 := by omega
    have hshE : (tc - ta - (tbe + 2)) / 2 = E - 1 := by omega
    rw [hA_def, hB_def, hC_def, hD_def, hE_def, hshB, hshD, hshC, hshE]
    change Real.sqrt (((tc + tga) * (tc - tga + 2) : ℤ) : ℝ) *
        (Real.sqrt (cgNormSq tc A B C D E) * racahSum A B C D E) =
      Real.sqrt (((ta - tal) * (ta + tal + 2) : ℤ) : ℝ) *
        (Real.sqrt (cgNormSq tc A (B - 1) C (D + 1) E) * racahSum A (B - 1) C (D + 1) E) +
      Real.sqrt (((tb - tbe) * (tb + tbe + 2) : ℤ) : ℝ) *
        (Real.sqrt (cgNormSq tc A B (C + 1) D (E - 1)) * racahSum A B (C + 1) D (E - 1))
    by_cases hbase : A < 0 ∨ B + D < 0 ∨ C + E < 0 ∨ C + D + 1 < 0 ∨ B + E - 1 < 0
    · rcases hbase with hA | hBD | hCE | hCD1 | hBE1
      · simp [racahSum_eq_zero_of_invalid _ _ _ _ _ (Or.inl hA)]
      · have z0 := racahSum_eq_zero_of_invalid A B C D E (by omega)
        have z1 := racahSum_eq_zero_of_invalid A (B - 1) C (D + 1) E (by omega)
        have z2 := racahSum_eq_zero_of_invalid A B (C + 1) D (E - 1) (by omega)
        simp [z0, z1, z2]
      · have z0 := racahSum_eq_zero_of_invalid A B C D E (by omega)
        have z1 := racahSum_eq_zero_of_invalid A (B - 1) C (D + 1) E (by omega)
        have z2 := racahSum_eq_zero_of_invalid A B (C + 1) D (E - 1) (by omega)
        simp [z0, z1, z2]
      · have z0 := racahSum_eq_zero_of_invalid A B C D E (by omega)
        have z1 := racahSum_eq_zero_of_invalid A (B - 1) C (D + 1) E (by omega)
        have z2 := racahSum_eq_zero_of_invalid A B (C + 1) D (E - 1) (by omega)
        simp [z0, z1, z2]
      · have z1 := racahSum_eq_zero_of_invalid A (B - 1) C (D + 1) E (by omega)
        have z2 := racahSum_eq_zero_of_invalid A B (C + 1) D (E - 1) (by omega)
        rw [z1, z2, mul_zero, mul_zero, mul_zero, mul_zero, add_zero]
        rcases lt_or_eq_of_le (show B + E ≤ 0 by omega) with hBElt | hBE0
        · rw [racahSum_eq_zero_of_invalid A B C D E (by omega), mul_zero, mul_zero]
        · have hcoef0 : ((tc + tga) * (tc - tga + 2) : ℤ) = 0 := by
            have : tc - tga + 2 = 2 * (B + E) := by omega
            have h0 : tc - tga + 2 = 0 := by omega
            rw [h0, mul_zero]
          simp [hcoef0]
    · push Not at hbase
      rcases hbase with ⟨hA0, hBD0, hCE0, hCD1, hBE1⟩
      obtain ⟨K, hK_def⟩ : ∃ v : ℝ,
          (((tc + 1 : ℝ) * factNat A * factNat (B + D) * factNat (C + E)) /
              factNat (A + B + C + D + E + 1)) *
            factNat (A + D) * factNat B * factNat C * factNat (A + E) *
            factNat (C + D + 1) * factNat (B + E - 1) = v := ⟨_, rfl⟩
      have hterm0 : Real.sqrt (((tc + tga) * (tc - tga + 2) : ℤ) : ℝ) *
          (Real.sqrt (cgNormSq tc A B C D E) * racahSum A B C D E) =
          (2 * Real.sqrt K) * (((B + E : ℤ) : ℝ) * racahSum A B C D E) := by
        by_cases hv0 : C + D < 0 ∨ A + D < 0 ∨ B < 0 ∨ C < 0 ∨ A + E < 0
        · have z0 : racahSum A B C D E = 0 := racahSum_eq_zero_of_invalid A B C D E (by omega)
          simp [z0]
        · push Not at hv0
          rcases hv0 with ⟨hCD0, hAD0, hB0, hC0, hAE0⟩
          rw [← mul_assoc, ← mul_assoc]
          congr 1
          have hc_eq : ((tc + tga) * (tc - tga + 2) : ℤ) = 4 * (C + D + 1) * (B + E) := by
            have e1 : tc + tga = 2 * (C + D + 1) := by omega
            have e2 : tc - tga + 2 = 2 * (B + E) := by omega
            rw [e1, e2]; ring
          have hc_nn : 0 ≤ (((tc + tga) * (tc - tga + 2) : ℤ) : ℝ) := by
            rw [hc_eq]; exact_mod_cast (show 0 ≤ 4 * (C + D + 1) * (B + E) by nlinarith)
          rw [← Real.sqrt_mul hc_nn, ← one_mul (Real.sqrt _),
            show 2 * Real.sqrt K * ((B + E : ℤ) : ℝ) = ((2 * (B + E) : ℤ) : ℝ) * Real.sqrt K by
              push_cast; ring]
          refine mul_sqrt_eq_mul_sqrt zero_le_one
            (by exact_mod_cast (show 0 ≤ 2 * (B + E) by omega)) ?_
          rw [← hK_def]
          dsimp only [cgNormSq]
          rw [hc_eq, ← mul_factNat_of_nonneg hCD0,
            show factNat (B + E) = ((B + E : ℤ) : ℝ) * factNat (B + E - 1) by
              conv_lhs => rw [show B + E = (B + E - 1) + 1 by ring, ← mul_factNat_of_nonneg hBE1]
              rw [sub_add_cancel]]
          generalize (((tc + 1 : ℝ) * factNat A * factNat (B + D) * factNat (C + E)) /
              factNat (A + B + C + D + E + 1)) *
            factNat (A + D) * factNat B * factNat C * factNat (A + E) = M0
          generalize factNat (C + D) = fCD
          generalize factNat (B + E - 1) = fBE1
          push_cast; ring
      have hterm1 : Real.sqrt (((ta - tal) * (ta + tal + 2) : ℤ) : ℝ) *
          (Real.sqrt (cgNormSq tc A (B - 1) C (D + 1) E) * racahSum A (B - 1) C (D + 1) E) =
          (2 * Real.sqrt K) * (((A + D + 1 : ℤ) : ℝ) * racahSum A (B - 1) C (D + 1) E) := by
        by_cases hv1 : A + D + 1 ≤ 0 ∨ B - 1 < 0 ∨ C < 0 ∨ A + E < 0
        · rcases hv1 with hAD1 | hB1 | hC0 | hAE0
          · rcases lt_or_eq_of_le hAD1 with hlt | heq
            · simp [racahSum_eq_zero_of_invalid A (B - 1) C (D + 1) E (by omega)]
            · have hc0 : ((ta - tal) * (ta + tal + 2) : ℤ) = 0 := by
                have : ta + tal + 2 = 2 * (A + D + 1) := by omega
                have h0 : ta + tal + 2 = 0 := by omega
                rw [h0, mul_zero]
              simp [hc0, heq]
          · simp [racahSum_eq_zero_of_invalid A (B - 1) C (D + 1) E (by omega)]
          · simp [racahSum_eq_zero_of_invalid A (B - 1) C (D + 1) E (by omega)]
          · simp [racahSum_eq_zero_of_invalid A (B - 1) C (D + 1) E (by omega)]
        · push Not at hv1
          rcases hv1 with ⟨hAD1, hB1, hC0, hAE0⟩
          have hAD0 : 0 ≤ A + D := by omega
          rw [← mul_assoc, ← mul_assoc]
          congr 1
          have hc_eq : ((ta - tal) * (ta + tal + 2) : ℤ) = 4 * B * (A + D + 1) := by
            have e1 : ta - tal = 2 * B := by omega
            have e2 : ta + tal + 2 = 2 * (A + D + 1) := by omega
            rw [e1, e2]; ring
          have hc_nn : 0 ≤ (((ta - tal) * (ta + tal + 2) : ℤ) : ℝ) := by
            rw [hc_eq]; exact_mod_cast (show 0 ≤ 4 * B * (A + D + 1) by nlinarith)
          rw [← Real.sqrt_mul hc_nn, ← one_mul (Real.sqrt _),
            show 2 * Real.sqrt K * ((A + D + 1 : ℤ) : ℝ) =
              ((2 * (A + D + 1) : ℤ) : ℝ) * Real.sqrt K by push_cast; ring]
          refine mul_sqrt_eq_mul_sqrt zero_le_one
            (by exact_mod_cast (show 0 ≤ 2 * (A + D + 1) by omega)) ?_
          rw [← hK_def]
          dsimp only [cgNormSq]
          have hs1 : B - 1 + (D + 1) = B + D := by ring
          have hs2 : A + (B - 1) + C + (D + 1) + E + 1 = A + B + C + D + E + 1 := by ring
          have hs3 : A + (D + 1) = A + D + 1 := by ring
          have hs4 : C + (D + 1) = C + D + 1 := by ring
          have hs5 : B - 1 + E = B + E - 1 := by ring
          rw [hs1, hs2, hs3, hs4, hs5, hc_eq, ← mul_factNat_of_nonneg hAD0,
            show factNat B = ((B : ℤ) : ℝ) * factNat (B - 1) by
              conv_lhs => rw [show B = (B - 1) + 1 by ring, ← mul_factNat_of_nonneg hB1]
              rw [sub_add_cancel]]
          generalize ((tc + 1 : ℝ) * factNat A * factNat (B + D) * factNat (C + E)) /
              factNat (A + B + C + D + E + 1) = M0
          generalize factNat (A + D) = fAD
          generalize factNat (B - 1) = fB1
          generalize factNat C = fC
          generalize factNat (A + E) = fAE
          generalize factNat (C + D + 1) = fCD1
          generalize factNat (B + E - 1) = fBE1
          push_cast; ring
      have hterm2 : Real.sqrt (((tb - tbe) * (tb + tbe + 2) : ℤ) : ℝ) *
          (Real.sqrt (cgNormSq tc A B (C + 1) D (E - 1)) * racahSum A B (C + 1) D (E - 1)) =
          (2 * Real.sqrt K) * (((C + 1 : ℤ) : ℝ) * racahSum A B (C + 1) D (E - 1)) := by
        by_cases hv2 : C + 1 ≤ 0 ∨ A + E - 1 < 0 ∨ B < 0 ∨ A + D < 0
        · rcases hv2 with hC1 | hAE1 | hB0 | hAD0
          · rcases lt_or_eq_of_le hC1 with hlt | heq
            · simp [racahSum_eq_zero_of_invalid A B (C + 1) D (E - 1) (by omega)]
            · have hc0 : ((tb - tbe) * (tb + tbe + 2) : ℤ) = 0 := by
                have : tb + tbe + 2 = 2 * (C + 1) := by omega
                have h0 : tb + tbe + 2 = 0 := by omega
                rw [h0, mul_zero]
              simp [hc0, heq]
          · simp [racahSum_eq_zero_of_invalid A B (C + 1) D (E - 1) (by omega)]
          · simp [racahSum_eq_zero_of_invalid A B (C + 1) D (E - 1) (by omega)]
          · simp [racahSum_eq_zero_of_invalid A B (C + 1) D (E - 1) (by omega)]
        · push Not at hv2
          rcases hv2 with ⟨hC1, hAE1, hB0, hAD0⟩
          have hC0 : 0 ≤ C := by omega
          rw [← mul_assoc, ← mul_assoc]
          congr 1
          have hc_eq : ((tb - tbe) * (tb + tbe + 2) : ℤ) = 4 * (A + E) * (C + 1) := by
            have e1 : tb - tbe = 2 * (A + E) := by omega
            have e2 : tb + tbe + 2 = 2 * (C + 1) := by omega
            rw [e1, e2]; ring
          have hc_nn : 0 ≤ (((tb - tbe) * (tb + tbe + 2) : ℤ) : ℝ) := by
            rw [hc_eq]; exact_mod_cast (show 0 ≤ 4 * (A + E) * (C + 1) by nlinarith)
          rw [← Real.sqrt_mul hc_nn, ← one_mul (Real.sqrt _),
            show 2 * Real.sqrt K * ((C + 1 : ℤ) : ℝ) = ((2 * (C + 1) : ℤ) : ℝ) * Real.sqrt K by
              push_cast; ring]
          refine mul_sqrt_eq_mul_sqrt zero_le_one
            (by exact_mod_cast (show 0 ≤ 2 * (C + 1) by omega)) ?_
          rw [← hK_def]
          dsimp only [cgNormSq]
          have hs1 : C + 1 + (E - 1) = C + E := by ring
          have hs2 : A + B + (C + 1) + D + (E - 1) + 1 = A + B + C + D + E + 1 := by ring
          have hs3 : A + (E - 1) = A + E - 1 := by ring
          have hs4 : C + 1 + D = C + D + 1 := by ring
          have hs5 : B + (E - 1) = B + E - 1 := by ring
          rw [hs1, hs2, hs3, hs4, hs5, hc_eq, ← mul_factNat_of_nonneg hC0,
            show factNat (A + E) = ((A + E : ℤ) : ℝ) * factNat (A + E - 1) by
              conv_lhs => rw [show A + E = (A + E - 1) + 1 by ring, ← mul_factNat_of_nonneg hAE1]
              rw [sub_add_cancel]]
          generalize (((tc + 1 : ℝ) * factNat A * factNat (B + D) * factNat (C + E)) /
              factNat (A + B + C + D + E + 1)) * factNat (A + D) * factNat B = M0
          generalize factNat C = fC
          generalize factNat (A + E - 1) = fAE1
          generalize factNat (C + D + 1) = fCD1
          generalize factNat (B + E - 1) = fBE1
          push_cast; ring
      rw [hterm0, hterm1, hterm2, ← mul_add, racahSum_pascal]
  · rw [ite_neg (mt hp0_iff.mp hp), ite_neg (mt hp1_iff.mp hp), ite_neg (mt hp2_iff.mp hp)]
    ring

/-- **Unconditional raising `𝔰𝔲(2)` ladder recurrence** for `Hypergeometric.su2ClebschGordan`. -/
theorem su2ClebschGordan_ladder_plus (ta tb tc tal tbe tga : ℤ) :
    Real.sqrt (((tc - tga) * (tc + tga + 2) : ℤ) : ℝ) *
        su2ClebschGordan ta tb tc tal tbe (tga + 2) =
      Real.sqrt (((ta + tal) * (ta - tal + 2) : ℤ) : ℝ) *
          su2ClebschGordan ta tb tc (tal - 2) tbe tga +
        Real.sqrt (((tb + tbe) * (tb - tbe + 2) : ℤ) : ℝ) *
          su2ClebschGordan ta tb tc tal (tbe - 2) tga := by
  have hm := su2ClebschGordan_ladder_minus tb ta tc (-tbe) (-tal) (-tga)
  rw [show -tga - 2 = -(tga + 2) by ring, show -tbe + 2 = -(tbe - 2) by ring,
    show -tal + 2 = -(tal - 2) by ring, su2ClebschGordan_swap_neg, su2ClebschGordan_swap_neg,
    su2ClebschGordan_swap_neg] at hm
  have hc0 : (tc + -tga) * (tc - -tga + 2) = (tc - tga) * (tc + tga + 2) := by ring
  have hc1 : (tb - -tbe) * (tb + -tbe + 2) = (tb + tbe) * (tb - tbe + 2) := by ring
  have hc2 : (ta - -tal) * (ta + -tal + 2) = (ta + tal) * (ta - tal + 2) := by ring
  rw [hc0, hc1, hc2] at hm
  linear_combination hm

/-- **Unconditional Kibler `(tα, tβ)` three-term Casimir recurrence** for
`Hypergeometric.su2ClebschGordan`. -/
theorem su2ClebschGordan_kibler_threeTerm (ta tb tc tal tbe tga : ℤ) :
    ((tc * (tc + 2) - ta * (ta + 2) - tb * (tb + 2) - 2 * tal * tbe : ℤ) : ℝ) *
        su2ClebschGordan ta tb tc tal tbe tga =
      Real.sqrt (((ta - tal) * (ta + tal + 2) * (tb + tbe) * (tb - tbe + 2) : ℤ) : ℝ) *
          su2ClebschGordan ta tb tc (tal + 2) (tbe - 2) tga +
        Real.sqrt (((ta + tal) * (ta - tal + 2) * (tb - tbe) * (tb + tbe + 2) : ℤ) : ℝ) *
          su2ClebschGordan ta tb tc (tal - 2) (tbe + 2) tga := by
  by_cases hsum : tal + tbe = tga
  · by_cases htc_bd : -tc ≤ tga ∧ tga ≤ tc + 2 ∧ 0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
        |tal| ≤ ta ∧ |tbe| ≤ tb
    · rcases htc_bd with ⟨htga_lo, htga_hi, hta, htb, htc, htal_b, htbe_b⟩
      rw [abs_le] at htal_b htbe_b
      have hplus := su2ClebschGordan_ladder_plus ta tb tc tal tbe (tga - 2)
      rw [show tga - 2 + 2 = tga by ring,
        show (tc - (tga - 2)) * (tc + (tga - 2) + 2) = (tc + tga) * (tc - tga + 2) by ring] at hplus
      have hm1 := su2ClebschGordan_ladder_minus ta tb tc (tal - 2) tbe tga
      have hm2 := su2ClebschGordan_ladder_minus ta tb tc tal (tbe - 2) tga
      rw [show tal - 2 + 2 = tal by ring,
        show (ta - (tal - 2)) * (ta + (tal - 2) + 2) = (ta + tal) * (ta - tal + 2) by ring] at hm1
      rw [show tbe - 2 + 2 = tbe by ring,
        show (tb - (tbe - 2)) * (tb + (tbe - 2) + 2) = (tb + tbe) * (tb - tbe + 2) by ring] at hm2
      have hnn_c : 0 ≤ (((tc + tga) * (tc - tga + 2) : ℤ) : ℝ) := by
        exact_mod_cast (show 0 ≤ (tc + tga) * (tc - tga + 2) by nlinarith)
      have hnn_a1 : 0 ≤ (((ta + tal) * (ta - tal + 2) : ℤ) : ℝ) := by
        exact_mod_cast (show 0 ≤ (ta + tal) * (ta - tal + 2) by nlinarith)
      have hnn_b1 : 0 ≤ (((tb + tbe) * (tb - tbe + 2) : ℤ) : ℝ) := by
        exact_mod_cast (show 0 ≤ (tb + tbe) * (tb - tbe + 2) by nlinarith)
      have hnn_a2 : 0 ≤ (((ta - tal) * (ta + tal + 2) : ℤ) : ℝ) := by
        exact_mod_cast (show 0 ≤ (ta - tal) * (ta + tal + 2) by nlinarith)
      have hnn_b2 : 0 ≤ (((tb - tbe) * (tb + tbe + 2) : ℤ) : ℝ) := by
        exact_mod_cast (show 0 ≤ (tb - tbe) * (tb + tbe + 2) by nlinarith)
      have hcomb :=
        congrArg (Real.sqrt (((ta + tal) * (ta - tal + 2) : ℤ) : ℝ) * ·) hm1
      have hcomb2 :=
        congrArg (Real.sqrt (((tb + tbe) * (tb - tbe + 2) : ℤ) : ℝ) * ·) hm2
      have htot :
          Real.sqrt (((tc + tga) * (tc - tga + 2) : ℤ) : ℝ) *
              (Real.sqrt (((tc + tga) * (tc - tga + 2) : ℤ) : ℝ) *
                su2ClebschGordan ta tb tc tal tbe tga) =
            (Real.sqrt (((ta + tal) * (ta - tal + 2) : ℤ) : ℝ) *
                Real.sqrt (((ta + tal) * (ta - tal + 2) : ℤ) : ℝ) +
              Real.sqrt (((tb + tbe) * (tb - tbe + 2) : ℤ) : ℝ) *
                Real.sqrt (((tb + tbe) * (tb - tbe + 2) : ℤ) : ℝ)) *
              su2ClebschGordan ta tb tc tal tbe tga +
            Real.sqrt (((tb + tbe) * (tb - tbe + 2) : ℤ) : ℝ) *
              Real.sqrt (((ta - tal) * (ta + tal + 2) : ℤ) : ℝ) *
              su2ClebschGordan ta tb tc (tal + 2) (tbe - 2) tga +
            Real.sqrt (((ta + tal) * (ta - tal + 2) : ℤ) : ℝ) *
              Real.sqrt (((tb - tbe) * (tb + tbe + 2) : ℤ) : ℝ) *
              su2ClebschGordan ta tb tc (tal - 2) (tbe + 2) tga := by
        linear_combination
          Real.sqrt (((tc + tga) * (tc - tga + 2) : ℤ) : ℝ) * hplus + hcomb + hcomb2
      rw [← mul_assoc, Real.mul_self_sqrt hnn_c, Real.mul_self_sqrt hnn_a1,
        Real.mul_self_sqrt hnn_b1, ← Real.sqrt_mul hnn_b1, ← Real.sqrt_mul hnn_a1] at htot
      have hmul1 : (((tb + tbe) * (tb - tbe + 2) : ℤ) : ℝ) *
          (((ta - tal) * (ta + tal + 2) : ℤ) : ℝ) =
          (((ta - tal) * (ta + tal + 2) * (tb + tbe) * (tb - tbe + 2) : ℤ) : ℝ) := by
        push_cast; ring
      have hmul2 : (((ta + tal) * (ta - tal + 2) : ℤ) : ℝ) *
          (((tb - tbe) * (tb + tbe + 2) : ℤ) : ℝ) =
          (((ta + tal) * (ta - tal + 2) * (tb - tbe) * (tb + tbe + 2) : ℤ) : ℝ) := by
        push_cast; ring
      rw [hmul1, hmul2] at htot
      have hdiag : (((tc + tga) * (tc - tga + 2) : ℤ) : ℝ) -
          ((((ta + tal) * (ta - tal + 2) : ℤ) : ℝ) +
            (((tb + tbe) * (tb - tbe + 2) : ℤ) : ℝ)) =
          ((tc * (tc + 2) - ta * (ta + 2) - tb * (tb + 2) - 2 * tal * tbe : ℤ) : ℝ) := by
        subst hsum; push_cast; ring
      linear_combination htot - hdiag * su2ClebschGordan ta tb tc tal tbe tga
    · -- Outside `-tc ≤ tga ≤ tc + 2 ∧ 0 ≤ ta, tb, tc ∧ |tal| ≤ ta ∧ |tbe| ≤ tb`:
      have hz0 : su2ClebschGordan ta tb tc tal tbe tga = 0 := by
        apply su2ClebschGordan_eq_zero_of_not_valid
        intro hv
        rcases hv with ⟨hta, htb, htc, _, _, _, _, htal_b, htbe_b, htga_b, _⟩
        rw [abs_le] at htga_b
        exact htc_bd ⟨htga_b.1, by omega, hta, htb, htc, htal_b, htbe_b⟩
      rw [hz0, mul_zero]
      -- Check the two RHS terms individually:
      have hr1 : Real.sqrt (((ta - tal) * (ta + tal + 2) * (tb + tbe) * (tb - tbe + 2) : ℤ) : ℝ) *
          su2ClebschGordan ta tb tc (tal + 2) (tbe - 2) tga = 0 := by
        by_cases hv1 : ValidSU2ClebschGordan ta tb tc (tal + 2) (tbe - 2) tga
        · rcases hv1 with ⟨hta, htb, htc, ⟨ka1, hka1⟩, ⟨kb1, hkb1⟩, _, _, htal1, htbe1, htga1, _⟩
          rw [abs_le] at htal1 htbe1 htga1
          have hbad : ¬ (|tal| ≤ ta ∧ |tbe| ≤ tb) := fun hb ↦
            htc_bd ⟨htga1.1, by omega, hta, htb, htc, hb.1, hb.2⟩
          simp only [abs_le] at hbad
          have hnonpos : ((ta - tal) * (ta + tal + 2) * (tb + tbe) * (tb - tbe + 2) : ℤ) ≤ 0 := by
            have : tal = -ta - 2 ∨ tbe = tb + 2 := by omega
            rcases this with rfl | rfl <;> ring_nf <;> omega
          rw [Real.sqrt_eq_zero_of_nonpos (by exact_mod_cast hnonpos), zero_mul]
        · rw [su2ClebschGordan_eq_zero_of_not_valid hv1, mul_zero]
      have hr2 : Real.sqrt (((ta + tal) * (ta - tal + 2) * (tb - tbe) * (tb + tbe + 2) : ℤ) : ℝ) *
          su2ClebschGordan ta tb tc (tal - 2) (tbe + 2) tga = 0 := by
        by_cases hv2 : ValidSU2ClebschGordan ta tb tc (tal - 2) (tbe + 2) tga
        · rcases hv2 with ⟨hta, htb, htc, ⟨ka2, hka2⟩, ⟨kb2, hkb2⟩, _, _, htal2, htbe2, htga2, _⟩
          rw [abs_le] at htal2 htbe2 htga2
          have hbad : ¬ (|tal| ≤ ta ∧ |tbe| ≤ tb) := fun hb ↦
            htc_bd ⟨htga2.1, by omega, hta, htb, htc, hb.1, hb.2⟩
          simp only [abs_le] at hbad
          have hnonpos : ((ta + tal) * (ta - tal + 2) * (tb - tbe) * (tb + tbe + 2) : ℤ) ≤ 0 := by
            have : tal = ta + 2 ∨ tbe = -tb - 2 := by omega
            rcases this with rfl | rfl <;> ring_nf <;> omega
          rw [Real.sqrt_eq_zero_of_nonpos (by exact_mod_cast hnonpos), zero_mul]
        · rw [su2ClebschGordan_eq_zero_of_not_valid hv2, mul_zero]
      rw [hr1, hr2, add_zero]
  · have hz0 : su2ClebschGordan ta tb tc tal tbe tga = 0 :=
      su2ClebschGordan_eq_zero_of_not_valid fun hv ↦ hsum hv.2.2.2.2.2.2.1
    have hz1 : su2ClebschGordan ta tb tc (tal + 2) (tbe - 2) tga = 0 :=
      su2ClebschGordan_eq_zero_of_not_valid fun hv ↦ hsum (by linarith [hv.2.2.2.2.2.2.1])
    have hz2 : su2ClebschGordan ta tb tc (tal - 2) (tbe + 2) tga = 0 :=
      su2ClebschGordan_eq_zero_of_not_valid fun hv ↦ hsum (by linarith [hv.2.2.2.2.2.2.1])
    simp [hz0, hz1, hz2]

private lemma cstep_alg_p
    (tc A xBD xCE xCD xBE xU4 xtc1 xtc3 fU4 fAm1 fBD fCE fAD fB fC fAE fCD fBE : ℝ)
    (h1 : xtc1 ≠ 0) (h3 : xtc3 ≠ 0) (hU : xU4 ≠ 0) :
    tc ^ 2 * ((64 * xBD * xCE * A * xU4 * xCD * xBE / (4 * xtc1 * xtc3)) *
      (((xtc3 * fAm1 * (xBD * fBD) * (xCE * fCE)) / (xU4 * fU4)) *
        fAD * fB * fC * fAE * (xCD * fCD) * (xBE * fBE))) =
    (4 * tc * xBD * xCE * xCD * xBE / xtc1) ^ 2 *
      (((xtc1 * (A * fAm1) * fBD * fCE) / fU4) *
        fAD * fB * fC * fAE * fCD * fBE) := by
  have c4 : (4 : ℝ) * (4 : ℝ)⁻¹ = 1 := by norm_num
  have c3 : xtc3 * xtc3⁻¹ = 1 := mul_inv_cancel₀ h3
  have cU : xU4 * xU4⁻¹ = 1 := mul_inv_cancel₀ hU
  have c1 : xtc1 * xtc1⁻¹ = 1 := mul_inv_cancel₀ h1
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow]
  calc tc ^ 2 * (64 * xBD * xCE * A * xU4 * xCD * xBE * (xtc3⁻¹ * (xtc1⁻¹ * 4⁻¹)) *
        (xtc3 * fAm1 * (xBD * fBD) * (xCE * fCE) * (fU4⁻¹ * xU4⁻¹) *
          fAD * fB * fC * fAE * (xCD * fCD) * (xBE * fBE)))
      = (16 * tc ^ 2 * xBD ^ 2 * xCE ^ 2 * xCD ^ 2 * xBE ^ 2 *
          A * fAm1 * fBD * fCE * fAD * fB * fC * fAE * fCD * fBE * xtc1⁻¹ * fU4⁻¹) *
          ((4 : ℝ) * 4⁻¹) * (xtc3 * xtc3⁻¹) * (xU4 * xU4⁻¹) := by ring
    _ = (16 * tc ^ 2 * xBD ^ 2 * xCE ^ 2 * xCD ^ 2 * xBE ^ 2 *
          A * fAm1 * fBD * fCE * fAD * fB * fC * fAE * fCD * fBE * xtc1⁻¹ * fU4⁻¹) *
          (xtc1 * xtc1⁻¹) := by rw [c4, c3, cU, c1]; ring
    _ = 4 ^ 2 * tc ^ 2 * xBD ^ 2 * xCE ^ 2 * xCD ^ 2 * xBE ^ 2 * (xtc1⁻¹) ^ 2 *
          (xtc1 * (A * fAm1) * fBD * fCE * fU4⁻¹ *
            fAD * fB * fC * fAE * fCD * fBE) := by ring

private lemma cstep_alg_m
    (xA1 xBD xCE xCD xBE xU4 xtc2 xtcm1 xtc1 fU40 fA fBD1 fCE1 fAD fB fC fAE fCD1 fBE1 : ℝ)
    (h1 : xtc1 ≠ 0) (hm1 : xtcm1 ≠ 0) (hU : xU4 ≠ 0) :
    xtc2 ^ 2 * ((64 * xBD * xCE * xA1 * xU4 * xCD * xBE / (4 * xtcm1 * xtc1)) *
      (((xtcm1 * (xA1 * fA) * fBD1 * fCE1) / fU40) *
        fAD * fB * fC * fAE * fCD1 * fBE1)) =
    (4 * xtc2 * xA1 * xU4 / xtc1) ^ 2 *
      (((xtc1 * fA * (xBD * fBD1) * (xCE * fCE1)) / (xU4 * fU40)) *
        fAD * fB * fC * fAE * (xCD * fCD1) * (xBE * fBE1)) := by
  have c4 : (4 : ℝ) * (4 : ℝ)⁻¹ = 1 := by norm_num
  have cm1 : xtcm1 * xtcm1⁻¹ = 1 := mul_inv_cancel₀ hm1
  have cU : xU4 * xU4⁻¹ = 1 := mul_inv_cancel₀ hU
  have c1 : xtc1 * xtc1⁻¹ = 1 := mul_inv_cancel₀ h1
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow]
  calc xtc2 ^ 2 * (64 * xBD * xCE * xA1 * xU4 * xCD * xBE * (xtc1⁻¹ * (xtcm1⁻¹ * 4⁻¹)) *
        (xtcm1 * (xA1 * fA) * fBD1 * fCE1 * fU40⁻¹ *
          fAD * fB * fC * fAE * fCD1 * fBE1))
      = (16 * xtc2 ^ 2 * xA1 ^ 2 * xU4 * xBD * xCE * xCD * xBE *
          fA * fBD1 * fCE1 * fAD * fB * fC * fAE * fCD1 * fBE1 * xtc1⁻¹ * fU40⁻¹) *
          ((4 : ℝ) * 4⁻¹) * (xtcm1 * xtcm1⁻¹) := by ring
    _ = (16 * xtc2 ^ 2 * xA1 ^ 2 * xU4 * xBD * xCE * xCD * xBE *
          fA * fBD1 * fCE1 * fAD * fB * fC * fAE * fCD1 * fBE1 * xtc1⁻¹ * fU40⁻¹) *
          (xtc1 * xtc1⁻¹) * (xU4 * xU4⁻¹) := by rw [c4, cm1, c1, cU]
    _ = 4 ^ 2 * xtc2 ^ 2 * xA1 ^ 2 * xU4 ^ 2 * (xtc1⁻¹) ^ 2 *
          (xtc1 * fA * (xBD * fBD1) * (xCE * fCE1) * (fU40⁻¹ * xU4⁻¹) *
            fAD * fB * fC * fAE * (xCD * fCD1) * (xBE * fBE1)) := by ring

/-- **Unconditional cleared coupled-spin `(tc ± 2)` three-term recurrence** for
`Hypergeometric.su2ClebschGordan`. -/
theorem su2ClebschGordan_cStep_threeTerm (ta tb tc tal tbe tga : ℤ) :
    ((tc * (tc + 2) * (tal - tbe) - tga * (ta - tb) * (ta + tb + 2) : ℤ) : ℝ) *
        su2ClebschGordan ta tb tc tal tbe tga =
      (tc : ℝ) * su2ClebschGordanStep ta tb tga (tc + 2) *
          su2ClebschGordan ta tb (tc + 2) tal tbe tga +
        ((tc + 2 : ℤ) : ℝ) * su2ClebschGordanStep ta tb tga tc *
          su2ClebschGordan ta tb (tc - 2) tal tbe tga := by
  by_cases htc0 : 0 ≤ tc
  · have hp_base_iff : ∀ tc' : ℤ, Even (tc' - tc) → 0 ≤ tc' →
        ((0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc' ∧
          Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc' + tga) ∧ tal + tbe = tga) ↔
        (0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
          Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧ tal + tbe = tga)) := by
      intro tc' ⟨k, hk⟩ htc'
      have he : Even (tc' + tga) ↔ Even (tc + tga) := by
        rw [show tc' + tga = (tc + tga) + 2 * k by omega]; exact even_add_two_mul _ _
      constructor <;> rintro ⟨h1, h2, _, h4, h5, h6, h7⟩
      · exact ⟨h1, h2, htc0, h4, h5, he.mp h6, h7⟩
      · exact ⟨h1, h2, htc', h4, h5, he.mpr h6, h7⟩
    by_cases hp : 0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
        Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧ tal + tbe = tga
    · rcases hp with ⟨hta, htb, _, hea, heb, hec, hsum⟩
      have hp0 : 0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
          Even (ta + tal) ∧ Even (tb + tbe) ∧ Even (tc + tga) ∧ tal + tbe = tga :=
        ⟨hta, htb, htc0, hea, heb, hec, hsum⟩
      have hdiv := parity_div_rels hea heb hec hsum
      dsimp only at hdiv
      obtain ⟨A, hA_def⟩ : ∃ x : ℤ, (ta + tb - tc) / 2 = x := ⟨_, rfl⟩
      obtain ⟨B, hB_def⟩ : ∃ x : ℤ, (ta - tal) / 2 = x := ⟨_, rfl⟩
      obtain ⟨C, hC_def⟩ : ∃ x : ℤ, (tb + tbe) / 2 = x := ⟨_, rfl⟩
      obtain ⟨D, hD_def⟩ : ∃ x : ℤ, (tc - tb + tal) / 2 = x := ⟨_, rfl⟩
      obtain ⟨E, hE_def⟩ : ∃ x : ℤ, (tc - ta - tbe) / 2 = x := ⟨_, rfl⟩
      rw [hA_def, hB_def, hC_def, hD_def, hE_def] at hdiv
      rcases hdiv with ⟨h2A, h2B, h2C, h2D, h2E⟩
      by_cases hab_mag : B < 0 ∨ C < 0 ∨ A + D < 0 ∨ A + E < 0
      · have z0 : su2ClebschGordan ta tb tc tal tbe tga = 0 := by
          rw [su2ClebschGordan_def, ite_pos hp0]
          dsimp only
          rw [hA_def, hB_def, hC_def, hD_def, hE_def,
            racahSum_eq_zero_of_invalid A B C D E (by omega), mul_zero]
        have zp : su2ClebschGordan ta tb (tc + 2) tal tbe tga = 0 := by
          rw [su2ClebschGordan_def,
            ite_pos ((hp_base_iff (tc + 2) ⟨1, by ring⟩ (by omega)).mpr hp0)]
          dsimp only
          have hsA : (ta + tb - (tc + 2)) / 2 = A - 1 := by omega
          have hsD : (tc + 2 - tb + tal) / 2 = D + 1 := by omega
          have hsE : (tc + 2 - ta - tbe) / 2 = E + 1 := by omega
          rw [hsA, hB_def, hC_def, hsD, hsE,
            racahSum_eq_zero_of_invalid (A - 1) B C (D + 1) (E + 1) (by omega), mul_zero]
        have zm : su2ClebschGordan ta tb (tc - 2) tal tbe tga = 0 := by
          by_cases htc2 : 2 ≤ tc
          · rw [su2ClebschGordan_def,
              ite_pos ((hp_base_iff (tc - 2) ⟨-1, by ring⟩ (by omega)).mpr hp0)]
            dsimp only
            have hsA : (ta + tb - (tc - 2)) / 2 = A + 1 := by omega
            have hsD : (tc - 2 - tb + tal) / 2 = D - 1 := by omega
            have hsE : (tc - 2 - ta - tbe) / 2 = E - 1 := by omega
            rw [hsA, hB_def, hC_def, hsD, hsE,
              racahSum_eq_zero_of_invalid (A + 1) B C (D - 1) (E - 1) (by omega), mul_zero]
          · exact su2ClebschGordan_eq_zero_of_not_valid fun hv ↦ htc2 (by linarith [hv.2.2.1])
        simp [z0, zp, zm]
      · push Not at hab_mag
        rcases hab_mag with ⟨hB0, hC0, hAD0, hAE0⟩
        have hracah := racahSum_cStep_threeTerm A B C D E
        have htc_eq : B + C + D + E = tc := by omega
        have htga_eq : C + D - B - E = tga := by omega
        have hta_eq : A + B + D = ta := by omega
        have htb_eq : A + C + E = tb := by omega
        have htal_eq : A + D - B = tal := by omega
        have htbe_eq : C - A - E = tbe := by omega
        dsimp only at hracah
        rw [htc_eq, htga_eq, hta_eq, htb_eq, htal_eq, htbe_eq] at hracah
        have htc1_pos : (0 : ℝ) < (tc + 1 : ℝ) := by exact_mod_cast (show 0 < tc + 1 by omega)
        obtain ⟨S0, hS0_def⟩ : ∃ v : ℝ, Real.sqrt (cgNormSq tc A B C D E) = v := ⟨_, rfl⟩
        have hterm_p :
            (tc : ℝ) * su2ClebschGordanStep ta tb tga (tc + 2) *
              su2ClebschGordan ta tb (tc + 2) tal tbe tga =
            (S0 / (tc + 1 : ℝ)) *
              (((4 * tc * (B + D + 1) * (C + E + 1) * (C + D + 1) * (B + E + 1) : ℤ) : ℝ) *
                racahSum (A - 1) B C (D + 1) (E + 1)) := by
          rw [su2ClebschGordan_def,
            ite_pos ((hp_base_iff (tc + 2) ⟨1, by ring⟩ (by omega)).mpr hp0)]
          dsimp only
          have hsA : (ta + tb - (tc + 2)) / 2 = A - 1 := by omega
          have hsD : (tc + 2 - tb + tal) / 2 = D + 1 := by omega
          have hsE : (tc + 2 - ta - tbe) / 2 = E + 1 := by omega
          rw [hsA, hB_def, hC_def, hsD, hsE]
          change (tc : ℝ) * su2ClebschGordanStep ta tb tga (tc + 2) *
              (Real.sqrt (cgNormSq (tc + 2) (A - 1) B C (D + 1) (E + 1)) *
                racahSum (A - 1) B C (D + 1) (E + 1)) = _
          by_cases hvp : tc = 0 ∨ A - 1 < 0 ∨ B + D + 1 ≤ 0 ∨ C + E + 1 ≤ 0 ∨
              C + D + 1 ≤ 0 ∨ B + E + 1 ≤ 0
          · rcases hvp with rfl | hA1 | hBD1 | hCE1 | hCD1 | hBE1
            · simp
            · simp [racahSum_eq_zero_of_invalid (A - 1) B C (D + 1) (E + 1) (by omega)]
            · rcases lt_or_eq_of_le hBD1 with hlt | heq
              · simp [racahSum_eq_zero_of_invalid (A - 1) B C (D + 1) (E + 1) (by omega)]
              · have hnum0 : ((tc + 2) ^ 2 - (ta - tb) ^ 2 : ℤ) = 0 := by
                  have : tc + 2 + ta - tb = 2 * (B + D + 1) := by omega
                  have h0 : tc + 2 + ta - tb = 0 := by omega
                  have : (tc + 2) ^ 2 - (ta - tb) ^ 2 =
                      (tc + 2 + ta - tb) * (tc + 2 - ta + tb) := by ring
                  rw [this, h0, zero_mul]
                simp [su2ClebschGordanStep_def, hnum0, heq]
            · rcases lt_or_eq_of_le hCE1 with hlt | heq
              · simp [racahSum_eq_zero_of_invalid (A - 1) B C (D + 1) (E + 1) (by omega)]
              · have hnum0 : ((tc + 2) ^ 2 - (ta - tb) ^ 2 : ℤ) = 0 := by
                  have : tc + 2 - ta + tb = 2 * (C + E + 1) := by omega
                  have h0 : tc + 2 - ta + tb = 0 := by omega
                  have : (tc + 2) ^ 2 - (ta - tb) ^ 2 =
                      (tc + 2 + ta - tb) * (tc + 2 - ta + tb) := by ring
                  rw [this, h0, mul_zero]
                simp [su2ClebschGordanStep_def, hnum0, heq]
            · rcases lt_or_eq_of_le hCD1 with hlt | heq
              · simp [racahSum_eq_zero_of_invalid (A - 1) B C (D + 1) (E + 1) (by omega)]
              · have hnum0 : ((tc + 2) ^ 2 - tga ^ 2 : ℤ) = 0 := by
                  have : tc + 2 + tga = 2 * (C + D + 1) := by omega
                  have h0 : tc + 2 + tga = 0 := by omega
                  have : (tc + 2) ^ 2 - tga ^ 2 = (tc + 2 + tga) * (tc + 2 - tga) := by ring
                  rw [this, h0, zero_mul]
                simp [su2ClebschGordanStep_def, hnum0, heq]
            · rcases lt_or_eq_of_le hBE1 with hlt | heq
              · simp [racahSum_eq_zero_of_invalid (A - 1) B C (D + 1) (E + 1) (by omega)]
              · have hnum0 : ((tc + 2) ^ 2 - tga ^ 2 : ℤ) = 0 := by
                  have : tc + 2 - tga = 2 * (B + E + 1) := by omega
                  have h0 : tc + 2 - tga = 0 := by omega
                  have : (tc + 2) ^ 2 - tga ^ 2 = (tc + 2 + tga) * (tc + 2 - tga) := by ring
                  rw [this, h0, mul_zero]
                simp [su2ClebschGordanStep_def, hnum0, heq]
          · push Not at hvp
            rcases hvp with ⟨htc_ne0, hA1, hBD1, hCE1, hCD1, hBE1⟩
            have htc_pos : 1 ≤ tc := by omega
            have hBD0 : 0 ≤ B + D := by omega
            have hCE0 : 0 ≤ C + E := by omega
            have hCD0 : 0 ≤ C + D := by omega
            have hBE0 : 0 ≤ B + E := by omega
            have hA0 : 0 ≤ A := by omega
            have hU40 : 0 ≤ A + B + C + D + E + 1 := by omega
            have hU42_nn : 0 ≤ A + B + C + D + E + 2 := by omega
            rw [← mul_assoc, ← mul_assoc]
            congr 1
            rw [su2ClebschGordanStep_def, ite_neg (by omega)]
            have hnum_eq : (((tc + 2) ^ 2 - (ta - tb) ^ 2) *
                ((ta + tb + 2) ^ 2 - (tc + 2) ^ 2) * ((tc + 2) ^ 2 - tga ^ 2) : ℤ) =
                64 * (B + D + 1) * (C + E + 1) * A * (A + B + C + D + E + 2) *
                  (C + D + 1) * (B + E + 1) := by
              have e1 : tc + 2 + ta - tb = 2 * (B + D + 1) := by omega
              have e2 : tc + 2 - ta + tb = 2 * (C + E + 1) := by omega
              have e3 : ta + tb - tc = 2 * A := by omega
              have e4 : ta + tb + tc + 4 = 2 * (A + B + C + D + E + 2) := by omega
              have e5 : tc + 2 + tga = 2 * (C + D + 1) := by omega
              have e6 : tc + 2 - tga = 2 * (B + E + 1) := by omega
              calc (((tc + 2) ^ 2 - (ta - tb) ^ 2) *
                      ((ta + tb + 2) ^ 2 - (tc + 2) ^ 2) * ((tc + 2) ^ 2 - tga ^ 2) : ℤ)
                  = (tc + 2 + ta - tb) * (tc + 2 - ta + tb) * (ta + tb - tc) *
                      (ta + tb + tc + 4) * (tc + 2 + tga) * (tc + 2 - tga) := by ring
                _ = 64 * (B + D + 1) * (C + E + 1) * A * (A + B + C + D + E + 2) *
                      (C + D + 1) * (B + E + 1) := by rw [e1, e2, e3, e4, e5, e6]; ring
            have hden_eq : (4 * ((tc + 2) ^ 2 - 1) : ℤ) = 4 * (tc + 1) * (tc + 3) := by ring
            have hstep_nn : 0 ≤ (((((tc + 2) ^ 2 - (ta - tb) ^ 2) *
                ((ta + tb + 2) ^ 2 - (tc + 2) ^ 2) * ((tc + 2) ^ 2 - tga ^ 2) : ℤ) : ℝ) /
                ((4 * ((tc + 2) ^ 2 - 1) : ℤ) : ℝ)) := by
              rw [hnum_eq, hden_eq]
              have hn : 0 ≤ ((64 * (B + D + 1) * (C + E + 1) * A *
                  (A + B + C + D + E + 2) * (C + D + 1) * (B + E + 1) : ℤ) : ℝ) := by
                exact_mod_cast (show 0 ≤ 64 * (B + D + 1) * (C + E + 1) * A *
                  (A + B + C + D + E + 2) * (C + D + 1) * (B + E + 1) by positivity)
              have hd : 0 < ((4 * (tc + 1) * (tc + 3) : ℤ) : ℝ) := by
                have : 0 < tc + 1 := by omega
                have : 0 < tc + 3 := by omega
                exact_mod_cast (show 0 < 4 * (tc + 1) * (tc + 3) by positivity)
              exact div_nonneg hn hd.le
            rw [mul_assoc (tc : ℝ), ← Real.sqrt_mul hstep_nn]
            have hcoef_r_nn : 0 ≤ (((4 * tc * (B + D + 1) * (C + E + 1) *
                (C + D + 1) * (B + E + 1) : ℤ) : ℝ) / (tc + 1 : ℝ)) := by
              have hn : 0 ≤ ((4 * tc * (B + D + 1) * (C + E + 1) *
                  (C + D + 1) * (B + E + 1) : ℤ) : ℝ) := by
                exact_mod_cast (show 0 ≤ 4 * tc * (B + D + 1) * (C + E + 1) *
                  (C + D + 1) * (B + E + 1) by positivity)
              exact div_nonneg hn htc1_pos.le
            have hrw_rhs : (S0 / (tc + 1 : ℝ)) *
                ((4 * tc * (B + D + 1) * (C + E + 1) * (C + D + 1) * (B + E + 1) : ℤ) : ℝ) =
                (((4 * tc * (B + D + 1) * (C + E + 1) * (C + D + 1) * (B + E + 1) : ℤ) : ℝ) /
                  (tc + 1 : ℝ)) * S0 := by ring
            rw [hrw_rhs, ← hS0_def]
            refine mul_sqrt_eq_mul_sqrt (by exact_mod_cast htc0) hcoef_r_nn ?_
            dsimp only [cgNormSq]
            rw [hnum_eq, hden_eq]
            have hs1 : B + (D + 1) = B + D + 1 := by ring
            have hs2 : C + (E + 1) = C + E + 1 := by ring
            have hs3 : (A - 1) + B + C + (D + 1) + (E + 1) + 1 =
                (A + B + C + D + E + 1) + 1 := by ring
            have hs4 : (A - 1) + (D + 1) = A + D := by ring
            have hs5 : (A - 1) + (E + 1) = A + E := by ring
            have hs6 : C + (D + 1) = C + D + 1 := by ring
            have hs7 : B + (E + 1) = B + E + 1 := by ring
            have hs8 : ((tc + 2 : ℤ) : ℝ) + 1 = ((tc + 3 : ℤ) : ℝ) := by push_cast; ring
            rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
              ← mul_factNat_of_nonneg hBD0, ← mul_factNat_of_nonneg hCE0,
              ← mul_factNat_of_nonneg hCD0, ← mul_factNat_of_nonneg hBE0,
              ← mul_factNat_of_nonneg hU40,
              show factNat A = ((A : ℤ) : ℝ) * factNat (A - 1) by
                conv_lhs => rw [show A = (A - 1) + 1 by ring, ← mul_factNat_of_nonneg hA1]
                rw [sub_add_cancel]]
            have htc1_ne : (tc + 1 : ℝ) ≠ 0 := htc1_pos.ne'
            have htc3_ne : ((tc + 3 : ℤ) : ℝ) ≠ 0 := by
              exact_mod_cast (show tc + 3 ≠ 0 by omega)
            have hU42_ne : ((A + B + C + D + E + 2 : ℤ) : ℝ) ≠ 0 := by
              exact_mod_cast (show A + B + C + D + E + 2 ≠ 0 by omega)
            rw [show ((A + B + C + D + E + 1) + 1 : ℤ) = A + B + C + D + E + 2 by ring]
            push_cast at htc3_ne hU42_ne ⊢
            exact cstep_alg_p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              htc1_ne htc3_ne hU42_ne
        have hterm_m :
            ((tc + 2 : ℤ) : ℝ) * su2ClebschGordanStep ta tb tga tc *
              su2ClebschGordan ta tb (tc - 2) tal tbe tga =
            (S0 / (tc + 1 : ℝ)) *
              (((4 * (tc + 2) * (A + 1) * (A + B + C + D + E + 1) : ℤ) : ℝ) *
                racahSum (A + 1) B C (D - 1) (E - 1)) := by
          by_cases htc2 : 2 ≤ tc
          · rw [su2ClebschGordan_def,
              ite_pos ((hp_base_iff (tc - 2) ⟨-1, by ring⟩ (by omega)).mpr hp0)]
            dsimp only
            have hsA : (ta + tb - (tc - 2)) / 2 = A + 1 := by omega
            have hsD : (tc - 2 - tb + tal) / 2 = D - 1 := by omega
            have hsE : (tc - 2 - ta - tbe) / 2 = E - 1 := by omega
            rw [hsA, hB_def, hC_def, hsD, hsE]
            change ((tc + 2 : ℤ) : ℝ) * su2ClebschGordanStep ta tb tga tc *
                (Real.sqrt (cgNormSq (tc - 2) (A + 1) B C (D - 1) (E - 1)) *
                  racahSum (A + 1) B C (D - 1) (E - 1)) = _
            by_cases hvm : A + 1 ≤ 0 ∨ A + B + C + D + E + 1 ≤ 0 ∨
                B + D - 1 < 0 ∨ C + E - 1 < 0 ∨ C + D - 1 < 0 ∨ B + E - 1 < 0
            · rcases hvm with hA1 | hU41 | hBD1 | hCE1 | hCD1 | hBE1
              · rcases lt_or_eq_of_le hA1 with hlt | heq
                · simp [racahSum_eq_zero_of_invalid (A + 1) B C (D - 1) (E - 1) (by omega)]
                · have hnum0 : ((ta + tb + 2) ^ 2 - tc ^ 2 : ℤ) = 0 := by
                    have : ta + tb + 2 - tc = 2 * (A + 1) := by omega
                    have h0 : ta + tb + 2 - tc = 0 := by omega
                    have : (ta + tb + 2) ^ 2 - tc ^ 2 =
                        (ta + tb + 2 - tc) * (ta + tb + 2 + tc) := by ring
                    rw [this, h0, zero_mul]
                  simp [su2ClebschGordanStep_def, hnum0, heq]
              · have : False := by omega
                exact this.elim
              · simp [racahSum_eq_zero_of_invalid (A + 1) B C (D - 1) (E - 1) (by omega)]
              · simp [racahSum_eq_zero_of_invalid (A + 1) B C (D - 1) (E - 1) (by omega)]
              · simp [racahSum_eq_zero_of_invalid (A + 1) B C (D - 1) (E - 1) (by omega)]
              · simp [racahSum_eq_zero_of_invalid (A + 1) B C (D - 1) (E - 1) (by omega)]
            · push Not at hvm
              rcases hvm with ⟨hA1, hU41, hBD1, hCE1, hCD1, hBE1⟩
              have hA0 : 0 ≤ A := by omega
              have hU40 : 0 ≤ A + B + C + D + E := by omega
              have hBD0 : 0 ≤ B + D := by omega
              have hCE0 : 0 ≤ C + E := by omega
              have hCD0 : 0 ≤ C + D := by omega
              have hBE0 : 0 ≤ B + E := by omega
              rw [← mul_assoc, ← mul_assoc]
              congr 1
              rw [su2ClebschGordanStep_def, ite_neg (by omega)]
              have hnum_eq : ((tc ^ 2 - (ta - tb) ^ 2) *
                  ((ta + tb + 2) ^ 2 - tc ^ 2) * (tc ^ 2 - tga ^ 2) : ℤ) =
                  64 * (B + D) * (C + E) * (A + 1) * (A + B + C + D + E + 1) *
                    (C + D) * (B + E) := by
                have e1 : tc + ta - tb = 2 * (B + D) := by omega
                have e2 : tc - ta + tb = 2 * (C + E) := by omega
                have e3 : ta + tb + 2 - tc = 2 * (A + 1) := by omega
                have e4 : ta + tb + 2 + tc = 2 * (A + B + C + D + E + 1) := by omega
                have e5 : tc + tga = 2 * (C + D) := by omega
                have e6 : tc - tga = 2 * (B + E) := by omega
                calc ((tc ^ 2 - (ta - tb) ^ 2) *
                        ((ta + tb + 2) ^ 2 - tc ^ 2) * (tc ^ 2 - tga ^ 2) : ℤ)
                    = (tc + ta - tb) * (tc - ta + tb) * (ta + tb + 2 - tc) *
                        (ta + tb + 2 + tc) * (tc + tga) * (tc - tga) := by ring
                  _ = 64 * (B + D) * (C + E) * (A + 1) * (A + B + C + D + E + 1) *
                        (C + D) * (B + E) := by rw [e1, e2, e3, e4, e5, e6]; ring
              have hden_eq : (4 * (tc ^ 2 - 1) : ℤ) = 4 * (tc - 1) * (tc + 1) := by ring
              have hstep_nn : 0 ≤ ((((tc ^ 2 - (ta - tb) ^ 2) *
                  ((ta + tb + 2) ^ 2 - tc ^ 2) * (tc ^ 2 - tga ^ 2) : ℤ) : ℝ) /
                  ((4 * (tc ^ 2 - 1) : ℤ) : ℝ)) := by
                rw [hnum_eq, hden_eq]
                have hn : 0 ≤ ((64 * (B + D) * (C + E) * (A + 1) *
                    (A + B + C + D + E + 1) * (C + D) * (B + E) : ℤ) : ℝ) := by
                  exact_mod_cast (show 0 ≤ 64 * (B + D) * (C + E) * (A + 1) *
                    (A + B + C + D + E + 1) * (C + D) * (B + E) by positivity)
                have hd : 0 < ((4 * (tc - 1) * (tc + 1) : ℤ) : ℝ) := by
                  have : 0 < tc - 1 := by omega
                  have : 0 < tc + 1 := by omega
                  exact_mod_cast (show 0 < 4 * (tc - 1) * (tc + 1) by positivity)
                exact div_nonneg hn hd.le
              rw [mul_assoc ((tc + 2 : ℤ) : ℝ), ← Real.sqrt_mul hstep_nn]
              have hcoef_r_nn : 0 ≤ (((4 * (tc + 2) * (A + 1) *
                  (A + B + C + D + E + 1) : ℤ) : ℝ) / (tc + 1 : ℝ)) := by
                have hn : 0 ≤ ((4 * (tc + 2) * (A + 1) *
                    (A + B + C + D + E + 1) : ℤ) : ℝ) := by
                  have : 0 ≤ tc + 2 := by omega
                  exact_mod_cast (show 0 ≤ 4 * (tc + 2) * (A + 1) *
                    (A + B + C + D + E + 1) by positivity)
                exact div_nonneg hn htc1_pos.le
              have hrw_rhs : (S0 / (tc + 1 : ℝ)) *
                  ((4 * (tc + 2) * (A + 1) * (A + B + C + D + E + 1) : ℤ) : ℝ) =
                  (((4 * (tc + 2) * (A + 1) * (A + B + C + D + E + 1) : ℤ) : ℝ) /
                    (tc + 1 : ℝ)) * S0 := by ring
              rw [hrw_rhs, ← hS0_def]
              refine mul_sqrt_eq_mul_sqrt (by exact_mod_cast (show 0 ≤ tc + 2 by omega))
                hcoef_r_nn ?_
              dsimp only [cgNormSq]
              rw [hnum_eq, hden_eq]
              have hs1 : B + (D - 1) = B + D - 1 := by ring
              have hs2 : C + (E - 1) = C + E - 1 := by ring
              have hs3 : (A + 1) + B + C + (D - 1) + (E - 1) + 1 =
                  A + B + C + D + E := by ring
              have hs4 : (A + 1) + (D - 1) = A + D := by ring
              have hs5 : (A + 1) + (E - 1) = A + E := by ring
              have hs6 : C + (D - 1) = C + D - 1 := by ring
              have hs7 : B + (E - 1) = B + E - 1 := by ring
              have hs8 : ((tc - 2 : ℤ) : ℝ) + 1 = ((tc - 1 : ℤ) : ℝ) := by push_cast; ring
              rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
                ← mul_factNat_of_nonneg hA0, ← mul_factNat_of_nonneg hU40,
                show factNat (B + D) = ((B + D : ℤ) : ℝ) * factNat (B + D - 1) by
                  conv_lhs =>
                    rw [show B + D = (B + D - 1) + 1 by ring, ← mul_factNat_of_nonneg hBD1]
                  rw [sub_add_cancel],
                show factNat (C + E) = ((C + E : ℤ) : ℝ) * factNat (C + E - 1) by
                  conv_lhs =>
                    rw [show C + E = (C + E - 1) + 1 by ring, ← mul_factNat_of_nonneg hCE1]
                  rw [sub_add_cancel],
                show factNat (C + D) = ((C + D : ℤ) : ℝ) * factNat (C + D - 1) by
                  conv_lhs =>
                    rw [show C + D = (C + D - 1) + 1 by ring, ← mul_factNat_of_nonneg hCD1]
                  rw [sub_add_cancel],
                show factNat (B + E) = ((B + E : ℤ) : ℝ) * factNat (B + E - 1) by
                  conv_lhs =>
                    rw [show B + E = (B + E - 1) + 1 by ring, ← mul_factNat_of_nonneg hBE1]
                  rw [sub_add_cancel]]
              have htc1_ne : (tc + 1 : ℝ) ≠ 0 := htc1_pos.ne'
              have htcm1_ne : ((tc - 1 : ℤ) : ℝ) ≠ 0 := by
                exact_mod_cast (show tc - 1 ≠ 0 by omega)
              have hU41_ne : ((A + B + C + D + E + 1 : ℤ) : ℝ) ≠ 0 := by
                exact_mod_cast (show A + B + C + D + E + 1 ≠ 0 by omega)
              push_cast at htcm1_ne hU41_ne ⊢
              exact cstep_alg_m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                htc1_ne htcm1_ne hU41_ne
          · -- `tc = 0` or `tc = 1`: both step weight and Racah sum vanish.
            have hstep0 : su2ClebschGordanStep ta tb tga tc = 0 := by
              rw [su2ClebschGordanStep_def, ite_pos (by omega)]
            have hr0 : racahSum (A + 1) B C (D - 1) (E - 1) = 0 := by
              exact racahSum_eq_zero_of_invalid (A + 1) B C (D - 1) (E - 1) (by omega)
            simp [hstep0, hr0]
        rw [su2ClebschGordan_def, ite_pos hp0]
        dsimp only
        rw [hA_def, hB_def, hC_def, hD_def, hE_def]
        change ((tc * (tc + 2) * (tal - tbe) - tga * (ta - tb) * (ta + tb + 2) : ℤ) : ℝ) *
            (Real.sqrt (cgNormSq tc A B C D E) * racahSum A B C D E) = _
        rw [hS0_def, hterm_p, hterm_m, ← mul_add, ← hracah]
        have hc1 : (tc + 1 : ℝ) * (tc + 1 : ℝ)⁻¹ = 1 := mul_inv_cancel₀ htc1_pos.ne'
        generalize (tc * (tc + 2) * (tal - tbe) - tga * (ta - tb) * (ta + tb + 2)) = M_int
        push_cast
        simp only [div_eq_mul_inv]
        linear_combination -(S0 * (M_int : ℝ) * racahSum A B C D E) * hc1
    · have z0 : su2ClebschGordan ta tb tc tal tbe tga = 0 := by
        rw [su2ClebschGordan_def, ite_neg hp]
      have zp : su2ClebschGordan ta tb (tc + 2) tal tbe tga = 0 := by
        rw [su2ClebschGordan_def,
          ite_neg (mt (hp_base_iff (tc + 2) ⟨1, by ring⟩ (by omega)).mp hp)]
      have zm : su2ClebschGordan ta tb (tc - 2) tal tbe tga = 0 := by
        by_cases htc2 : 2 ≤ tc
        · rw [su2ClebschGordan_def,
            ite_neg (mt (hp_base_iff (tc - 2) ⟨-1, by ring⟩ (by omega)).mp hp)]
        · exact su2ClebschGordan_eq_zero_of_not_valid fun hv ↦ htc2 (by linarith [hv.2.2.1])
      simp [z0, zp, zm]
  · -- `tc < 0`:
    have z0 : su2ClebschGordan ta tb tc tal tbe tga = 0 :=
      su2ClebschGordan_eq_zero_of_not_valid fun hv ↦ htc0 hv.2.2.1
    have zm : su2ClebschGordan ta tb (tc - 2) tal tbe tga = 0 :=
      su2ClebschGordan_eq_zero_of_not_valid fun hv ↦ htc0 (by linarith [hv.2.2.1])
    have zp : su2ClebschGordanStep ta tb tga (tc + 2) *
        su2ClebschGordan ta tb (tc + 2) tal tbe tga = 0 := by
      by_cases htc_le : tc + 2 ≤ 1
      · rw [su2ClebschGordanStep_def, ite_pos htc_le, zero_mul]
      · have : False := by omega
        exact this.elim
    rw [z0, zm, mul_zero, mul_zero, add_zero, mul_assoc, zp, mul_zero]

/-! ### 4. Spin-`1/2` Singlet Witness -/

/-- **Spin-`1/2` singlet witness**: `C^{0, 0}_{1/2, ±1/2; 1/2, ∓1/2} = ± 1 / √2`. -/
theorem su2ClebschGordan_singlet_witness :
    su2ClebschGordan 1 1 0 1 (-1) 0 = 1 / Real.sqrt 2 ∧
      su2ClebschGordan 1 1 0 (-1) 1 0 = -(1 / Real.sqrt 2) := by
  have h1 : su2ClebschGordan 1 1 0 1 (-1) 0 = 1 / Real.sqrt 2 := by
    have hp : (0 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 0 ∧
        Even ((1 : ℤ) + 1) ∧ Even ((1 : ℤ) + -1) ∧ Even ((0 : ℤ) + 0) ∧ (1 : ℤ) + -1 = 0 :=
      ⟨by omega, by omega, by omega, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, rfl⟩
    rw [su2ClebschGordan_def, ite_pos hp]
    dsimp only
    norm_num [racahSum_witness.1, Real.sqrt_div]
  have h2 : su2ClebschGordan 1 1 0 (-1) 1 0 = -(1 / Real.sqrt 2) := by
    have hp : (0 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 0 ∧
        Even ((1 : ℤ) + -1) ∧ Even ((1 : ℤ) + 1) ∧ Even ((0 : ℤ) + 0) ∧ (-1 : ℤ) + 1 = 0 :=
      ⟨by omega, by omega, by omega, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩, rfl⟩
    rw [su2ClebschGordan_def, ite_pos hp]
    dsimp only
    have hr : racahSum 1 1 1 (-1) (-1) = -1 := by
      rw [racahSum_def]
      simp [sum_range_succ, invFactInt_def]
    norm_num [hr, Real.sqrt_div]
  exact ⟨h1, h2⟩

end Hypergeometric
