/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.ModularSteinbergCup

/-!
# `(c, d)`-Smoothing Compatibility for Siegel Units and Modular Steinberg Cups

This module provides coprimality convenience bridges for smoothed Siegel units and modular
Steinberg cup elements on `X(M, N)`, proves exact `(c, d)`-smoothing cocycle laws for
`smoothedSiegelFunction`, `gammaMNUnitLeft`, `gammaMNUnitRight`, and `katoSiegelCup` in
`K₂(ℂ(X(M, N)))`, and transfers the smoothing identity to the archimedean Beilinson regulator
pairing against any weight-2 cusp form `f ∈ S₂(Γ(M, N))`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.gammaMNUnitLeftOfCoprime`,
  `PaperLib.NumberTheory.ModularForms.gammaMNUnitRightOfCoprime`,
  `PaperLib.NumberTheory.ModularForms.katoSiegelCupOfCoprime`: convenience constructors from
  `Nat.Coprime c.natAbs (6 * M)` and `Nat.Coprime d.natAbs (6 * N)`.

## Main results

* `PaperLib.NumberTheory.ModularForms.isCoprime_six_of_coprime_six_mul`,
  `PaperLib.NumberTheory.ModularForms.not_dvd_mul_of_coprime_six_mul`,
  `PaperLib.NumberTheory.ModularForms.coe_gammaMNUnitLeftOfCoprime`,
  `PaperLib.NumberTheory.ModularForms.coe_gammaMNUnitRightOfCoprime`: extracting
  `IsCoprime _ 6`, non-divisibility stability under coprime scaling, and interior evaluation.
* `PaperLib.NumberTheory.ModularForms.smoothedSiegelFunction_mul_smooth`,
  `PaperLib.NumberTheory.ModularForms.smoothedSiegelFunction_smoothing_compat`: multiplicative
  smoothing composition and symmetric `(c, c')`-cocycle identity on `ℍ`.
* `PaperLib.NumberTheory.ModularForms.gammaMNUnitLeft_mul_smooth`,
  `PaperLib.NumberTheory.ModularForms.gammaMNUnitLeft_smoothing_compat`,
  `PaperLib.NumberTheory.ModularForms.gammaMNUnitRight_mul_smooth`,
  `PaperLib.NumberTheory.ModularForms.gammaMNUnitRight_smoothing_compat`: lifted smoothing
  composition and compatibility for horizontal and vertical modular units on `X(M, N)`.
* `PaperLib.NumberTheory.ModularForms.katoSiegelCup_smoothing_compat_left`,
  `PaperLib.NumberTheory.ModularForms.katoSiegelCup_smoothing_compat_right`,
  `PaperLib.NumberTheory.ModularForms.katoSiegelCup_smoothing_compat`: left, right, and joint
  four-term `(c, d)`-smoothing compatibility in `K₂(ℂ(X(M, N)))`.
* `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_katoSiegelCup_smoothing_compat`:
  induced `(c, c')`-smoothing compatibility for `beilinsonRegulatorPairing` against
  `f ∈ S₂(Γ(M, N))`.

## References

* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [D. S. Kubert and S. Lang, *Modular Units*][kubert-lang1981] (1981), Grundlehren math. Wiss.
  244, Springer-Verlag.
* [A. J. Scholl, *An introduction to Kato's Euler systems*][scholl1998] (1998), LMS Lecture
  Note Ser. 254, Cambridge Univ. Press, 379--460.
-/

public noncomputable section

open Complex UpperHalfPlane TauCeti TauCeti.RiemannSurface
open _root_.CongruenceSubgroup hiding Gamma
open _root_.Subgroup.CompactifiedQuotient
open Matrix Matrix.SpecialLinearGroup

open scoped MatrixGroups ModularForm OnePoint Pointwise

namespace PaperLib.NumberTheory.ModularForms

section CoprimeBridge

/-- Extract `IsCoprime c 6` from `Nat.Coprime c.natAbs (6 * N)`. -/
theorem isCoprime_six_of_coprime_six_mul {c : ℤ} {N : ℕ}
    (hc : Nat.Coprime c.natAbs (6 * N)) : IsCoprime c 6 :=
  Int.isCoprime_iff_nat_coprime.mpr
    (by simpa using hc.coprime_dvd_right (dvd_mul_right 6 N))

/-- From `Nat.Coprime c.natAbs (6 * N)` and `¬ (N : ℤ) ∣ a`, deduce `¬ (N : ℤ) ∣ c * a`. -/
theorem not_dvd_mul_of_coprime_six_mul {c a : ℤ} {N : ℕ}
    (hc : Nat.Coprime c.natAbs (6 * N)) (ha : ¬ (N : ℤ) ∣ a) :
    ¬ (N : ℤ) ∣ c * a := by
  have hcop : IsCoprime c (N : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr
      (by simpa using hc.coprime_dvd_right (dvd_mul_left N 6))
  exact fun h ↦ ha (hcop.symm.dvd_of_dvd_mul_left h)

/-- Convenience wrapper for `gammaMNUnitLeft` using `Nat.Coprime c.natAbs (6 * M)`. -/
def gammaMNUnitLeftOfCoprime (M N : ℕ) [NeZero M] [NeZero N] {c : ℤ}
    (hc : Nat.Coprime c.natAbs (6 * M)) (a₀ : ℤ) (ha : ¬ (M : ℤ) ∣ a₀) :
    (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ :=
  gammaMNUnitLeft M N (isCoprime_six_of_coprime_six_mul hc) a₀ ha
    (not_dvd_mul_of_coprime_six_mul hc ha)

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.gammaMNUnitLeftOfCoprime`. -/
theorem gammaMNUnitLeftOfCoprime_def (M N : ℕ) [NeZero M] [NeZero N] {c : ℤ}
    (hc : Nat.Coprime c.natAbs (6 * M)) (a₀ : ℤ) (ha : ¬ (M : ℤ) ∣ a₀) :
    gammaMNUnitLeftOfCoprime M N hc a₀ ha =
      gammaMNUnitLeft M N (isCoprime_six_of_coprime_six_mul hc) a₀ ha
        (not_dvd_mul_of_coprime_six_mul hc ha) := by
  rw [gammaMNUnitLeftOfCoprime]

/-- Interior evaluation of `gammaMNUnitLeftOfCoprime` on `ℍ`. -/
@[simp]
theorem coe_gammaMNUnitLeftOfCoprime (M N : ℕ) [NeZero M] [NeZero N] {c : ℤ}
    (hc : Nat.Coprime c.natAbs (6 * M)) (a₀ : ℤ) (ha : ¬ (M : ℤ) ∣ a₀) (τ : ℍ) :
    (gammaMNUnitLeftOfCoprime M N hc a₀ ha :
        MeromorphicFunction ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) =
      ((smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] τ : ℂ) : OnePoint ℂ) := by
  rw [gammaMNUnitLeftOfCoprime_def, coe_gammaMNUnitLeft]

/-- Convenience wrapper for `gammaMNUnitRight` using `Nat.Coprime d.natAbs (6 * N)`. -/
def gammaMNUnitRightOfCoprime (M N : ℕ) [NeZero M] [NeZero N] {d : ℤ}
    (hd : Nat.Coprime d.natAbs (6 * N)) (a₁ : ℤ) (ha : ¬ (N : ℤ) ∣ a₁) :
    (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ :=
  gammaMNUnitRight M N (isCoprime_six_of_coprime_six_mul hd) a₁ ha
    (not_dvd_mul_of_coprime_six_mul hd ha)

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.gammaMNUnitRightOfCoprime`. -/
theorem gammaMNUnitRightOfCoprime_def (M N : ℕ) [NeZero M] [NeZero N] {d : ℤ}
    (hd : Nat.Coprime d.natAbs (6 * N)) (a₁ : ℤ) (ha : ¬ (N : ℤ) ∣ a₁) :
    gammaMNUnitRightOfCoprime M N hd a₁ ha =
      gammaMNUnitRight M N (isCoprime_six_of_coprime_six_mul hd) a₁ ha
        (not_dvd_mul_of_coprime_six_mul hd ha) := by
  rw [gammaMNUnitRightOfCoprime]

/-- Interior evaluation of `gammaMNUnitRightOfCoprime` on `ℍ`. -/
@[simp]
theorem coe_gammaMNUnitRightOfCoprime (M N : ℕ) [NeZero M] [NeZero N] {d : ℤ}
    (hd : Nat.Coprime d.natAbs (6 * N)) (a₁ : ℤ) (ha : ¬ (N : ℤ) ∣ a₁) (τ : ℍ) :
    (gammaMNUnitRightOfCoprime M N hd a₁ ha :
        MeromorphicFunction ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) =
      ((smoothedSiegelFunction d ![0, (a₁ : ℝ) / N] τ : ℂ) : OnePoint ℂ) := by
  rw [gammaMNUnitRightOfCoprime_def, coe_gammaMNUnitRight]

/-- Convenience wrapper for `katoSiegelCup` using `Nat.Coprime c.natAbs (6 * M)` and
`Nat.Coprime d.natAbs (6 * N)`. -/
def katoSiegelCupOfCoprime (M N : ℕ) [NeZero M] [NeZero N] {c d : ℤ}
    (hc : Nat.Coprime c.natAbs (6 * M)) (hd : Nat.Coprime d.natAbs (6 * N))
    (a₀ a₁ : ℤ) (ha₀ : ¬ (M : ℤ) ∣ a₀) (ha₁ : ¬ (N : ℤ) ∣ a₁) :
    MilnorKTheory.MilnorKGroup (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient) 2 :=
  katoSiegelCup M N (isCoprime_six_of_coprime_six_mul hc)
    (isCoprime_six_of_coprime_six_mul hd) a₀ a₁ ha₀ (not_dvd_mul_of_coprime_six_mul hc ha₀)
    ha₁ (not_dvd_mul_of_coprime_six_mul hd ha₁)

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.katoSiegelCupOfCoprime`. -/
theorem katoSiegelCupOfCoprime_def (M N : ℕ) [NeZero M] [NeZero N] {c d : ℤ}
    (hc : Nat.Coprime c.natAbs (6 * M)) (hd : Nat.Coprime d.natAbs (6 * N))
    (a₀ a₁ : ℤ) (ha₀ : ¬ (M : ℤ) ∣ a₀) (ha₁ : ¬ (N : ℤ) ∣ a₁) :
    katoSiegelCupOfCoprime M N hc hd a₀ a₁ ha₀ ha₁ =
      katoSiegelCup M N (isCoprime_six_of_coprime_six_mul hc)
        (isCoprime_six_of_coprime_six_mul hd) a₀ a₁ ha₀ (not_dvd_mul_of_coprime_six_mul hc ha₀)
        ha₁ (not_dvd_mul_of_coprime_six_mul hd ha₁) := by
  rw [katoSiegelCupOfCoprime]

end CoprimeBridge

section SmoothingLaws

/-- **Multiplicative smoothing composition**: `{}_c g_r(τ)^{c'^2} * {}_{c'} g_{c • r}(τ) =
{}_{c * c'} g_r(τ)` on `ℍ`. -/
theorem smoothedSiegelFunction_mul_smooth (c c' : ℤ) (r : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ)) :
    smoothedSiegelFunction c r τ ^ (c'.natAbs ^ 2) *
        smoothedSiegelFunction c' (c • r) τ =
      smoothedSiegelFunction (c * c') r τ := by
  have hg1 : TauCeti.ModularForm.siegelFunction (c • r) τ ≠ 0 :=
    TauCeti.ModularForm.siegelFunction_ne_zero hcr hτ
  have hsmul : c' • (c • r) = (c * c') • r := by
    rw [smul_smul, mul_comm]
  have hpow : c.natAbs ^ 2 * c'.natAbs ^ 2 = (c * c').natAbs ^ 2 := by
    rw [Int.natAbs_mul, mul_pow]
  rw [smoothedSiegelFunction_def, smoothedSiegelFunction_def, smoothedSiegelFunction_def,
    div_pow, ← pow_mul, hpow, hsmul]
  field_simp [hg1]

/-- **Symmetry cocycle for `smoothedSiegelFunction`**:
`{}_c g_r(τ)^{c'^2} * ({}_c g_{c' • r}(τ))⁻¹ = {}_{c'} g_r(τ)^{c^2} * ({}_{c'} g_{c • r}(τ))⁻¹`. -/
theorem smoothedSiegelFunction_smoothing_compat (c c' : ℤ) (r : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    (hc'r : ∀ s : Fin 2 → ℤ, c' • r ≠ fun i ↦ (s i : ℝ))
    (hcc'r : ∀ s : Fin 2 → ℤ, (c * c') • r ≠ fun i ↦ (s i : ℝ)) :
    smoothedSiegelFunction c r τ ^ (c'.natAbs ^ 2) *
        (smoothedSiegelFunction c (c' • r) τ)⁻¹ =
      smoothedSiegelFunction c' r τ ^ (c.natAbs ^ 2) *
        (smoothedSiegelFunction c' (c • r) τ)⁻¹ := by
  have hcc' : ∀ s : Fin 2 → ℤ, c • (c' • r) ≠ fun i ↦ (s i : ℝ) := fun s ↦ by
    rw [smul_smul]
    exact hcc'r s
  have hc'c : ∀ s : Fin 2 → ℤ, c' • (c • r) ≠ fun i ↦ (s i : ℝ) := fun s ↦ by
    rw [smul_smul, mul_comm]
    exact hcc'r s
  have hne₁ : smoothedSiegelFunction c (c' • r) τ ≠ 0 :=
    smoothedSiegelFunction_ne_zero hc'r hcc' hτ
  have hne₂ : smoothedSiegelFunction c' (c • r) τ ≠ 0 :=
    smoothedSiegelFunction_ne_zero hcr hc'c hτ
  have hmul₁ := smoothedSiegelFunction_mul_smooth c c' r hτ hcr
  have hmul₂ := smoothedSiegelFunction_mul_smooth c' c r hτ hc'r
  have heq : smoothedSiegelFunction c r τ ^ (c'.natAbs ^ 2) *
        smoothedSiegelFunction c' (c • r) τ =
      smoothedSiegelFunction c' r τ ^ (c.natAbs ^ 2) *
        smoothedSiegelFunction c (c' • r) τ := by
    rw [hmul₁, hmul₂, mul_comm]
  rw [eq_comm]
  calc smoothedSiegelFunction c' r τ ^ (c.natAbs ^ 2) *
        (smoothedSiegelFunction c' (c • r) τ)⁻¹
      = (smoothedSiegelFunction c' r τ ^ (c.natAbs ^ 2) *
          smoothedSiegelFunction c (c' • r) τ) *
          (smoothedSiegelFunction c (c' • r) τ)⁻¹ *
          (smoothedSiegelFunction c' (c • r) τ)⁻¹ := by
        rw [mul_assoc _ (smoothedSiegelFunction c (c' • r) τ),
          mul_inv_cancel₀ hne₁, mul_one]
    _ = (smoothedSiegelFunction c r τ ^ (c'.natAbs ^ 2) *
          smoothedSiegelFunction c' (c • r) τ) *
          (smoothedSiegelFunction c (c' • r) τ)⁻¹ *
          (smoothedSiegelFunction c' (c • r) τ)⁻¹ := by rw [heq]
    _ = smoothedSiegelFunction c r τ ^ (c'.natAbs ^ 2) *
          (smoothedSiegelFunction c (c' • r) τ)⁻¹ := by
        rw [mul_right_comm _ (smoothedSiegelFunction c' (c • r) τ),
          mul_right_comm _ (smoothedSiegelFunction c' (c • r) τ),
          mul_assoc _ (smoothedSiegelFunction c' (c • r) τ)⁻¹,
          inv_mul_cancel₀ hne₂, mul_one]

private lemma smul_vec_left_eq (M : ℕ) (c a₀ : ℤ) :
    c • ![(a₀ : ℝ) / M, 0] = ![((c * a₀ : ℤ) : ℝ) / M, 0] := by
  ext i
  fin_cases i <;> simp [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc]

private lemma smul_vec_right_eq (N : ℕ) (d a₁ : ℤ) :
    d • ![0, (a₁ : ℝ) / N] = ![0, ((d * a₁ : ℤ) : ℝ) / N] := by
  ext i
  fin_cases i <;> simp [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc]

private lemma nonint_left_of_not_dvd {M : ℕ} [NeZero M] (a : ℤ) (ha : ¬ (M : ℤ) ∣ a) :
    ∀ s : Fin 2 → ℤ, ![(a : ℝ) / M, 0] ≠ fun i ↦ (s i : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  intro s hs
  have h0 : (a : ℝ) / M = (s 0 : ℝ) := by simpa using congrFun hs 0
  exact ha ⟨s 0, by exact_mod_cast ((div_eq_iff hM0).mp h0).trans (mul_comm _ _)⟩

private lemma nonint_right_of_not_dvd {N : ℕ} [NeZero N] (a : ℤ) (ha : ¬ (N : ℤ) ∣ a) :
    ∀ s : Fin 2 → ℤ, ![0, (a : ℝ) / N] ≠ fun i ↦ (s i : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  intro s hs
  have h1 : (a : ℝ) / N = (s 1 : ℝ) := by simpa using congrFun hs 1
  exact ha ⟨s 1, by exact_mod_cast ((div_eq_iff hN0).mp h1).trans (mul_comm _ _)⟩

/-- Multiplicative smoothing composition for `gammaMNUnitLeft`. -/
theorem gammaMNUnitLeft_mul_smooth (M N : ℕ) [NeZero M] [NeZero N] {c c' : ℤ}
    (hc6 : IsCoprime c 6) (hc'6 : IsCoprime c' 6) (a₀ : ℤ)
    (ha : ¬ (M : ℤ) ∣ a₀) (hca : ¬ (M : ℤ) ∣ c * a₀)
    (hcca : ¬ (M : ℤ) ∣ (c * c') * a₀) :
    have hcca' : ¬ (M : ℤ) ∣ c' * (c * a₀) := by
      simpa [mul_assoc, mul_left_comm] using hcca
    gammaMNUnitLeft M N hc6 a₀ ha hca ^ (c'.natAbs ^ 2) *
        gammaMNUnitLeft M N hc'6 (c * a₀) hca hcca' =
      gammaMNUnitLeft M N (hc6.mul_left hc'6) a₀ ha hcca := by
  intro hcca'
  apply Units.ext
  refine meromorphicFunction_ext fun τ ↦ ?_
  rw [Units.val_mul, Units.val_pow_eq_pow_val]
  have hpow : ((gammaMNUnitLeft M N hc6 a₀ ha hca :
      MeromorphicFunction ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient) ^
        (c'.natAbs ^ 2)) (ofQuotient (Quotient.mk _ τ)) =
      ((smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] τ ^ (c'.natAbs ^ 2) : ℂ) : OnePoint ℂ) := by
    induction (c'.natAbs ^ 2) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, MeromorphicFunction.mul_apply_of_eq_coe ih (coe_gammaMNUnitLeft _ _ _ _ _ _ τ),
        pow_succ]
  rw [MeromorphicFunction.mul_apply_of_eq_coe hpow (coe_gammaMNUnitLeft _ _ _ _ _ _ τ),
    coe_gammaMNUnitLeft, ← smul_vec_left_eq M c a₀]
  congr 1
  exact smoothedSiegelFunction_mul_smooth c c' ![(a₀ : ℝ) / M, 0] τ.im_pos
    (by simpa only [smul_vec_left_eq] using nonint_left_of_not_dvd (c * a₀) hca)

/-- `(c, c')`-smoothing symmetry for `gammaMNUnitLeft`. -/
theorem gammaMNUnitLeft_smoothing_compat (M N : ℕ) [NeZero M] [NeZero N] {c c' : ℤ}
    (hc6 : IsCoprime c 6) (hc'6 : IsCoprime c' 6) (a₀ : ℤ)
    (ha : ¬ (M : ℤ) ∣ a₀) (hca : ¬ (M : ℤ) ∣ c * a₀) (hc'a : ¬ (M : ℤ) ∣ c' * a₀)
    (hcca : ¬ (M : ℤ) ∣ (c * c') * a₀) :
    have hcc'a : ¬ (M : ℤ) ∣ c * (c' * a₀) := by
      simpa [mul_assoc] using hcca
    have hc'ca : ¬ (M : ℤ) ∣ c' * (c * a₀) := by
      simpa [mul_assoc, mul_left_comm] using hcca
    gammaMNUnitLeft M N hc6 a₀ ha hca ^ (c'.natAbs ^ 2) *
        (gammaMNUnitLeft M N hc6 (c' * a₀) hc'a hcc'a)⁻¹ =
      gammaMNUnitLeft M N hc'6 a₀ ha hc'a ^ (c.natAbs ^ 2) *
        (gammaMNUnitLeft M N hc'6 (c * a₀) hca hc'ca)⁻¹ := by
  intro hcc'a hc'ca
  have h1 := gammaMNUnitLeft_mul_smooth M N hc6 hc'6 a₀ ha hca hcca
  have h2 := gammaMNUnitLeft_mul_smooth M N hc'6 hc6 a₀ ha hc'a
    (by simpa [mul_comm] using hcca)
  have hcc_eq : gammaMNUnitLeft M N (hc6.mul_left hc'6) a₀ ha hcca =
      gammaMNUnitLeft M N (hc'6.mul_left hc6) a₀ ha (by simpa [mul_comm] using hcca) := by
    apply Units.ext
    refine meromorphicFunction_ext fun τ ↦ ?_
    rw [coe_gammaMNUnitLeft, coe_gammaMNUnitLeft, mul_comm c c']
  dsimp only at h1 h2
  rw [hcc_eq, ← h2] at h1
  calc gammaMNUnitLeft M N hc6 a₀ ha hca ^ (c'.natAbs ^ 2) *
        (gammaMNUnitLeft M N hc6 (c' * a₀) hc'a hcc'a)⁻¹
      = (gammaMNUnitLeft M N hc6 a₀ ha hca ^ (c'.natAbs ^ 2) *
          gammaMNUnitLeft M N hc'6 (c * a₀) hca hc'ca) *
          (gammaMNUnitLeft M N hc'6 (c * a₀) hca hc'ca)⁻¹ *
          (gammaMNUnitLeft M N hc6 (c' * a₀) hc'a hcc'a)⁻¹ := by
        rw [mul_inv_cancel_right]
    _ = (gammaMNUnitLeft M N hc'6 a₀ ha hc'a ^ (c.natAbs ^ 2) *
          gammaMNUnitLeft M N hc6 (c' * a₀) hc'a hcc'a) *
          (gammaMNUnitLeft M N hc'6 (c * a₀) hca hc'ca)⁻¹ *
          (gammaMNUnitLeft M N hc6 (c' * a₀) hc'a hcc'a)⁻¹ := by rw [h1]
    _ = gammaMNUnitLeft M N hc'6 a₀ ha hc'a ^ (c.natAbs ^ 2) *
          (gammaMNUnitLeft M N hc'6 (c * a₀) hca hc'ca)⁻¹ := by
        rw [mul_right_comm _ (gammaMNUnitLeft M N hc6 (c' * a₀) hc'a hcc'a),
          mul_inv_cancel_right]

/-- Multiplicative smoothing composition for `gammaMNUnitRight`. -/
theorem gammaMNUnitRight_mul_smooth (M N : ℕ) [NeZero M] [NeZero N] {d d' : ℤ}
    (hd6 : IsCoprime d 6) (hd'6 : IsCoprime d' 6) (a₁ : ℤ)
    (ha : ¬ (N : ℤ) ∣ a₁) (hda : ¬ (N : ℤ) ∣ d * a₁)
    (hdda : ¬ (N : ℤ) ∣ (d * d') * a₁) :
    have hdda' : ¬ (N : ℤ) ∣ d' * (d * a₁) := by
      simpa [mul_assoc, mul_left_comm] using hdda
    gammaMNUnitRight M N hd6 a₁ ha hda ^ (d'.natAbs ^ 2) *
        gammaMNUnitRight M N hd'6 (d * a₁) hda hdda' =
      gammaMNUnitRight M N (hd6.mul_left hd'6) a₁ ha hdda := by
  intro hdda'
  apply Units.ext
  refine meromorphicFunction_ext fun τ ↦ ?_
  rw [Units.val_mul, Units.val_pow_eq_pow_val]
  have hpow : ((gammaMNUnitRight M N hd6 a₁ ha hda :
      MeromorphicFunction ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient) ^
        (d'.natAbs ^ 2)) (ofQuotient (Quotient.mk _ τ)) =
      ((smoothedSiegelFunction d ![0, (a₁ : ℝ) / N] τ ^ (d'.natAbs ^ 2) : ℂ) : OnePoint ℂ) := by
    induction (d'.natAbs ^ 2) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, MeromorphicFunction.mul_apply_of_eq_coe ih (coe_gammaMNUnitRight _ _ _ _ _ _ τ),
        pow_succ]
  rw [MeromorphicFunction.mul_apply_of_eq_coe hpow (coe_gammaMNUnitRight _ _ _ _ _ _ τ),
    coe_gammaMNUnitRight, ← smul_vec_right_eq N d a₁]
  congr 1
  exact smoothedSiegelFunction_mul_smooth d d' ![0, (a₁ : ℝ) / N] τ.im_pos
    (by simpa only [smul_vec_right_eq] using nonint_right_of_not_dvd (d * a₁) hda)

/-- `(d, d')`-smoothing symmetry for `gammaMNUnitRight`. -/
theorem gammaMNUnitRight_smoothing_compat (M N : ℕ) [NeZero M] [NeZero N] {d d' : ℤ}
    (hd6 : IsCoprime d 6) (hd'6 : IsCoprime d' 6) (a₁ : ℤ)
    (ha : ¬ (N : ℤ) ∣ a₁) (hda : ¬ (N : ℤ) ∣ d * a₁) (hd'a : ¬ (N : ℤ) ∣ d' * a₁)
    (hdda : ¬ (N : ℤ) ∣ (d * d') * a₁) :
    have hdd'a : ¬ (N : ℤ) ∣ d * (d' * a₁) := by
      simpa [mul_assoc] using hdda
    have hd'da : ¬ (N : ℤ) ∣ d' * (d * a₁) := by
      simpa [mul_assoc, mul_left_comm] using hdda
    gammaMNUnitRight M N hd6 a₁ ha hda ^ (d'.natAbs ^ 2) *
        (gammaMNUnitRight M N hd6 (d' * a₁) hd'a hdd'a)⁻¹ =
      gammaMNUnitRight M N hd'6 a₁ ha hd'a ^ (d.natAbs ^ 2) *
        (gammaMNUnitRight M N hd'6 (d * a₁) hda hd'da)⁻¹ := by
  intro hdd'a hd'da
  have h1 := gammaMNUnitRight_mul_smooth M N hd6 hd'6 a₁ ha hda hdda
  have h2 := gammaMNUnitRight_mul_smooth M N hd'6 hd6 a₁ ha hd'a
    (by simpa [mul_comm] using hdda)
  have hdd_eq : gammaMNUnitRight M N (hd6.mul_left hd'6) a₁ ha hdda =
      gammaMNUnitRight M N (hd'6.mul_left hd6) a₁ ha (by simpa [mul_comm] using hdda) := by
    apply Units.ext
    refine meromorphicFunction_ext fun τ ↦ ?_
    rw [coe_gammaMNUnitRight, coe_gammaMNUnitRight, mul_comm d d']
  dsimp only at h1 h2
  rw [hdd_eq, ← h2] at h1
  calc gammaMNUnitRight M N hd6 a₁ ha hda ^ (d'.natAbs ^ 2) *
        (gammaMNUnitRight M N hd6 (d' * a₁) hd'a hdd'a)⁻¹
      = (gammaMNUnitRight M N hd6 a₁ ha hda ^ (d'.natAbs ^ 2) *
          gammaMNUnitRight M N hd'6 (d * a₁) hda hd'da) *
          (gammaMNUnitRight M N hd'6 (d * a₁) hda hd'da)⁻¹ *
          (gammaMNUnitRight M N hd6 (d' * a₁) hd'a hdd'a)⁻¹ := by
        rw [mul_inv_cancel_right]
    _ = (gammaMNUnitRight M N hd'6 a₁ ha hd'a ^ (d.natAbs ^ 2) *
          gammaMNUnitRight M N hd6 (d' * a₁) hd'a hdd'a) *
          (gammaMNUnitRight M N hd'6 (d * a₁) hda hd'da)⁻¹ *
          (gammaMNUnitRight M N hd6 (d' * a₁) hd'a hdd'a)⁻¹ := by rw [h1]
    _ = gammaMNUnitRight M N hd'6 a₁ ha hd'a ^ (d.natAbs ^ 2) *
          (gammaMNUnitRight M N hd'6 (d * a₁) hda hd'da)⁻¹ := by
        rw [mul_right_comm _ (gammaMNUnitRight M N hd6 (d' * a₁) hd'a hdd'a),
          mul_inv_cancel_right]

private lemma symbol₂_pow_right {R : Type*} [CommRing R] (u v : Rˣ) (n : ℕ) :
    MilnorKTheory.symbol₂ u (v ^ n) = n • MilnorKTheory.symbol₂ u v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, MilnorKTheory.symbol₂_mul_right, ih, succ_nsmul]

/-- **Left `(c, c')`-smoothing compatibility for `katoSiegelCup`** in `K₂(ℂ(X(M, N)))`:
`(c'^2 - σ_{c',1}) z_{c,d}(a₀, a₁) = (c^2 - σ_{c,1}) z_{c',d}(a₀, a₁)`. -/
theorem katoSiegelCup_smoothing_compat_left (M N : ℕ) [NeZero M] [NeZero N]
    {c c' d : ℤ} (hc6 : IsCoprime c 6) (hc'6 : IsCoprime c' 6) (hd6 : IsCoprime d 6)
    (a₀ a₁ : ℤ) (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (hc'a₀ : ¬ (M : ℤ) ∣ c' * a₀) (hcca₀ : ¬ (M : ℤ) ∣ (c * c') * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁) :
    have hcc'a₀ : ¬ (M : ℤ) ∣ c * (c' * a₀) := by simpa [mul_assoc] using hcca₀
    have hc'ca₀ : ¬ (M : ℤ) ∣ c' * (c * a₀) := by
      simpa [mul_assoc, mul_left_comm] using hcca₀
    (c'.natAbs ^ 2) • katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ -
        katoSiegelCup M N hc6 hd6 (c' * a₀) a₁ hc'a₀ hcc'a₀ ha₁ hda₁ =
      (c.natAbs ^ 2) • katoSiegelCup M N hc'6 hd6 a₀ a₁ ha₀ hc'a₀ ha₁ hda₁ -
        katoSiegelCup M N hc'6 hd6 (c * a₀) a₁ hca₀ hc'ca₀ ha₁ hda₁ := by
  intro hcc'a₀ hc'ca₀
  simp only [katoSiegelCup_def, sub_eq_add_neg, ← MilnorKTheory.symbol₂_pow_left,
    ← MilnorKTheory.symbol₂_inv_left, ← MilnorKTheory.symbol₂_mul_left]
  rw [gammaMNUnitLeft_smoothing_compat M N hc6 hc'6 a₀ ha₀ hca₀ hc'a₀ hcca₀]

/-- **Right `(d, d')`-smoothing compatibility for `katoSiegelCup`** in `K₂(ℂ(X(M, N)))`:
`(d'^2 - σ_{1,d'}) z_{c,d}(a₀, a₁) = (d^2 - σ_{1,d}) z_{c,d'}(a₀, a₁)`. -/
theorem katoSiegelCup_smoothing_compat_right (M N : ℕ) [NeZero M] [NeZero N]
    {c d d' : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (hd'6 : IsCoprime d' 6)
    (a₀ a₁ : ℤ) (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁)
    (hd'a₁ : ¬ (N : ℤ) ∣ d' * a₁) (hdda₁ : ¬ (N : ℤ) ∣ (d * d') * a₁) :
    have hdd'a₁ : ¬ (N : ℤ) ∣ d * (d' * a₁) := by simpa [mul_assoc] using hdda₁
    have hd'da₁ : ¬ (N : ℤ) ∣ d' * (d * a₁) := by
      simpa [mul_assoc, mul_left_comm] using hdda₁
    (d'.natAbs ^ 2) • katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ -
        katoSiegelCup M N hc6 hd6 a₀ (d' * a₁) ha₀ hca₀ hd'a₁ hdd'a₁ =
      (d.natAbs ^ 2) • katoSiegelCup M N hc6 hd'6 a₀ a₁ ha₀ hca₀ ha₁ hd'a₁ -
        katoSiegelCup M N hc6 hd'6 a₀ (d * a₁) ha₀ hca₀ hda₁ hd'da₁ := by
  intro hdd'a₁ hd'da₁
  simp only [katoSiegelCup_def, sub_eq_add_neg, ← symbol₂_pow_right,
    ← MilnorKTheory.symbol₂_inv_right, ← MilnorKTheory.symbol₂_mul_right]
  rw [gammaMNUnitRight_smoothing_compat M N hd6 hd'6 a₁ ha₁ hda₁ hd'a₁ hdda₁]

private lemma abel_smoothing_grid {A : Type*} [AddCommGroup A] (kc kc' kd kd' : ℕ)
    (z00 z10 z01 z11 w00 w10 y00 y10 u00 u10 u01 u11 : A)
    (hL0 : kc' • z00 - z10 = kc • w00 - w10)
    (hL1 : kc' • z01 - z11 = kc • y00 - y10)
    (hR0 : kd' • w00 - y00 = kd • u00 - u01)
    (hR1 : kd' • w10 - y10 = kd • u10 - u11) :
    kd' • (kc' • z00 - z10) - (kc' • z01 - z11) =
      kd • (kc • u00 - u10) - (kc • u01 - u11) := by
  have h1 : kd' • (kc' • z00 - z10) - (kc' • z01 - z11) =
      kc • (kd' • w00 - y00) - (kd' • w10 - y10) := by
    rw [hL0, hL1]
    simp only [nsmul_sub, smul_comm kd' kc]
    abel
  rw [h1, hR0, hR1]
  simp only [nsmul_sub, smul_comm kc kd]
  abel

/-- **Joint `(c, d)`-smoothing compatibility for `katoSiegelCup`** in `K₂(ℂ(X(M, N)))`:
`(c'^2 - σ_{c',1})(d'^2 - σ_{1,d'}) z_{c,d}(a₀, a₁) =
(c^2 - σ_{c,1})(d^2 - σ_{1,d}) z_{c',d'}(a₀, a₁)`. -/
theorem katoSiegelCup_smoothing_compat (M N : ℕ) [NeZero M] [NeZero N]
    {c c' d d' : ℤ} (hc6 : IsCoprime c 6) (hc'6 : IsCoprime c' 6)
    (hd6 : IsCoprime d 6) (hd'6 : IsCoprime d' 6)
    (a₀ a₁ : ℤ) (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (hc'a₀ : ¬ (M : ℤ) ∣ c' * a₀) (hcca₀ : ¬ (M : ℤ) ∣ (c * c') * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁)
    (hd'a₁ : ¬ (N : ℤ) ∣ d' * a₁) (hdda₁ : ¬ (N : ℤ) ∣ (d * d') * a₁) :
    have hcc'a₀ : ¬ (M : ℤ) ∣ c * (c' * a₀) := by simpa [mul_assoc] using hcca₀
    have hc'ca₀ : ¬ (M : ℤ) ∣ c' * (c * a₀) := by
      simpa [mul_assoc, mul_left_comm] using hcca₀
    have hdd'a₁ : ¬ (N : ℤ) ∣ d * (d' * a₁) := by simpa [mul_assoc] using hdda₁
    have hd'da₁ : ¬ (N : ℤ) ∣ d' * (d * a₁) := by
      simpa [mul_assoc, mul_left_comm] using hdda₁
    (d'.natAbs ^ 2) •
        ((c'.natAbs ^ 2) • katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ -
          katoSiegelCup M N hc6 hd6 (c' * a₀) a₁ hc'a₀ hcc'a₀ ha₁ hda₁) -
      ((c'.natAbs ^ 2) • katoSiegelCup M N hc6 hd6 a₀ (d' * a₁) ha₀ hca₀ hd'a₁ hdd'a₁ -
        katoSiegelCup M N hc6 hd6 (c' * a₀) (d' * a₁) hc'a₀ hcc'a₀ hd'a₁ hdd'a₁) =
    (d.natAbs ^ 2) •
        ((c.natAbs ^ 2) • katoSiegelCup M N hc'6 hd'6 a₀ a₁ ha₀ hc'a₀ ha₁ hd'a₁ -
          katoSiegelCup M N hc'6 hd'6 (c * a₀) a₁ hca₀ hc'ca₀ ha₁ hd'a₁) -
      ((c.natAbs ^ 2) • katoSiegelCup M N hc'6 hd'6 a₀ (d * a₁) ha₀ hc'a₀ hda₁ hd'da₁ -
        katoSiegelCup M N hc'6 hd'6 (c * a₀) (d * a₁) hca₀ hc'ca₀ hda₁ hd'da₁) := by
  intro hcc'a₀ hc'ca₀ hdd'a₁ hd'da₁
  exact abel_smoothing_grid (c.natAbs ^ 2) (c'.natAbs ^ 2) (d.natAbs ^ 2) (d'.natAbs ^ 2)
    _ _ _ _ _ _ _ _ _ _ _ _
    (katoSiegelCup_smoothing_compat_left M N hc6 hc'6 hd6 a₀ a₁ ha₀ hca₀ hc'a₀ hcca₀ ha₁ hda₁)
    (katoSiegelCup_smoothing_compat_left M N hc6 hc'6 hd6 a₀ (d' * a₁)
      ha₀ hca₀ hc'a₀ hcca₀ hd'a₁ hdd'a₁)
    (katoSiegelCup_smoothing_compat_right M N hc'6 hd6 hd'6 a₀ a₁
      ha₀ hc'a₀ ha₁ hda₁ hd'a₁ hdda₁)
    (katoSiegelCup_smoothing_compat_right M N hc'6 hd6 hd'6 (c * a₀) a₁
      hca₀ hc'ca₀ ha₁ hda₁ hd'a₁ hdda₁)

/-- **Beilinson regulator pairing compatibility under `(c, c')`-smoothing**:
changing smoothing parameter from `c` to `c'` on `gammaMNUnitLeft` satisfies the 4-term
operator identity against any cusp form `f ∈ S₂(Γ(M, N))`. -/
theorem beilinsonRegulatorPairing_katoSiegelCup_smoothing_compat
    (M N : ℕ) [NeZero M] [NeZero N] {c c' d : ℤ}
    (hc6 : IsCoprime c 6) (hc'6 : IsCoprime c' 6) (hd6 : IsCoprime d 6)
    (a₀ a₁ : ℤ) (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (hc'a₀ : ¬ (M : ℤ) ∣ c' * a₀) (hcca₀ : ¬ (M : ℤ) ∣ (c * c') * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁)
    (f : CuspForm ((GammaMN M N).map (mapGL ℝ)) 2) :
    have hcc'a₀ : ¬ (M : ℤ) ∣ c * (c' * a₀) := by simpa [mul_assoc] using hcca₀
    have hc'ca₀ : ¬ (M : ℤ) ∣ c' * (c * a₀) := by
      simpa [mul_assoc, mul_left_comm] using hcca₀
    ((c'.natAbs ^ 2 : ℕ) : ℂ) * beilinsonRegulatorPairing
        (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀) (gammaMNUnitRight M N hd6 a₁ ha₁ hda₁) f -
      beilinsonRegulatorPairing (gammaMNUnitLeft M N hc6 (c' * a₀) hc'a₀ hcc'a₀)
        (gammaMNUnitRight M N hd6 a₁ ha₁ hda₁) f =
    ((c.natAbs ^ 2 : ℕ) : ℂ) * beilinsonRegulatorPairing
        (gammaMNUnitLeft M N hc'6 a₀ ha₀ hc'a₀) (gammaMNUnitRight M N hd6 a₁ ha₁ hda₁) f -
      beilinsonRegulatorPairing (gammaMNUnitLeft M N hc'6 (c * a₀) hca₀ hc'ca₀)
        (gammaMNUnitRight M N hd6 a₁ ha₁ hda₁) f := by
  intro hcc'a₀ hc'ca₀
  let u₁ := gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀
  let u₁' := gammaMNUnitLeft M N hc'6 a₀ ha₀ hc'a₀
  let v₁ := gammaMNUnitLeft M N hc6 (c' * a₀) hc'a₀ hcc'a₀
  let v₁' := gammaMNUnitLeft M N hc'6 (c * a₀) hca₀ hc'ca₀
  let u₂ := gammaMNUnitRight M N hd6 a₁ ha₁ hda₁
  let X := ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient
  have hu₁ : ∀ τ : ℍ, (u₁ : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) ≠
      ((0 : ℂ) : OnePoint ℂ) ∧ (u₁ : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
    fun τ ↦ gammaMNUnitLeft_ne_zero_ne_infty M N hc6 a₀ ha₀ hca₀ τ
  have hu₁' : ∀ τ : ℍ, (u₁' : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) ≠
      ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁' : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
    fun τ ↦ gammaMNUnitLeft_ne_zero_ne_infty M N hc'6 a₀ ha₀ hc'a₀ τ
  have hv₁ : ∀ τ : ℍ, (v₁ : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) ≠
      ((0 : ℂ) : OnePoint ℂ) ∧ (v₁ : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
    fun τ ↦ gammaMNUnitLeft_ne_zero_ne_infty M N hc6 (c' * a₀) hc'a₀ hcc'a₀ τ
  have hv₁' : ∀ τ : ℍ, (v₁' : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) ≠
      ((0 : ℂ) : OnePoint ℂ) ∧
      (v₁' : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
    fun τ ↦ gammaMNUnitLeft_ne_zero_ne_infty M N hc'6 (c * a₀) hca₀ hc'ca₀ τ
  have hu₂ : ∀ τ : ℍ, (u₂ : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) ≠
      ((0 : ℂ) : OnePoint ℂ) ∧ (u₂ : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
    fun τ ↦ gammaMNUnitRight_ne_zero_ne_infty M N hd6 a₁ ha₁ hda₁ τ
  have hpow_left : ∀ {u : (MeromorphicFunction X)ˣ}
      (_hu : ∀ τ : ℍ, (u : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) ≠
        ((0 : ℂ) : OnePoint ℂ) ∧ (u : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
      (k : ℕ),
      (∀ τ : ℍ, ((u ^ k : (MeromorphicFunction X)ˣ) : MeromorphicFunction X)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
        ((u ^ k : (MeromorphicFunction X)ˣ) : MeromorphicFunction X)
          (ofQuotient (Quotient.mk _ τ)) ≠ ∞) ∧
      beilinsonRegulatorPairing (u ^ k) u₂ f =
        (k : ℂ) * beilinsonRegulatorPairing u u₂ f := by
    intro u hu k
    induction k with
    | zero =>
      refine ⟨fun τ ↦ by simp, by simp [beilinsonRegulatorPairing_one_left]⟩
    | succ n ih =>
      have hn : ∀ τ : ℍ, ((u ^ n : (MeromorphicFunction X)ˣ) : MeromorphicFunction X)
          (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
          ((u ^ n : (MeromorphicFunction X)ˣ) : MeromorphicFunction X)
            (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := ih.1
      refine ⟨fun τ ↦ ?_, ?_⟩
      · rw [pow_succ, Units.val_mul]
        set z₁ := ((u ^ n : (MeromorphicFunction X)ˣ) : MeromorphicFunction X).finitePart
          (ofQuotient (Quotient.mk _ τ))
        set z₂ := (u : MeromorphicFunction X).finitePart (ofQuotient (Quotient.mk _ τ))
        have hz₁' : ((u ^ n : (MeromorphicFunction X)ˣ) : MeromorphicFunction X)
            (ofQuotient (Quotient.mk _ τ)) = (z₁ : OnePoint ℂ) :=
          (MeromorphicFunction.coe_finitePart (hn τ).2).symm
        have hz₂' : (u : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) =
            (z₂ : OnePoint ℂ) :=
          (MeromorphicFunction.coe_finitePart (hu τ).2).symm
        have hz₁ne : z₁ ≠ 0 := fun h ↦ (hn τ).1 (by rw [hz₁', h])
        have hz₂ne : z₂ ≠ 0 := fun h ↦ (hu τ).1 (by rw [hz₂', h])
        rw [MeromorphicFunction.mul_apply_of_eq_coe hz₁' hz₂']
        exact ⟨by simpa using mul_ne_zero hz₁ne hz₂ne, OnePoint.coe_ne_infty _⟩
      · rw [pow_succ, beilinsonRegulatorPairing_mul_left hn hu hu₂ f, ih.2]
        push_cast
        ring
  have hL_pow := hpow_left hu₁ (c'.natAbs ^ 2)
  have hR_pow := hpow_left hu₁' (c.natAbs ^ 2)
  have hcomp := gammaMNUnitLeft_smoothing_compat M N hc6 hc'6 a₀ ha₀ hca₀ hc'a₀ hcca₀
  have hL_pair : beilinsonRegulatorPairing (u₁ ^ (c'.natAbs ^ 2) * v₁⁻¹) u₂ f =
      ((c'.natAbs ^ 2 : ℕ) : ℂ) * beilinsonRegulatorPairing u₁ u₂ f -
        beilinsonRegulatorPairing v₁ u₂ f := by
    have hv₁inv : ∀ τ : ℍ, ((v₁⁻¹ : (MeromorphicFunction X)ˣ) : MeromorphicFunction X)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
        ((v₁⁻¹ : (MeromorphicFunction X)ˣ) : MeromorphicFunction X)
          (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := fun τ ↦ by
      set z := (v₁ : MeromorphicFunction X).finitePart (ofQuotient (Quotient.mk _ τ))
      have hz' : (v₁ : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) = (z : OnePoint ℂ) :=
        (MeromorphicFunction.coe_finitePart (hv₁ τ).2).symm
      have hzne : z ≠ 0 := fun h ↦ (hv₁ τ).1 (by rw [hz', h])
      rw [Units.val_inv_eq_inv_val,
        MeromorphicFunction.inv_apply (hz' ▸ OnePoint.coe_ne_infty z) (hz' ▸ by simpa using hzne),
        MeromorphicFunction.finitePart_of_eq_coe hz']
      exact ⟨by simpa using inv_ne_zero hzne, OnePoint.coe_ne_infty _⟩
    rw [beilinsonRegulatorPairing_mul_left hL_pow.1 hv₁inv hu₂ f, hL_pow.2,
      beilinsonRegulatorPairing_inv_left hv₁ hu₂ f, sub_eq_add_neg]
  have hR_pair : beilinsonRegulatorPairing (u₁' ^ (c.natAbs ^ 2) * v₁'⁻¹) u₂ f =
      ((c.natAbs ^ 2 : ℕ) : ℂ) * beilinsonRegulatorPairing u₁' u₂ f -
        beilinsonRegulatorPairing v₁' u₂ f := by
    have hv₁'inv : ∀ τ : ℍ, ((v₁'⁻¹ : (MeromorphicFunction X)ˣ) : MeromorphicFunction X)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
        ((v₁'⁻¹ : (MeromorphicFunction X)ˣ) : MeromorphicFunction X)
          (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := fun τ ↦ by
      set z := (v₁' : MeromorphicFunction X).finitePart (ofQuotient (Quotient.mk _ τ))
      have hz' : (v₁' : MeromorphicFunction X) (ofQuotient (Quotient.mk _ τ)) = (z : OnePoint ℂ) :=
        (MeromorphicFunction.coe_finitePart (hv₁' τ).2).symm
      have hzne : z ≠ 0 := fun h ↦ (hv₁' τ).1 (by rw [hz', h])
      rw [Units.val_inv_eq_inv_val,
        MeromorphicFunction.inv_apply (hz' ▸ OnePoint.coe_ne_infty z) (hz' ▸ by simpa using hzne),
        MeromorphicFunction.finitePart_of_eq_coe hz']
      exact ⟨by simpa using inv_ne_zero hzne, OnePoint.coe_ne_infty _⟩
    rw [beilinsonRegulatorPairing_mul_left hR_pow.1 hv₁'inv hu₂ f, hR_pow.2,
      beilinsonRegulatorPairing_inv_left hv₁' hu₂ f, sub_eq_add_neg]
  rw [← hL_pair, ← hR_pair]
  exact congrArg (beilinsonRegulatorPairing · u₂ f) hcomp

example :
    (11 ^ 2 : ℕ) • katoSiegelCupOfCoprime 5 5
        (c := 7) (d := 13) (by decide) (by decide) 1 2 (by decide) (by decide) -
      katoSiegelCupOfCoprime 5 5
        (c := 7) (d := 13) (by decide) (by decide) (11 * 1) 2 (by decide) (by decide) =
    (7 ^ 2 : ℕ) • katoSiegelCupOfCoprime 5 5
        (c := 11) (d := 13) (by decide) (by decide) 1 2 (by decide) (by decide) -
      katoSiegelCupOfCoprime 5 5
        (c := 11) (d := 13) (by decide) (by decide) (7 * 1) 2 (by decide) (by decide) := by
  simp only [katoSiegelCupOfCoprime_def]
  exact katoSiegelCup_smoothing_compat_left 5 5
    (isCoprime_six_of_coprime_six_mul (N := 5) (by decide))
    (isCoprime_six_of_coprime_six_mul (N := 5) (by decide))
    (isCoprime_six_of_coprime_six_mul (N := 5) (by decide))
    1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end SmoothingLaws

end PaperLib.NumberTheory.ModularForms

end
