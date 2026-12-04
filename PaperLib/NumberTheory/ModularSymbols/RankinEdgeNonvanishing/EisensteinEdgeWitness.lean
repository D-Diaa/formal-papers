module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import TauCeti.NumberTheory.DirichletCharacter.Even
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.ConstantTerm
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Normalized
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic

import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO

/-!
# Isobaric `GL(2)` Rankin–Selberg Convolutions and Eisenstein Edge Non-Vanishing

This module develops unconditional modular-form and isobaric `GL(2)` realizations of the
Rankin–Selberg convolution, pole continuation across `s = 1`, Landau pole cancellation, and
vertical-edge non-vanishing, following Hecke (1937), Rankin (1939), Iwaniec (1997, Chapters 5
and 13), and Diamond–Shurman (2005, Chapters 4–5):

1. **Isobaric `GL(2)` (`χ₁ ⊞ χ₂`) Rankin–Selberg convolution and positivity**:
   For `χ₁, χ₂ : DirichletCharacter ℂ M`, we define `isobaricSatakeSum`, `isobaricDirichletCoeff`,
   `isobaricRankinCoeff`, `isobaricRankinLogEuler`, and `isobaricRankinLogCoeff`, proving exact
   `LSeries` factorization on `1 < s.re`, the Satake norm-square formula, the Newton–Girard
   prime-power recurrence, nonnegativity in `ComplexOrder`, and the Euler-logarithm identity.
2. **Meromorphic continuation, exact pole order at `s = 1`, and Rankin–Landau non-vanishing**:
   We define `isobaricRankinLFunction`, `completedPoleTwoRankin`, and `completedPoleFourRankin`,
   proving entire continuation and nonzero leading Laurent coefficient of `(s - 1) ^ 2 * R(s)` for
   `χ₁ ≠ χ₂` and of `(s - 1) ^ 4 * R(s)` for `χ₁ = χ₂`, and recovering `L(χ, 1 + I * t) ≠ 0`.
3. **Unconditional edge non-vanishing and boundary sharpness for character Eisenstein series**:
   For weight `k ≥ 3` and nontrivial characters `ψ` mod `u` and primitive `φ` mod `v` of matching
   parity, `ModularForm.L` of `normalizedCharEisensteinSeriesMF` is entire on `ℂ`, non-vanishing
   on `k ≤ s.re` (including `s.re = k`), and vanishes at a concrete integer in `s.re ≤ k - 1`.
4. **Concrete mod-`4` and mod-`5` witnesses**:
   We construct `chiModFour`, `chiModFiveQuad`, and `chiModFiveQuartic`, inhabiting every theorem.
-/

@[expose] public section

open Complex Filter Asymptotics TauCeti.EisensteinSeries
open UpperHalfPlane hiding I
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped ComplexOrder ConjAct LSeries.notation MatrixGroups ModularForm Pointwise Real Topology

namespace ModularSymbols.RankinEdge.EisensteinWitness

/-! ### 1. Isobaric `GL(2)` (`χ₁ ⊞ χ₂`) Satake Sums and Self-Rankin Convolutions -/

/-- The `m`-th power sum `χ₁ p ^ m + χ₂ p ^ m` of the local Satake pair `{χ₁ p, χ₂ p}` of
`χ₁ ⊞ χ₂`. -/
noncomputable def isobaricSatakeSum {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) (p m : ℕ) : ℂ :=
  χ₁ p ^ m + χ₂ p ^ m

/-- Zeroth power sum of the local Satake pair `{χ₁ p, χ₂ p}`. -/
@[simp] theorem isobaricSatakeSum_zero {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) (p : ℕ) :
    isobaricSatakeSum χ₁ χ₂ p 0 = 2 := by
  simp only [isobaricSatakeSum, pow_zero]
  norm_num

/-- First power sum (local Satake trace) of `{χ₁ p, χ₂ p}`. -/
@[simp] theorem isobaricSatakeSum_one {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) (p : ℕ) :
    isobaricSatakeSum χ₁ χ₂ p 1 = χ₁ p + χ₂ p := by
  simp only [isobaricSatakeSum, pow_one]

/-- Symmetry of `isobaricSatakeSum` under swapping `χ₁` and `χ₂`. -/
theorem isobaricSatakeSum_comm {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) (p m : ℕ) :
    isobaricSatakeSum χ₁ χ₂ p m = isobaricSatakeSum χ₂ χ₁ p m :=
  add_comm (χ₁ p ^ m) (χ₂ p ^ m)

/-- The degree-`2` Dirichlet coefficients `(χ₁ ·) ⍟ (χ₂ ·)` of `χ₁ ⊞ χ₂`. -/
noncomputable def isobaricDirichletCoeff {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) : ℕ → ℂ :=
  (χ₁ ·) ⍟ (χ₂ ·)

/-- Vanishing of `isobaricDirichletCoeff` at `0`. -/
@[simp] theorem isobaricDirichletCoeff_zero {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) :
    isobaricDirichletCoeff χ₁ χ₂ 0 = 0 :=
  LSeries.convolution_map_zero (χ₁ ·) (χ₂ ·)

/-- Normalization `isobaricDirichletCoeff χ₁ χ₂ 1 = 1`. -/
@[simp] theorem isobaricDirichletCoeff_one {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) :
    isobaricDirichletCoeff χ₁ χ₂ 1 = 1 := by
  rw [isobaricDirichletCoeff, LSeries.convolution_def]
  simp only [Nat.divisorsAntidiagonal_one, Finset.sum_singleton, Nat.cast_one, map_one, mul_one]

/-- At any prime `p`, `isobaricDirichletCoeff χ₁ χ₂ p` equals the Satake trace `χ₁ p + χ₂ p`. -/
theorem isobaricDirichletCoeff_prime {M : ℕ}
    (χ₁ χ₂ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) :
    isobaricDirichletCoeff χ₁ χ₂ p = isobaricSatakeSum χ₁ χ₂ p 1 := by
  rw [isobaricDirichletCoeff, LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal (fun a b ↦ χ₁ a * χ₂ b), hp.sum_divisors,
    Nat.div_self hp.pos, Nat.div_one, isobaricSatakeSum_one]
  simp only [Nat.cast_one, map_one, one_mul, mul_one]

/-- Summability of `LSeries (isobaricDirichletCoeff χ₁ χ₂)` on `1 < s.re`. -/
theorem LSeriesSummable_isobaricDirichletCoeff {M : ℕ} [NeZero M]
    (χ₁ χ₂ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (isobaricDirichletCoeff χ₁ χ₂) s :=
  LSeriesSummable.convolution ((DirichletCharacter.LSeriesSummable_iff (NeZero.ne M) χ₁).mpr hs)
    ((DirichletCharacter.LSeriesSummable_iff (NeZero.ne M) χ₂).mpr hs)

/-- Factorization `L(isobaricDirichletCoeff χ₁ χ₂, s) = L(χ₁, s) * L(χ₂, s)` on `1 < s.re`. -/
theorem LSeries_isobaricDirichletCoeff {M : ℕ} [NeZero M]
    (χ₁ χ₂ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    LSeries (isobaricDirichletCoeff χ₁ χ₂) s = χ₁.LFunction s * χ₂.LFunction s := by
  have h₁ := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne M) χ₁).mpr hs
  have h₂ := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne M) χ₂).mpr hs
  rw [isobaricDirichletCoeff, LSeries_convolution' h₁ h₂,
    χ₁.LFunction_eq_LSeries hs, χ₂.LFunction_eq_LSeries hs]

/-- The exact four-factor self-Rankin Dirichlet convolution attached to `χ₁ ⊞ χ₂`:
`((χ₁ * χ₁⁻¹) ·) ⍟ ((χ₁ * χ₂⁻¹) ·) ⍟ ((χ₂ * χ₁⁻¹) ·) ⍟ ((χ₂ * χ₂⁻¹) ·)`. -/
noncomputable def isobaricRankinCoeff {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) : ℕ → ℂ :=
  ((χ₁ * χ₁⁻¹) ·) ⍟ ((χ₁ * χ₂⁻¹) ·) ⍟ ((χ₂ * χ₁⁻¹) ·) ⍟ ((χ₂ * χ₂⁻¹) ·)

/-- Vanishing of `isobaricRankinCoeff` at `0`. -/
@[simp] theorem isobaricRankinCoeff_zero {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) :
    isobaricRankinCoeff χ₁ χ₂ 0 = 0 :=
  LSeries.convolution_map_zero _ _

/-- Normalization `isobaricRankinCoeff χ₁ χ₂ 1 = 1`. -/
@[simp] theorem isobaricRankinCoeff_one {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) :
    isobaricRankinCoeff χ₁ χ₂ 1 = 1 := by
  have hc (f g : ℕ → ℂ) (hf : f 1 = 1) (hg : g 1 = 1) : (f ⍟ g) 1 = 1 := by
    simp only [LSeries.convolution_def, Nat.divisorsAntidiagonal_one, Finset.sum_singleton, hf, hg,
      mul_one]
  exact hc _ _ (hc _ _ (hc _ _ (by simp only [Nat.cast_one, map_one])
    (by simp only [Nat.cast_one, map_one])) (by simp only [Nat.cast_one, map_one]))
    (by simp only [Nat.cast_one, map_one])

/-- Strictly positive leading coefficient `0 < isobaricRankinCoeff χ₁ χ₂ 1` in `ComplexOrder`. -/
theorem isobaricRankinCoeff_one_pos {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) :
    (0 : ℂ) < isobaricRankinCoeff χ₁ χ₂ 1 := by
  rw [isobaricRankinCoeff_one]
  exact zero_lt_one

/-- Absolute convergence of `LSeries (isobaricRankinCoeff χ₁ χ₂)` on `1 < s.re`. -/
theorem LSeriesSummable_isobaricRankinCoeff {M : ℕ} [NeZero M]
    (χ₁ χ₂ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (isobaricRankinCoeff χ₁ χ₂) s := by
  have h11 := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne M) (χ₁ * χ₁⁻¹)).mpr hs
  have h12 := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne M) (χ₁ * χ₂⁻¹)).mpr hs
  have h21 := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne M) (χ₂ * χ₁⁻¹)).mpr hs
  have h22 := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne M) (χ₂ * χ₂⁻¹)).mpr hs
  exact ((h11.convolution h12).convolution h21).convolution h22

/-- Upper bound `abscissaOfAbsConv (isobaricRankinCoeff χ₁ χ₂) ≤ 1`. -/
theorem abscissaOfAbsConv_isobaricRankinCoeff_le {M : ℕ} [NeZero M]
    (χ₁ χ₂ : DirichletCharacter ℂ M) :
    LSeries.abscissaOfAbsConv (isobaricRankinCoeff χ₁ χ₂) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun x hx ↦ ?_
  exact LSeriesSummable_isobaricRankinCoeff χ₁ χ₂
    (by simpa only [ofReal_re] using EReal.coe_lt_coe_iff.mp hx)

/-- **Exact `LSeries` factorization** of `isobaricRankinCoeff χ₁ χ₂` on `1 < s.re`. -/
theorem LSeries_isobaricRankinCoeff {M : ℕ} [NeZero M]
    (χ₁ χ₂ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    LSeries (isobaricRankinCoeff χ₁ χ₂) s =
      (1 : DirichletCharacter ℂ M).LFunction s ^ 2 *
        (χ₁ * χ₂⁻¹).LFunction s * (χ₂ * χ₁⁻¹).LFunction s := by
  have h11 := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne M) (χ₁ * χ₁⁻¹)).mpr hs
  have h12 := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne M) (χ₁ * χ₂⁻¹)).mpr hs
  have h21 := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne M) (χ₂ * χ₁⁻¹)).mpr hs
  have h22 := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne M) (χ₂ * χ₂⁻¹)).mpr hs
  rw [isobaricRankinCoeff, LSeries_convolution' ((h11.convolution h12).convolution h21) h22,
    LSeries_convolution' (h11.convolution h12) h21, LSeries_convolution' h11 h12,
    mul_inv_cancel χ₁, mul_inv_cancel χ₂,
    ← (1 : DirichletCharacter ℂ M).LFunction_eq_LSeries hs,
    ← (χ₁ * χ₂⁻¹).LFunction_eq_LSeries hs, ← (χ₂ * χ₁⁻¹).LFunction_eq_LSeries hs]
  ring

/-! ### 2. Nonnegativity of Log-Euler and Dirichlet Coefficients -/

private lemma unit_inv_eq_conj {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = starRingEnd ℂ z := by
  have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  simp [Complex.inv_def, hns]

private lemma char_inv_apply_eq_conj {M : ℕ} (χ : DirichletCharacter ℂ M) (a : ZMod M) :
    χ⁻¹ a = starRingEnd ℂ (χ a) := by
  by_cases ha : IsUnit a
  · rw [MulChar.inv_apply_eq_inv']
    exact unit_inv_eq_conj (ha.unit_spec ▸ DirichletCharacter.unit_norm_eq_one χ ha.unit)
  · rw [MulChar.map_nonunit χ⁻¹ ha, MulChar.map_nonunit χ ha, map_zero]

/-- The `m`-th power sum of the four self-Rankin local Satake parameters equals
`‖χ₁ p ^ m + χ₂ p ^ m‖ ^ 2`. -/
theorem four_factor_satake_power_sum_eq_norm_sq {M : ℕ}
    (χ₁ χ₂ : DirichletCharacter ℂ M) (p m : ℕ) :
    (χ₁ * χ₁⁻¹) p ^ m + (χ₁ * χ₂⁻¹) p ^ m + (χ₂ * χ₁⁻¹) p ^ m + (χ₂ * χ₂⁻¹) p ^ m =
      ((‖isobaricSatakeSum χ₁ χ₂ p m‖ ^ 2 : ℝ) : ℂ) := by
  simp only [MulChar.mul_apply, char_inv_apply_eq_conj, mul_pow, ← map_pow (starRingEnd ℂ)]
  rw [isobaricSatakeSum, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj (χ₁ p ^ m + χ₂ p ^ m), map_add]
  ring

/-- Local logarithmic Euler coefficient of the self-Rankin convolution at `(p, m)`. -/
noncomputable def isobaricRankinLogEuler {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) (p m : ℕ) : ℂ :=
  if m = 0 then 0
  else ((χ₁ * χ₁⁻¹) p ^ m + (χ₁ * χ₂⁻¹) p ^ m + (χ₂ * χ₁⁻¹) p ^ m + (χ₂ * χ₂⁻¹) p ^ m) / m

/-- Vanishing of `isobaricRankinLogEuler` at `m = 0`. -/
@[simp] theorem isobaricRankinLogEuler_zero {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) (p : ℕ) :
    isobaricRankinLogEuler χ₁ χ₂ p 0 = 0 := by
  simp only [isobaricRankinLogEuler, ↓reduceIte]

/-- Explicit norm-square formula `‖χ₁ p ^ m + χ₂ p ^ m‖ ^ 2 / m` for `isobaricRankinLogEuler`. -/
theorem isobaricRankinLogEuler_eq_norm_sq_div {M : ℕ}
    (χ₁ χ₂ : DirichletCharacter ℂ M) (p : ℕ) {m : ℕ} (hm : m ≠ 0) :
    isobaricRankinLogEuler χ₁ χ₂ p m = ((‖isobaricSatakeSum χ₁ χ₂ p m‖ ^ 2 / m : ℝ) : ℂ) := by
  simp only [isobaricRankinLogEuler, hm, ↓reduceIte,
    four_factor_satake_power_sum_eq_norm_sq χ₁ χ₂ p m]
  push_cast
  rfl

/-- Nonnegativity of `isobaricRankinLogEuler` in `ComplexOrder`. -/
theorem isobaricRankinLogEuler_nonneg {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) (p m : ℕ) :
    (0 : ℂ) ≤ isobaricRankinLogEuler χ₁ χ₂ p m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [isobaricRankinLogEuler_zero, le_refl]
  · rw [isobaricRankinLogEuler_eq_norm_sq_div χ₁ χ₂ p hm, Complex.zero_le_real]
    positivity

/-- Global logarithmic Dirichlet-series coefficient supported on prime powers `n = p ^ m`. -/
noncomputable def isobaricRankinLogCoeff {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) (n : ℕ) : ℂ :=
  if IsPrimePow n then isobaricRankinLogEuler χ₁ χ₂ n.minFac (n.factorization n.minFac) else 0

/-- Vanishing of `isobaricRankinLogCoeff` at `0`. -/
@[simp] theorem isobaricRankinLogCoeff_zero {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) :
    isobaricRankinLogCoeff χ₁ χ₂ 0 = 0 := by
  simp only [isobaricRankinLogCoeff, not_isPrimePow_zero, ↓reduceIte]

/-- Vanishing of `isobaricRankinLogCoeff` at `1`. -/
@[simp] theorem isobaricRankinLogCoeff_one {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) :
    isobaricRankinLogCoeff χ₁ χ₂ 1 = 0 := by
  simp only [isobaricRankinLogCoeff, not_isPrimePow_one, ↓reduceIte]

/-- Evaluation of `isobaricRankinLogCoeff` at a prime power `p ^ m` (`m ≥ 1`). -/
theorem isobaricRankinLogCoeff_prime_pow {M : ℕ}
    (χ₁ χ₂ : DirichletCharacter ℂ M) {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    isobaricRankinLogCoeff χ₁ χ₂ (p ^ m) = ((‖isobaricSatakeSum χ₁ χ₂ p m‖ ^ 2 / m : ℝ) : ℂ) := by
  simp only [isobaricRankinLogCoeff, hp.isPrimePow.pow hm, ↓reduceIte, hp.pow_minFac hm,
    hp.factorization_pow, Finsupp.single_eq_same]
  exact isobaricRankinLogEuler_eq_norm_sq_div χ₁ χ₂ p hm

/-- Nonnegativity of `isobaricRankinLogCoeff χ₁ χ₂` in `ComplexOrder`. -/
theorem isobaricRankinLogCoeff_nonneg {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) :
    0 ≤ isobaricRankinLogCoeff χ₁ χ₂ := by
  intro n
  change (0 : ℂ) ≤ isobaricRankinLogCoeff χ₁ χ₂ n
  rw [isobaricRankinLogCoeff]
  split_ifs
  · exact isobaricRankinLogEuler_nonneg χ₁ χ₂ _ _
  · exact le_rfl

private lemma isobaricRankinLogCoeff_eq_vonMangoldt {M : ℕ}
    (χ₁ χ₂ : DirichletCharacter ℂ M) (n : ℕ) :
    isobaricRankinLogCoeff χ₁ χ₂ n =
      ((χ₁ * χ₁⁻¹) n + (χ₁ * χ₂⁻¹) n + (χ₂ * χ₁⁻¹) n + (χ₂ * χ₂⁻¹) n) *
        ArithmeticFunction.vonMangoldt n / Real.log n := by
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, m, hp_pr, hm_pos, rfl⟩ := hpp
    rw [← Nat.prime_iff] at hp_pr
    have hm : m ≠ 0 := hm_pos.ne'
    have hlogp : (Real.log p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp_pr.log_ne_zero
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    simp only [isobaricRankinLogCoeff, hp_pr.isPrimePow.pow hm, ↓reduceIte, hp_pr.pow_minFac hm,
      hp_pr.factorization_pow, Finsupp.single_eq_same, isobaricRankinLogEuler, hm,
      ArithmeticFunction.vonMangoldt_apply_pow hm,
      ArithmeticFunction.vonMangoldt_apply_prime hp_pr, Nat.cast_pow, map_pow]
    rw [Real.log_pow, ofReal_mul, ofReal_natCast]
    field_simp
  · simp only [isobaricRankinLogCoeff, hpp, ↓reduceIte,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, ofReal_zero, mul_zero, zero_div]

private lemma LSeriesSummable_char_vonMangoldt {M : ℕ}
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ χ n * ArithmeticFunction.vonMangoldt n / Real.log n) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs
  by_cases hn1 : n ≤ 1
  · interval_cases n
    · simp
    · simp
  · have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [norm_div, norm_mul, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_of_nonneg hlog_pos.le, div_le_one hlog_pos]
    exact le_trans (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n))
      ArithmeticFunction.vonMangoldt_le_log

/-- Summability of `LSeries (isobaricRankinLogCoeff χ₁ χ₂)` on `1 < s.re`. -/
theorem LSeriesSummable_isobaricRankinLogCoeff {M : ℕ}
    (χ₁ χ₂ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (isobaricRankinLogCoeff χ₁ χ₂) s := by
  have h11 := LSeriesSummable_char_vonMangoldt (χ₁ * χ₁⁻¹) hs
  have h12 := LSeriesSummable_char_vonMangoldt (χ₁ * χ₂⁻¹) hs
  have h21 := LSeriesSummable_char_vonMangoldt (χ₂ * χ₁⁻¹) hs
  have h22 := LSeriesSummable_char_vonMangoldt (χ₂ * χ₂⁻¹) hs
  refine (((h11.add h12).add h21).add h22).congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, add_zero]
  · simp only [LSeries.term_of_ne_zero hn, isobaricRankinLogCoeff_eq_vonMangoldt]
    ring

/-- **Exponential Euler-logarithm identity**: on `1 < s.re`,
`exp (LSeries (isobaricRankinLogCoeff χ₁ χ₂) s) = LSeries (isobaricRankinCoeff χ₁ χ₂) s`. -/
theorem exp_LSeries_isobaricRankinLogCoeff {M : ℕ} [NeZero M]
    (χ₁ χ₂ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries (isobaricRankinLogCoeff χ₁ χ₂) s) =
      LSeries (isobaricRankinCoeff χ₁ χ₂) s := by
  have h11 := LSeriesSummable_char_vonMangoldt (χ₁ * χ₁⁻¹) hs
  have h12 := LSeriesSummable_char_vonMangoldt (χ₁ * χ₂⁻¹) hs
  have h21 := LSeriesSummable_char_vonMangoldt (χ₂ * χ₁⁻¹) hs
  have h22 := LSeriesSummable_char_vonMangoldt (χ₂ * χ₂⁻¹) hs
  have hcongr : LSeries (isobaricRankinLogCoeff χ₁ χ₂) s =
      LSeries (fun n ↦ (χ₁ * χ₁⁻¹) n * ArithmeticFunction.vonMangoldt n / Real.log n) s +
        LSeries (fun n ↦ (χ₁ * χ₂⁻¹) n * ArithmeticFunction.vonMangoldt n / Real.log n) s +
        LSeries (fun n ↦ (χ₂ * χ₁⁻¹) n * ArithmeticFunction.vonMangoldt n / Real.log n) s +
        LSeries (fun n ↦ (χ₂ * χ₂⁻¹) n * ArithmeticFunction.vonMangoldt n / Real.log n) s := by
    simp only [LSeries, ← h11.tsum_add h12, ← (h11.add h12).tsum_add h21,
      ← ((h11.add h12).add h21).tsum_add h22]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [LSeries.term_zero, add_zero]
    · simp only [LSeries.term_of_ne_zero hn, isobaricRankinLogCoeff_eq_vonMangoldt]
      ring
  rw [hcongr, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    DirichletCharacter.LSeries_eq_exp_LSeries (χ₁ * χ₁⁻¹) hs,
    DirichletCharacter.LSeries_eq_exp_LSeries (χ₁ * χ₂⁻¹) hs,
    DirichletCharacter.LSeries_eq_exp_LSeries (χ₂ * χ₁⁻¹) hs,
    DirichletCharacter.LSeries_eq_exp_LSeries (χ₂ * χ₂⁻¹) hs,
    mul_inv_cancel χ₁, mul_inv_cancel χ₂, LSeries_isobaricRankinCoeff χ₁ χ₂ hs,
    (1 : DirichletCharacter ℂ M).LFunction_eq_LSeries hs,
    (χ₁ * χ₂⁻¹).LFunction_eq_LSeries hs, (χ₂ * χ₁⁻¹).LFunction_eq_LSeries hs]
  ring

private def cauchySeqConv (a b : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), a i * b (k - i)

private lemma cauchySeqConv_comm (a b : ℕ → ℂ) (k : ℕ) :
    cauchySeqConv a b k = cauchySeqConv b a k := by
  rw [cauchySeqConv, cauchySeqConv, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [add_tsub_cancel_right, Nat.sub_sub_self (Finset.mem_range_succ_iff.mp hi), mul_comm]

private lemma sum_range_triangular (f : ℕ → ℕ → ℂ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (i + 1), f m i) =
      ∑ m ∈ Finset.range (k + 1), ∑ u ∈ Finset.range (k - m + 1), f m (m + u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun i ↦ ∑ m ∈ Finset.range (i + 1), f m i), ih,
      Finset.sum_range_succ (fun m ↦ f m (k + 1)),
      Finset.sum_range_succ (fun m ↦ ∑ u ∈ Finset.range (k + 1 - m + 1), f m (m + u))]
    simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, add_zero]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Finset.mem_range_succ_iff.mp hm
    have hsub : k + 1 - m + 1 = (k - m + 1) + 1 := by omega
    rw [hsub, Finset.sum_range_succ (fun u ↦ f m (m + u)) (k - m + 1),
      show m + (k - m + 1) = k + 1 by omega]

private lemma newtonGirard_geom (α : ℂ) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) * α ^ (k + 1) =
      ∑ m ∈ Finset.range (k + 1), α ^ (m + 1) * α ^ (k - m) := by
  have hterm : ∀ m ∈ Finset.range (k + 1), α ^ (m + 1) * α ^ (k - m) = α ^ (k + 1) := fun m hm ↦ by
    have hmk : m ≤ k := Finset.mem_range_succ_iff.mp hm
    rw [← pow_add, show m + 1 + (k - m) = k + 1 by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma newtonGirard_cauchySeqConv_left (a b P : ℕ → ℂ)
    (ha : ∀ k, ((k + 1 : ℕ) : ℂ) * a (k + 1) =
      ∑ m ∈ Finset.range (k + 1), P (m + 1) * a (k - m)) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 2), ((i : ℂ) * a i) * b (k + 1 - i)) =
      ∑ m ∈ Finset.range (k + 1), P (m + 1) * cauchySeqConv a b (k - m) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have h1 : (∑ i ∈ Finset.range (k + 1), (((i + 1 : ℕ) : ℂ) * a (i + 1)) * b (k + 1 - (i + 1))) =
      ∑ i ∈ Finset.range (k + 1),
        ∑ m ∈ Finset.range (i + 1), P (m + 1) * a (i - m) * b (k - i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [ha i, Nat.succ_sub_succ_eq_sub, Finset.sum_mul]
  rw [h1, sum_range_triangular (fun m i ↦ P (m + 1) * a (i - m) * b (k - i)) k]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [cauchySeqConv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Nat.add_sub_cancel_left, show k - (m + u) = k - m - u by omega]
  ring

private lemma newtonGirard_cauchySeqConv (a b P Q : ℕ → ℂ)
    (ha : ∀ k, ((k + 1 : ℕ) : ℂ) * a (k + 1) =
      ∑ m ∈ Finset.range (k + 1), P (m + 1) * a (k - m))
    (hb : ∀ k, ((k + 1 : ℕ) : ℂ) * b (k + 1) =
      ∑ m ∈ Finset.range (k + 1), Q (m + 1) * b (k - m)) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) * cauchySeqConv a b (k + 1) =
      ∑ m ∈ Finset.range (k + 1), (P (m + 1) + Q (m + 1)) * cauchySeqConv a b (k - m) := by
  have hsplit : ((k + 1 : ℕ) : ℂ) * cauchySeqConv a b (k + 1) =
      (∑ i ∈ Finset.range (k + 2), ((i : ℂ) * a i) * b (k + 1 - i)) +
        ∑ j ∈ Finset.range (k + 2), ((j : ℂ) * b j) * a (k + 1 - j) := by
    have hrefl : (∑ j ∈ Finset.range (k + 2), ((j : ℂ) * b j) * a (k + 1 - j)) =
        ∑ i ∈ Finset.range (k + 2), a i * (((k + 1 - i : ℕ) : ℂ) * b (k + 1 - i)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k + 1 := Finset.mem_range_succ_iff.mp hi
      rw [show k + 2 - 1 - i = k + 1 - i by omega, Nat.sub_sub_self hik, mul_comm]
    rw [hrefl, ← Finset.sum_add_distrib, cauchySeqConv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hcast : ((k + 1 : ℕ) : ℂ) = (i : ℂ) + ((k + 1 - i : ℕ) : ℂ) := by
      exact_mod_cast (Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hi)).symm
    rw [hcast]
    ring
  rw [hsplit, newtonGirard_cauchySeqConv_left a b P ha k,
    newtonGirard_cauchySeqConv_left b a Q hb k]
  simp_rw [cauchySeqConv_comm b a]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def isobaricRankinArith {M : ℕ}
    (χ₁ χ₂ : DirichletCharacter ℂ M) : ArithmeticFunction ℂ :=
  toArithmeticFunction ((χ₁ * χ₁⁻¹) ·) * toArithmeticFunction ((χ₁ * χ₂⁻¹) ·) *
    toArithmeticFunction ((χ₂ * χ₁⁻¹) ·) * toArithmeticFunction ((χ₂ * χ₂⁻¹) ·)

private lemma coe_isobaricRankinArith {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) :
    ⇑(isobaricRankinArith χ₁ χ₂) = isobaricRankinCoeff χ₁ χ₂ := by
  simp only [isobaricRankinArith, isobaricRankinCoeff, LSeries.convolution,
    ArithmeticFunction.toArithmeticFunction_eq_self]

private lemma isMultiplicative_isobaricRankinArith {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) :
    (isobaricRankinArith χ₁ χ₂).IsMultiplicative :=
  (((DirichletCharacter.isMultiplicative_toArithmeticFunction (χ₁ * χ₁⁻¹)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction (χ₁ * χ₂⁻¹))).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction (χ₂ * χ₁⁻¹))).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction (χ₂ * χ₂⁻¹))

private lemma arith_mul_prime_pow (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = cauchySeqConv (fun i ↦ f (p ^ i)) (fun i ↦ g (p ^ i)) k := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp, cauchySeqConv]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Nat.pow_div (Finset.mem_range_succ_iff.mp hi) hp.pos]

private lemma toArithmeticFunction_char_prime_pow {M : ℕ}
    (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    toArithmeticFunction (χ ·) (p ^ k) = χ p ^ k := by
  simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, pow_ne_zero k hp.ne_zero, ↓reduceIte,
    Nat.cast_pow, map_pow]

/-- **Newton–Girard prime-power recurrence** for `isobaricRankinCoeff` at every prime `p`. -/
theorem mul_isobaricRankinCoeff_prime_pow_succ {M : ℕ}
    (χ₁ χ₂ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) * isobaricRankinCoeff χ₁ χ₂ (p ^ (k + 1)) =
      ∑ m ∈ Finset.range (k + 1),
        ((‖isobaricSatakeSum χ₁ χ₂ p (m + 1)‖ ^ 2 : ℝ) : ℂ) *
          isobaricRankinCoeff χ₁ χ₂ (p ^ (k - m)) := by
  set A₁ : ArithmeticFunction ℂ := toArithmeticFunction ((χ₁ * χ₁⁻¹) ·)
  set A₂ : ArithmeticFunction ℂ := toArithmeticFunction ((χ₁ * χ₂⁻¹) ·)
  set A₃ : ArithmeticFunction ℂ := toArithmeticFunction ((χ₂ * χ₁⁻¹) ·)
  set A₄ : ArithmeticFunction ℂ := toArithmeticFunction ((χ₂ * χ₂⁻¹) ·)
  set s₁ : ℕ → ℂ := fun i ↦ (χ₁ * χ₁⁻¹) p ^ i
  set s₂ : ℕ → ℂ := fun i ↦ (χ₁ * χ₂⁻¹) p ^ i
  set s₃ : ℕ → ℂ := fun i ↦ (χ₂ * χ₁⁻¹) p ^ i
  set s₄ : ℕ → ℂ := fun i ↦ (χ₂ * χ₂⁻¹) p ^ i
  have hseq (j : ℕ) : isobaricRankinCoeff χ₁ χ₂ (p ^ j) =
      cauchySeqConv (cauchySeqConv (cauchySeqConv s₁ s₂) s₃) s₄ j := by
    rw [← coe_isobaricRankinArith, isobaricRankinArith,
      arith_mul_prime_pow ((A₁ * A₂) * A₃) A₄ hp j, cauchySeqConv, cauchySeqConv]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [toArithmeticFunction_char_prime_pow (χ₂ * χ₂⁻¹) hp,
      arith_mul_prime_pow (A₁ * A₂) A₃ hp i₁, cauchySeqConv, cauchySeqConv]
    congr 1
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [toArithmeticFunction_char_prime_pow (χ₂ * χ₁⁻¹) hp,
      arith_mul_prime_pow A₁ A₂ hp i₂, cauchySeqConv, cauchySeqConv]
    congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [toArithmeticFunction_char_prime_pow (χ₁ * χ₁⁻¹) hp,
      toArithmeticFunction_char_prime_pow (χ₁ * χ₂⁻¹) hp]
  have hg12 := newtonGirard_cauchySeqConv s₁ s₂ s₁ s₂
    (newtonGirard_geom ((χ₁ * χ₁⁻¹) p)) (newtonGirard_geom ((χ₁ * χ₂⁻¹) p))
  have hg123 := newtonGirard_cauchySeqConv (cauchySeqConv s₁ s₂) s₃
    (fun n ↦ s₁ n + s₂ n) s₃ hg12 (newtonGirard_geom ((χ₂ * χ₁⁻¹) p))
  have hg1234 := newtonGirard_cauchySeqConv (cauchySeqConv (cauchySeqConv s₁ s₂) s₃) s₄
    (fun n ↦ (s₁ n + s₂ n) + s₃ n) s₄ hg123 (newtonGirard_geom ((χ₂ * χ₂⁻¹) p)) k
  rw [← hseq (k + 1)] at hg1234
  rw [hg1234]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← hseq (k - m)]
  dsimp only [s₁, s₂, s₃, s₄]
  rw [four_factor_satake_power_sum_eq_norm_sq χ₁ χ₂ p (m + 1)]

private lemma isobaricRankinCoeff_prime_pow_nonneg {M : ℕ}
    (χ₁ χ₂ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (0 : ℂ) ≤ isobaricRankinCoeff χ₁ χ₂ (p ^ k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · simp only [pow_zero, isobaricRankinCoeff_one, zero_le_one]
    · have hmul := mul_isobaricRankinCoeff_prime_pow_succ χ₁ χ₂ hp k
      have hrhs : (0 : ℂ) ≤ ∑ m ∈ Finset.range (k + 1),
          ((‖isobaricSatakeSum χ₁ χ₂ p (m + 1)‖ ^ 2 : ℝ) : ℂ) *
            isobaricRankinCoeff χ₁ χ₂ (p ^ (k - m)) := by
        refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_
          (ih (k - m) (Nat.lt_succ_of_le (Nat.sub_le k m)))
        rw [Complex.zero_le_real]
        positivity
      rw [← hmul] at hrhs
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hcast : ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
      rw [hcast, Complex.nonneg_iff] at hrhs
      simp only [mul_re, ofReal_re, mul_im, ofReal_im, zero_mul, sub_zero, add_zero] at hrhs
      exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right hrhs.1 hkpos,
        ((mul_eq_zero.mp hrhs.2.symm).resolve_left hkpos.ne').symm⟩

/-- **Nonnegativity of `isobaricRankinCoeff`** in `ComplexOrder`. -/
theorem isobaricRankinCoeff_nonneg {M : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ M) :
    0 ≤ isobaricRankinCoeff χ₁ χ₂ := by
  intro n
  change (0 : ℂ) ≤ isobaricRankinCoeff χ₁ χ₂ n
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [isobaricRankinCoeff_zero, le_refl]
  · rw [← coe_isobaricRankinArith,
      (isMultiplicative_isobaricRankinArith χ₁ χ₂).multiplicative_factorization _ hn]
    refine Finset.prod_nonneg fun p hp ↦ ?_
    rw [coe_isobaricRankinArith]
    exact isobaricRankinCoeff_prime_pow_nonneg χ₁ χ₂ (Nat.prime_of_mem_primeFactors hp) _

/-! ### 3. Meromorphic Continuation, Pole Order at `s = 1`, and Rankin–Landau Non-Vanishing -/

/-- Meromorphically continued global Rankin–Selberg `L`-function attached to `χ₁ ⊞ χ₂`:
`R(s) = L(1_M, s) ^ 2 * L(χ₁ * χ₂⁻¹, s) * L(χ₂ * χ₁⁻¹, s)`. -/
noncomputable def isobaricRankinLFunction {M : ℕ} [NeZero M]
    (χ₁ χ₂ : DirichletCharacter ℂ M) (s : ℂ) : ℂ :=
  (1 : DirichletCharacter ℂ M).LFunction s ^ 2 *
    (χ₁ * χ₂⁻¹).LFunction s * (χ₂ * χ₁⁻¹).LFunction s

/-- Agreement of `isobaricRankinLFunction` with `LSeries (isobaricRankinCoeff χ₁ χ₂)` on
`1 < s.re`. -/
theorem isobaricRankinLFunction_eq_LSeries {M : ℕ} [NeZero M]
    (χ₁ χ₂ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    isobaricRankinLFunction χ₁ χ₂ s = LSeries (isobaricRankinCoeff χ₁ χ₂) s :=
  (LSeries_isobaricRankinCoeff χ₁ χ₂ hs).symm

/-- `isobaricRankinLFunction χ₁ χ₂` is complex-differentiable at every `s ≠ 1`. -/
theorem differentiableAt_isobaricRankinLFunction_of_ne_one {M : ℕ} [NeZero M]
    (χ₁ χ₂ : DirichletCharacter ℂ M) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (isobaricRankinLFunction χ₁ χ₂) s := by
  unfold isobaricRankinLFunction
  exact (((DirichletCharacter.differentiableAt_LFunction _ s (.inl hs)).pow 2).mul
    (DirichletCharacter.differentiableAt_LFunction _ s (.inl hs))).mul
    (DirichletCharacter.differentiableAt_LFunction _ s (.inl hs))

/-- Pole-cleared Rankin–Selberg function for distinct characters (`χ₁ ≠ χ₂`), extending
`(s - 1) ^ 2 * isobaricRankinLFunction χ₁ χ₂ s` across `s = 1`. -/
noncomputable def completedPoleTwoRankin {M : ℕ} [NeZero M]
    (χ₁ χ₂ : DirichletCharacter ℂ M) (s : ℂ) : ℂ :=
  DirichletCharacter.LFunctionTrivChar₁ M s ^ 2 *
    (χ₁ * χ₂⁻¹).LFunction s * (χ₂ * χ₁⁻¹).LFunction s

/-- Away from `s = 1`, `completedPoleTwoRankin χ₁ χ₂ s = (s - 1) ^ 2 * R(s)`. -/
theorem completedPoleTwoRankin_eq_of_ne_one {M : ℕ} [NeZero M]
    (χ₁ χ₂ : DirichletCharacter ℂ M) {s : ℂ} (hs : s ≠ 1) :
    completedPoleTwoRankin χ₁ χ₂ s = (s - 1) ^ 2 * isobaricRankinLFunction χ₁ χ₂ s := by
  rw [completedPoleTwoRankin, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar, isobaricRankinLFunction]
  ring

/-- Value of `completedPoleTwoRankin` at `s = 1`. -/
@[simp] theorem completedPoleTwoRankin_apply_one {M : ℕ} [NeZero M]
    (χ₁ χ₂ : DirichletCharacter ℂ M) :
    completedPoleTwoRankin χ₁ χ₂ 1 =
      (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) ^ 2 *
        (χ₁ * χ₂⁻¹).LFunction 1 * (χ₂ * χ₁⁻¹).LFunction 1 := by
  simp only [completedPoleTwoRankin, DirichletCharacter.LFunctionTrivChar₁, Function.update_self]

/-- **Entire continuation of `(s - 1) ^ 2 * R(s)` for `χ₁ ≠ χ₂`**. -/
theorem differentiable_completedPoleTwoRankin {M : ℕ} [NeZero M]
    {χ₁ χ₂ : DirichletCharacter ℂ M} (hχ : χ₁ ≠ χ₂) :
    Differentiable ℂ (completedPoleTwoRankin χ₁ χ₂) := by
  have h12 : χ₁ * χ₂⁻¹ ≠ 1 := fun heq ↦ hχ (mul_inv_eq_one.mp heq)
  have h21 : χ₂ * χ₁⁻¹ ≠ 1 := fun heq ↦ hχ.symm (mul_inv_eq_one.mp heq)
  unfold completedPoleTwoRankin
  exact (((DirichletCharacter.differentiable_LFunctionTrivChar₁ M).pow 2).mul
    (DirichletCharacter.differentiable_LFunction h12)).mul
    (DirichletCharacter.differentiable_LFunction h21)

/-- Convergence of `(s - 1) ^ 2 * isobaricRankinLFunction χ₁ χ₂ s` at `s = 1` when `χ₁ ≠ χ₂`. -/
theorem tendsto_sub_one_sq_mul_isobaricRankinLFunction {M : ℕ} [NeZero M]
    {χ₁ χ₂ : DirichletCharacter ℂ M} (hχ : χ₁ ≠ χ₂) :
    Tendsto (fun s ↦ (s - 1) ^ 2 * isobaricRankinLFunction χ₁ χ₂ s) (𝓝[≠] 1)
      (𝓝 (completedPoleTwoRankin χ₁ χ₂ 1)) := by
  refine (tendsto_nhdsWithin_of_tendsto_nhds
    (differentiable_completedPoleTwoRankin hχ 1).continuousAt.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact completedPoleTwoRankin_eq_of_ne_one χ₁ χ₂ hs

/-- Pole-cleared Rankin–Selberg function for equal characters (`χ₁ = χ₂`), extending
`(s - 1) ^ 4 * isobaricRankinLFunction χ χ s` across `s = 1`. -/
noncomputable def completedPoleFourRankin (M : ℕ) [NeZero M] (s : ℂ) : ℂ :=
  DirichletCharacter.LFunctionTrivChar₁ M s ^ 4

/-- Away from `s = 1`, `completedPoleFourRankin M s = (s - 1) ^ 4 * R(s)` for `χ₁ = χ₂ = χ`. -/
theorem completedPoleFourRankin_eq_of_ne_one {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : s ≠ 1) :
    completedPoleFourRankin M s = (s - 1) ^ 4 * isobaricRankinLFunction χ χ s := by
  rw [completedPoleFourRankin, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar, isobaricRankinLFunction, mul_inv_cancel χ]
  ring

/-- Value of `completedPoleFourRankin` at `s = 1`. -/
@[simp] theorem completedPoleFourRankin_apply_one (M : ℕ) [NeZero M] :
    completedPoleFourRankin M 1 = (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) ^ 4 := by
  simp only [completedPoleFourRankin, DirichletCharacter.LFunctionTrivChar₁, Function.update_self]

/-- **Entire continuation of `(s - 1) ^ 4 * R(s)` for `χ₁ = χ₂`**. -/
theorem differentiable_completedPoleFourRankin (M : ℕ) [NeZero M] :
    Differentiable ℂ (completedPoleFourRankin M) :=
  (DirichletCharacter.differentiable_LFunctionTrivChar₁ M).pow 4

/-- Non-vanishing of the quadruple-pole leading Laurent coefficient at `s = 1` when `χ₁ = χ₂`. -/
theorem completedPoleFourRankin_apply_one_ne_zero (M : ℕ) [NeZero M] :
    completedPoleFourRankin M 1 ≠ 0 :=
  pow_ne_zero 4 (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero M)

/-- Convergence of `(s - 1) ^ 4 * isobaricRankinLFunction χ χ s` at `s = 1`. -/
theorem tendsto_sub_one_pow_four_mul_isobaricRankinLFunction {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) :
    Tendsto (fun s ↦ (s - 1) ^ 4 * isobaricRankinLFunction χ χ s) (𝓝[≠] 1)
      (𝓝 ((∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) ^ 4)) := by
  rw [← completedPoleFourRankin_apply_one M]
  refine (tendsto_nhdsWithin_of_tendsto_nhds
    (differentiable_completedPoleFourRankin M 1).continuousAt.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact completedPoleFourRankin_eq_of_ne_one χ hs

/-- **Sharpness of `χ₁ ≠ χ₂` for pole order `2`**: `(s - 1) ^ 2 * R(s)` has no finite limit at
`s = 1` when `χ₁ = χ₂ = χ`. -/
theorem not_exists_tendsto_sub_one_sq_mul_self {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    ¬ ∃ w : ℂ, Tendsto (fun s ↦ (s - 1) ^ 2 * isobaricRankinLFunction χ χ s) (𝓝[≠] 1) (𝓝 w) := by
  rintro ⟨w, hw⟩
  have hzero : Tendsto (fun s : ℂ ↦ (s - 1) ^ 2) (𝓝[≠] 1) (𝓝 0) := by
    have hc : Continuous (fun s : ℂ ↦ (s - 1) ^ 2) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 1)
  have heq : (fun s ↦ (s - 1) ^ 2 * ((s - 1) ^ 2 * isobaricRankinLFunction χ χ s)) =ᶠ[𝓝[≠] 1]
      fun s ↦ (s - 1) ^ 4 * isobaricRankinLFunction χ χ s := by
    filter_upwards [self_mem_nhdsWithin] with s _
    ring
  have hlim0 : Tendsto (fun s ↦ (s - 1) ^ 4 * isobaricRankinLFunction χ χ s) (𝓝[≠] 1) (𝓝 0) := by
    simpa only [zero_mul] using (hzero.mul hw).congr' heq
  have heq_lim := tendsto_nhds_unique (tendsto_sub_one_pow_four_mul_isobaricRankinLFunction χ) hlim0
  rw [← completedPoleFourRankin_apply_one M] at heq_lim
  exact completedPoleFourRankin_apply_one_ne_zero M heq_lim

/-- **Rankin–Landau pole-cancellation theorem for quadratic `1 ⊞ χ` at `s = 1`**:
for nontrivial quadratic `χ` (`χ ≠ 1`, `χ ^ 2 = 1`), `χ.LFunction 1 ≠ 0` via `isobaricRankinCoeff`
and `LSeries.positive_of_differentiable_of_eqOn` evaluated at `s = -2`. -/
theorem LFunction_one_ne_zero_of_quadratic_via_isobaricRankin {M : ℕ} [NeZero M]
    {χ : DirichletCharacter ℂ M} (hχne : χ ≠ 1) (hχsq : χ ^ 2 = 1) :
    χ.LFunction 1 ≠ 0 := by
  intro hzero
  have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (by simpa only [sq] using hχsq)
  let Q : ℂ → ℂ := Function.update (fun s ↦ (χ.LFunction s - χ.LFunction 1) / (s - 1)) 1
    (deriv χ.LFunction 1)
  have hQ_diff : Differentiable ℂ Q := by
    rw [← differentiableOn_univ,
      ← differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) Filter.univ_mem]
    refine ⟨DifferentiableOn.congr (f := fun s ↦ (χ.LFunction s - χ.LFunction 1) / (s - 1))
      (fun s hs ↦ ?_)
      (fun s hs ↦ Function.update_of_ne (Set.mem_sdiff_singleton.mp hs).2 ..),
      (DirichletCharacter.differentiable_LFunction hχne 1).hasDerivAt.continuousAt_div⟩
    have hs1 : s ≠ 1 := (Set.mem_sdiff_singleton.mp hs).2
    exact (((DirichletCharacter.differentiable_LFunction hχne s).sub_const _).div
      (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs1)).differentiableWithinAt
  let F : ℂ → ℂ := fun s ↦ (DirichletCharacter.LFunctionTrivChar₁ M s * Q s) ^ 2
  have hF_diff : Differentiable ℂ F :=
    ((DirichletCharacter.differentiable_LFunctionTrivChar₁ M).mul hQ_diff).pow 2
  have hF_eq_ne_one : ∀ {s : ℂ}, s ≠ 1 → F s = isobaricRankinLFunction 1 χ s := fun {s} hs ↦ by
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    simp only [F, Q, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
      DirichletCharacter.LFunctionTrivChar, hzero, sub_zero, isobaricRankinLFunction,
      one_mul, inv_one, mul_one, hinv]
    field_simp
  have hF_eqOn : {s : ℂ | (1 : ℝ) < s.re}.EqOn F (LSeries (isobaricRankinCoeff 1 χ)) := by
    intro s hs
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    rw [hF_eq_ne_one hs1, isobaricRankinLFunction_eq_LSeries 1 χ hs]
  have hpos := LSeries.positive_of_differentiable_of_eqOn (isobaricRankinCoeff_nonneg 1 χ)
    (isobaricRankinCoeff_one_pos 1 χ) hF_diff (abscissaOfAbsConv_isobaricRankinCoeff_le 1 χ)
    hF_eqOn (-2 : ℝ)
  have hzeta : riemannZeta (-2 : ℂ) = 0 := by simpa using riemannZeta_neg_two_mul_nat_add_one 0
  have hF0 : F (-2 : ℝ) = 0 := by
    have hne : ((-2 : ℝ) : ℂ) ≠ 1 := by norm_num
    rw [hF_eq_ne_one hne, isobaricRankinLFunction]
    have htriv : (1 : DirichletCharacter ℂ M).LFunction ((-2 : ℝ) : ℂ) = 0 := by
      rw [← DirichletCharacter.LFunctionTrivChar,
        DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne]
      simp only [ofReal_neg, ofReal_ofNat, hzeta, mul_zero]
    rw [htriv]
    ring
  exact lt_irrefl (0 : ℂ) (hF0 ▸ hpos)

/-- **Fourth-power Satake trace identity**: for `‖z‖ = 1`,
`2⁻¹ * ‖1 + z‖ ^ 4 = 3 + 4 * z.re + (z ^ 2).re`. -/
theorem half_norm_one_add_pow_four_eq {z : ℂ} (hz : ‖z‖ = 1) :
    (2 : ℝ)⁻¹ * ‖1 + z‖ ^ 4 = 3 + 4 * z.re + (z ^ 2).re := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    simpa only [Complex.normSq_apply, sq] using hns
  have hy2 : z.im ^ 2 = 1 - z.re ^ 2 := by linarith
  have hnorm1 : ‖1 + z‖ ^ 2 = (1 + z.re) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add, sq]
  rw [show ‖1 + z‖ ^ 4 = (‖1 + z‖ ^ 2) ^ 2 by ring, hnorm1,
    show (z ^ 2).re = z.re ^ 2 - z.im ^ 2 by rw [sq, mul_re, sq, sq], hy2]
  ring

/-- **Unconditional Rankin–Landau edge non-vanishing for Dirichlet `L`-functions**:
for every `χ ≠ 1` and `t : ℝ`, `χ.LFunction (1 + I * t) ≠ 0`. -/
theorem LFunction_one_add_I_mul_ne_zero_via_rankin {M : ℕ} [NeZero M]
    {χ : DirichletCharacter ℂ M} (hχne : χ ≠ 1) (t : ℝ) :
    χ.LFunction (1 + I * t) ≠ 0 := by
  by_cases hcase : χ ^ 2 = 1 ∧ t = 0
  · obtain ⟨hsq, rfl⟩ := hcase
    simpa using LFunction_one_ne_zero_of_quadratic_via_isobaricRankin hχne hsq
  · rw [not_and_or] at hcase
    intro hzero
    have h2t : 2 * t ≠ 0 ∨ χ ^ 2 ≠ 1 :=
      hcase.elim Or.inr (fun ht ↦ Or.inl (mul_ne_zero two_ne_zero ht))
    have hderiv := (χ.differentiableAt_LFunction (1 + I * t) (.inr hχne)).hasDerivAt
    rw [← zero_add (1 + I * t)] at hderiv
    have hχ_bigO : (fun x : ℝ ↦ χ.LFunction (1 + x + I * t)) =O[𝓝[>] 0] fun x : ℝ ↦ (x : ℂ) := by
      have hshift : (fun x : ℝ ↦ χ.LFunction (1 + x + I * t)) =
          fun x : ℝ ↦ χ.LFunction ((x : ℂ) + (1 + I * t)) := funext fun x ↦ by
        congr 1
        ring
      rw [hshift]
      simpa only [zero_add, hzero, sub_zero] using
        (Complex.isBigO_comp_ofReal_nhds
          (hderiv.comp_add_const 0 _).differentiableAt.isBigO_sub).mono nhdsWithin_le_nhds
    have hcancel (x : ℝ) : ((1 / (x : ℂ)) ^ 3 * (x : ℂ) ^ 4 * 1 : ℂ) = x := by
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0
        field_simp
    have hlow : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0]
        fun x ↦ DirichletCharacter.LFunctionTrivChar M (1 + x) ^ 3 *
          χ.LFunction (1 + x + I * t) ^ 4 * (χ ^ 2).LFunction (1 + x + 2 * I * t) :=
      IsBigO.of_bound' <| eventually_nhdsWithin_of_forall fun _ hx ↦
        (norm_one (α := ℝ)).symm ▸ (χ.norm_LFunction_product_ge_one hx t).le
    have hupp :=
      ((DirichletCharacter.LFunctionTrivChar_isBigO_near_one_horizontal (N := M)).pow 3).mul
        ((hχ_bigO.pow 4).mul (DirichletCharacter.LFunction_isBigO_horizontal (χ ^ 2) h2t))
    simp only [ofReal_mul, ofReal_ofNat, mul_left_comm I, ← mul_assoc, hcancel] at hupp
    have htrans := (hlow.trans hupp).norm_right
    simp only [norm_real] at htrans
    exact isLittleO_irrefl (.of_forall fun _ ↦ one_ne_zero)
      (htrans.of_norm_right.trans_isLittleO (isLittleO_id_one.mono nhdsWithin_le_nhds))

/-- Non-vanishing of `completedPoleTwoRankin χ₁ χ₂ 1` when `χ₁ ≠ χ₂` (exact pole order `2`). -/
theorem completedPoleTwoRankin_apply_one_ne_zero {M : ℕ} [NeZero M]
    {χ₁ χ₂ : DirichletCharacter ℂ M} (hχ : χ₁ ≠ χ₂) :
    completedPoleTwoRankin χ₁ χ₂ 1 ≠ 0 := by
  have h12 : χ₁ * χ₂⁻¹ ≠ 1 := fun heq ↦ hχ (mul_inv_eq_one.mp heq)
  have h21 : χ₂ * χ₁⁻¹ ≠ 1 := fun heq ↦ hχ.symm (mul_inv_eq_one.mp heq)
  rw [completedPoleTwoRankin_apply_one]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact pow_ne_zero 2 (by
      simpa only [DirichletCharacter.LFunctionTrivChar₁, Function.update_self] using
        DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero M)
  · simpa using LFunction_one_add_I_mul_ne_zero_via_rankin h12 0
  · simpa using LFunction_one_add_I_mul_ne_zero_via_rankin h21 0

/-! ### 4. Unconditional Edge Non-Vanishing and Sharpness for Character Eisenstein Series -/

private lemma isArithmetic_conj_S {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] :
    Subgroup.IsArithmetic (ConjAct.toConjAct (ModularGroup.S : GL (Fin 2) ℝ)⁻¹ • Γ) := by
  convert Subgroup.IsArithmetic.conj Γ ↑(ModularGroup.S⁻¹)
  simp only [ModularGroup.S_inv, ← map_inv]
  ext i j
  fin_cases i
  · fin_cases j
    · simp [ModularGroup.S]
    · simp [ModularGroup.S]
  · fin_cases j
    · simp [ModularGroup.S]
    · simp [ModularGroup.S]

private lemma level_ne_one_of_ne_one {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) :
    m ≠ 1 := by
  rintro rfl
  exact hχ (Subsingleton.elim χ 1)

private lemma not_natCast_dvd_one {m : ℕ} (hm : m ≠ 1) : ¬ ((m : ℤ) ∣ 1) :=
  fun hdvd ↦ hm (Nat.eq_one_of_dvd_one (Int.natCast_dvd.mp hdvd))

private lemma constantTermAt_one_eq_valInfty {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.constantTermAt 1 f = valueAtInfty f := by
  rw [ModularForm.constantTermAt_eq_valueAtInfty]
  congr 1
  ext z
  simp only [ModularForm.coe_translate, map_one, SlashAction.slash_one]

private lemma constantTermAt_S_eq_valInfty {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.constantTermAt ModularGroup.S f =
      valueAtInfty (ModularForm.translate f ModularGroup.S) := by
  rw [ModularForm.constantTermAt_eq_valueAtInfty]
  rfl

/-- Vanishing of `normalizedCharEisensteinSeriesMF ψ φ hk huv` at the cusp `∞` when `ψ ≠ 1`. -/
theorem valueAtInfty_normalizedCharEisenstein_eq_zero {u v N k : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hψ : ψ ≠ 1) :
    valueAtInfty (normalizedCharEisensteinSeriesMF ψ φ hk huv) = 0 := by
  have : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)
  rw [← constantTermAt_one_eq_valInfty, normalizedCharEisensteinSeriesMF_def, map_smul,
    constantTermAt_charEisensteinSeriesMF]
  simp [ψ.map_zero' (level_ne_one_of_ne_one hψ)]

/-- Vanishing of `normalizedCharEisensteinSeriesMF ψ φ hk huv` at the cusp `0` when `φ ≠ 1`. -/
theorem valueAtInfty_translate_S_normalizedCharEisenstein_eq_zero {u v N k : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hφ : φ ≠ 1) :
    valueAtInfty (ModularForm.translate (normalizedCharEisensteinSeriesMF ψ φ hk huv)
      ModularGroup.S) = 0 := by
  have : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)
  have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := rfl
  rw [← constantTermAt_S_eq_valInfty, normalizedCharEisensteinSeriesMF_def, map_smul,
    constantTermAt_charEisensteinSeriesMF]
  simp [hS10, not_natCast_dvd_one (level_ne_one_of_ne_one hφ)]

/-- **Entire continuation of `ModularForm.Λ`** for `normalizedCharEisensteinSeriesMF` when
`ψ ≠ 1` and `φ ≠ 1`. -/
theorem differentiable_Λ_normalizedCharEisenstein {u v N k : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    Differentiable ℂ (ModularForm.Λ (by omega : 0 < (k : ℤ))
      (normalizedCharEisensteinSeriesMF ψ φ hk huv)) := by
  have : Subgroup.IsArithmetic
    (ConjAct.toConjAct (ModularGroup.S : GL (Fin 2) ℝ)⁻¹ • (Gamma1 N).map (mapGL ℝ)) :=
    isArithmetic_conj_S
  exact ({ hf₀ := valueAtInfty_normalizedCharEisenstein_eq_zero ψ φ hk huv hψ
           hg₀ := valueAtInfty_translate_S_normalizedCharEisenstein_eq_zero ψ φ hk huv hφ } :
    IsStrongFEPair (ModularForm.weakFEPair (by omega : 0 < (k : ℤ))
      (normalizedCharEisensteinSeriesMF ψ φ hk huv))).differentiable_Λ

/-- **Entire continuation of `ModularForm.L`** for `normalizedCharEisensteinSeriesMF` when
`ψ ≠ 1` and `φ ≠ 1`. -/
theorem differentiable_L_normalizedCharEisenstein {u v N k : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    Differentiable ℂ (ModularForm.L (by omega : 0 < (k : ℤ))
      (normalizedCharEisensteinSeriesMF ψ φ hk huv)) := by
  have hΛ := differentiable_Λ_normalizedCharEisenstein ψ φ hk huv hψ hφ
  have hf0 := valueAtInfty_normalizedCharEisenstein_eq_zero ψ φ hk huv hψ
  rw [ModularForm.L, Function.update_eq_self_iff.2 (by simp [hf0, Gammaℂ])]
  simp only [div_eq_mul_inv]
  fun_prop

private lemma twistedDivisorSum_eq_conv {u v : ℕ} (e : ℕ)
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (n : ℕ) :
    LSeries.convolution (fun m : ℕ ↦ ψ m) (fun m : ℕ ↦ φ m * (m : ℂ) ^ e) n =
      DirichletCharacter.twistedDivisorSum e ψ φ n := by
  rw [LSeries.convolution_def, DirichletCharacter.twistedDivisorSum_apply]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal' (fun a b : ℕ ↦ ψ a * (φ b * (b : ℂ) ^ e))]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma term_char_mul_pow {v : ℕ} (e : ℕ)
    (φ : DirichletCharacter ℂ v) (s : ℂ) (n : ℕ) :
    LSeries.term (fun m : ℕ ↦ φ m * (m : ℂ) ^ e) s n = LSeries.term (φ ·) (s - (e : ℂ)) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn]
    rw [← Complex.cpow_natCast (n : ℂ) e, Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn),
      div_div_eq_mul_div]

private lemma LSeries_twistedDivisorSum_eq {u v : ℕ} [NeZero u] [NeZero v] (e : ℕ)
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) {s : ℂ} (hs : (e : ℝ) + 1 < s.re) :
    LSeries (fun n ↦ DirichletCharacter.twistedDivisorSum e ψ φ n) s =
      ψ.LFunction s * φ.LFunction (s - (e : ℂ)) := by
  have hs1 : 1 < s.re := by linarith [show (0 : ℝ) ≤ e from Nat.cast_nonneg e]
  have hs' : 1 < (s - (e : ℂ)).re := by
    simp only [sub_re, natCast_re]
    linarith
  have hψ := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne u) ψ).mpr hs1
  have hφ_shift : LSeriesSummable (fun n : ℕ ↦ φ n * (n : ℂ) ^ e) s :=
    ((DirichletCharacter.LSeriesSummable_iff (NeZero.ne v) φ).mpr hs').congr
      fun n ↦ (term_char_mul_pow e φ s n).symm
  rw [LSeries_congr (fun {_} _ ↦ (twistedDivisorSum_eq_conv e ψ φ _).symm) s,
    LSeries_convolution' hψ hφ_shift, ψ.LFunction_eq_LSeries hs1, φ.LFunction_eq_LSeries hs']
  congr 1
  exact tsum_congr (term_char_mul_pow e φ s)

/-- **Global Dirichlet `L`-function factorization of `ModularForm.L`** for
`normalizedCharEisensteinSeriesMF`: `L(E_k^{ψ, φ}, s) = L(ψ, s) * L(φ, s - k + 1)` on all of `ℂ`. -/
theorem L_normalizedCharEisenstein_eq {u v N k : ℕ} [NeZero u] [NeZero v] [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) (hψne : ψ ≠ 1) (hφne : φ ≠ 1) (s : ℂ) :
    ModularForm.L (by omega : 0 < (k : ℤ))
      (normalizedCharEisensteinSeriesMF ψ φ hk huv) s =
        ψ.LFunction s * φ.LFunction (s - (k : ℂ) + 1) := by
  let G : ℂ → ℂ := fun z ↦ ψ.LFunction z * φ.LFunction (z - (k : ℂ) + 1)
  have hG : Differentiable ℂ G :=
    (DirichletCharacter.differentiable_LFunction hψne).mul
      ((DirichletCharacter.differentiable_LFunction hφne).comp
        ((differentiable_id.sub_const (k : ℂ)).add_const 1))
  have hL := differentiable_L_normalizedCharEisenstein ψ φ hk huv hψne hφne
  let z₀ : ℂ := (((k : ℝ) + 2 : ℝ) : ℂ)
  have hev : ModularForm.L (by omega : 0 < (k : ℤ))
      (normalizedCharEisensteinSeriesMF ψ φ hk huv) =ᶠ[𝓝 z₀] G := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | (k : ℝ) + 1 < z.re}, ?_, ?_⟩
    · refine (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_
      change (k : ℝ) + 1 < z₀.re
      simp only [z₀, ofReal_re]
      linarith
    · intro z hz
      have hq := ModularForm.LSeries_qExpansion_coeff_eq (by omega : (0 : ℤ) < (k : ℤ))
        (normalizedCharEisensteinSeriesMF ψ φ hk huv) (by exact_mod_cast hz)
      simp only [CongruenceSubgroup.strictWidthInfty_Gamma1, ofReal_one, one_cpow, one_mul] at hq
      rw [← hq, LSeries_congr (fun hn ↦
        qExpansion_normalizedCharEisensteinSeriesMF_coeff ψ φ hk huv hpar hφ hn) z]
      have hk1 : 1 ≤ k := by omega
      have hz' : ((k - 1 : ℕ) : ℝ) + 1 < z.re := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
        linarith [show (k : ℝ) + 1 < z.re from hz]
      rw [LSeries_twistedDivisorSum_eq (k - 1) ψ φ hz', Nat.cast_sub hk1, Nat.cast_one]
      dsimp only [G]
      ring_nf
  exact congrFun ((Complex.analyticOnNhd_univ_iff_differentiable.mpr hL).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG) hev) s

/-- **100% Unconditional Closed Right Half-Plane Non-Vanishing** for `ModularForm.L` of
`normalizedCharEisensteinSeriesMF` on `(k : ℝ) ≤ s.re`. -/
theorem L_normalizedCharEisenstein_ne_zero_of_le_re {u v N k : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) (hψne : ψ ≠ 1) (hφne : φ ≠ 1) {s : ℂ} (hs : (k : ℝ) ≤ s.re) :
    ModularForm.L (by omega : 0 < (k : ℤ))
      (normalizedCharEisensteinSeriesMF ψ φ hk huv) s ≠ 0 := by
  have : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans huv)
  have : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)
  rw [L_normalizedCharEisenstein_eq ψ φ hk huv hpar hφ hψne hφne s]
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs1 : 1 ≤ s.re := by linarith
  have hshift : 1 ≤ (s - (k : ℂ) + 1).re := by
    simp only [add_re, sub_re, natCast_re, one_re]
    linarith
  exact mul_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (.inl hψne) hs1)
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re φ (.inl hφne) hshift)

/-- Equal-level formulation of closed half-plane non-vanishing with `(ψ * φ) (-1) = (-1) ^ k`. -/
theorem L_normalizedCharEisenstein_ne_zero_of_same_level {M N k : ℕ} [NeZero N]
    (ψ φ : DirichletCharacter ℂ M) (hk : 3 ≤ (k : ℤ)) (hM : M * M ∣ N)
    (hpar : (ψ * φ) (-1) = (-1) ^ (k : ℤ)) (hφ : φ.IsPrimitive)
    (hψne : ψ ≠ 1) (hφne : φ ≠ 1) {s : ℂ} (hs : (k : ℝ) ≤ s.re) :
    ModularForm.L (by omega : 0 < (k : ℤ))
      (normalizedCharEisensteinSeriesMF ψ φ hk hM) s ≠ 0 :=
  L_normalizedCharEisenstein_ne_zero_of_le_re ψ φ hk hM
    (by simpa only [MulChar.mul_apply] using hpar) hφ hψne hφne hs

/-- **Sharp Unconditional Vertical-Edge Non-Vanishing on `s.re = k`** (`s = k + I * t`). -/
theorem L_normalizedCharEisenstein_ne_zero_on_edge {u v N k : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) (hψne : ψ ≠ 1) (hφne : φ ≠ 1) (t : ℝ) :
    ModularForm.L (by omega : 0 < (k : ℤ))
      (normalizedCharEisensteinSeriesMF ψ φ hk huv) ((k : ℂ) + I * t) ≠ 0 := by
  refine L_normalizedCharEisenstein_ne_zero_of_le_re ψ φ hk huv hpar hφ hψne hφne ?_
  simp [Complex.I_re, Complex.I_im]

/-- Unconditional closed half-plane non-vanishing for `ModularForm.Λ` on `(k : ℝ) ≤ s.re`. -/
theorem Λ_normalizedCharEisenstein_ne_zero_of_le_re {u v N k : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) (hψne : ψ ≠ 1) (hφne : φ ≠ 1) {s : ℂ} (hs : (k : ℝ) ≤ s.re) :
    ModularForm.Λ (by omega : 0 < (k : ℤ))
      (normalizedCharEisensteinSeriesMF ψ φ hk huv) s ≠ 0 := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_ne : s ≠ 0 := fun h0 ↦ by linarith [show s.re = 0 by simp [h0]]
  intro hΛ0
  apply L_normalizedCharEisenstein_ne_zero_of_le_re ψ φ hk huv hpar hφ hψne hφne hs
  rw [ModularForm.L_apply_of_ne_zero (by omega : 0 < (k : ℤ)) _ hs_ne, hΛ0, zero_mul]

/-! ### 5. Sharpness of the Boundary Line `s.re = k` via Concrete Trivial Zeros -/

/-- For any nontrivial even Dirichlet character `φ` (`φ ≠ 1`, `φ.Even`), `φ.LFunction 0 = 0`. -/
theorem LFunction_zero_of_even_ne_one {v : ℕ} [NeZero v]
    {φ : DirichletCharacter ℂ v} (hφeven : φ.Even) (hφne : φ ≠ 1) :
    φ.LFunction 0 = 0 := by
  rw [DirichletCharacter.LFunction, ZMod.LFunction_apply_zero_of_even hφeven.to_fun,
    φ.map_zero' (level_ne_one_of_ne_one hφne)]
  norm_num

/-- **Boundary sharpness (even `φ`)**: `ModularForm.L` vanishes at `s = (k : ℂ) - 1`. -/
theorem L_normalizedCharEisenstein_sub_one_eq_zero_of_even {u v N k : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) (hψne : ψ ≠ 1) (hφne : φ ≠ 1) (hφeven : φ.Even) :
    ModularForm.L (by omega : 0 < (k : ℤ))
      (normalizedCharEisensteinSeriesMF ψ φ hk huv) ((k : ℂ) - 1) = 0 := by
  have : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans huv)
  have : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)
  rw [L_normalizedCharEisenstein_eq ψ φ hk huv hpar hφ hψne hφne ((k : ℂ) - 1),
    show ((k : ℂ) - 1) - (k : ℂ) + 1 = 0 by ring,
    LFunction_zero_of_even_ne_one hφeven hφne, mul_zero]

/-- **Impossibility of widening `s.re ≥ k` past `k - 1`** when `φ` is even. -/
theorem not_forall_L_ne_zero_of_le_sub_one_of_even {u v N k : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) (hψne : ψ ≠ 1) (hφne : φ ≠ 1) (hφeven : φ.Even)
    {σ : ℝ} (hσ : σ ≤ (k : ℝ) - 1) :
    ¬ ∀ s : ℂ, σ ≤ s.re → ModularForm.L (by omega : 0 < (k : ℤ))
      (normalizedCharEisensteinSeriesMF ψ φ hk huv) s ≠ 0 := fun hall ↦
  hall ((k : ℂ) - 1) (by simpa only [sub_re, natCast_re, one_re] using hσ)
    (L_normalizedCharEisenstein_sub_one_eq_zero_of_even ψ φ hk huv hpar hφ hψne hφne hφeven)

/-- **Boundary sharpness (odd `φ`)**: `ModularForm.L` vanishes at `s = (k : ℂ) - 2`. -/
theorem L_normalizedCharEisenstein_sub_two_eq_zero_of_odd {u v N k : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) (hψne : ψ ≠ 1) (hφne : φ ≠ 1) (hφodd : φ.Odd) :
    ModularForm.L (by omega : 0 < (k : ℤ))
      (normalizedCharEisensteinSeriesMF ψ φ hk huv) ((k : ℂ) - 2) = 0 := by
  have : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans huv)
  have : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)
  have hneg1 : φ.LFunction (-1 : ℂ) = 0 := by simpa using hφodd.LFunction_neg_two_mul_nat_sub_one 0
  rw [L_normalizedCharEisenstein_eq ψ φ hk huv hpar hφ hψne hφne ((k : ℂ) - 2),
    show ((k : ℂ) - 2) - (k : ℂ) + 1 = -1 by ring, hneg1, mul_zero]

/-- **Universal zero existence inside `s.re ≤ k - 1`** at a concrete integer in `{k - 1, k - 2}`. -/
theorem exists_zero_L_normalizedCharEisenstein_le_sub_one {u v N k : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) (hψne : ψ ≠ 1) (hφne : φ ≠ 1) :
    ∃ s₀ : ℂ, s₀.re ≤ (k : ℝ) - 1 ∧ ModularForm.L (by omega : 0 < (k : ℤ))
      (normalizedCharEisensteinSeriesMF ψ φ hk huv) s₀ = 0 := by
  rcases φ.even_or_odd with hφeven | hφodd
  · exact ⟨(k : ℂ) - 1, by simp only [sub_re, natCast_re, one_re, le_refl],
      L_normalizedCharEisenstein_sub_one_eq_zero_of_even ψ φ hk huv hpar hφ hψne hφne hφeven⟩
  · refine ⟨(k : ℂ) - 2, ?_,
      L_normalizedCharEisenstein_sub_two_eq_zero_of_odd ψ φ hk huv hpar hφ hψne hφne hφodd⟩
    simp only [sub_re, natCast_re, re_ofNat]
    linarith

/-! ### 6. Concrete Primitive Mod-`4` and Mod-`5` Instantiations and Witnesses -/

/-- The integer-valued primitive odd Dirichlet character modulo `4`. -/
def chiModFourInt : DirichletCharacter ℤ 4 where
  toFun a := if a = 1 then 1 else if a = 3 then -1 else 0
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' a ha := by
    have hsq : ∀ b : ZMod 4,
        (if b = 1 then (1 : ℤ) else if b = 3 then -1 else 0) ≠ 0 → b * b = 1 := by decide
    by_contra hne
    exact ha (IsUnit.of_mul_eq_one a (hsq a hne))

/-- The unique nontrivial primitive Dirichlet character `χ₄ : DirichletCharacter ℂ 4`. -/
noncomputable def chiModFour : DirichletCharacter ℂ 4 :=
  chiModFourInt.ringHomComp (Int.castRingHom ℂ)

/-- Value `chiModFour 0 = 0`. -/
@[simp] theorem chiModFour_apply_zero : chiModFour 0 = 0 := by
  have h0 : chiModFourInt 0 = 0 := rfl
  rw [chiModFour, MulChar.ringHomComp_apply, h0, map_zero]

/-- Value `chiModFour 1 = 1`. -/
@[simp] theorem chiModFour_apply_one : chiModFour 1 = 1 := map_one chiModFour

/-- Value `chiModFour 2 = 0`. -/
@[simp] theorem chiModFour_apply_two : chiModFour 2 = 0 := by
  have h2 : chiModFourInt 2 = 0 := by decide
  rw [chiModFour, MulChar.ringHomComp_apply, h2, map_zero]

/-- Value `chiModFour 3 = -1`. -/
@[simp] theorem chiModFour_apply_three : chiModFour 3 = -1 := by
  have h3 : chiModFourInt 3 = -1 := by decide
  rw [chiModFour, MulChar.ringHomComp_apply, h3, map_neg, map_one]

/-- Value `chiModFour (-1) = -1`. -/
@[simp] theorem chiModFour_apply_neg_one : chiModFour (-1) = -1 := by
  rw [show (-1 : ZMod 4) = 3 from rfl, chiModFour_apply_three]

/-- `chiModFour` is odd (`chiModFour (-1) = -1`). -/
theorem chiModFour_odd : chiModFour.Odd := chiModFour_apply_neg_one

/-- `chiModFour` is non-principal (`chiModFour ≠ 1`). -/
theorem chiModFour_ne_one : chiModFour ≠ 1 := by
  intro h
  have hval : chiModFour (-1) = (1 : DirichletCharacter ℂ 4) (-1) := by rw [h]
  rw [chiModFour_apply_neg_one, MulChar.one_apply isUnit_one.neg] at hval
  norm_num at hval

/-- `chiModFour` is quadratic (`chiModFour.IsQuadratic`). -/
theorem chiModFour_isQuadratic : chiModFour.IsQuadratic := fun a ↦ by
  fin_cases a
  · exact Or.inl chiModFour_apply_zero
  · exact Or.inr (Or.inl chiModFour_apply_one)
  · exact Or.inl chiModFour_apply_two
  · exact Or.inr (Or.inr chiModFour_apply_three)

/-- `chiModFour` has order `2` (`chiModFour ^ 2 = 1`). -/
theorem chiModFour_sq_eq_one : chiModFour ^ 2 = 1 := chiModFour_isQuadratic.sq_eq_one

/-- `chiModFour` is primitive (`chiModFour.conductor = 4`). -/
theorem chiModFour_isPrimitive : chiModFour.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chiModFour.conductor ∣ 4 := chiModFour.conductor_dvd_level
  have hc_ne_zero : chiModFour.conductor ≠ 0 := fun h0 ↦
    absurd (zero_dvd_iff.mp (h0 ▸ hdvd)) (by norm_num)
  have hle : chiModFour.conductor ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hgt2 : 2 < chiModFour.conductor := by
    by_contra hnot
    have : NeZero chiModFour.conductor := ⟨hc_ne_zero⟩
    obtain ⟨hd, χ₀, hχ₀⟩ := chiModFour.conductor_mem_conductorSet
    have hev : χ₀ (-1) = 1 := DirichletCharacter.even_of_le_two (by omega) χ₀
    have hcast := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ hd isCoprime_one_left.neg_left
    simp only [Int.cast_neg, Int.cast_one] at hcast
    have h1 : chiModFour (-1) = 1 := by rw [hχ₀, hcast, hev]
    rw [chiModFour_apply_neg_one] at h1
    norm_num at h1
  have hne3 : chiModFour.conductor ≠ 3 := fun h3 ↦ by
    rw [h3] at hdvd
    norm_num at hdvd
  omega

/-- The primitive even quadratic (Legendre) Dirichlet character `χ₅ : DirichletCharacter ℂ 5`. -/
noncomputable def chiModFiveQuad : DirichletCharacter ℂ 5 :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)

/-- `chiModFiveQuad` is non-principal (`chiModFiveQuad ≠ 1`). -/
theorem chiModFiveQuad_ne_one : chiModFiveQuad ≠ 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact DirichletCharacter.quadraticChar_ringHomComp_ne_one (R := ℂ) (p := 5) (by simp) (by decide)

/-- `chiModFiveQuad` is primitive (`chiModFiveQuad.conductor = 5`). -/
theorem chiModFiveQuad_isPrimitive : chiModFiveQuad.IsPrimitive := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [DirichletCharacter.isPrimitive_def]
  simpa [chiModFiveQuad] using DirichletCharacter.conductor_changeLevel_quadraticChar
    (R := ℂ) (p := 5) (by simp) (by decide) (dvd_refl 5)

/-- `chiModFiveQuad` is quadratic (`chiModFiveQuad ^ 2 = 1`). -/
theorem chiModFiveQuad_sq_eq_one : chiModFiveQuad ^ 2 = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ((quadraticChar_isQuadratic (ZMod 5)).comp (Int.castRingHom ℂ)).sq_eq_one

/-- `chiModFiveQuad` is even (`chiModFiveQuad (-1) = 1`). -/
theorem chiModFiveQuad_even : chiModFiveQuad.Even := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hquad : chiModFiveQuad.IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod 5)).comp (Int.castRingHom ℂ)
  rw [DirichletCharacter.Even, show (-1 : ZMod 5) = (2 : ZMod 5) ^ 2 from rfl, map_pow]
  rcases hquad 2 with h0 | h1 | hneg
  · have h2u : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, rfl, rfl⟩, rfl⟩
    exact absurd h0 (IsUnit.ne_zero (h2u.map chiModFiveQuad))
  · rw [h1, one_pow]
  · rw [hneg]
    norm_num

/-- Value `chiModFiveQuad (-1) = 1`. -/
@[simp] theorem chiModFiveQuad_apply_neg_one : chiModFiveQuad (-1) = 1 := chiModFiveQuad_even

private lemma I_pow_eq_of_mod_four {m n : ℕ} (h : m % 4 = n % 4) : (I : ℂ) ^ m = (I : ℂ) ^ n := by
  rw [← Nat.div_add_mod m 4, ← Nat.div_add_mod n 4]
  simp [h, pow_add, pow_mul, Complex.I_pow_four]

/-- The primitive odd quartic (order-`4`, non-quadratic) Dirichlet character
`ω₅ : DirichletCharacter ℂ 5` sending `2 mod 5` to `I`. -/
noncomputable def chiModFiveQuartic : DirichletCharacter ℂ 5 where
  toFun a :=
    if a = 0 then 0
    else I ^ (if a = 1 then 0 else if a = 2 then 1 else if a = 4 then 2 else 3)
  map_one' := by
    have h10 : (1 : ZMod 5) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, pow_zero]
  map_mul' a b := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hmod : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 →
        (if x * y = 1 then 0 else if x * y = 2 then 1 else if x * y = 4 then 2 else 3) % 4 =
          ((if x = 1 then 0 else if x = 2 then 1 else if x = 4 then 2 else 3) +
            (if y = 1 then 0 else if y = 2 then 1 else if y = 4 then 2 else 3)) % 4 := by
      decide +revert
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [zero_mul, ↓reduceIte]
    · rcases eq_or_ne b 0 with rfl | hb
      · simp only [mul_zero, ↓reduceIte]
      · simp only [ha, hb, mul_ne_zero ha hb, ↓reduceIte, ← pow_add]
        exact I_pow_eq_of_mod_four (hmod a b ha hb)
  map_nonunit' a ha := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have ha0 : a = 0 := by
      by_contra hne
      exact ha (IsUnit.mk0 a hne)
    simp only [ha0, ↓reduceIte]

/-- Value `chiModFiveQuartic 2 = I`. -/
@[simp] theorem chiModFiveQuartic_apply_two : chiModFiveQuartic 2 = I := by
  have h20 : (2 : ZMod 5) ≠ 0 := by decide
  have h21 : (2 : ZMod 5) ≠ 1 := by decide
  change (if (2 : ZMod 5) = 0 then (0 : ℂ) else I ^ _) = I
  simp only [h20, h21, ↓reduceIte, pow_one]

/-- Value `chiModFiveQuartic (-1) = -1`. -/
@[simp] theorem chiModFiveQuartic_apply_neg_one : chiModFiveQuartic (-1) = -1 := by
  have h40 : (4 : ZMod 5) ≠ 0 := by decide
  have h41 : (4 : ZMod 5) ≠ 1 := by decide
  have h42 : (4 : ZMod 5) ≠ 2 := by decide
  rw [show (-1 : ZMod 5) = 4 from rfl]
  change (if (4 : ZMod 5) = 0 then (0 : ℂ) else I ^ _) = -1
  simp only [h40, h41, h42, ↓reduceIte, Complex.I_sq]

/-- `chiModFiveQuartic` is odd (`chiModFiveQuartic (-1) = -1`). -/
theorem chiModFiveQuartic_odd : chiModFiveQuartic.Odd := chiModFiveQuartic_apply_neg_one

/-- `chiModFiveQuartic` is non-principal (`chiModFiveQuartic ≠ 1`). -/
theorem chiModFiveQuartic_ne_one : chiModFiveQuartic ≠ 1 := by
  intro h
  have h2 : chiModFiveQuartic 2 = (1 : DirichletCharacter ℂ 5) 2 := by rw [h]
  have h2u : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, rfl, rfl⟩, rfl⟩
  rw [chiModFiveQuartic_apply_two, MulChar.one_apply h2u] at h2
  have him := congrArg Complex.im h2
  simp at him

/-- `chiModFiveQuartic` is non-quadratic (`chiModFiveQuartic ^ 2 ≠ 1`). -/
theorem chiModFiveQuartic_sq_ne_one : chiModFiveQuartic ^ 2 ≠ 1 := by
  intro hsq
  have h2 : (chiModFiveQuartic ^ 2) 2 = (1 : DirichletCharacter ℂ 5) 2 := by rw [hsq]
  have h2u : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, rfl, rfl⟩, rfl⟩
  rw [MulChar.pow_apply' _ two_ne_zero, chiModFiveQuartic_apply_two, Complex.I_sq,
    MulChar.one_apply h2u] at h2
  norm_num at h2

/-- `chiModFiveQuad` and `chiModFiveQuartic` are distinct characters modulo `5`. -/
theorem chiModFiveQuad_ne_quartic : chiModFiveQuad ≠ chiModFiveQuartic := by
  intro heq
  have hpar := congrArg (fun χ : DirichletCharacter ℂ 5 ↦ χ (-1)) heq
  rw [chiModFiveQuad_apply_neg_one, chiModFiveQuartic_apply_neg_one] at hpar
  norm_num at hpar

/-- `chiModFiveQuartic` is primitive (`chiModFiveQuartic.conductor = 5`). -/
theorem chiModFiveQuartic_isPrimitive : chiModFiveQuartic.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hp : Nat.Prime 5 := by decide
  refine (hp.eq_one_or_self_of_dvd _ chiModFiveQuartic.conductor_dvd_level).resolve_left fun hc1 ↦
    chiModFiveQuartic_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1)

/-- **Concrete mod-`4` witness for the isobaric `GL(2)` Rankin–Selberg convolution (`1 ⊞ χ₄`)**. -/
theorem modFour_isobaricRankin_witness :
    isobaricSatakeSum (1 : DirichletCharacter ℂ 4) chiModFour 3 1 = 0 ∧
      isobaricDirichletCoeff (1 : DirichletCharacter ℂ 4) chiModFour 3 = 0 ∧
      0 ≤ isobaricRankinCoeff (1 : DirichletCharacter ℂ 4) chiModFour ∧
      0 ≤ isobaricRankinLogCoeff (1 : DirichletCharacter ℂ 4) chiModFour ∧
      Differentiable ℂ (completedPoleTwoRankin (1 : DirichletCharacter ℂ 4) chiModFour) ∧
      completedPoleTwoRankin (1 : DirichletCharacter ℂ 4) chiModFour 1 ≠ 0 ∧
      ∀ t : ℝ, chiModFour.LFunction (1 + I * t) ≠ 0 := by
  have h3u : IsUnit (3 : ZMod 4) := by
    rw [show (3 : ZMod 4) = -1 from rfl]
    exact isUnit_one.neg
  have hsat : isobaricSatakeSum (1 : DirichletCharacter ℂ 4) chiModFour 3 1 = 0 := by
    rw [isobaricSatakeSum_one]
    change (1 : DirichletCharacter ℂ 4) 3 + chiModFour 3 = 0
    rw [MulChar.one_apply h3u, chiModFour_apply_three, add_neg_cancel]
  exact ⟨hsat, (isobaricDirichletCoeff_prime 1 chiModFour Nat.prime_three).trans hsat,
    isobaricRankinCoeff_nonneg 1 chiModFour, isobaricRankinLogCoeff_nonneg 1 chiModFour,
    differentiable_completedPoleTwoRankin chiModFour_ne_one.symm,
    completedPoleTwoRankin_apply_one_ne_zero chiModFour_ne_one.symm,
    LFunction_one_add_I_mul_ne_zero_via_rankin chiModFour_ne_one⟩

/-- **Concrete mod-`5` witness for distinct nontrivial characters (`χ₅ ⊞ ω₅`)**. -/
theorem modFive_distinct_isobaricRankin_witness :
    isobaricSatakeSum chiModFiveQuad chiModFiveQuartic 2 1 = chiModFiveQuad 2 + I ∧
      isobaricDirichletCoeff chiModFiveQuad chiModFiveQuartic 2 = chiModFiveQuad 2 + I ∧
      0 ≤ isobaricRankinCoeff chiModFiveQuad chiModFiveQuartic ∧
      0 ≤ isobaricRankinLogCoeff chiModFiveQuad chiModFiveQuartic ∧
      Differentiable ℂ (completedPoleTwoRankin chiModFiveQuad chiModFiveQuartic) ∧
      completedPoleTwoRankin chiModFiveQuad chiModFiveQuartic 1 ≠ 0 ∧
      completedPoleFourRankin 5 1 ≠ 0 := by
  have hsat : isobaricSatakeSum chiModFiveQuad chiModFiveQuartic 2 1 = chiModFiveQuad 2 + I := by
    rw [isobaricSatakeSum_one]
    change chiModFiveQuad 2 + chiModFiveQuartic 2 = chiModFiveQuad 2 + I
    rw [chiModFiveQuartic_apply_two]
  exact ⟨hsat, (isobaricDirichletCoeff_prime chiModFiveQuad chiModFiveQuartic Nat.prime_two).trans
      hsat,
    isobaricRankinCoeff_nonneg chiModFiveQuad chiModFiveQuartic,
    isobaricRankinLogCoeff_nonneg chiModFiveQuad chiModFiveQuartic,
    differentiable_completedPoleTwoRankin chiModFiveQuad_ne_quartic,
    completedPoleTwoRankin_apply_one_ne_zero chiModFiveQuad_ne_quartic,
    completedPoleFourRankin_apply_one_ne_zero 5⟩

/-- **Concrete weight-`4`, level-`16` mod-`4` Eisenstein edge witness (`E_4^{χ₄, χ₄}`)**. -/
theorem modFour_weightFour_eisenstein_edge_witness :
    let E := normalizedCharEisensteinSeriesMF chiModFour chiModFour
      (by omega : 3 ≤ ((4 : ℕ) : ℤ)) (dvd_refl (4 * 4))
    E ≠ 0 ∧ Differentiable ℂ (ModularForm.L (by omega : 0 < ((4 : ℕ) : ℤ)) E) ∧
      (∀ s : ℂ, (4 : ℝ) ≤ s.re → ModularForm.L (by omega : 0 < ((4 : ℕ) : ℤ)) E s ≠ 0) ∧
      ModularForm.L (by omega : 0 < ((4 : ℕ) : ℤ)) E 2 = 0 := by
  have hpar : chiModFour (-1) * chiModFour (-1) = (-1 : ℂ) ^ ((4 : ℕ) : ℤ) := by
    rw [chiModFour_apply_neg_one]
    norm_num
  refine ⟨normalizedCharEisensteinSeriesMF_ne_zero chiModFour chiModFour (by omega)
      (dvd_refl (4 * 4)) hpar chiModFour_isPrimitive,
    differentiable_L_normalizedCharEisenstein chiModFour chiModFour (by omega)
      (dvd_refl (4 * 4)) chiModFour_ne_one chiModFour_ne_one,
    fun s hs ↦ L_normalizedCharEisenstein_ne_zero_of_le_re chiModFour chiModFour (by omega)
      (dvd_refl (4 * 4)) hpar chiModFour_isPrimitive chiModFour_ne_one chiModFour_ne_one
      (by simpa using hs), ?_⟩
  simpa only [Nat.cast_ofNat, show (4 : ℂ) - 2 = 2 by norm_num] using
    L_normalizedCharEisenstein_sub_two_eq_zero_of_odd chiModFour chiModFour (by omega)
      (dvd_refl (4 * 4)) hpar chiModFour_isPrimitive chiModFour_ne_one chiModFour_ne_one
      chiModFour_odd

/-- **Concrete weight-`4`, level-`25` mod-`5` Eisenstein edge witness (`E_4^{χ₅, χ₅}`)**. -/
theorem modFive_weightFour_eisenstein_edge_witness :
    let E := normalizedCharEisensteinSeriesMF chiModFiveQuad chiModFiveQuad
      (by omega : 3 ≤ ((4 : ℕ) : ℤ)) (dvd_refl (5 * 5))
    E ≠ 0 ∧ Differentiable ℂ (ModularForm.L (by omega : 0 < ((4 : ℕ) : ℤ)) E) ∧
      (∀ s : ℂ, (4 : ℝ) ≤ s.re → ModularForm.L (by omega : 0 < ((4 : ℕ) : ℤ)) E s ≠ 0) ∧
      ModularForm.L (by omega : 0 < ((4 : ℕ) : ℤ)) E 3 = 0 := by
  have hpar : chiModFiveQuad (-1) * chiModFiveQuad (-1) = (-1 : ℂ) ^ ((4 : ℕ) : ℤ) := by
    rw [chiModFiveQuad_apply_neg_one]
    norm_num
  refine ⟨normalizedCharEisensteinSeriesMF_ne_zero chiModFiveQuad chiModFiveQuad (by omega)
      (dvd_refl (5 * 5)) hpar chiModFiveQuad_isPrimitive,
    differentiable_L_normalizedCharEisenstein chiModFiveQuad chiModFiveQuad (by omega)
      (dvd_refl (5 * 5)) chiModFiveQuad_ne_one chiModFiveQuad_ne_one,
    fun s hs ↦ L_normalizedCharEisenstein_ne_zero_of_le_re chiModFiveQuad chiModFiveQuad (by omega)
      (dvd_refl (5 * 5)) hpar chiModFiveQuad_isPrimitive chiModFiveQuad_ne_one
      chiModFiveQuad_ne_one (by simpa using hs), ?_⟩
  simpa only [Nat.cast_ofNat, show (4 : ℂ) - 1 = 3 by norm_num] using
    L_normalizedCharEisenstein_sub_one_eq_zero_of_even chiModFiveQuad chiModFiveQuad (by omega)
      (dvd_refl (5 * 5)) hpar chiModFiveQuad_isPrimitive chiModFiveQuad_ne_one
      chiModFiveQuad_ne_one chiModFiveQuad_even

/-- **Concrete odd-weight (`k = 3`), mixed level-`20` (`4 × 5`) Eisenstein witness
(`E_3^{χ₄, χ₅}`)**. -/
theorem modFourModFive_weightThree_eisenstein_edge_witness :
    let E := normalizedCharEisensteinSeriesMF chiModFour chiModFiveQuad
      (by omega : 3 ≤ ((3 : ℕ) : ℤ)) (dvd_refl (4 * 5))
    E ≠ 0 ∧ Differentiable ℂ (ModularForm.L (by omega : 0 < ((3 : ℕ) : ℤ)) E) ∧
      (∀ s : ℂ, (3 : ℝ) ≤ s.re → ModularForm.L (by omega : 0 < ((3 : ℕ) : ℤ)) E s ≠ 0) ∧
      ModularForm.L (by omega : 0 < ((3 : ℕ) : ℤ)) E 2 = 0 := by
  have hpar : chiModFour (-1) * chiModFiveQuad (-1) = (-1 : ℂ) ^ ((3 : ℕ) : ℤ) := by
    rw [chiModFour_apply_neg_one, chiModFiveQuad_apply_neg_one]
    norm_num
  refine ⟨normalizedCharEisensteinSeriesMF_ne_zero chiModFour chiModFiveQuad (by omega)
      (dvd_refl (4 * 5)) hpar chiModFiveQuad_isPrimitive,
    differentiable_L_normalizedCharEisenstein chiModFour chiModFiveQuad (by omega)
      (dvd_refl (4 * 5)) chiModFour_ne_one chiModFiveQuad_ne_one,
    fun s hs ↦ L_normalizedCharEisenstein_ne_zero_of_le_re chiModFour chiModFiveQuad (by omega)
      (dvd_refl (4 * 5)) hpar chiModFiveQuad_isPrimitive chiModFour_ne_one
      chiModFiveQuad_ne_one (by simpa using hs), ?_⟩
  simpa only [Nat.cast_ofNat, show (3 : ℂ) - 1 = 2 by norm_num] using
    L_normalizedCharEisenstein_sub_one_eq_zero_of_even chiModFour chiModFiveQuad (by omega)
      (dvd_refl (4 * 5)) hpar chiModFiveQuad_isPrimitive chiModFour_ne_one
      chiModFiveQuad_ne_one chiModFiveQuad_even

/-- **Concrete odd-weight (`k = 3`), non-self-dual level-`25` (`ω₅ × χ₅`) Eisenstein witness
(`E_3^{ω₅, χ₅}`)**. -/
theorem modFiveQuartic_weightThree_eisenstein_edge_witness :
    let E := normalizedCharEisensteinSeriesMF chiModFiveQuartic chiModFiveQuad
      (by omega : 3 ≤ ((3 : ℕ) : ℤ)) (dvd_refl (5 * 5))
    E ≠ 0 ∧ Differentiable ℂ (ModularForm.L (by omega : 0 < ((3 : ℕ) : ℤ)) E) ∧
      (∀ s : ℂ, (3 : ℝ) ≤ s.re → ModularForm.L (by omega : 0 < ((3 : ℕ) : ℤ)) E s ≠ 0) ∧
      ModularForm.L (by omega : 0 < ((3 : ℕ) : ℤ)) E 2 = 0 := by
  have hpar : chiModFiveQuartic (-1) * chiModFiveQuad (-1) = (-1 : ℂ) ^ ((3 : ℕ) : ℤ) := by
    rw [chiModFiveQuartic_apply_neg_one, chiModFiveQuad_apply_neg_one]
    norm_num
  refine ⟨normalizedCharEisensteinSeriesMF_ne_zero chiModFiveQuartic chiModFiveQuad (by omega)
      (dvd_refl (5 * 5)) hpar chiModFiveQuad_isPrimitive,
    differentiable_L_normalizedCharEisenstein chiModFiveQuartic chiModFiveQuad (by omega)
      (dvd_refl (5 * 5)) chiModFiveQuartic_ne_one chiModFiveQuad_ne_one,
    fun s hs ↦ L_normalizedCharEisenstein_ne_zero_of_le_re chiModFiveQuartic chiModFiveQuad
      (by omega) (dvd_refl (5 * 5)) hpar chiModFiveQuad_isPrimitive chiModFiveQuartic_ne_one
      chiModFiveQuad_ne_one (by simpa using hs), ?_⟩
  simpa only [Nat.cast_ofNat, show (3 : ℂ) - 1 = 2 by norm_num] using
    L_normalizedCharEisenstein_sub_one_eq_zero_of_even chiModFiveQuartic chiModFiveQuad (by omega)
      (dvd_refl (5 * 5)) hpar chiModFiveQuad_isPrimitive chiModFiveQuartic_ne_one
      chiModFiveQuad_ne_one chiModFiveQuad_even

end ModularSymbols.RankinEdge.EisensteinWitness

end
