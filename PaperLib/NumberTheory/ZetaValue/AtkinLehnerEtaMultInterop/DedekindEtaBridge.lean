module

public import PaperLib.NumberTheory.ModularForms.DedekindEtaMultiplier.Basic
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalized
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation

import PaperLib.NumberTheory.LegendreSymbol.JacobiSymbol
import PaperLib.NumberTheory.ModularForms.DedekindEtaMultiplier.Cocycle
import PaperLib.NumberTheory.ModularForms.DedekindEtaMultiplier.Transform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.Fricke.Operator

/-!
# Atkin–Lehner Involutions and the Dedekind Eta Multiplier Bridge

This module bridges Knopp's signed Dedekind eta multiplier system
(`PaperLib.NumberTheory.ModularForms.DedekindEtaMultiplier.Basic`), Dedekind eta quotients
$\eta_{r, N}(\tau) = \prod_{d \mid N} \eta(d\tau)^{r(d)}$, and exact-divisor Atkin–Lehner and
Fricke operators (`TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalized`,
`TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation`).

## Main definitions

* `etaQuotient`: Dedekind eta quotient $\eta_{r, N}(\tau) = \prod_{d \mid N} \eta(d\tau)^{r(d)}$.
* `etaQuotientDisc` and `IsNewmanEtaQuotient`: Newman's discriminant and arithmetic conditions.
* `atkinLehnerDivisor` and `atkinLehnerDivisorSL`: exact-divisor involution
  $d \mapsto Q d / \gcd(Q, d)^2$ and the associated $\mathrm{SL}_2(\mathbb{Z})$ divisor-factor
  matrix.
* `atkinLehnerEtaEigenvalue`: explicit eta-multiplier product eigenvalue $\lambda_{Q, M, r}$.

## Main results

1. **Knopp sign and signed Jacobi reciprocity**: API for `ModularForm.knoppSign`,
   `ModularForm.jacobiStar`, and `ModularForm.jacobiSub`, sign symmetries `jacobiSub_neg_left` and
   `jacobiSub_neg_right`, and `knoppSign_jacobiReciprocity` for all odd integers `c, d : ℤ`.
2. **Multiplier bridges, divisor-factor matrices, and Fricke phase**:
   `etaMultiplier_eq_tauCeti_etaMultiplier`, `etaMultiplier_S_conj_of_pos`, `atkinLehnerDivisor`,
   `atkinLehnerDivisorSL` (reducing to `ModularGroup.S` for the Fricke matrix, with no sign
   restriction on `M 1 0`), and `etaMultiplier_frickeInvolution_phase`.
3. **Atkin–Lehner eigenvalues of eta quotients**: `etaQuotient_slash_atkinLehnerGL_etaMultiplier`,
   `etaQuotient_atkinLehner_eigenvalue` (complete cancellation of `Real.sqrt (Nat.gcd Q d)` factors
   under `TauCeti.atkinLehnerNormalizer Q k`), and `±1` bundled `ModularForm`/`CuspForm` eigenvalue
   theorems `normalizedAtkinLehnerOperator_etaQuotient_eigenvalue` and
   `normalizedAtkinLehnerOperatorCusp_etaQuotient_eigenvalue`.
4. **Level-one discriminant specialization**: `etaQuotient_levelOne_twentyFour_eq_discriminant`
   (`Δ = η^{24}`) and `levelOne_weightTwelve_cuspForm_slash_fricke`.

## References

* T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, GTM 41, Springer,
  1990 (DOI: `10.1007/978-1-4612-0999-7`).
* A. O. L. Atkin and J. Lehner, *Hecke operators on $\Gamma_0(m)$*, Math. Ann. 185 (1970),
  134–160 (DOI: `10.1007/bf01359701`).
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, Springer, 2005
  (DOI: `10.1007/b138781`).
* G. Köhler, *Eta Products and Theta Series Identities*, Springer Monographs in Mathematics,
  Springer, 2011 (DOI: `10.1007/978-3-642-16152-0`).
* M. Newman, *Construction and Application of a Class of Modular Functions*, Proc. London Math.
  Soc. (3) 7 (1957), 334–350 (DOI: `10.1112/plms/s3-7.1.334`).
* M. Newman, *Construction and Application of a Class of Modular Functions (II)*, Proc. London
  Math. Soc. (3) 9 (1959), 373–387 (DOI: `10.1112/plms/s3-9.3.373`).
-/

public section

open Complex Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups ModularForm Real TauCeti.ExactDivisor

namespace PaperLib.NumberTheory.AtkinLehnerEtaInterop

/-! ### 1. Knopp Sign and Signed Jacobi Reciprocity -/

/-- For nonnegative integers, `ModularForm.knoppSign x = 1`. -/
theorem knoppSign_of_nonneg {x : ℤ} (hx : 0 ≤ x) : ModularForm.knoppSign x = 1 := by
  rw [ModularForm.knoppSign_def]; simp [not_lt.mpr hx]

/-- For negative integers, `ModularForm.knoppSign x = -1`. -/
theorem knoppSign_of_neg {x : ℤ} (hx : x < 0) : ModularForm.knoppSign x = -1 := by
  rw [ModularForm.knoppSign_def]; simp [hx]

/-- `ModularForm.knoppSign x = 1` if and only if `0 ≤ x`. -/
@[simp, grind =]
theorem knoppSign_eq_one_iff (x : ℤ) : ModularForm.knoppSign x = 1 ↔ 0 ≤ x := by
  rw [ModularForm.knoppSign_def]
  split_ifs with h
  · exact ⟨fun h1 ↦ by norm_num at h1, fun h1 ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩

/-- `ModularForm.knoppSign x = -1` if and only if `x < 0`. -/
@[simp, grind =]
theorem knoppSign_eq_neg_one_iff (x : ℤ) : ModularForm.knoppSign x = -1 ↔ x < 0 := by
  rw [ModularForm.knoppSign_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ by norm_num at h1, fun h1 ↦ absurd h1 h⟩

/-- Every value of `ModularForm.knoppSign` is `1` or `-1`. -/
theorem knoppSign_eq_one_or_neg_one (x : ℤ) :
    ModularForm.knoppSign x = 1 ∨ ModularForm.knoppSign x = -1 := by
  rw [ModularForm.knoppSign_def]; split_ifs <;> simp

/-- `ModularForm.knoppSign x` is never zero. -/
@[simp]
theorem knoppSign_ne_zero (x : ℤ) : ModularForm.knoppSign x ≠ 0 := by
  rcases knoppSign_eq_one_or_neg_one x with h | h <;> simp [h]

/-- Multiplicativity of `ModularForm.knoppSign` on nonzero integers. -/
theorem knoppSign_mul {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ModularForm.knoppSign (x * y) = ModularForm.knoppSign x * ModularForm.knoppSign y := by
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · rw [knoppSign_of_nonneg (mul_pos_of_neg_of_neg hx' hy').le, knoppSign_of_neg hx',
      knoppSign_of_neg hy']; norm_num
  · rw [knoppSign_of_neg (mul_neg_of_neg_of_pos hx' hy'), knoppSign_of_neg hx',
      knoppSign_of_nonneg hy'.le]; norm_num
  · rw [knoppSign_of_neg (mul_neg_of_pos_of_neg hx' hy'), knoppSign_of_nonneg hx'.le,
      knoppSign_of_neg hy']; norm_num
  · rw [knoppSign_of_nonneg (mul_pos hx' hy').le, knoppSign_of_nonneg hx'.le,
      knoppSign_of_nonneg hy'.le]; norm_num

/-- Multiplicativity of `ModularForm.jacobiStar` in the numerator. -/
theorem jacobiStar_mul_left (a b c : ℤ) :
    ModularForm.jacobiStar (a * b) c =
      ModularForm.jacobiStar a c * ModularForm.jacobiStar b c := by
  simp only [ModularForm.jacobiStar_def, jacobiSym.mul_left]

private lemma odd_natAbs_of_odd {x : ℤ} (hx : Odd x) : Odd x.natAbs :=
  Nat.odd_iff.mpr (by have := Int.odd_iff.mp hx; omega)

private lemma chi4_nat_eq {n : ℕ} (hn : Odd n) :
    ZMod.χ₄ n = if n % 4 = 1 then 1 else -1 := by
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by have := Nat.odd_iff.mp hn; omega
  rcases hmod with h1 | h3
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ZMod.χ₄_nat_one_mod_four h1]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ZMod.χ₄_nat_three_mod_four h3]

/-- Negation in the numerator of `ModularForm.jacobiStar` for odd denominator `c`. -/
theorem jacobiStar_neg_left (d : ℤ) {c : ℤ} (hc : Odd c) :
    ModularForm.jacobiStar (-d) c = ZMod.χ₄ c.natAbs * ModularForm.jacobiStar d c := by
  rw [ModularForm.jacobiStar_def, ModularForm.jacobiStar_def,
    show -d = (-1) * d by ring, jacobiSym.mul_left, jacobiSym.at_neg_one (odd_natAbs_of_odd hc)]

/-- `ModularForm.jacobiSub` expressed via `ModularForm.jacobiStar` and `ModularForm.knoppSign`. -/
theorem jacobiSub_eq_knoppSign_mul_jacobiStar (c d : ℤ) :
    ModularForm.jacobiSub c d =
      ModularForm.jacobiStar c d *
        (-1 : ℤ) ^
          (((ModularForm.knoppSign c - 1) / 2 * ((ModularForm.knoppSign d - 1) / 2)).natAbs) := by
  rw [ModularForm.jacobiSub_eq_knopp_pow, ModularForm.jacobiStar_def]

/-- For nonnegative `c`, `ModularForm.jacobiSub c d = ModularForm.jacobiStar c d`. -/
theorem jacobiSub_of_nonneg_left {c : ℤ} (hc : 0 ≤ c) (d : ℤ) :
    ModularForm.jacobiSub c d = ModularForm.jacobiStar c d := by
  rw [ModularForm.jacobiSub_def, ModularForm.jacobiStar_def]; simp [not_lt.mpr hc]

/-- For nonnegative `d`, `ModularForm.jacobiSub c d = ModularForm.jacobiStar c d`. -/
theorem jacobiSub_of_nonneg_right (c : ℤ) {d : ℤ} (hd : 0 ≤ d) :
    ModularForm.jacobiSub c d = ModularForm.jacobiStar c d := by
  rw [ModularForm.jacobiSub_def, ModularForm.jacobiStar_def]; simp [not_lt.mpr hd]

private lemma neg_one_pow_half_sub_one_eq {d : ℤ} (hd : Odd d) :
    (-1 : ℤ) ^ ((d - 1) / 2).natAbs = ModularForm.knoppSign d * ZMod.χ₄ d.natAbs := by
  rw [chi4_nat_eq (odd_natAbs_of_odd hd), ModularForm.knoppSign_def]
  have hd_mod : d % 4 = 1 ∨ d % 4 = 3 := by have := Int.odd_iff.mp hd; omega
  rcases hd_mod with h1 | h3
  · rw [(Nat.even_iff.mpr (by omega) : Even ((d - 1) / 2).natAbs).neg_one_pow]; split_ifs <;> omega
  · rw [(Nat.odd_iff.mpr (by omega) : Odd ((d - 1) / 2).natAbs).neg_one_pow]; split_ifs <;> omega

/-- Sign symmetry of `ModularForm.jacobiSub` in the first argument for nonzero `c` and odd `d`. -/
theorem jacobiSub_neg_left {c d : ℤ} (hc : c ≠ 0) (hd : Odd d) :
    ModularForm.jacobiSub (-c) d =
      (-1 : ℤ) ^ ((d - 1) / 2).natAbs * ModularForm.jacobiSub c d := by
  rw [ModularForm.jacobiSub_def, ModularForm.jacobiSub_def, show -c = (-1) * c by ring,
    jacobiSym.mul_left, jacobiSym.at_neg_one (odd_natAbs_of_odd hd),
    neg_one_pow_half_sub_one_eq hd, ModularForm.knoppSign_def]
  by_cases hc0 : c < 0 <;> by_cases hd0 : d < 0
  · have h1 : ¬(0 < c) := by omega
    simp [hc0, hd0, h1]
  · simp [hd0]
  · have h1 : ¬(c ≤ 0) := by omega
    simp [hc0, hd0, h1]
  · simp [hd0]

/-- Sign symmetry of `ModularForm.jacobiSub` in the second argument for nonzero `d`. -/
theorem jacobiSub_neg_right (c : ℤ) {d : ℤ} (hd : d ≠ 0) :
    ModularForm.jacobiSub c (-d) = ModularForm.knoppSign c * ModularForm.jacobiSub c d := by
  rw [ModularForm.jacobiSub_def, ModularForm.jacobiSub_def, ModularForm.knoppSign_def,
    Int.natAbs_neg]
  by_cases hc0 : c < 0 <;> by_cases hd0 : d < 0
  · have h1 : ¬(0 < d) := by omega
    simp [hc0, hd0, h1]
  · have h1 : ¬(d ≤ 0) := by omega
    simp [hc0, hd0, h1]
  · simp [hc0]
  · simp [hc0]

private lemma neg_one_pow_reciprocity_sign {c d : ℤ} (hc : Odd c) (hd : Odd d) :
    (-1 : ℤ) ^ (((c - 1) / 2 * ((d - 1) / 2)).natAbs) =
      if c % 4 = 3 ∧ d % 4 = 3 then -1 else 1 := by
  have hc4 : c % 4 = 1 ∨ c % 4 = 3 := by have := Int.odd_iff.mp hc; omega
  have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by have := Int.odd_iff.mp hd; omega
  rw [Int.natAbs_mul]
  rcases hc4 with h1 | h3 <;> rcases hd4 with k1 | k3
  · rw [(Even.mul_right (Nat.even_iff.mpr (by omega)) _).neg_one_pow]; simp [h1]
  · rw [(Even.mul_right (Nat.even_iff.mpr (by omega)) _).neg_one_pow]; simp [h1]
  · rw [(Even.mul_left (Nat.even_iff.mpr (by omega)) _).neg_one_pow]; simp [k1]
  · rw [((Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega))).neg_one_pow]; simp [h3, k3]

private lemma jacobiSym_eq_sign_mul_natAbs (a : ℤ) {b : ℕ} (hb : Odd b) :
    jacobiSym a b = (if a < 0 then ZMod.χ₄ b else 1) * jacobiSym (a.natAbs : ℤ) b := by
  split_ifs with h
  · have ha : a = (-1) * (a.natAbs : ℤ) := by omega
    conv_lhs => rw [ha]
    rw [jacobiSym.mul_left, jacobiSym.at_neg_one hb]
  · have ha : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (not_lt.mp h)
    rw [ha, one_mul]

/-- **Knopp's signed Jacobi reciprocity law**: for all odd integers `c, d : ℤ` (of arbitrary sign),
`jacobiStar d c = (-1) ^ |((c - 1) / 2) * ((d - 1) / 2)| * jacobiSub c d`. -/
theorem knoppSign_jacobiReciprocity {c d : ℤ} (hc : Odd c) (hd : Odd d) :
    ModularForm.jacobiStar d c =
      (-1 : ℤ) ^ (((c - 1) / 2 * ((d - 1) / 2)).natAbs) * ModularForm.jacobiSub c d := by
  have hc_odd : Odd c.natAbs := odd_natAbs_of_odd hc
  have hd_odd : Odd d.natAbs := odd_natAbs_of_odd hd
  have hpow_nat : (-1 : ℤ) ^ (d.natAbs / 2 * (c.natAbs / 2)) =
      if c.natAbs % 4 = 3 ∧ d.natAbs % 4 = 3 then -1 else 1 := by
    have h1 : c.natAbs % 4 = 1 ∨ c.natAbs % 4 = 3 := by have := Nat.odd_iff.mp hc_odd; omega
    have h2 : d.natAbs % 4 = 1 ∨ d.natAbs % 4 = 3 := by have := Nat.odd_iff.mp hd_odd; omega
    rcases h1 with hc1 | hc3 <;> rcases h2 with hd1 | hd3
    · rw [(Even.mul_right (Nat.even_iff.mpr (by omega)) _).neg_one_pow]; simp [hc1]
    · rw [(Even.mul_left (Nat.even_iff.mpr (by omega)) _).neg_one_pow]; simp [hc1]
    · rw [(Even.mul_right (Nat.even_iff.mpr (by omega)) _).neg_one_pow]; simp [hd1]
    · rw [((Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega))).neg_one_pow]
      simp [hc3, hd3]
  rw [ModularForm.jacobiStar_def, ModularForm.jacobiSub_def,
    neg_one_pow_reciprocity_sign hc hd, jacobiSym_eq_sign_mul_natAbs d hc_odd,
    jacobiSym_eq_sign_mul_natAbs c hd_odd, jacobiSym.quadratic_reciprocity hd_odd hc_odd,
    hpow_nat, chi4_nat_eq hc_odd, chi4_nat_eq hd_odd]
  have hsign :
      (if d < 0 then if c.natAbs % 4 = 1 then (1 : ℤ) else -1 else 1) *
          (if c.natAbs % 4 = 3 ∧ d.natAbs % 4 = 3 then -1 else 1) =
        (if c % 4 = 3 ∧ d % 4 = 3 then -1 else 1) *
          ((if c < 0 then if d.natAbs % 4 = 1 then 1 else -1 else 1) *
            if c < 0 ∧ d < 0 then -1 else 1) := by
    have hc4 : c % 4 = 1 ∨ c % 4 = 3 := by have := Int.odd_iff.mp hc; omega
    have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by have := Int.odd_iff.mp hd; omega
    split_ifs <;> omega
  calc _ = ((if d < 0 then if c.natAbs % 4 = 1 then 1 else -1 else 1) *
            (if c.natAbs % 4 = 3 ∧ d.natAbs % 4 = 3 then -1 else 1)) *
          jacobiSym (c.natAbs : ℤ) d.natAbs := by ring
    _ = _ := by rw [hsign]; ring

/-- Compatibility alias for `knoppSign_jacobiReciprocity`. -/
theorem knoppSign_jacobiReciprocity_simp {c d : ℤ} (hc : Odd c) (hd : Odd d) :
    ModularForm.jacobiStar d c =
      (-1 : ℤ) ^ (((c - 1) / 2 * ((d - 1) / 2)).natAbs) * ModularForm.jacobiSub c d :=
  knoppSign_jacobiReciprocity hc hd

/-- Knopp's `knoppSign`-coupled reciprocity identity relating `jacobiStar d c` and
`jacobiStar c d` for all odd integers `c, d : ℤ`. -/
theorem knoppSign_jacobiStar_reciprocity {c d : ℤ} (hc : Odd c) (hd : Odd d) :
    ModularForm.jacobiStar d c =
      (-1 : ℤ) ^ (((c - 1) / 2 * ((d - 1) / 2)).natAbs) *
        (-1 : ℤ) ^
          (((ModularForm.knoppSign c - 1) / 2 * ((ModularForm.knoppSign d - 1) / 2)).natAbs) *
        ModularForm.jacobiStar c d := by
  rw [knoppSign_jacobiReciprocity hc hd, jacobiSub_eq_knoppSign_mul_jacobiStar]; ring

/-- Symmetric form of Knopp's signed Jacobi reciprocity law. -/
theorem jacobiSub_reciprocity {c d : ℤ} (hc : Odd c) (hd : Odd d) :
    ModularForm.jacobiSub c d =
      (-1 : ℤ) ^ (((c - 1) / 2 * ((d - 1) / 2)).natAbs) * ModularForm.jacobiStar d c := by
  rw [knoppSign_jacobiReciprocity hc hd, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- Consistency check connecting Knopp's reciprocity with `jacobiSym` mod-4 reciprocity. -/
theorem jacobiStar_eq_chi4_mul_jacobiSub_of_pos {c d : ℤ} (hc_pos : 0 < c) (hc : Odd c)
    (hd : d % 4 = 3) :
    ModularForm.jacobiStar d c = ZMod.χ₄ c.natAbs * ModularForm.jacobiSub c d := by
  rw [ModularForm.jacobiStar_def, jacobiSub_of_nonneg_left hc_pos.le, ModularForm.jacobiStar_def,
    jacobiSym.eq_mul_natAbs_of_emod_four_eq_three hd (odd_natAbs_of_odd hc),
    Int.natAbs_of_nonneg hc_pos.le]

/-! ### 2. Eta Multiplier Bridges, Eta Quotients, and Divisor-Factor Matrices -/

/-- Global identification of `ModularForm.etaMultiplier` with `TauCeti.ModularForm.etaMultiplier`.
-/
theorem etaMultiplier_eq_tauCeti_etaMultiplier (M : SL(2, ℤ)) :
    ModularForm.etaMultiplier M = TauCeti.ModularForm.etaMultiplier M := by
  let τ : ℍ := ⟨Complex.I, by simp⟩
  have h := ModularForm.eta_smul_eq_etaMultiplier M τ
  rw [show UpperHalfPlane.denom M τ = (M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ) by
    simp [UpperHalfPlane.denom]] at h
  exact (TauCeti.ModularForm.etaMultiplier_eq_of_eta_smul_eq h).symm

/-- Even integer powers of `ModularForm.etaMultiplier ModularGroup.S`. -/
theorem etaMultiplier_S_zpow_two_mul (k : ℤ) :
    ModularForm.etaMultiplier ModularGroup.S ^ (2 * k) = (-I) ^ k := by
  rw [ModularForm.etaMultiplier_S, zpow_mul, zpow_two, ← Complex.exp_add,
    show -π * I / 4 + -π * I / 4 = -(π / 2 * I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

/-- Left `S`-cocycle identity expressed directly in terms of `ModularForm.etaMultiplier S`. -/
theorem etaMultiplier_S_mul_eq (M : SL(2, ℤ)) :
    ModularForm.etaMultiplier (ModularGroup.S * M) =
      (if (M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0) then -1 else 1) *
        ModularForm.etaMultiplier ModularGroup.S * ModularForm.etaMultiplier M := by
  rw [ModularForm.etaMultiplier_S_mul, ModularForm.etaMultiplier_S]

/-- Right `S`-cocycle identity for `M : SL(2, ℤ)` with `0 < M 1 1`. -/
theorem etaMultiplier_mul_S_of_pos {M : SL(2, ℤ)} (hd : 0 < M 1 1) :
    ModularForm.etaMultiplier (M * ModularGroup.S) =
      ModularForm.etaMultiplier ModularGroup.S * ModularForm.etaMultiplier M := by
  rw [etaMultiplier_eq_tauCeti_etaMultiplier, etaMultiplier_eq_tauCeti_etaMultiplier,
    etaMultiplier_eq_tauCeti_etaMultiplier, TauCeti.ModularForm.etaMultiplier_mul_S M hd,
    TauCeti.ModularForm.etaMultiplier_S]

/-- `S`-conjugation invariance of `ModularForm.etaMultiplier` for positive diagonal entries. -/
theorem etaMultiplier_S_conj_of_pos {M : SL(2, ℤ)} (ha : 0 < M 0 0) (hd : 0 < M 1 1) :
    ModularForm.etaMultiplier (ModularGroup.S * M * ModularGroup.S⁻¹) =
      ModularForm.etaMultiplier M := by
  have hSinv : ModularGroup.S⁻¹ = -ModularGroup.S := inv_eq_of_mul_eq_one_right (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.S])
  have hS2 : ModularForm.etaMultiplier ModularGroup.S *
      ModularForm.etaMultiplier ModularGroup.S = -I := by
    rw [← zpow_two]; simpa using etaMultiplier_S_zpow_two_mul 1
  rw [show ModularGroup.S * M * ModularGroup.S⁻¹ = -(ModularGroup.S * (M * ModularGroup.S)) by
      rw [hSinv, mul_neg, mul_assoc],
    ModularForm.etaMultiplier_neg, etaMultiplier_S_mul_eq, etaMultiplier_mul_S_of_pos hd,
    show (ModularGroup.S * (M * ModularGroup.S)) 1 0 =
      M 0 1 by simp [ModularGroup.S, Matrix.mul_apply],
    show (ModularGroup.S * (M * ModularGroup.S)) 1 1 =
      -M 0 0 by simp [ModularGroup.S, Matrix.mul_apply],
    show (M * ModularGroup.S) 0 0 = M 0 1 by simp [ModularGroup.S, Matrix.mul_apply],
    show (M * ModularGroup.S) 1 0 = M 1 1 by simp [ModularGroup.S, Matrix.mul_apply]]
  have hII : I * (-I) = (1 : ℂ) := by simp
  rcases lt_or_ge (M 0 1) 0 with hb | hb
  · rw [ite_eq_right_iff.mpr (fun _ ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr ⟨hd, hb⟩) h)]
    calc _ = I * (ModularForm.etaMultiplier ModularGroup.S *
              ModularForm.etaMultiplier ModularGroup.S) * ModularForm.etaMultiplier M := by ring
      _ = _ := by rw [hS2, hII, one_mul]
  · have hcond : 0 < M 0 1 ∨ (M 0 1 = 0 ∧ -M 0 0 < 0) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), ite_eq_right_iff.mpr (fun _ ↦ by omega)]
    calc _ = I * (ModularForm.etaMultiplier ModularGroup.S *
              ModularForm.etaMultiplier ModularGroup.S) * ModularForm.etaMultiplier M := by ring
      _ = _ := by rw [hS2, hII, one_mul]

/-- The Dedekind eta quotient of level `N` and exponent function `r : ℕ → ℤ`:
`η_{r, N}(τ) = ∏ d ∈ N.divisors, η(d * τ) ^ (r d)`. -/
noncomputable def etaQuotient (r : ℕ → ℤ) (N : ℕ) (τ : ℍ) : ℂ :=
  ∏ d ∈ N.divisors, (η ((d : ℂ) * (τ : ℂ))) ^ (r d)

/-- Defining formula for `etaQuotient`. -/
theorem etaQuotient_def (r : ℕ → ℤ) (N : ℕ) (τ : ℍ) :
    etaQuotient r N τ = ∏ d ∈ N.divisors, (η ((d : ℂ) * (τ : ℂ))) ^ (r d) := by
  rw [etaQuotient]

/-- Evaluating `etaQuotient` at the zero exponent function gives `1`. -/
@[simp, grind =]
theorem etaQuotient_zero_exp (N : ℕ) (τ : ℍ) : etaQuotient 0 N τ = 1 := by
  simp [etaQuotient_def]

/-- Evaluating `etaQuotient` at level `0` gives `1`. -/
@[simp, grind =]
theorem etaQuotient_zero_level (r : ℕ → ℤ) (τ : ℍ) : etaQuotient r 0 τ = 1 := by
  simp [etaQuotient_def]

private lemma im_nat_mul_pos {d : ℕ} (hd : 0 < d) (τ : ℍ) : 0 < ((d : ℂ) * (τ : ℂ)).im := by
  simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos

/-- Every eta quotient is nonvanishing on `ℍ`. -/
@[simp]
theorem etaQuotient_ne_zero (r : ℕ → ℤ) (N : ℕ) (τ : ℍ) : etaQuotient r N τ ≠ 0 := by
  rw [etaQuotient_def]
  exact Finset.prod_ne_zero_iff.mpr fun d hd ↦
    zpow_ne_zero _ (ModularForm.eta_ne_zero (im_nat_mul_pos (Nat.pos_of_mem_divisors hd) τ))

/-- Every eta quotient is holomorphic (`MDifferentiable`) on `ℍ`. -/
theorem etaQuotient_mdifferentiable (r : ℕ → ℤ) (N : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (etaQuotient r N) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hdiff : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∏ d ∈ N.divisors, (η ((d : ℂ) * z)) ^ (r d)) upperHalfPlaneSet := by
    have hfun : (fun z : ℂ ↦ ∏ d ∈ N.divisors, (η ((d : ℂ) * z)) ^ (r d)) =
        ∏ d ∈ N.divisors, fun z : ℂ ↦ (η ((d : ℂ) * z)) ^ (r d) := by ext z; simp
    rw [hfun]
    refine DifferentiableOn.finsetProd fun d hd z hz ↦ ?_
    have hdz : (d : ℂ) * z ∈ upperHalfPlaneSet :=
      im_nat_mul_pos (Nat.pos_of_mem_divisors hd) ⟨z, hz⟩
    have hη : DifferentiableAt ℂ (fun w : ℂ ↦ η ((d : ℂ) * w)) z :=
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hdz).comp z
        (differentiableAt_id.const_mul (d : ℂ))
    exact (hη.zpow (Or.inl (ModularForm.eta_ne_zero hdz))).differentiableWithinAt
  exact hdiff.congr fun z hz ↦ by
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz, etaQuotient_def]

/-- The Newman discriminant associated with `(r, N, k)`. -/
def etaQuotientDisc (r : ℕ → ℤ) (N : ℕ) (k : ℤ) : ℤ :=
  (-1 : ℤ) ^ k.natAbs * ∏ d ∈ N.divisors, if r d % 2 = 1 then (d : ℤ) else 1

/-- Defining formula for `etaQuotientDisc`. -/
theorem etaQuotientDisc_def (r : ℕ → ℤ) (N : ℕ) (k : ℤ) :
    etaQuotientDisc r N k =
      (-1 : ℤ) ^ k.natAbs * ∏ d ∈ N.divisors, if r d % 2 = 1 then (d : ℤ) else 1 := by
  rw [etaQuotientDisc]

/-- Newman's arithmetic conditions for `etaQuotient r N` to transform with weight `k` on `Γ₀(N)`.
-/
structure IsNewmanEtaQuotient (r : ℕ → ℤ) (N : ℕ) (k : ℤ) : Prop where
  /-- The level `N` is nonzero. -/
  level_ne_zero : N ≠ 0
  /-- The sum of exponents equals twice the weight. -/
  sum_eq : ∑ d ∈ N.divisors, r d = 2 * k
  /-- The weighted sum `∑ d * r(d)` is divisible by `24`. -/
  dvd_sum_mul : (24 : ℤ) ∣ ∑ d ∈ N.divisors, (d : ℤ) * r d
  /-- The dual weighted sum `∑ (N / d) * r(d)` is divisible by `24`. -/
  dvd_sum_div : (24 : ℤ) ∣ ∑ d ∈ N.divisors, ((N / d : ℕ) : ℤ) * r d

/-- The Atkin–Lehner permutation on divisors of `N` induced by an exact divisor `Q ∥ N`:
`atkinLehnerDivisor Q d = Q * d / (Nat.gcd Q d) ^ 2`. -/
def atkinLehnerDivisor (Q d : ℕ) : ℕ :=
  Q * d / Nat.gcd Q d ^ 2

/-- Defining formula for `atkinLehnerDivisor`. -/
theorem atkinLehnerDivisor_def (Q d : ℕ) :
    atkinLehnerDivisor Q d = Q * d / Nat.gcd Q d ^ 2 := by
  rw [atkinLehnerDivisor]

/-- At `Q = 1`, `atkinLehnerDivisor 1` is the identity. -/
@[simp, grind =]
theorem atkinLehnerDivisor_one (d : ℕ) : atkinLehnerDivisor 1 d = d := by
  simp [atkinLehnerDivisor_def]

/-- At `Q = N`, `atkinLehnerDivisor N d = N / d` for every `d ∣ N`. -/
@[simp, grind =]
theorem atkinLehnerDivisor_self {N d : ℕ} (hd : d ∣ N) : atkinLehnerDivisor N d = N / d := by
  rw [atkinLehnerDivisor_def, Nat.gcd_eq_right hd]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rw [sq, mul_comm N d, Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hd0)]

private lemma atkinLehnerDivisor_eq_mul {Q d : ℕ} (hQ : 0 < Q) :
    atkinLehnerDivisor Q d = (Q / Nat.gcd Q d) * (d / Nat.gcd Q d) := by
  set g := Nat.gcd Q d
  have hmul : Q * d = g ^ 2 * ((Q / g) * (d / g)) := by
    calc Q * d = (g * (Q / g)) * (g * (d / g)) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left Q d),
            Nat.mul_div_cancel' (Nat.gcd_dvd_right Q d)]
      _ = g ^ 2 * ((Q / g) * (d / g)) := by ring
  rw [atkinLehnerDivisor_def, hmul,
    Nat.mul_div_cancel_left _ (pow_pos (Nat.gcd_pos_of_pos_left d hQ) 2)]

private lemma div_gcd_dvd_div_exact {Q N d : ℕ} (hQ : Q ∥ N) (hd : d ∈ N.divisors) :
    d / Nat.gcd Q d ∣ N / Q := by
  set g := Nat.gcd Q d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hQ.pos
  have h4 : g * (d / g) ∣ g * ((Q / g) * (N / Q)) := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right Q d), ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left Q d), Nat.mul_div_cancel' hQ.dvd]
    exact Nat.dvd_of_mem_divisors hd
  exact (Nat.coprime_div_gcd_div_gcd hg_pos).symm.dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul_iff_left hg_pos).mp h4)

/-- For `Q ∥ N`, `atkinLehnerDivisor Q` maps `N.divisors` into `N.divisors`. -/
theorem atkinLehnerDivisor_mem_divisors {Q N d : ℕ} (hQ : Q ∥ N) (hd : d ∈ N.divisors) :
    atkinLehnerDivisor Q d ∈ N.divisors := by
  rw [Nat.mem_divisors, atkinLehnerDivisor_eq_mul hQ.pos]
  refine ⟨?_, (Nat.mem_divisors.mp hd).2⟩
  have hmul := mul_dvd_mul (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left Q d)) (div_gcd_dvd_div_exact hQ hd)
  rwa [Nat.mul_div_cancel' hQ.dvd] at hmul

/-- Exact-divisor `gcd` duality: `gcd(Q, atkinLehnerDivisor Q d) = Q / gcd(Q, d)`. -/
theorem gcd_atkinLehnerDivisor {Q N d : ℕ} (hQ : Q ∥ N) (hd : d ∈ N.divisors) :
    Nat.gcd Q (atkinLehnerDivisor Q d) = Q / Nat.gcd Q d := by
  set g := Nat.gcd Q d
  have hcop : Nat.Coprime (d / g) Q :=
    hQ.coprime.symm.coprime_dvd_left (div_gcd_dvd_div_exact hQ hd)
  rw [atkinLehnerDivisor_eq_mul hQ.pos, Nat.gcd_comm, hcop.gcd_mul_right_cancel (Q / g),
    Nat.gcd_comm, Nat.gcd_eq_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left Q d))]

/-- Product of dual `gcd`s: `gcd(Q, d) * gcd(Q, atkinLehnerDivisor Q d) = Q`. -/
theorem gcd_mul_gcd_atkinLehnerDivisor {Q N d : ℕ} (hQ : Q ∥ N) (hd : d ∈ N.divisors) :
    Nat.gcd Q d * Nat.gcd Q (atkinLehnerDivisor Q d) = Q := by
  rw [gcd_atkinLehnerDivisor hQ hd, Nat.mul_div_cancel' (Nat.gcd_dvd_left Q d)]

/-- `atkinLehnerDivisor Q` is an involution on `N.divisors` when `Q ∥ N`. -/
theorem atkinLehnerDivisor_involutive {Q N d : ℕ} (hQ : Q ∥ N) (hd : d ∈ N.divisors) :
    atkinLehnerDivisor Q (atkinLehnerDivisor Q d) = d := by
  set g := Nat.gcd Q d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hQ.pos
  have hQg_pos : 0 < Q / g := Nat.div_pos (Nat.le_of_dvd hQ.pos (Nat.gcd_dvd_left Q d)) hg_pos
  rw [atkinLehnerDivisor_def, gcd_atkinLehnerDivisor hQ hd, atkinLehnerDivisor_eq_mul hQ.pos]
  have hmul : Q * ((Q / g) * (d / g)) = (Q / g) ^ 2 * d := by
    calc Q * ((Q / g) * (d / g)) = (g * (Q / g)) * ((Q / g) * (d / g)) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left Q d)]
      _ = (Q / g) ^ 2 * (g * (d / g)) := by ring
      _ = (Q / g) ^ 2 * d := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right Q d)]
  rw [hmul, Nat.mul_div_cancel_left _ (pow_pos hQg_pos 2)]

/-- Explicit `SL(2, ℤ)` divisor-factor matrix for `(Q ∥ N, M, d)` (no sign restriction on `M 1 0`).
-/
def atkinLehnerDivisorSL {N Q : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (d : ℕ) (hd : d ∈ N.divisors) : SL(2, ℤ) :=
  ⟨!![(Nat.gcd Q d : ℤ) * (M 0 0 / (Q : ℤ)), ((d / Nat.gcd Q d : ℕ) : ℤ) * M 0 1;
      ((N / (Q * (d / Nat.gcd Q d)) : ℕ) : ℤ) * (M 1 0 / (N : ℤ)),
      ((Q / Nat.gcd Q d : ℕ) : ℤ) * (M 1 1 / (Q : ℤ))], by
    set g := Nat.gcd Q d
    have hN_eq : N = Q * (N / Q) := (Nat.mul_div_cancel' hQ.dvd).symm
    have hN_fac : N = Q * (d / g) * (N / (Q * (d / g))) := (Nat.mul_div_cancel' (by
      rw [hN_eq]; exact Nat.mul_dvd_mul_left Q (div_gcd_dvd_div_exact hQ hd))).symm
    have hM00 : (Q : ℤ) * (M 0 0 / (Q : ℤ)) = M 0 0 := Int.mul_ediv_cancel' hM.dvd_apply_zero_zero
    have hM10 : (N : ℤ) * (M 1 0 / (N : ℤ)) = M 1 0 := Int.mul_ediv_cancel' hM.dvd_apply_one_zero
    have hM11 : (Q : ℤ) * (M 1 1 / (Q : ℤ)) = M 1 1 := Int.mul_ediv_cancel' hM.dvd_apply_one_one
    have hred : (Q : ℤ) * ((M 0 0 / (Q : ℤ)) * (M 1 1 / (Q : ℤ))) -
        ((N / Q : ℕ) : ℤ) * (M 0 1 * (M 1 0 / (N : ℤ))) = 1 := by
      have hNZ : (N : ℤ) = (Q : ℤ) * ((N / Q : ℕ) : ℤ) := by exact_mod_cast hN_eq
      have hdet := hM.det_eq; rw [Matrix.det_fin_two] at hdet
      refine mul_left_cancel₀ (Int.natCast_ne_zero.mpr hQ.ne_zero) ?_
      set c' : ℤ := M 1 0 / (N : ℤ); have hM10' : (N : ℤ) * c' = M 1 0 := hM10
      rw [← hM00, ← hM11, ← hM10', hNZ] at hdet; linear_combination hdet
    have hNQ_eq : ((N / Q : ℕ) : ℤ) = ((d / g : ℕ) : ℤ) * ((N / (Q * (d / g)) : ℕ) : ℤ) := by
      exact_mod_cast Nat.eq_of_mul_eq_mul_left hQ.pos (by rw [← hN_eq, ← mul_assoc]; exact hN_fac)
    have hQZ : (Q : ℤ) = (g : ℤ) * ((Q / g : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left Q d)).symm
    rw [Matrix.det_fin_two_of]
    linear_combination hred - ((M 0 0 / (Q : ℤ)) * (M 1 1 / (Q : ℤ))) * hQZ +
      (M 0 1 * (M 1 0 / (N : ℤ))) * hNQ_eq⟩

/-- `(0, 0)`-entry of `atkinLehnerDivisorSL`. -/
@[simp]
theorem atkinLehnerDivisorSL_apply_zero_zero {N Q : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (d : ℕ) (hd : d ∈ N.divisors) :
    atkinLehnerDivisorSL hQ hM d hd 0 0 = (Nat.gcd Q d : ℤ) * (M 0 0 / (Q : ℤ)) := by
  rw [atkinLehnerDivisorSL]; rfl

/-- `(0, 1)`-entry of `atkinLehnerDivisorSL`. -/
@[simp]
theorem atkinLehnerDivisorSL_apply_zero_one {N Q : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (d : ℕ) (hd : d ∈ N.divisors) :
    atkinLehnerDivisorSL hQ hM d hd 0 1 = ((d / Nat.gcd Q d : ℕ) : ℤ) * M 0 1 := by
  rw [atkinLehnerDivisorSL]; rfl

/-- `(1, 0)`-entry of `atkinLehnerDivisorSL`. -/
@[simp]
theorem atkinLehnerDivisorSL_apply_one_zero {N Q : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (d : ℕ) (hd : d ∈ N.divisors) :
    atkinLehnerDivisorSL hQ hM d hd 1 0 =
      ((N / (Q * (d / Nat.gcd Q d)) : ℕ) : ℤ) * (M 1 0 / (N : ℤ)) := by
  rw [atkinLehnerDivisorSL]; rfl

/-- `(1, 1)`-entry of `atkinLehnerDivisorSL`. -/
@[simp]
theorem atkinLehnerDivisorSL_apply_one_one {N Q : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (d : ℕ) (hd : d ∈ N.divisors) :
    atkinLehnerDivisorSL hQ hM d hd 1 1 = ((Q / Nat.gcd Q d : ℕ) : ℤ) * (M 1 1 / (Q : ℤ)) := by
  rw [atkinLehnerDivisorSL]; rfl

/-- For the Fricke matrix, `atkinLehnerDivisorSL` equals `ModularGroup.S`. -/
@[simp]
theorem atkinLehnerDivisorSL_fricke {N : ℕ} [NeZero N] (d : ℕ) (hd : d ∈ N.divisors) :
    atkinLehnerDivisorSL (TauCeti.Nat.isExactDivisor_self (NeZero.ne N))
      (TauCeti.isAtkinLehnerMatrix_fricke (N := N)) d hd = ModularGroup.S := by
  have hgcd : Nat.gcd N d = d := Nat.gcd_eq_right (Nat.dvd_of_mem_divisors hd)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.S, hgcd, Nat.div_self (Nat.pos_of_mem_divisors hd),
      Nat.div_self (NeZero.pos N), Int.ediv_self (Int.natCast_ne_zero.mpr (NeZero.ne N))]

private lemma coe_SL_entry_C (γ : SL(2, ℤ)) (i j : Fin 2) :
    (((γ : GL (Fin 2) ℝ) i j : ℝ) : ℂ) = (γ i j : ℂ) := by simp

private lemma csqrt_nat_mul (N : ℕ) (z : ℂ) :
    Complex.sqrt ((N : ℂ) * z) = (Real.sqrt N : ℂ) * Complex.sqrt z := by
  change Complex.sqrt (((N : ℝ) : ℂ) * z) = _
  rw [Complex.sqrt, TauCeti.ofReal_mul_cpow (Nat.cast_nonneg N) z 2⁻¹]
  congr 1; exact Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (Nat.cast_nonneg N))

private lemma sqrt_mul_sqrt_div_C {N d : ℕ} (hd : d ∣ N) :
    (Real.sqrt d : ℂ) * (Real.sqrt (N / d : ℕ) : ℂ) = (Real.sqrt N : ℂ) := by
  exact_mod_cast (show (Real.sqrt d : ℝ) * Real.sqrt (N / d : ℕ) = Real.sqrt N by
    rw [← Real.sqrt_mul (Nat.cast_nonneg d)]; congr 1; exact_mod_cast Nat.mul_div_cancel' hd)

/-- Denominator scaling identity: `denom γ (d' * τ) = (gcd Q d)⁻¹ * denom W τ`. -/
theorem denom_atkinLehnerDivisorSL {N Q : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (d : ℕ) (hd : d ∈ N.divisors) (τ : ℍ) :
    UpperHalfPlane.denom (atkinLehnerDivisorSL hQ hM d hd)
        (⟨(atkinLehnerDivisor Q d : ℂ) * (τ : ℂ), by
          simpa [Complex.mul_im] using mul_pos
            (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors (atkinLehnerDivisor_mem_divisors hQ hd)))
            τ.im_pos⟩ : ℍ) =
      ((Nat.gcd Q d : ℂ))⁻¹ * UpperHalfPlane.denom (TauCeti.atkinLehnerGL hQ.pos hM) τ := by
  set g := Nat.gcd Q d
  have hgC_ne : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left d hQ.pos).ne'
  have hQC : (Q : ℂ) = (g : ℂ) * ((Q / g : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left Q d)).symm
  have hNC : (N : ℂ) = (Q : ℂ) * ((d / g : ℕ) : ℂ) * ((N / (Q * (d / g)) : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' (by
      rw [← Nat.mul_div_cancel' hQ.dvd]
      exact Nat.mul_dvd_mul_left Q (div_gcd_dvd_div_exact hQ hd))).symm
  have hM10C : (N : ℂ) * ((M 1 0 / (N : ℤ) : ℤ) : ℂ) = (M 1 0 : ℂ) := by
    exact_mod_cast Int.mul_ediv_cancel' hM.dvd_apply_one_zero
  have hM11C : (Q : ℂ) * ((M 1 1 / (Q : ℤ) : ℤ) : ℂ) = (M 1 1 : ℂ) := by
    exact_mod_cast Int.mul_ediv_cancel' hM.dvd_apply_one_one
  have h1 : (g : ℂ) * UpperHalfPlane.denom (atkinLehnerDivisorSL hQ hM d hd)
        (⟨(atkinLehnerDivisor Q d : ℂ) * (τ : ℂ),
          im_nat_mul_pos
            (Nat.pos_of_mem_divisors (atkinLehnerDivisor_mem_divisors hQ hd)) τ⟩ : ℍ) =
      UpperHalfPlane.denom (TauCeti.atkinLehnerGL hQ.pos hM) τ := by
    simp only [UpperHalfPlane.denom, coe_SL_entry_C, atkinLehnerDivisorSL_apply_one_zero,
      atkinLehnerDivisorSL_apply_one_one, TauCeti.coe_atkinLehnerGL, Matrix.map_apply,
      Complex.ofReal_intCast, Int.cast_mul, Int.cast_natCast, atkinLehnerDivisor_eq_mul hQ.pos,
      Nat.cast_mul]
    linear_combination
      (((N / (Q * (d / g)) : ℕ) : ℂ) * ((M 1 0 / (N : ℤ) : ℤ) : ℂ) *
        ((d / g : ℕ) : ℂ) * (τ : ℂ)) * (-hQC) +
      (((M 1 0 / (N : ℤ) : ℤ) : ℂ) * (τ : ℂ)) * (-hNC) + (τ : ℂ) * hM10C +
      ((M 1 1 / (Q : ℤ) : ℤ) : ℂ) * (-hQC) + hM11C
  rw [← h1, inv_mul_cancel_left₀ hgC_ne]

/-- Action intertwining identity `d * (W • τ) = atkinLehnerDivisorSL • (d' * τ)`. -/
theorem atkinLehnerDivisorSL_smul {N Q : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (d : ℕ) (hd : d ∈ N.divisors) (τ : ℍ) :
    (d : ℂ) * ((TauCeti.atkinLehnerGL hQ.pos hM • τ : ℍ) : ℂ) =
      ((atkinLehnerDivisorSL hQ hM d hd •
        (⟨(atkinLehnerDivisor Q d : ℂ) * (τ : ℂ), by
          simpa [Complex.mul_im] using mul_pos
            (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors (atkinLehnerDivisor_mem_divisors hQ hd)))
            τ.im_pos⟩ : ℍ) : ℍ) : ℂ) := by
  set g := Nat.gcd Q d
  have hgC_ne : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left d hQ.pos).ne'
  have hQC : (Q : ℂ) = (g : ℂ) * ((Q / g : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left Q d)).symm
  have hdC : (d : ℂ) = (g : ℂ) * ((d / g : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right Q d)).symm
  have hM00C : (Q : ℂ) * ((M 0 0 / (Q : ℤ) : ℤ) : ℂ) = (M 0 0 : ℂ) := by
    exact_mod_cast Int.mul_ediv_cancel' hM.dvd_apply_zero_zero
  have hdetγ :
      0 < ((atkinLehnerDivisorSL hQ hM d hd : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  rw [UpperHalfPlane.coe_smul_of_det_pos (TauCeti.val_det_atkinLehnerGL_pos hQ.pos hM),
    show atkinLehnerDivisorSL hQ hM d hd • _ =
      (atkinLehnerDivisorSL hQ hM d hd : GL (Fin 2) ℝ) • _ from rfl,
    UpperHalfPlane.coe_smul_of_det_pos hdetγ, denom_atkinLehnerDivisorSL hQ hM d hd τ]
  have hdenW_ne := UpperHalfPlane.denom_ne_zero (TauCeti.atkinLehnerGL hQ.pos hM) τ
  have hnum_rel :
      (d : ℂ) * UpperHalfPlane.num (TauCeti.atkinLehnerGL hQ.pos hM) τ =
        (g : ℂ) * UpperHalfPlane.num (atkinLehnerDivisorSL hQ hM d hd)
          (⟨(atkinLehnerDivisor Q d : ℂ) * (τ : ℂ),
            im_nat_mul_pos
              (Nat.pos_of_mem_divisors (atkinLehnerDivisor_mem_divisors hQ hd)) τ⟩ : ℍ) := by
    simp only [UpperHalfPlane.num, coe_SL_entry_C, atkinLehnerDivisorSL_apply_zero_zero,
      atkinLehnerDivisorSL_apply_zero_one, TauCeti.coe_atkinLehnerGL, Matrix.map_apply,
      Complex.ofReal_intCast, Int.cast_mul, Int.cast_natCast, atkinLehnerDivisor_eq_mul hQ.pos,
      Nat.cast_mul]
    linear_combination ((M 0 0 : ℂ) * (τ : ℂ) + (M 0 1 : ℂ)) * hdC +
      ((g : ℂ) * ((d / g : ℕ) : ℂ) * (τ : ℂ)) * (-hM00C) +
      ((g : ℂ) * ((d / g : ℕ) : ℂ) * ((M 0 0 / (Q : ℤ) : ℤ) : ℂ) * (τ : ℂ)) * hQC
  field_simp [hdenW_ne, hgC_ne]; rw [mul_comm _ (g : ℂ)]; exact hnum_rel

private lemma csqrt_inv_nat_mul (g : ℕ) (z : ℂ) :
    Complex.sqrt (((g : ℂ))⁻¹ * z) = (Real.sqrt g : ℂ)⁻¹ * Complex.sqrt z := by
  have hgR_inv : ((g : ℂ))⁻¹ = (((g : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hgR_inv, Complex.sqrt, TauCeti.ofReal_mul_cpow (inv_nonneg.mpr (Nat.cast_nonneg g))]
  congr 1; change Complex.sqrt (((g : ℝ)⁻¹ : ℝ) : ℂ) = (Real.sqrt g : ℂ)⁻¹
  rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg g))),
    Complex.ofReal_re, Real.sqrt_inv, Complex.ofReal_inv]

/-- Single-divisor transformation law for `η(d · (W • τ))` under any Atkin–Lehner matrix `M`. -/
theorem eta_nat_mul_atkinLehnerGL_smul {N Q : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (d : ℕ) (hd : d ∈ N.divisors) (τ : ℍ) :
    η ((d : ℂ) * ((TauCeti.atkinLehnerGL hQ.pos hM • τ : ℍ) : ℂ)) =
      ModularForm.etaMultiplier (atkinLehnerDivisorSL hQ hM d hd) *
        (Real.sqrt (Nat.gcd Q d) : ℂ)⁻¹ *
        Complex.sqrt (UpperHalfPlane.denom (TauCeti.atkinLehnerGL hQ.pos hM) τ) *
        η ((atkinLehnerDivisor Q d : ℂ) * (τ : ℂ)) := by
  let τ' : ℍ := ⟨(atkinLehnerDivisor Q d : ℂ) * (τ : ℂ),
    im_nat_mul_pos (Nat.pos_of_mem_divisors (atkinLehnerDivisor_mem_divisors hQ hd)) τ⟩
  rw [atkinLehnerDivisorSL_smul hQ hM d hd τ,
    ModularForm.eta_smul_eq_etaMultiplier (atkinLehnerDivisorSL hQ hM d hd) τ',
    denom_atkinLehnerDivisorSL hQ hM d hd τ, csqrt_inv_nat_mul]
  change _ = _; ring

/-- Single-divisor Fricke transformation law for `η(d · (W_N • τ))`. -/
theorem eta_nat_mul_fricke_smul {N d : ℕ} [NeZero N] (hd : d ∈ N.divisors) (τ : ℍ) :
    η ((d : ℂ) * ((TauCeti.atkinLehnerGL (NeZero.pos N)
        (TauCeti.isAtkinLehnerMatrix_fricke (N := N)) • τ : ℍ) : ℂ)) =
      ModularForm.etaMultiplier ModularGroup.S * (Real.sqrt (N / d : ℕ) : ℂ) *
        Complex.sqrt (τ : ℂ) * η (((N / d : ℕ) : ℂ) * (τ : ℂ)) := by
  have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hd
  have h := eta_nat_mul_atkinLehnerGL_smul (TauCeti.Nat.isExactDivisor_self (NeZero.ne N))
    (TauCeti.isAtkinLehnerMatrix_fricke (N := N)) d hd τ
  rw [atkinLehnerDivisorSL_fricke d hd, Nat.gcd_eq_right hd_dvd, atkinLehnerDivisor_self hd_dvd,
    show UpperHalfPlane.denom
      (TauCeti.atkinLehnerGL (NeZero.pos N) (TauCeti.isAtkinLehnerMatrix_fricke (N := N))) τ =
      (N : ℂ) * (τ : ℂ) by simp [UpperHalfPlane.denom, TauCeti.coe_atkinLehnerGL],
    csqrt_nat_mul] at h
  have hd_ne : (Real.sqrt d : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))).ne'
  rw [h, mul_assoc (ModularForm.etaMultiplier ModularGroup.S), ← mul_assoc (Real.sqrt d : ℂ)⁻¹,
    ← sqrt_mul_sqrt_div_C hd_dvd, inv_mul_cancel_left₀ hd_ne]
  ring

/-- Evaluation of `η(frickeGL ℝ N • τ)` via `TauCeti.frickeGL_smul_eq_S_smul`. -/
theorem eta_frickeGL_smul_eq_S_phase {N : ℕ} [NeZero N] (τ : ℍ) :
    η ((TauCeti.frickeGL ℝ N • τ : ℍ) : ℂ) =
      ModularForm.etaMultiplier ModularGroup.S * (Real.sqrt N : ℂ) * Complex.sqrt (τ : ℂ) *
        η ((N : ℂ) * (τ : ℂ)) := by
  let Nτ : ℍ := (⟨(N : ℝ), Nat.cast_pos.mpr (NeZero.pos N)⟩ : {x : ℝ // 0 < x}) • τ
  have hNτ_coe : (Nτ : ℂ) = (N : ℂ) * (τ : ℂ) := by simp [Nτ]
  have hden : UpperHalfPlane.denom ModularGroup.S Nτ = (N : ℂ) * (τ : ℂ) := by
    simp [UpperHalfPlane.denom, ModularGroup.S, hNτ_coe]
  rw [TauCeti.frickeGL_smul_eq_S_smul τ,
    ModularForm.eta_smul_eq_etaMultiplier ModularGroup.S Nτ, hden, hNτ_coe, csqrt_nat_mul]
  ring

/-- Squared Fricke transformation law `η(frickeGL ℝ N • τ)^2 = -I * N * τ * η(N * τ)^2`. -/
theorem eta_frickeGL_smul_sq {N : ℕ} [NeZero N] (τ : ℍ) :
    η ((TauCeti.frickeGL ℝ N • τ : ℍ) : ℂ) ^ 2 =
      -I * ((N : ℂ) * (τ : ℂ)) * η ((N : ℂ) * (τ : ℂ)) ^ 2 := by
  have harg : ((TauCeti.frickeGL ℝ N • τ : ℍ) : ℂ) = -1 / ((N : ℂ) * (τ : ℂ)) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos TauCeti.val_det_frickeGL_pos]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, TauCeti.coe_frickeGL]
  rw [harg]
  exact TauCeti.ModularForm.eta_neg_one_div_sq (im_nat_mul_pos (NeZero.pos N) τ)

/-! ### 3. General Atkin–Lehner Transformation and Eigenvalue Theorem -/

/-- The explicit eta-multiplier product eigenvalue associated with `(Q ∥ N, M, r)`. -/
noncomputable def atkinLehnerEtaEigenvalue {N Q : ℕ} (hQ : Q ∥ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (r : ℕ → ℤ) : ℂ :=
  ∏ d ∈ N.divisors.attach,
    ModularForm.etaMultiplier (atkinLehnerDivisorSL hQ hM d.1 d.2) ^ r d.1

/-- Defining formula for `atkinLehnerEtaEigenvalue`. -/
theorem atkinLehnerEtaEigenvalue_def {N Q : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (r : ℕ → ℤ) :
    atkinLehnerEtaEigenvalue hQ hM r =
      ∏ d ∈ N.divisors.attach,
        ModularForm.etaMultiplier (atkinLehnerDivisorSL hQ hM d.1 d.2) ^ r d.1 := by
  rw [atkinLehnerEtaEigenvalue]

/-- Every `atkinLehnerEtaEigenvalue` lies on the complex unit circle. -/
@[simp]
theorem norm_atkinLehnerEtaEigenvalue {N Q : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (r : ℕ → ℤ) :
    ‖atkinLehnerEtaEigenvalue hQ hM r‖ = 1 := by
  rw [atkinLehnerEtaEigenvalue_def, norm_prod]
  exact Finset.prod_eq_one fun d _ ↦ by rw [norm_zpow, ModularForm.norm_etaMultiplier, one_zpow]

/-- Every `atkinLehnerEtaEigenvalue` is nonzero. -/
@[simp]
theorem atkinLehnerEtaEigenvalue_ne_zero {N Q : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (r : ℕ → ℤ) :
    atkinLehnerEtaEigenvalue hQ hM r ≠ 0 := fun h0 ↦ by
  have h := norm_atkinLehnerEtaEigenvalue hQ hM r; rw [h0, norm_zero] at h; exact zero_ne_one h

/-- Every `atkinLehnerEtaEigenvalue` is a `24`-th root of unity. -/
@[simp]
theorem atkinLehnerEtaEigenvalue_pow_24 {N Q : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (r : ℕ → ℤ) :
    atkinLehnerEtaEigenvalue hQ hM r ^ 24 = 1 := by
  rw [atkinLehnerEtaEigenvalue_def, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun d _ ↦ by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      ModularForm.etaMultiplier_pow_24, one_zpow]

private lemma finset_prod_zpow_const {ι α : Type*} [CommGroupWithZero α] (s : Finset ι)
    {a : α} (ha : a ≠ 0) (f : ι → ℤ) : ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, ← zpow_add₀ ha]

/-- For the Fricke matrix, `atkinLehnerEtaEigenvalue` collapses to `(-I) ^ k`. -/
theorem atkinLehnerEtaEigenvalue_fricke {N : ℕ} [NeZero N] {r : ℕ → ℤ} {k : ℤ}
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k) :
    atkinLehnerEtaEigenvalue (TauCeti.Nat.isExactDivisor_self (NeZero.ne N))
      (TauCeti.isAtkinLehnerMatrix_fricke (N := N)) r = (-I) ^ k := by
  rw [atkinLehnerEtaEigenvalue_def]
  have hcongr :
      ∏ d ∈ N.divisors.attach, ModularForm.etaMultiplier (atkinLehnerDivisorSL
          (TauCeti.Nat.isExactDivisor_self (NeZero.ne N))
          (TauCeti.isAtkinLehnerMatrix_fricke (N := N)) d.1 d.2) ^ r d.1 =
      ∏ d ∈ N.divisors, ModularForm.etaMultiplier ModularGroup.S ^ r d := by
    rw [← Finset.prod_attach N.divisors (fun d ↦ ModularForm.etaMultiplier ModularGroup.S ^ r d)]
    exact Finset.prod_congr rfl fun d _ ↦ by rw [atkinLehnerDivisorSL_fricke d.1 d.2]
  have hS_ne : ModularForm.etaMultiplier ModularGroup.S ≠ 0 := by
    rw [ModularForm.etaMultiplier_S]; exact Complex.exp_ne_zero _
  rw [hcongr, finset_prod_zpow_const _ hS_ne, hsum, etaMultiplier_S_zpow_two_mul]

/-- **General Newman–Atkin–Lehner transformation law** for `etaQuotient r N` under ANY
Atkin–Lehner matrix `M` for `(N, Q)` (with no sign restriction on `M 1 0`). -/
theorem etaQuotient_slash_atkinLehnerGL_etaMultiplier {r : ℕ → ℤ} {N Q : ℕ} {k : ℤ}
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k) (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (τ : ℍ) :
    (etaQuotient r N ∣[k] TauCeti.atkinLehnerGL hQ.pos hM) τ =
      (Q : ℂ) ^ (k - 1) * atkinLehnerEtaEigenvalue hQ hM r *
        (∏ d ∈ N.divisors, ((Real.sqrt (Nat.gcd Q d) : ℂ)⁻¹) ^ r d) *
        etaQuotient (fun d ↦ r (atkinLehnerDivisor Q d)) N τ := by
  rw [ModularForm.slash_apply,
    UpperHalfPlane.σ_eq_refl_of_det_pos (TauCeti.val_det_atkinLehnerGL_pos hQ.pos hM),
    ContinuousAlgEquiv.refl_apply, TauCeti.val_det_atkinLehnerGL,
    abs_of_pos (Nat.cast_pos.mpr hQ.pos), etaQuotient_def, etaQuotient_def,
    atkinLehnerEtaEigenvalue_def]
  set W := TauCeti.atkinLehnerGL hQ.pos hM
  have hattach : ∏ d ∈ N.divisors, η ((d : ℂ) * ((W • τ : ℍ) : ℂ)) ^ r d =
      ∏ d ∈ N.divisors.attach, (ModularForm.etaMultiplier (atkinLehnerDivisorSL hQ hM d.1 d.2) ^
        r d.1 * ((Real.sqrt (Nat.gcd Q d.1) : ℂ)⁻¹) ^ r d.1 *
        Complex.sqrt (UpperHalfPlane.denom W τ) ^ r d.1 *
        η ((atkinLehnerDivisor Q d.1 : ℂ) * (τ : ℂ)) ^ r d.1) := by
    rw [← Finset.prod_attach N.divisors (fun d ↦ η ((d : ℂ) * ((W • τ : ℍ) : ℂ)) ^ r d)]
    exact Finset.prod_congr rfl fun d _ ↦ by
      rw [eta_nat_mul_atkinLehnerGL_smul hQ hM d.1 d.2 τ, mul_zpow, mul_zpow, mul_zpow]
  rw [hattach, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hden_ne := UpperHalfPlane.denom_ne_zero W τ
  have hsqrt_ne : Complex.sqrt (UpperHalfPlane.denom W τ) ≠ 0 := fun h0 ↦
    hden_ne <| by simpa [h0] using (Complex.sq_sqrt (UpperHalfPlane.denom W τ)).symm
  have hden_prod : (∏ d ∈ N.divisors.attach, Complex.sqrt (UpperHalfPlane.denom W τ) ^ r d.1) *
      UpperHalfPlane.denom W τ ^ (-k) = 1 := by
    rw [Finset.prod_attach N.divisors (fun d ↦ Complex.sqrt (UpperHalfPlane.denom W τ) ^ r d),
      finset_prod_zpow_const _ hsqrt_ne, hsum, zpow_mul, zpow_two, ← sq, Complex.sq_sqrt,
      ← zpow_add₀ hden_ne, add_neg_cancel, zpow_zero]
  have hreindex : ∏ d ∈ N.divisors.attach,
      η ((atkinLehnerDivisor Q d.1 : ℂ) * (τ : ℂ)) ^ r d.1 =
      ∏ d ∈ N.divisors, η ((d : ℂ) * (τ : ℂ)) ^ r (atkinLehnerDivisor Q d) := by
    rw [Finset.prod_attach N.divisors
      (fun d ↦ η ((atkinLehnerDivisor Q d : ℂ) * (τ : ℂ)) ^ r d)]
    refine Finset.prod_bij (fun d _ ↦ atkinLehnerDivisor Q d)
      (fun _ hd ↦ atkinLehnerDivisor_mem_divisors hQ hd)
      (fun _ hd₁ _ hd₂ h ↦ by
        rw [← atkinLehnerDivisor_involutive hQ hd₁, h, atkinLehnerDivisor_involutive hQ hd₂])
      (fun d hd ↦ ⟨atkinLehnerDivisor Q d, atkinLehnerDivisor_mem_divisors hQ hd,
        atkinLehnerDivisor_involutive hQ hd⟩)
      (fun _ hd ↦ by rw [atkinLehnerDivisor_involutive hQ hd])
  rw [Finset.prod_attach N.divisors (fun d ↦ ((Real.sqrt (Nat.gcd Q d) : ℂ)⁻¹) ^ r d),
    hreindex, Complex.ofReal_natCast]
  linear_combination (Q : ℂ) ^ (k - 1) * (∏ d ∈ N.divisors.attach,
      ModularForm.etaMultiplier (atkinLehnerDivisorSL hQ hM d.1 d.2) ^ r d.1) *
    (∏ d ∈ N.divisors, ((Real.sqrt (Nat.gcd Q d) : ℂ)⁻¹) ^ r d) *
    (∏ d ∈ N.divisors, η ((d : ℂ) * (τ : ℂ)) ^ r (atkinLehnerDivisor Q d)) * hden_prod

/-- **Fricke involution phase bridge**: for `∑ d ∈ N.divisors, r d = 2 * k`, `W_N` transforms
`etaQuotient r N` with overall phase `ModularForm.etaMultiplier ModularGroup.S ^ (2 * k)`. -/
theorem etaMultiplier_frickeInvolution_phase {r : ℕ → ℤ} {N : ℕ} [NeZero N] {k : ℤ}
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k) (τ : ℍ) :
    (etaQuotient r N ∣[k]
      TauCeti.atkinLehnerGL (NeZero.pos N) (TauCeti.isAtkinLehnerMatrix_fricke (N := N))) τ =
      ModularForm.etaMultiplier ModularGroup.S ^ (2 * k) * (N : ℂ)⁻¹ *
        (∏ d ∈ N.divisors, (Real.sqrt (N / d : ℕ) : ℂ) ^ r d) *
        etaQuotient (fun d ↦ r (N / d)) N τ := by
  have hQ : N ∥ N := TauCeti.Nat.isExactDivisor_self (NeZero.ne N)
  rw [etaQuotient_slash_atkinLehnerGL_etaMultiplier hsum hQ
    (TauCeti.isAtkinLehnerMatrix_fricke (N := N)) τ,
    atkinLehnerEtaEigenvalue_fricke hsum, etaMultiplier_S_zpow_two_mul k]
  have heta_eq : etaQuotient (fun d ↦ r (atkinLehnerDivisor N d)) N τ =
      etaQuotient (fun d ↦ r (N / d)) N τ := by
    rw [etaQuotient_def, etaQuotient_def]
    exact Finset.prod_congr rfl fun _ hd ↦ by
      rw [atkinLehnerDivisor_self (Nat.dvd_of_mem_divisors hd)]
  have hN_sqrt_ne : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  have hsqrt_prod : ∏ d ∈ N.divisors, ((Real.sqrt (Nat.gcd N d) : ℂ)⁻¹) ^ r d =
      (Real.sqrt N : ℂ) ^ (-(2 * k)) * ∏ d ∈ N.divisors, (Real.sqrt (N / d : ℕ) : ℂ) ^ r d := by
    have hterm : ∀ d ∈ N.divisors, ((Real.sqrt (Nat.gcd N d) : ℂ)⁻¹) ^ r d =
        ((Real.sqrt N : ℂ)⁻¹) ^ r d * (Real.sqrt (N / d : ℕ) : ℂ) ^ r d := fun d hd ↦ by
      have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hd
      have hd_ne : (Real.sqrt d : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))).ne'
      rw [← mul_zpow]; congr 1; rw [Nat.gcd_eq_right hd_dvd]
      field_simp [hd_ne, hN_sqrt_ne]; exact (sqrt_mul_sqrt_div_C hd_dvd).symm
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
      finset_prod_zpow_const _ (inv_ne_zero hN_sqrt_ne), hsum, inv_zpow, zpow_neg]
  have hN_pow : (N : ℂ) ^ (k - 1) * (Real.sqrt N : ℂ) ^ (-(2 * k)) = (N : ℂ)⁻¹ := by
    rw [TauCeti.natCast_eq_ofReal_sqrt_zpow_two N, ← zpow_mul, ← zpow_add₀ hN_sqrt_ne,
      show (2 : ℤ) * (k - 1) + -(2 * k) = -(2 : ℤ) by ring, zpow_neg]
  rw [heta_eq, hsqrt_prod]
  linear_combination (-I) ^ k * (∏ d ∈ N.divisors, (Real.sqrt (N / d : ℕ) : ℂ) ^ r d) *
    etaQuotient (fun d ↦ r (N / d)) N τ * hN_pow

/-- Exact cancellation of all `Real.sqrt (Nat.gcd Q d)` factors when `r` is
`atkinLehnerDivisor Q`-invariant and `∑ d ∈ N.divisors, r d = 2 * k`. -/
theorem prod_sqrt_gcd_eq_sqrt_zpow {r : ℕ → ℤ} {N Q : ℕ} {k : ℤ} (hQ : Q ∥ N)
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k)
    (hinv : ∀ d ∈ N.divisors, r (atkinLehnerDivisor Q d) = r d) :
    ∏ d ∈ N.divisors, (Real.sqrt (Nat.gcd Q d)) ^ r d = (Real.sqrt Q) ^ k := by
  set A : ℝ := ∏ d ∈ N.divisors, (Real.sqrt (Nat.gcd Q d)) ^ r d
  set B : ℝ := (Real.sqrt Q) ^ k
  have hQ_sqrt_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hQ.pos)
  have hA_pos : 0 < A := Finset.prod_pos fun d _ ↦
    zpow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left d hQ.pos))) _
  have hB_pos : 0 < B := zpow_pos hQ_sqrt_pos k
  have hA_reindex : A = ∏ d ∈ N.divisors,
      (Real.sqrt (Nat.gcd Q (atkinLehnerDivisor Q d))) ^ r d :=
    Finset.prod_bij (fun d _ ↦ atkinLehnerDivisor Q d)
      (fun _ hd ↦ atkinLehnerDivisor_mem_divisors hQ hd)
      (fun _ hd₁ _ hd₂ h ↦ by
        rw [← atkinLehnerDivisor_involutive hQ hd₁, h, atkinLehnerDivisor_involutive hQ hd₂])
      (fun d hd ↦ ⟨atkinLehnerDivisor Q d, atkinLehnerDivisor_mem_divisors hQ hd,
        atkinLehnerDivisor_involutive hQ hd⟩)
      (fun d hd ↦ by rw [atkinLehnerDivisor_involutive hQ hd, hinv d hd])
  have hsq : A ^ 2 = B ^ 2 := by
    rw [sq]; nth_rw 1 [hA_reindex]; rw [← Finset.prod_mul_distrib]
    have hterm : ∀ d ∈ N.divisors,
        (Real.sqrt (Nat.gcd Q (atkinLehnerDivisor Q d))) ^ r d *
          (Real.sqrt (Nat.gcd Q d)) ^ r d = (Real.sqrt Q) ^ r d := fun d hd ↦ by
      rw [← mul_zpow, ← Real.sqrt_mul (Nat.cast_nonneg _)]; congr 2
      have hmul := gcd_mul_gcd_atkinLehnerDivisor hQ hd; rw [mul_comm] at hmul; exact_mod_cast hmul
    rw [Finset.prod_congr rfl hterm, finset_prod_zpow_const _ hQ_sqrt_pos.ne', hsum,
      mul_comm 2 k, zpow_mul, zpow_two, sq]
  nlinarith

/-- **Atkin–Lehner eigenvalue theorem for invariant eta quotients**: when `r` is
`atkinLehnerDivisor Q`-invariant and `∑ d ∈ N.divisors, r d = 2 * k`, `atkinLehnerNormalizer Q k`
cancels all `Real.sqrt (Nat.gcd Q d)` factors identically to `1`. -/
theorem etaQuotient_atkinLehner_eigenvalue {r : ℕ → ℤ} {N Q : ℕ} {k : ℤ} (hQ : Q ∥ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N Q M)
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k)
    (hinv : ∀ d ∈ N.divisors, r (atkinLehnerDivisor Q d) = r d) :
    TauCeti.atkinLehnerNormalizer Q k •
        (etaQuotient r N ∣[k] TauCeti.atkinLehnerGL hQ.pos hM) =
      atkinLehnerEtaEigenvalue hQ hM r • etaQuotient r N := by
  have hQ_sqrt_ne : (Real.sqrt Q : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hQ.pos)).ne'
  have hprodC : ∏ d ∈ N.divisors, ((Real.sqrt (Nat.gcd Q d) : ℂ)⁻¹) ^ r d =
      ((Real.sqrt Q : ℂ) ^ k)⁻¹ := by
    rw [show ∏ d ∈ N.divisors, ((Real.sqrt (Nat.gcd Q d) : ℂ)⁻¹) ^ r d =
        (∏ d ∈ N.divisors, (Real.sqrt (Nat.gcd Q d) : ℂ) ^ r d)⁻¹ by
      rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun d _ ↦ inv_zpow _ _]
    congr 1; exact_mod_cast prod_sqrt_gcd_eq_sqrt_zpow hQ hsum hinv
  have hscalar : TauCeti.atkinLehnerNormalizer Q k * (Q : ℂ) ^ (k - 1) *
      (∏ d ∈ N.divisors, ((Real.sqrt (Nat.gcd Q d) : ℂ)⁻¹) ^ r d) = 1 := by
    rw [hprodC, TauCeti.atkinLehnerNormalizer_def, TauCeti.natCast_eq_ofReal_sqrt_zpow_two Q,
      ← zpow_mul, ← zpow_add₀ hQ_sqrt_ne, ← zpow_neg, ← zpow_add₀ hQ_sqrt_ne,
      show 2 - k + 2 * (k - 1) + -k = 0 by ring, zpow_zero]
  have heta_eq : etaQuotient (fun d ↦ r (atkinLehnerDivisor Q d)) N = etaQuotient r N := by
    ext τ; rw [etaQuotient_def, etaQuotient_def]
    exact Finset.prod_congr rfl fun d hd ↦ by rw [hinv d hd]
  ext τ
  simp only [Pi.smul_apply, smul_eq_mul,
    etaQuotient_slash_atkinLehnerGL_etaMultiplier hsum hQ hM τ, heta_eq]
  linear_combination (atkinLehnerEtaEigenvalue hQ hM r * etaQuotient r N τ) * hscalar

/-- Normalized Fricke involution on Fricke-palindromic eta quotients. -/
theorem normalized_etaQuotient_frickeInvolution {r : ℕ → ℤ} {N : ℕ} [NeZero N] {k : ℤ}
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k)
    (hinv : ∀ d ∈ N.divisors, r (N / d) = r d) :
    TauCeti.atkinLehnerNormalizer N k •
        (etaQuotient r N ∣[k]
          TauCeti.atkinLehnerGL (NeZero.pos N) (TauCeti.isAtkinLehnerMatrix_fricke (N := N))) =
      ModularForm.etaMultiplier ModularGroup.S ^ (2 * k) • etaQuotient r N := by
  have hQ : N ∥ N := TauCeti.Nat.isExactDivisor_self (NeZero.ne N)
  have hinv' : ∀ d ∈ N.divisors, r (atkinLehnerDivisor N d) = r d := fun d hd ↦ by
    rw [atkinLehnerDivisor_self (Nat.dvd_of_mem_divisors hd)]; exact hinv d hd
  rw [etaQuotient_atkinLehner_eigenvalue hQ (TauCeti.isAtkinLehnerMatrix_fricke (N := N))
    hsum hinv', atkinLehnerEtaEigenvalue_fricke hsum, etaMultiplier_S_zpow_two_mul]

/-- For any `Γ₀(N)`-invariant eta quotient of weight `k`, the eigenvalue squares to `1`. -/
theorem atkinLehnerEtaEigenvalue_sq_eq_one {r : ℕ → ℤ} {N Q : ℕ} {k : ℤ} (hQ : Q ∥ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N Q M)
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k)
    (hΓ : ∀ γ ∈ (Gamma0 N).map (mapGL ℝ), etaQuotient r N ∣[k] γ = etaQuotient r N)
    (hinv : ∀ d ∈ N.divisors, r (atkinLehnerDivisor Q d) = r d) :
    atkinLehnerEtaEigenvalue hQ hM r ^ 2 = 1 := by
  set f := etaQuotient r N; set W := TauCeti.atkinLehnerGL hQ.pos hM
  set c := TauCeti.atkinLehnerNormalizer Q k; set lam := atkinLehnerEtaEigenvalue hQ hM r
  have hWpos := TauCeti.val_det_atkinLehnerGL_pos hQ.pos hM
  have heig : c • (f ∣[k] W) = lam • f := etaQuotient_atkinLehner_eigenvalue hQ hM hsum hinv
  have h1 : c • ((c • (f ∣[k] W)) ∣[k] W) = f := by
    rw [ModularForm.smul_slash_of_det_pos k hWpos,
      TauCeti.slash_atkinLehnerGL_slash_atkinLehnerGL hQ.pos hM f hΓ, smul_smul, smul_smul, ← sq,
      TauCeti.atkinLehnerNormalizer_sq_mul hQ.ne_zero k, one_smul]
  have h2 : c • ((c • (f ∣[k] W)) ∣[k] W) = lam ^ 2 • f := by
    rw [heig, ModularForm.smul_slash_of_det_pos k hWpos, smul_comm c lam, heig, smul_smul, sq]
  let τ : ℍ := ⟨Complex.I, by simp⟩
  have h4 := congrFun (h2.symm.trans h1) τ
  simp only [Pi.smul_apply, smul_eq_mul] at h4
  exact mul_right_cancel₀ (etaQuotient_ne_zero r N τ) (by rw [h4, one_mul])

/-- For any `Γ₀(N)`-invariant eta quotient of weight `k`, the eigenvalue is `1` or `-1`. -/
theorem atkinLehnerEtaEigenvalue_eq_one_or_neg_one {r : ℕ → ℤ} {N Q : ℕ} {k : ℤ}
    (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N Q M)
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k)
    (hΓ : ∀ γ ∈ (Gamma0 N).map (mapGL ℝ), etaQuotient r N ∣[k] γ = etaQuotient r N)
    (hinv : ∀ d ∈ N.divisors, r (atkinLehnerDivisor Q d) = r d) :
    atkinLehnerEtaEigenvalue hQ hM r = 1 ∨ atkinLehnerEtaEigenvalue hQ hM r = -1 :=
  sq_eq_one_iff.mp (atkinLehnerEtaEigenvalue_sq_eq_one hQ hM hsum hΓ hinv)

/-- Independence of `atkinLehnerEtaEigenvalue` from the choice of Atkin–Lehner matrix `M`. -/
theorem atkinLehnerEtaEigenvalue_congr {r : ℕ → ℤ} {N Q : ℕ} {k : ℤ} (hQ : Q ∥ N)
    {M M' : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N Q M)
    (hM' : TauCeti.IsAtkinLehnerMatrix N Q M')
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k)
    (hΓ : ∀ γ ∈ (Gamma0 N).map (mapGL ℝ), etaQuotient r N ∣[k] γ = etaQuotient r N)
    (hinv : ∀ d ∈ N.divisors, r (atkinLehnerDivisor Q d) = r d) :
    atkinLehnerEtaEigenvalue hQ hM r = atkinLehnerEtaEigenvalue hQ hM' r := by
  obtain ⟨γ, hγ, hMM'⟩ := hM.exists_mem_Gamma0_eq_mul_left hQ.ne_zero hQ.dvd hM'
  have hGL : TauCeti.atkinLehnerGL hQ.pos hM' = mapGL ℝ γ * TauCeti.atkinLehnerGL hQ.pos hM := by
    apply Units.ext; ext i j
    simp only [Matrix.GeneralLinearGroup.coe_mul, TauCeti.coe_atkinLehnerGL, hMM',
      Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]; rfl
  have he2 := etaQuotient_atkinLehner_eigenvalue hQ hM' hsum hinv
  rw [hGL, SlashAction.slash_mul, hΓ _ ⟨γ, hγ, rfl⟩,
    etaQuotient_atkinLehner_eigenvalue hQ hM hsum hinv] at he2
  let τ : ℍ := ⟨Complex.I, by simp⟩
  have hτ := congrFun he2 τ; simp only [Pi.smul_apply, smul_eq_mul] at hτ
  exact mul_right_cancel₀ (etaQuotient_ne_zero r N τ) hτ

/-- Bundled `ModularForm` version of `etaQuotient_atkinLehner_eigenvalue`. -/
theorem normalizedAtkinLehnerOperator_etaQuotient_eigenvalue {r : ℕ → ℤ} {N Q : ℕ}
    {k : ℤ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M)
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k)
    (hinv : ∀ d ∈ N.divisors, r (atkinLehnerDivisor Q d) = r d)
    (F : ModularForm ((Gamma0 N).map (mapGL ℝ)) k)
    (hF : (⇑F : ℍ → ℂ) = etaQuotient r N) :
    hQ.normalizedAtkinLehnerOperator k F = atkinLehnerEtaEigenvalue hQ hM r • F ∧
      (atkinLehnerEtaEigenvalue hQ hM r = 1 ∨ atkinLehnerEtaEigenvalue hQ hM r = -1) := by
  have hΓ : ∀ γ ∈ (Gamma0 N).map (mapGL ℝ), etaQuotient r N ∣[k] γ = etaQuotient r N := fun γ hγ ↦
    by rw [← hF]; exact F.slash_action_eq' γ hγ
  refine ⟨?_, atkinLehnerEtaEigenvalue_eq_one_or_neg_one hQ hM hsum hΓ hinv⟩
  ext τ
  rw [congrFun (hQ.coe_normalizedAtkinLehnerOperator k F) τ, hF,
    congrFun (etaQuotient_atkinLehner_eigenvalue hQ
      (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix hQ) hsum hinv) τ,
    atkinLehnerEtaEigenvalue_congr hQ (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix hQ)
      hM hsum hΓ hinv]
  simp [hF]

/-- Bundled `CuspForm` version of `etaQuotient_atkinLehner_eigenvalue`. -/
theorem normalizedAtkinLehnerOperatorCusp_etaQuotient_eigenvalue {r : ℕ → ℤ} {N Q : ℕ}
    {k : ℤ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M)
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k)
    (hinv : ∀ d ∈ N.divisors, r (atkinLehnerDivisor Q d) = r d)
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (hF : (⇑F : ℍ → ℂ) = etaQuotient r N) :
    hQ.normalizedAtkinLehnerOperatorCusp k F = atkinLehnerEtaEigenvalue hQ hM r • F ∧
      (atkinLehnerEtaEigenvalue hQ hM r = 1 ∨ atkinLehnerEtaEigenvalue hQ hM r = -1) := by
  have hΓ : ∀ γ ∈ (Gamma0 N).map (mapGL ℝ), etaQuotient r N ∣[k] γ = etaQuotient r N := fun γ hγ ↦
    by rw [← hF]; exact F.slash_action_eq' γ hγ
  refine ⟨?_, atkinLehnerEtaEigenvalue_eq_one_or_neg_one hQ hM hsum hΓ hinv⟩
  ext τ
  rw [congrFun (hQ.coe_normalizedAtkinLehnerOperatorCusp k F) τ, hF,
    congrFun (etaQuotient_atkinLehner_eigenvalue hQ
      (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix hQ) hsum hinv) τ,
    atkinLehnerEtaEigenvalue_congr hQ (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix hQ)
      hM hsum hΓ hinv]
  simp [hF]

/-! ### 4. Level-One Discriminant Specialization and Concrete Examples -/

/-- Level-`1` identification `etaQuotient (fun _ ↦ 24) 1 = ModularForm.discriminant`. -/
@[simp]
theorem etaQuotient_levelOne_twentyFour_eq_discriminant :
    etaQuotient (fun _ ↦ 24) 1 = ModularForm.discriminant := by
  ext τ; rw [etaQuotient_def, ModularForm.discriminant]; simp

private noncomputable def levelOneDiscCusp : CuspForm ((Gamma0 1).map (mapGL ℝ)) 12 where
  toFun := CuspForm.discriminant
  slash_action_eq' := fun _ ⟨γ, _, hγ⟩ ↦ hγ ▸ CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩
  holo' := CuspForm.discriminant.holo'
  zero_at_cusps' := fun hc ↦
    CuspForm.discriminant.zero_at_cusps' (hc.mono (Subgroup.map_le_range (mapGL ℝ) (Gamma0 1)))

private lemma coe_levelOneDiscCusp : (⇑levelOneDiscCusp : ℍ → ℂ) = ModularForm.discriminant :=
  CuspForm.coe_discriminant

/-- **Level-`1` weight-`12` Ramanujan discriminant witness** (`Δ = η^{24}`). -/
private theorem ramanujanDelta_frickeEta_witness :
    CuspForm.discriminant ≠ 0 ∧
      etaQuotient (fun _ ↦ 24) 1 = ModularForm.discriminant ∧
      IsNewmanEtaQuotient (fun _ ↦ 24) 1 12 ∧
      IsSquare (etaQuotientDisc (fun _ ↦ 24) 1 12) ∧
      ModularForm.etaMultiplier ModularGroup.S ^ 24 = 1 ∧
      TauCeti.atkinLehnerNormalizer 1 12 = 1 ∧
      (ModularForm.discriminant ∣[(12 : ℤ)]
        TauCeti.atkinLehnerGL one_pos (TauCeti.isAtkinLehnerMatrix_fricke (N := 1))) =
        ModularForm.discriminant ∧
      ∃ F : CuspForm ((Gamma0 1).map (mapGL ℝ)) 12,
        F ≠ 0 ∧ (⇑F : ℍ → ℂ) = ModularForm.discriminant ∧
          (TauCeti.Nat.isExactDivisor_self one_ne_zero).normalizedAtkinLehnerOperatorCusp 12 F =
            F := by
  let τI : ℍ := ⟨Complex.I, by simp⟩
  have hdisc_ne : CuspForm.discriminant ≠ 0 := fun h0 ↦
    ModularForm.discriminant_ne_zero τI
      (by simpa [CuspForm.coe_discriminant] using congrArg (fun f : CuspForm 𝒮ℒ 12 ↦ f τI) h0)
  have hNew : IsNewmanEtaQuotient (fun _ ↦ 24) 1 12 :=
    ⟨one_ne_zero, by decide, by decide, by decide⟩
  have hsq : IsSquare (etaQuotientDisc (fun _ ↦ 24) 1 12) :=
    ⟨1, by rw [etaQuotientDisc_def]; decide⟩
  have hS24 := ModularForm.etaMultiplier_pow_24 ModularGroup.S
  have hnorm1 := TauCeti.atkinLehnerNormalizer_one 12
  have hslash : (ModularForm.discriminant ∣[(12 : ℤ)]
      TauCeti.atkinLehnerGL one_pos (TauCeti.isAtkinLehnerMatrix_fricke (N := 1))) =
      ModularForm.discriminant := by
    have hfr := normalized_etaQuotient_frickeInvolution (N := 1) (r := fun _ ↦ 24) (k := 12)
      hNew.sum_eq (fun _ _ ↦ rfl)
    rw [etaQuotient_levelOne_twentyFour_eq_discriminant, hnorm1, one_smul] at hfr
    rwa [show ModularForm.etaMultiplier ModularGroup.S ^ (2 * (12 : ℤ)) = 1 by simpa using hS24,
      one_smul] at hfr
  have hF_ne : levelOneDiscCusp ≠ 0 := fun h0 ↦
    ModularForm.discriminant_ne_zero τI
      (by simpa [coe_levelOneDiscCusp] using
        congrArg (fun f : CuspForm ((Gamma0 1).map (mapGL ℝ)) 12 ↦ f τI) h0)
  have hact := (normalizedAtkinLehnerOperatorCusp_etaQuotient_eigenvalue
    (TauCeti.Nat.isExactDivisor_self one_ne_zero) (TauCeti.isAtkinLehnerMatrix_fricke (N := 1))
    hNew.sum_eq (fun _ _ ↦ rfl) levelOneDiscCusp
    (coe_levelOneDiscCusp.trans etaQuotient_levelOne_twentyFour_eq_discriminant.symm)).1
  have heig : atkinLehnerEtaEigenvalue (TauCeti.Nat.isExactDivisor_self one_ne_zero)
      (TauCeti.isAtkinLehnerMatrix_fricke (N := 1)) (fun _ ↦ 24) = 1 := by
    rw [atkinLehnerEtaEigenvalue_fricke hNew.sum_eq,
      show (-I) ^ (12 : ℤ) = ((-I) ^ 4) ^ (3 : ℕ) by norm_num,
      show (-I) ^ 4 = I ^ 4 by ring, I_pow_four, one_pow]
  rw [heig, one_smul] at hact
  exact ⟨hdisc_ne, etaQuotient_levelOne_twentyFour_eq_discriminant, hNew, hsq, hS24, hnorm1,
    hslash, ⟨levelOneDiscCusp, hF_ne, coe_levelOneDiscCusp, hact⟩⟩

/-- Every weight-`12` level-`1` cusp form is fixed by the level-`1` Fricke involution. -/
theorem levelOne_weightTwelve_cuspForm_slash_fricke (f : CuspForm 𝒮ℒ 12) :
    (⇑f ∣[(12 : ℤ)]
      TauCeti.atkinLehnerGL one_pos (TauCeti.isAtkinLehnerMatrix_fricke (N := 1))) = ⇑f := by
  obtain ⟨c, rfl⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve f
  have hWpos := TauCeti.val_det_atkinLehnerGL_pos one_pos
    (TauCeti.isAtkinLehnerMatrix_fricke (N := 1))
  have hcoe : (⇑(c • CuspForm.discriminant) : ℍ → ℂ) = c • ModularForm.discriminant := by
    ext τ; simp [CuspForm.coe_discriminant]
  rw [hcoe, ModularForm.smul_slash_of_det_pos 12 hWpos,
    ramanujanDelta_frickeEta_witness.2.2.2.2.2.2.1]

private lemma jacobiSym_sq_eq_one_of_isCoprime {a b : ℤ} (hcop : IsCoprime a b) :
    jacobiSym a b.natAbs ^ 2 = 1 := by
  have hgcd : Int.gcd a (b.natAbs : ℤ) = 1 := by
    have h1 : Int.gcd a b = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
    change a.natAbs.gcd (b.natAbs : ℤ).natAbs = 1; rwa [Int.natAbs_natCast]
  have hne : jacobiSym a b.natAbs ≠ 0 := by
    rw [ne_eq, jacobiSym.eq_zero_iff]; push Not; intro _; exact hgcd
  rcases jacobiSym.trichotomy a b.natAbs with h0 | h1 | hm1
  · exact absurd h0 hne
  · simp [h1]
  · simp [hm1]

private lemma etaMultiplier_pow_eight_eq_exp (M : SL(2, ℤ)) :
    ModularForm.etaMultiplier M ^ 8 =
      Complex.exp (2 * π * I / 3 *
        (((M 0 0 + M 1 1) * M 1 0 - M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1) : ℤ) : ℂ)) := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have hcop : IsCoprime (M 1 1) (M 1 0) := ⟨M 0 0, -M 0 1, by linarith⟩
  have hsq_exp : ∀ (s E R : ℤ), s ^ 2 = 1 → (3 : ℤ) ∣ R →
      ((s : ℂ) * Complex.exp (π * I / 12 * ((E + R : ℤ) : ℂ))) ^ 8 =
        Complex.exp (2 * π * I / 3 * (E : ℂ)) := by
    intro s E R hs hR; obtain ⟨m, rfl⟩ := hR
    rw [mul_pow, ← Int.cast_pow, show (8 : ℕ) = 2 * 4 by decide, pow_mul, hs, one_pow,
      Int.cast_one, one_mul, ← Complex.exp_nat_mul,
      show (8 : ℕ) * (π * I / 12 * ((E + 3 * m : ℤ) : ℂ)) =
        2 * π * I / 3 * (E : ℂ) + (m : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [ModularForm.etaMultiplier_def]
  split_ifs with hodd
  · rw [show (M 0 0 + M 1 1) * M 1 0 - M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1) - 3 * M 1 0 =
        ((M 0 0 + M 1 1) * M 1 0 - M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1)) + (-3 * M 1 0) by ring]
    exact hsq_exp _ _ _
      (by rw [ModularForm.jacobiStar_def]; exact jacobiSym_sq_eq_one_of_isCoprime hcop)
      ⟨-M 1 0, by ring⟩
  · have hjsq : ModularForm.jacobiSub (M 1 0) (M 1 1) ^ 2 = 1 := by
      rw [ModularForm.jacobiSub_def, mul_pow, jacobiSym_sq_eq_one_of_isCoprime hcop.symm, one_mul]
      split_ifs <;> norm_num
    rw [show (M 0 0 + M 1 1) * M 1 0 - M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1) +
        3 * M 1 1 - 3 - 3 * M 1 0 * M 1 1 =
        ((M 0 0 + M 1 1) * M 1 0 - M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1)) +
        (3 * (M 1 1 - 1 - M 1 0 * M 1 1)) by ring]
    exact hsq_exp _ _ _ hjsq ⟨M 1 1 - 1 - M 1 0 * M 1 1, by ring⟩

private lemma etaQuotient_levelTwo_weightEight_slash_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 2) :
    etaQuotient (fun _ ↦ 8) 2 ∣[(8 : ℤ)] γ = etaQuotient (fun _ ↦ 8) 2 := by
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
  obtain ⟨c', hc'⟩ : (2 : ℤ) ∣ γ 1 0 := by simpa using (CongruenceSubgroup.mem_Gamma0_iff_dvd).mp hγ
  let γ₂ : SL(2, ℤ) := ⟨!![γ 0 0, 2 * γ 0 1; c', γ 1 1], by
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.det_coe; rwa [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two_of]; linear_combination hdet + γ 0 1 * hc'⟩
  have hmult : ModularForm.etaMultiplier γ ^ 8 * ModularForm.etaMultiplier γ₂ ^ 8 = 1 := by
    rw [etaMultiplier_pow_eight_eq_exp γ, etaMultiplier_pow_eight_eq_exp γ₂, ← Complex.exp_add,
      ← mul_add]
    change Complex.exp (2 * π * I / 3 *
      ((((γ 0 0 + γ 1 1) * γ 1 0 - γ 0 1 * γ 1 1 * (γ 1 0 ^ 2 - 1) : ℤ) : ℂ) +
       (((γ 0 0 + γ 1 1) * c' - (2 * γ 0 1) * γ 1 1 * (c' ^ 2 - 1) : ℤ) : ℂ))) = 1
    rw [hc']
    set m : ℤ := (γ 0 0 + γ 1 1) * c' - γ 0 1 * γ 1 1 * (2 * c' ^ 2 - 1)
    rw [show (((γ 0 0 + γ 1 1) * (2 * c') - γ 0 1 * γ 1 1 * ((2 * c') ^ 2 - 1) : ℤ) : ℂ) +
        (((γ 0 0 + γ 1 1) * c' - 2 * γ 0 1 * γ 1 1 * (c' ^ 2 - 1) : ℤ) : ℂ) = 3 * (m : ℂ) by
          push_cast [m]; ring,
      show 2 * π * I / 3 * (3 * (m : ℂ)) = (m : ℂ) * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
  ext τ
  have hdet : ∀ g : SL(2, ℤ), 0 < ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := fun g ↦ by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  let τ2 : ℍ := ⟨(2 : ℂ) * (τ : ℂ), im_nat_mul_pos two_pos τ⟩
  have hden2 : UpperHalfPlane.denom γ₂ τ2 = UpperHalfPlane.denom γ τ := by
    simp only [UpperHalfPlane.denom, coe_SL_entry_C, τ2]
    change (c' : ℂ) * ((2 : ℂ) * (τ : ℂ)) + (γ 1 1 : ℂ) = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)
    rw [hc']; push_cast; ring
  have hsmul2 : (2 : ℂ) * ((γ • τ : ℍ) : ℂ) = ((γ₂ • τ2 : ℍ) : ℂ) := by
    rw [show γ • τ = (γ : GL (Fin 2) ℝ) • τ from rfl, UpperHalfPlane.coe_smul_of_det_pos (hdet γ),
      show γ₂ • τ2 = (γ₂ : GL (Fin 2) ℝ) • τ2 from rfl,
      UpperHalfPlane.coe_smul_of_det_pos (hdet γ₂), hden2, mul_div_assoc']
    congr 1; simp only [UpperHalfPlane.num, coe_SL_entry_C, τ2]
    change (2 : ℂ) * ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) =
      (γ 0 0 : ℂ) * ((2 : ℂ) * (τ : ℂ)) + (((2 * γ 0 1 : ℤ) : ℂ))
    push_cast; ring
  have hη2 := ModularForm.eta_smul_eq_etaMultiplier γ₂ τ2; rw [hden2] at hη2
  have hsq8 : Complex.sqrt (UpperHalfPlane.denom γ τ) ^ 8 = UpperHalfPlane.denom γ τ ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Complex.sq_sqrt]
  rw [ModularForm.SL_slash_apply, etaQuotient_def, etaQuotient_def, hdiv2]
  simp only [Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_one, one_mul, Nat.cast_ofNat,
    zpow_ofNat]
  rw [ModularForm.eta_smul_eq_etaMultiplier γ τ, hsmul2, hη2, mul_pow, mul_pow, mul_pow, mul_pow,
    hsq8]
  have hden8 : UpperHalfPlane.denom γ τ ^ 4 * UpperHalfPlane.denom γ τ ^ 4 *
      UpperHalfPlane.denom γ τ ^ (-(8 : ℤ)) = 1 := by
    rw [show UpperHalfPlane.denom γ τ ^ 4 * UpperHalfPlane.denom γ τ ^ 4 =
        UpperHalfPlane.denom γ τ ^ (8 : ℤ) by rw [zpow_ofNat]; ring,
      ← zpow_add₀ (UpperHalfPlane.denom_ne_zero γ τ), add_neg_cancel, zpow_zero]
  linear_combination (η (τ : ℂ) ^ 8 * η ((2 : ℂ) * (τ : ℂ)) ^ 8) *
    (UpperHalfPlane.denom γ τ ^ 4 * UpperHalfPlane.denom γ τ ^ 4 *
      UpperHalfPlane.denom γ τ ^ (-(8 : ℤ)) * hmult + hden8)

private lemma norm_eta_le_of_im_large (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, ∀ z : ℍ, A ≤ z.im → ‖η (z : ℂ)‖ ≤ ε := by
  obtain ⟨A, hA⟩ := UpperHalfPlane.isZeroAtImInfty_iff.mp ModularForm.discriminant_isZeroAtImInfty
    (ε ^ 24) (pow_pos hε 24)
  refine ⟨A, fun z hz ↦ ?_⟩
  have h1 : ‖η (z : ℂ)‖ ^ 24 ≤ ε ^ 24 := by
    have h2 := hA z hz; rw [ModularForm.discriminant, norm_pow] at h2; exact h2
  have hpow := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) 24) h1 (by positivity : (0 : ℝ) ≤ 24⁻¹)
  rw [← Real.rpow_natCast ‖η (z : ℂ)‖ 24, ← Real.rpow_natCast ε 24,
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hε.le] at hpow
  norm_num at hpow; exact hpow

private lemma norm_mul_pow_eight_le {x y ε : ℝ} (hε : 0 < ε) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx1 : x ≤ 1) (hxε : x ≤ ε) (hy1 : y ≤ 1) : x ^ 8 * y ^ 8 ≤ ε := by
  have hp1 : x ^ 8 ≤ ε := by
    simpa [pow_succ] using mul_le_mul (pow_le_pow_left₀ hx0 hx1 7) hxε hx0 (by positivity)
  simpa using mul_le_mul hp1 (pow_le_pow_left₀ hy0 hy1 8) (by positivity) hε.le

private lemma etaQuotient_levelTwo_weightEight_slash_S (z : ℍ) :
    (etaQuotient (fun _ ↦ 8) 2 ∣[(8 : ℤ)] ModularGroup.S) z =
      (1 / 16 : ℂ) * η (z : ℂ) ^ 8 * η ((z : ℂ) / 2) ^ 8 := by
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
  have hdenS : UpperHalfPlane.denom ModularGroup.S z = (z : ℂ) := by
    simp [UpperHalfPlane.denom, ModularGroup.S]
  let z2 : ℍ := ⟨(z : ℂ) / 2, by rw [Complex.div_ofNat_im]; exact half_pos z.im_pos⟩
  have h2S : (2 : ℂ) * ((ModularGroup.S • z : ℍ) : ℂ) = ((ModularGroup.S • z2 : ℍ) : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.modular_S_smul]
    change (2 : ℂ) * (-(z : ℂ))⁻¹ = (-((z : ℂ) / 2))⁻¹; field_simp [z.ne_zero]
  have hη2 : η ((ModularGroup.S • z2 : ℍ) : ℂ) =
      ModularForm.etaMultiplier ModularGroup.S * Complex.sqrt ((z : ℂ) / 2) * η ((z : ℂ) / 2) := by
    simpa [UpperHalfPlane.denom, ModularGroup.S, z2] using
      ModularForm.eta_smul_eq_etaMultiplier ModularGroup.S z2
  have hS8 : ModularForm.etaMultiplier ModularGroup.S ^ 8 = 1 := by
    have h := etaMultiplier_S_zpow_two_mul 4
    have hI4 : (-I) ^ (4 : ℤ) = (1 : ℂ) := by
      change (-I) ^ (4 : ℕ) = 1; rw [show (-I) ^ 4 = I ^ 4 by ring, I_pow_four]
    rw [hI4] at h; exact_mod_cast h
  have hsqz : Complex.sqrt (z : ℂ) ^ 8 = (z : ℂ) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Complex.sq_sqrt]
  have hsqz2 : Complex.sqrt ((z : ℂ) / 2) ^ 8 = (1 / 16 : ℂ) * (z : ℂ) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Complex.sq_sqrt]; ring
  rw [ModularForm.SL_slash_apply, etaQuotient_def, hdiv2, hdenS]
  simp only [Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_one, one_mul, Nat.cast_ofNat,
    zpow_ofNat]
  rw [ModularForm.eta_smul_eq_etaMultiplier ModularGroup.S z, hdenS, h2S, hη2, mul_pow, mul_pow,
    mul_pow, mul_pow, hS8, hsqz, hsqz2]
  have hz8 : (z : ℂ) ^ 4 * (z : ℂ) ^ 4 * (z : ℂ) ^ (-(8 : ℤ)) = 1 := by
    rw [show (z : ℂ) ^ 4 * (z : ℂ) ^ 4 = (z : ℂ) ^ (8 : ℤ) by rw [zpow_ofNat]; ring,
      ← zpow_add₀ z.ne_zero, add_neg_cancel, zpow_zero]
  linear_combination (1 / 16 : ℂ) * η (z : ℂ) ^ 8 * η ((z : ℂ) / 2) ^ 8 * hz8

private lemma etaQuotient_levelTwo_weightEight_isZeroAt {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    c.IsZeroAt (etaQuotient (fun _ ↦ 8) 2) 8 := by
  rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]; intro γ _
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
  rw [UpperHalfPlane.isZeroAtImInfty_iff]; intro ε hε
  obtain ⟨A, hA⟩ := norm_eta_le_of_im_large (min 1 ε) (lt_min one_pos hε)
  by_cases h2 : (2 : ℤ) ∣ γ 1 0
  · rw [etaQuotient_levelTwo_weightEight_slash_Gamma0
      (CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr (by simpa using h2))]
    refine ⟨max A 0, fun z hz ↦ ?_⟩
    have h1 := hA z ((le_max_left A 0).trans hz)
    have h2' := hA ⟨(2 : ℂ) * (z : ℂ), im_nat_mul_pos two_pos z⟩
      (by have : (⟨(2 : ℂ) * (z : ℂ), im_nat_mul_pos two_pos z⟩ : ℍ).im = 2 * z.im := by
            simp [Complex.mul_im]
          linarith [le_max_left A 0, le_max_right A 0])
    rw [etaQuotient_def, hdiv2]
    simp only [Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_one, one_mul, Nat.cast_ofNat,
      zpow_ofNat, norm_mul, norm_pow]
    exact norm_mul_pow_eight_le hε (norm_nonneg _) (norm_nonneg _)
      (h1.trans (min_le_left _ _)) (h1.trans (min_le_right _ _)) (h2'.trans (min_le_left _ _))
  · let m : ℤ := if (2 : ℤ) ∣ γ 1 1 then 0 else 1
    let δ : SL(2, ℤ) := γ * ModularGroup.T ^ m * ModularGroup.S
    have hδ_mem : δ ∈ Gamma0 2 := by
      rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
      have hδ10 : δ 1 0 = γ 1 0 * m + γ 1 1 := by
        simp only [δ, m]; split_ifs <;> simp [ModularGroup.S, ModularGroup.T, Matrix.mul_apply]
      rw [hδ10]; simp only [m]; split_ifs with hd2
      · simpa using hd2
      · omega
    have hSinv : ModularGroup.S⁻¹ = -ModularGroup.S := inv_eq_of_mul_eq_one_right <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]
    set Tm : SL(2, ℤ) := ModularGroup.T ^ (-m)
    have hγ_eq : γ = δ * (-ModularGroup.S) * Tm := by
      simp only [δ, Tm, ← hSinv, mul_assoc, mul_inv_cancel_left, ← zpow_add, add_neg_cancel,
        zpow_zero, mul_one]
    refine ⟨max (2 * A) 0, fun z hz ↦ ?_⟩
    set w : ℍ := Tm • z
    have hdenT : UpperHalfPlane.denom Tm z = 1 := by
      rw [UpperHalfPlane.denom, coe_SL_entry_C, coe_SL_entry_C]
      have hT : (Tm : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -m; 0, 1] := ModularGroup.coe_T_zpow (-m)
      simp [hT]
    have hγ_val : (etaQuotient (fun _ ↦ 8) 2 ∣[(8 : ℤ)] γ) z =
        (1 / 16 : ℂ) * η (w : ℂ) ^ 8 * η ((w : ℂ) / 2) ^ 8 := by
      rw [hγ_eq, SlashAction.slash_mul, SlashAction.slash_mul,
        etaQuotient_levelTwo_weightEight_slash_Gamma0 hδ_mem, TauCeti.ModularForm.SL_slash_neg,
        show (-1 : ℂ) ^ (8 : ℤ) = 1 by norm_num, one_smul, ModularForm.SL_slash_apply,
        etaQuotient_levelTwo_weightEight_slash_S, hdenT, one_zpow, mul_one]
    have hw_im : w.im = z.im := by
      rw [show w = ((-m : ℤ) : ℝ) +ᵥ z by simpa [w,
        Tm] using UpperHalfPlane.modular_T_zpow_smul z (-m)]
      simp
    let w2 : ℍ := ⟨(w : ℂ) / 2, by rw [Complex.div_ofNat_im]; exact half_pos w.im_pos⟩
    have h1 := hA w (by linarith [le_max_left (2 * A) 0, le_max_right (2 * A) 0])
    have h2' := hA w2 (by
      have : w2.im = z.im / 2 := by simp [w2, Complex.div_ofNat_im, hw_im]
      linarith [le_max_left (2 * A) 0])
    rw [hγ_val, norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
    simpa using mul_le_mul (by norm_num : ‖(1 / 16 : ℂ)‖ ≤ 1)
      (norm_mul_pow_eight_le hε (norm_nonneg _) (norm_nonneg _)
        (h1.trans (min_le_left _ _)) (h1.trans (min_le_right _ _)) (h2'.trans (min_le_left _ _)))
      (by positivity) zero_le_one

private noncomputable def levelTwoWeightEightCusp : CuspForm ((Gamma0 2).map (mapGL ℝ)) 8 where
  toFun := etaQuotient (fun _ ↦ 8) 2
  slash_action_eq' :=
    fun _ ⟨_, hγ, hγ'⟩ ↦ hγ' ▸ etaQuotient_levelTwo_weightEight_slash_Gamma0 hγ
  holo' := etaQuotient_mdifferentiable (fun _ ↦ 8) 2
  zero_at_cusps' := fun hc ↦
    etaQuotient_levelTwo_weightEight_isZeroAt (hc.mono (Subgroup.map_le_range (mapGL ℝ) (Gamma0 2)))

private lemma coe_levelTwoWeightEightCusp :
    (⇑levelTwoWeightEightCusp : ℍ → ℂ) = etaQuotient (fun _ ↦ 8) 2 := rfl

-- **Level-`2` weight-`8` cuspidal eta-quotient example** (`η(τ)^8 η(2τ)^8`).
example :
    IsNewmanEtaQuotient (fun _ ↦ 8) 2 8 ∧
      IsSquare (etaQuotientDisc (fun _ ↦ 8) 2 8) ∧
      atkinLehnerEtaEigenvalue (TauCeti.Nat.isExactDivisor_self (by decide : (2 : ℕ) ≠ 0))
        (TauCeti.isAtkinLehnerMatrix_fricke (N := 2)) (fun _ ↦ 8) = 1 ∧
      ∃ F : CuspForm ((Gamma0 2).map (mapGL ℝ)) 8,
        F ≠ 0 ∧ (⇑F : ℍ → ℂ) = etaQuotient (fun _ ↦ 8) 2 ∧
          (TauCeti.Nat.isExactDivisor_self
            (by decide : (2 : ℕ) ≠ 0)).normalizedAtkinLehnerOperatorCusp 8 F = F := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
  have hNew : IsNewmanEtaQuotient (fun _ ↦ 8) 2 8 :=
    ⟨h2, by rw [hdiv2]; decide, by rw [hdiv2]; decide, by rw [hdiv2]; decide⟩
  have hsq : IsSquare (etaQuotientDisc (fun _ ↦ 8) 2 8) :=
    ⟨1, by rw [etaQuotientDisc_def, hdiv2]; decide⟩
  have heig : atkinLehnerEtaEigenvalue (TauCeti.Nat.isExactDivisor_self h2)
      (TauCeti.isAtkinLehnerMatrix_fricke (N := 2)) (fun _ ↦ 8) = 1 := by
    rw [atkinLehnerEtaEigenvalue_fricke hNew.sum_eq,
      show (-I) ^ (8 : ℤ) = ((-I) ^ 4) ^ (2 : ℕ) by norm_num,
      show (-I) ^ 4 = I ^ 4 by ring, I_pow_four, one_pow]
  have hF_ne : levelTwoWeightEightCusp ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun f : CuspForm ((Gamma0 2).map (mapGL ℝ)) 8 ↦ f ⟨I, by simp⟩) h0
    simp [coe_levelTwoWeightEightCusp] at hval
  have hact := (normalizedAtkinLehnerOperatorCusp_etaQuotient_eigenvalue
    (TauCeti.Nat.isExactDivisor_self h2) (TauCeti.isAtkinLehnerMatrix_fricke (N := 2))
    hNew.sum_eq (fun _ _ ↦ rfl) levelTwoWeightEightCusp coe_levelTwoWeightEightCusp).1
  rw [heig, one_smul] at hact
  exact ⟨hNew, hsq, heig, ⟨levelTwoWeightEightCusp, hF_ne, coe_levelTwoWeightEightCusp, hact⟩⟩

-- **Level-`11` weight-`2` Fricke-eigenvalue `-1` example** (`η(τ)^2 η(11τ)^2`).
example :
    IsNewmanEtaQuotient (fun _ ↦ 2) 11 2 ∧
      IsSquare (etaQuotientDisc (fun _ ↦ 2) 11 2) ∧
      etaQuotient (fun _ ↦ 2) 11 ≠ 0 ∧
      atkinLehnerEtaEigenvalue (TauCeti.Nat.isExactDivisor_self (by decide : (11 : ℕ) ≠ 0))
        (TauCeti.isAtkinLehnerMatrix_fricke (N := 11)) (fun _ ↦ 2) = -1 ∧
      TauCeti.atkinLehnerNormalizer 11 2 •
        (etaQuotient (fun _ ↦ 2) 11 ∣[(2 : ℤ)]
          TauCeti.atkinLehnerGL (by decide : 0 < 11)
            (TauCeti.isAtkinLehnerMatrix_fricke (N := 11))) =
        (-1 : ℂ) • etaQuotient (fun _ ↦ 2) 11 := by
  have h11 : (11 : ℕ) ≠ 0 := by decide
  have hdiv11 : (11 : ℕ).divisors = {1, 11} := by decide
  have hNew : IsNewmanEtaQuotient (fun _ ↦ 2) 11 2 :=
    ⟨h11, by rw [hdiv11]; decide, by rw [hdiv11]; decide, by rw [hdiv11]; decide⟩
  have hsq : IsSquare (etaQuotientDisc (fun _ ↦ 2) 11 2) :=
    ⟨1, by rw [etaQuotientDisc_def, hdiv11]; decide⟩
  have hne : etaQuotient (fun _ ↦ 2) 11 ≠ 0 := fun h0 ↦
    etaQuotient_ne_zero (fun _ ↦ 2) 11 ⟨I, by simp⟩ (congrFun h0 ⟨I, by simp⟩)
  have heig : atkinLehnerEtaEigenvalue (TauCeti.Nat.isExactDivisor_self h11)
      (TauCeti.isAtkinLehnerMatrix_fricke (N := 11)) (fun _ ↦ 2) = -1 := by
    rw [atkinLehnerEtaEigenvalue_fricke hNew.sum_eq,
      show (-I) ^ (2 : ℤ) = (-I) ^ (2 : ℕ) from rfl, show (-I) ^ 2 = I ^ 2 by ring, I_sq]
  have hact := etaQuotient_atkinLehner_eigenvalue (TauCeti.Nat.isExactDivisor_self h11)
    (TauCeti.isAtkinLehnerMatrix_fricke (N := 11)) hNew.sum_eq (fun _ _ ↦ rfl)
  rw [heig] at hact
  exact ⟨hNew, hsq, hne, heig, hact⟩

end PaperLib.NumberTheory.AtkinLehnerEtaInterop
