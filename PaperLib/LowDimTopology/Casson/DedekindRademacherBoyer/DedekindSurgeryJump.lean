module

public import PaperLib.KnotTheory.Slice.FoxMilnor
public import PaperLib.NumberTheory.GaussSum.DedekindSum
public import TauCeti.Algebra.Polynomial.Laurent.Derivative
public import TauCeti.KnotTheory.SeifertMatrix.Polynomial.Conway

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Injective
import TauCeti.KnotTheory.Alexander
import TauCeti.KnotTheory.SeifertMatrix.Conway
import TauCeti.KnotTheory.SeifertMatrix.Polynomial.Basic

/-!
# Dedekind Sums, Rademacher Three-Term Reciprocity, Boyer–Lines Surgery Jump, and Brieskorn Spheres

This module develops the classical sawtooth Dedekind sum $s(q, p)$, proves Rademacher's three-term
reciprocity law by a purely rational finite-sum telescoping argument on the uniform grid
$\{0, \dots, abc - 1\}$, establishes the $6p$- and $12p$-denominator integrality theorems for
Dedekind sums via strong induction and Bézout's identity, and connects Dedekind sums to the
Boyer–Lines Casson–Walker rational surgery jump formula on knot Seifert matrices and to the
Lescop–Walker–Neumann–Wahl Casson invariant of Brieskorn homology spheres $\Sigma(a, b, c)$.

All theorems in this module are proved unconditionally under standard Lean axioms.

## Main declarations

All declarations below are in `PaperLib.LowDimTopology.Casson.DedekindSurgery`:

- `sawtooth`, `sawtooth_eq_periodicBernoulli`:
  the classical midpoint-regularized sawtooth function $((x))$ on $\mathbb{Q}$ and its
  identification with `Rat.periodicBernoulli 1`.
- `dedekindSawtoothSum`, `dedekindSawtoothSum_eq_gaussSum_dedekindSum`:
  the sawtooth Dedekind sum $s(q, p) = \sum_{k=1}^{p-1} ((k / p))\,((kq / p))$ and its equality
  with `GaussSum.dedekindSum q p`, together with periodicity, oddness, unit-numerator closed form,
  and modular-inverse symmetry.
- `rademacher_threeTerm_dedekindReciprocity`, `dedekindSawtoothSum_twoTerm_reciprocity`:
  Rademacher's three-term reciprocity law for pairwise coprime positive integers $a, b, c$ and
  Dedekind's two-term reciprocity law deduced as the $c = 1$ corollary.
- `exists_int_six_mul_dedekindSawtoothSum`, `exists_int_twelve_mul_dedekindSawtoothSum`,
  `den_dedekindSawtoothSum_dvd_six_mul`:
  strong-induction proof that $6 p \, s(q, p) \in \mathbb{Z}$ whenever $\gcd(q, p) = 1$,
  with immediate $12p$-integrality and denominator-divisibility corollaries.
- `cassonWalkerSurgeryJump`, `cassonWalkerSeifertSurgeryJump`,
  `cassonWalker_surgeryFormula_conwayDerivative`:
  the Boyer–Lines Casson–Walker surgery jump $(q/p)\,c_2(K) - \frac{1}{2} s(q, p)$, its
  equivalence with the second-derivative Alexander formula $(q / (2p))\,\Delta_K''(1) -
  \frac{1}{2} s(q, p)$ on even-size Seifert matrices, S-equivalence invariance, orientation
  reversal, integral surgery reduction, lens-space reciprocity, and connected-sum additivity.
- `brieskornCassonInvariant`, `brieskornCassonInvariant_mul_add_one`,
  `brieskornCassonInvariant_mul_sub_one`, `brieskornCassonInvariant_poincare`,
  `brieskornCassonInvariant_two_three_six_mul_sub_one`,
  `brieskornCassonInvariant_two_three_six_mul_add_one`:
  the Lescop–Walker–Neumann–Wahl Casson invariant for Brieskorn homology spheres $\Sigma(a, b, c)$,
  general torus-knot surgery formulas for $\Sigma(a, b, abn \pm 1)$, and exact evaluations including
  $\Sigma(2, 3, 5)$, $\Sigma(2, 3, 6n \pm 1)$, $\Sigma(2, 3, 7)$, $\Sigma(2, 3, 11)$, and
  $\Sigma(2, 5, 7)$.
-/

public section

namespace PaperLib.LowDimTopology.Casson.DedekindSurgery

open scoped BigOperators Matrix LaurentPolynomial Polynomial
open Finset

/-! ## Section 1: The Sawtooth Function and Dedekind Sum Bridge -/

/-- The classical midpoint-regularized sawtooth function `((x))` on `ℚ`: zero on integers, and
`x - ⌊x⌋ - 1 / 2` on non-integers. -/
def sawtooth (x : ℚ) : ℚ :=
  if x.den = 1 then 0 else x - ⌊x⌋ - 1 / 2

/-- Definitional expansion of `sawtooth`. -/
theorem sawtooth_def (x : ℚ) :
    sawtooth x = if x.den = 1 then 0 else x - ⌊x⌋ - 1 / 2 := by unfold sawtooth; rfl

private lemma rat_den_eq_one_iff_fract_eq_zero (x : ℚ) : x.den = 1 ↔ Int.fract x = 0 := by
  refine ⟨fun hden ↦ ?_, fun hfr ↦ ?_⟩
  · have hx : x = (x.num : ℚ) := by simpa [hden] using (Rat.num_div_den x).symm
    rw [hx, Int.fract_intCast]
  · have hx : x = (⌊x⌋ : ℚ) := by simpa [hfr] using (Int.fract_add_floor x).symm
    rw [hx]; simp

/-- The sawtooth function coincides with the first periodic Bernoulli function
`Rat.periodicBernoulli 1`. -/
theorem sawtooth_eq_periodicBernoulli (x : ℚ) : sawtooth x = Rat.periodicBernoulli 1 x := by
  rw [sawtooth_def, Rat.periodicBernoulli_one]
  by_cases h : x.den = 1
  · simp only [h, (rat_den_eq_one_iff_fract_eq_zero x).mp h, ↓reduceIte]
  · have hfr : Int.fract x ≠ 0 := fun h0 ↦ h ((rat_den_eq_one_iff_fract_eq_zero x).mpr h0)
    simp only [h, hfr, ↓reduceIte]; rfl

/-- The sawtooth function vanishes on integers. -/
@[simp] theorem sawtooth_int (z : ℤ) : sawtooth (z : ℚ) = 0 := by
  rw [sawtooth_eq_periodicBernoulli]
  exact Rat.periodicBernoulli_one_of_fract_eq_zero (Int.fract_intCast z)

/-- The sawtooth function vanishes at `0`. -/
@[simp] theorem sawtooth_zero : sawtooth 0 = 0 := by simpa using sawtooth_int 0

/-- The sawtooth function is invariant under integer shifts. -/
@[simp] theorem sawtooth_add_int (x : ℚ) (z : ℤ) : sawtooth (x + (z : ℚ)) = sawtooth x := by
  simp only [sawtooth_eq_periodicBernoulli]; exact Rat.periodicBernoulli_add_intCast 1 x z

/-- The sawtooth function is `1`-periodic. -/
@[simp] theorem sawtooth_add_one (x : ℚ) : sawtooth (x + 1) = sawtooth x := by
  simpa using sawtooth_add_int x 1

/-- The sawtooth function is odd. -/
@[simp] theorem sawtooth_neg (x : ℚ) : sawtooth (-x) = -sawtooth x := by
  simp only [sawtooth_eq_periodicBernoulli, Rat.periodicBernoulli_neg]; ring

/-- On a non-integral rational `m / p` (`0 < p`, `¬ p ∣ m`),
`sawtooth (m / p) = (m % p) / p - 1 / 2`. -/
theorem sawtooth_div_nat_of_not_dvd {m p : ℕ} (hp : 0 < p) (h : ¬ p ∣ m) :
    sawtooth ((m : ℚ) / (p : ℚ)) = ((m % p : ℕ) : ℚ) / (p : ℚ) - 1 / 2 := by
  have hmod_pos : 0 < m % p := Nat.pos_of_ne_zero fun h0 ↦ h (Nat.dvd_of_mod_eq_zero h0)
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hnat : (m : ℚ) = ((m % p : ℕ) : ℚ) + (p : ℚ) * ((m / p : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mod_add_div m p).symm
  rw [show (m : ℚ) / (p : ℚ) = ((m % p : ℕ) : ℚ) / (p : ℚ) + (((m / p : ℕ) : ℤ) : ℚ) by
      rw [hnat, add_div, mul_div_cancel_left₀ _ hpq]; norm_cast,
    sawtooth_add_int, sawtooth_eq_periodicBernoulli, Rat.periodicBernoulli_one]
  have h0 : 0 < ((m % p : ℕ) : ℚ) / (p : ℚ) := by positivity
  have h1 : ((m % p : ℕ) : ℚ) / (p : ℚ) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast Nat.mod_lt m hp
  have hfr : Int.fract (((m % p : ℕ) : ℚ) / (p : ℚ)) = ((m % p : ℕ) : ℚ) / (p : ℚ) := by
    rw [Int.fract, Int.floor_eq_zero_iff.mpr ⟨le_of_lt h0, h1⟩]; simp
  rw [hfr, ite_eq_right_iff.mpr fun habs ↦ absurd habs (ne_of_gt h0)]

/-- The classical sawtooth Dedekind sum
`s(q, p) = ∑_{k=1}^{p-1} sawtooth (k / p) * sawtooth (k * q / p)`. -/
def dedekindSawtoothSum (q : ℤ) (p : ℕ) : ℚ :=
  ∑ k ∈ Finset.Ico 1 p, sawtooth ((k : ℚ) / (p : ℚ)) * sawtooth ((k * q : ℚ) / (p : ℚ))

/-- Definitional expansion of `dedekindSawtoothSum`. -/
theorem dedekindSawtoothSum_def (q : ℤ) (p : ℕ) :
    dedekindSawtoothSum q p =
      ∑ k ∈ Finset.Ico 1 p, sawtooth ((k : ℚ) / (p : ℚ)) * sawtooth ((k * q : ℚ) / (p : ℚ)) := by
  unfold dedekindSawtoothSum; rfl

/-- The sawtooth Dedekind sum agrees with `GaussSum.dedekindSum q (p : ℤ)` for all `q : ℤ` and
`p : ℕ`. -/
theorem dedekindSawtoothSum_eq_gaussSum_dedekindSum (q : ℤ) (p : ℕ) :
    dedekindSawtoothSum q p = GaussSum.dedekindSum q (p : ℤ) := by
  cases p with
  | zero => simp [dedekindSawtoothSum_def, GaussSum.dedekindSum_zero_right]
  | succ n =>
    rw [dedekindSawtoothSum_def, GaussSum.dedekindSum_def, Int.natAbs_natCast, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    rw [show Rat.periodicBernoulli 1 (((0 : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)) = 0 by
      simp [Rat.periodicBernoulli_eval_zero], zero_mul, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [sawtooth_eq_periodicBernoulli, sawtooth_eq_periodicBernoulli, mul_comm (q : ℚ) (k : ℚ)]

/-- Boundary evaluation `s(q, 0) = 0`. -/
@[simp] theorem dedekindSawtoothSum_zero_right (q : ℤ) : dedekindSawtoothSum q 0 = 0 := by
  rw [dedekindSawtoothSum_eq_gaussSum_dedekindSum]; exact GaussSum.dedekindSum_zero_right q

/-- Boundary evaluation `s(q, 1) = 0`. -/
@[simp] theorem dedekindSawtoothSum_one_right (q : ℤ) : dedekindSawtoothSum q 1 = 0 := by
  rw [dedekindSawtoothSum_eq_gaussSum_dedekindSum]; exact GaussSum.dedekindSum_one_right q

/-- Boundary evaluation `s(0, p) = 0`. -/
@[simp] theorem dedekindSawtoothSum_zero_left (p : ℕ) : dedekindSawtoothSum 0 p = 0 := by
  rw [dedekindSawtoothSum_eq_gaussSum_dedekindSum]; exact GaussSum.dedekindSum_zero_left (p : ℤ)

/-- Diagonal evaluation `s(p, p) = 0`. -/
@[simp] theorem dedekindSawtoothSum_self (p : ℕ) : dedekindSawtoothSum (p : ℤ) p = 0 := by
  rw [dedekindSawtoothSum_eq_gaussSum_dedekindSum]; exact GaussSum.dedekindSum_self (p : ℤ)

/-- Oddness in the numerator: `s(-q, p) = -s(q, p)`. -/
@[simp] theorem dedekindSawtoothSum_neg_left (q : ℤ) (p : ℕ) :
    dedekindSawtoothSum (-q) p = -dedekindSawtoothSum q p := by
  simp only [dedekindSawtoothSum_eq_gaussSum_dedekindSum]; exact GaussSum.dedekindSum_neg_left q p

/-- Periodicity in the numerator modulo `p`: `s(q + t * p, p) = s(q, p)`. -/
theorem dedekindSawtoothSum_add_mul (q t : ℤ) (p : ℕ) :
    dedekindSawtoothSum (q + t * (p : ℤ)) p = dedekindSawtoothSum q p := by
  simp only [dedekindSawtoothSum_eq_gaussSum_dedekindSum]; exact GaussSum.dedekindSum_add_mul q t p

/-- Congruence invariance in the numerator modulo `p`. -/
theorem dedekindSawtoothSum_congr {q₁ q₂ : ℤ} {p : ℕ} (h : q₁ ≡ q₂ [ZMOD (p : ℤ)]) :
    dedekindSawtoothSum q₁ p = dedekindSawtoothSum q₂ p := by
  simp only [dedekindSawtoothSum_eq_gaussSum_dedekindSum]; exact GaussSum.dedekindSum_congr h

/-- Unit-numerator closed form `s(1, p) = (p - 1)(p - 2) / (12 p)` for `0 < p`. -/
theorem dedekindSawtoothSum_one_left {p : ℕ} (hp : 0 < p) :
    dedekindSawtoothSum 1 p = ((p : ℚ) - 1) * ((p : ℚ) - 2) / (12 * (p : ℚ)) := by
  rw [dedekindSawtoothSum_eq_gaussSum_dedekindSum]; exact GaussSum.dedekindSum_one_left hp

/-- Modular-inverse symmetry: if `q * q' ≡ 1 [ZMOD p]`, then `s(q, p) = s(q', p)`. -/
theorem dedekindSawtoothSum_inv_mod {p : ℕ} {q q' : ℤ} (h : q * q' ≡ 1 [ZMOD (p : ℤ)]) :
    dedekindSawtoothSum q p = dedekindSawtoothSum q' p := by
  simp only [dedekindSawtoothSum_eq_gaussSum_dedekindSum]
  exact GaussSum.dedekindSum_eq_of_mul_modEq_one h

/-- Exact value `s(1, 2) = 0`. -/
@[simp] theorem dedekindSawtoothSum_one_two : dedekindSawtoothSum 1 2 = 0 := by
  rw [dedekindSawtoothSum_one_left (by omega)]; norm_num

/-- Exact value `s(1, 3) = 1 / 18`. -/
@[simp] theorem dedekindSawtoothSum_one_three : dedekindSawtoothSum 1 3 = 1 / 18 := by
  rw [dedekindSawtoothSum_one_left (by omega)]; norm_num

/-- Exact value `s(1, 5) = 1 / 5`. -/
@[simp] theorem dedekindSawtoothSum_one_five : dedekindSawtoothSum 1 5 = 1 / 5 := by
  rw [dedekindSawtoothSum_one_left (by omega)]; norm_num

/-- Exact value `s(1, 6) = 5 / 18`. -/
@[simp] theorem dedekindSawtoothSum_one_six : dedekindSawtoothSum 1 6 = 5 / 18 := by
  rw [dedekindSawtoothSum_one_left (by omega)]; norm_num

/-- Exact value `s(1, 7) = 5 / 14`. -/
@[simp] theorem dedekindSawtoothSum_one_seven : dedekindSawtoothSum 1 7 = 5 / 14 := by
  rw [dedekindSawtoothSum_one_left (by omega)]; norm_num

/-! ## Section 2: Rademacher's Three-Term Reciprocity Law -/

private def gridSaw (M k : ℕ) : ℚ := ((k % M : ℕ) : ℚ) / (M : ℚ) - 1 / 2

private lemma gridSaw_zero (M : ℕ) : gridSaw M 0 = -1 / 2 := by simp [gridSaw]; ring

private lemma gridSaw_of_dvd {M k : ℕ} (h : M ∣ k) : gridSaw M k = -1 / 2 := by
  simp [gridSaw, Nat.mod_eq_zero_of_dvd h]; ring

private lemma gridSaw_add_inv {M : ℕ} (hM : 0 < M) (k : ℕ) :
    gridSaw M k + 1 / (M : ℚ) = gridSaw M (k + 1) + if M ∣ k + 1 then 1 else 0 := by
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  by_cases hdvd : M ∣ k + 1
  · have hkm : k % M = M - 1 := by
      rcases hdvd with ⟨t, ht⟩
      have htpos : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ht
      have hk : k = M * (t - 1) + (M - 1) := by
        have : M * t = M * (t - 1) + M := by rw [← Nat.mul_add_one, Nat.sub_add_cancel htpos]
        omega
      rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hM zero_lt_one)]
    rw [gridSaw_of_dvd hdvd]
    simp only [hdvd, ↓reduceIte, gridSaw, hkm, Nat.cast_sub hM, Nat.cast_one]
    field_simp [hMq]; ring
  · have hmod_lt : k % M + 1 < M := by
      have := Nat.mod_lt k hM
      have hne : k % M + 1 ≠ M := fun heq ↦ hdvd ⟨k / M + 1, by
        have := Nat.div_add_mod k M; linarith⟩
      omega
    have hmod_succ : (k + 1) % M = k % M + 1 := by
      have h1 : k + 1 = M * (k / M) + (k % M + 1) := by have := Nat.div_add_mod k M; omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
    simp only [hdvd, ↓reduceIte, gridSaw, hmod_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hMq]; ring

private lemma sum_natCast_range (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_sq_natCast_range (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℚ) ^ 2 = (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 := by
  induction n with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_gridSaw_range {M : ℕ} (hM : 0 < M) :
    ∑ k ∈ Finset.range M, gridSaw M k = -1 / 2 := by
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hcongr : ∑ k ∈ Finset.range M, gridSaw M k = ∑ k ∈ Finset.range M, ((k : ℚ) / M - 1 / 2) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [gridSaw, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_div, sum_natCast_range, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp [hMq]; ring

private lemma sum_gridSaw_range_mul {a M : ℕ} (hM : 0 < M) :
    ∑ k ∈ Finset.range (a * M), gridSaw M k = -(a : ℚ) / 2 := by
  induction a with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * M = m * M + M by ring, Finset.sum_range_add, ih,
      show ∑ k ∈ Finset.range M, gridSaw M (m * M + k) = ∑ k ∈ Finset.range M, gridSaw M k from
        Finset.sum_congr rfl fun k _ ↦ by simp [gridSaw], sum_gridSaw_range hM]
    push_cast; ring

private lemma sum_sq_gridSaw_range {a : ℕ} (ha : 0 < a) :
    ∑ r ∈ Finset.range a, gridSaw a r ^ 2 = ((a : ℚ) ^ 2 + 2) / (12 * (a : ℚ)) := by
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hcongr : ∑ r ∈ Finset.range a, gridSaw a r ^ 2 =
      ∑ r ∈ Finset.range a, ((r : ℚ) ^ 2 / (a : ℚ) ^ 2 - (r : ℚ) / (a : ℚ) + 1 / 4) :=
    Finset.sum_congr rfl fun r hr ↦ by
      simp only [gridSaw, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]; ring
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    sum_sq_natCast_range, sum_natCast_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [haq]; ring

private lemma add_mul_mod_mul_of_lt {r a q m : ℕ} (hr : r < a) :
    (r + a * q) % (a * m) = r + a * (q % m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  have hlt : r + a * (q % m) < a * m := by have := Nat.mod_lt q hm; nlinarith
  have hdecomp : r + a * q = (a * m) * (q / m) + (r + a * (q % m)) := by
    have := Nat.div_add_mod q m; nlinarith
  rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma sum_linear_gridSaw {r a m : ℕ} (ha : 0 < a) (hm : 0 < m) (hr : r < a) :
    ∑ u ∈ Finset.range m, (((r + a * u : ℕ) : ℚ) / ((m * a : ℕ) : ℚ) - 1 / 2) =
      gridSaw a r := by
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hterm : ∑ u ∈ Finset.range m, (((r + a * u : ℕ) : ℚ) / ((m * a : ℕ) : ℚ) - 1 / 2) =
      ∑ u ∈ Finset.range m, (((r : ℚ) / ((m : ℚ) * (a : ℚ)) - 1 / 2) + (u : ℚ) / (m : ℚ)) :=
    Finset.sum_congr rfl fun u _ ↦ by push_cast; field_simp [haq, hmq]; ring
  rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div, sum_natCast_range]
  simp only [gridSaw, Nat.mod_eq_of_lt hr]; field_simp [haq, hmq]; ring

private lemma sum_Ico_mod_mul_coprime {p r : ℕ} (hp : 0 < p) (hcop : Nat.Coprime p r)
    (f : ℕ → ℚ) :
    ∑ m ∈ Finset.Ico 1 p, f ((m * r) % p) = ∑ j ∈ Finset.Ico 1 p, f j := by
  have hmaps : ∀ m ∈ Finset.Ico 1 p, (m * r) % p ∈ Finset.Ico 1 p := fun m hm ↦ by
    rw [Finset.mem_Ico] at hm ⊢
    refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, Nat.mod_lt _ hp⟩
    have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0)); omega
  have hinj : ∀ m₁ m₂, m₁ ∈ Finset.Ico 1 p → m₂ ∈ Finset.Ico 1 p →
      (m₁ * r) % p = (m₂ * r) % p → m₁ = m₂ := by
    have haux : ∀ x y, x < p → y < p → (x * r) % p = (y * r) % p → x ≤ y → x = y :=
      fun x y _ _ hxy hle ↦ by
        have hd : p ∣ (y - x) * r := by
          rw [Nat.sub_mul]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right r hle)).mp hxy
        have := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right hd) (by omega); omega
    intro m₁ m₂ hm₁ hm₂ heq; rw [Finset.mem_Ico] at hm₁ hm₂
    rcases le_total m₁ m₂ with hle | hle
    · exact haux m₁ m₂ hm₁.2 hm₂.2 heq hle
    · exact (haux m₂ m₁ hm₂.2 hm₁.2 heq.symm hle).symm
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (fun m _ ↦ (m * r) % p) hmaps hinj le_rfl
  exact Finset.sum_bij (fun m _ ↦ (m * r) % p) hmaps (fun m₁ hm₁ m₂ hm₂ h ↦ hinj m₁ m₂ hm₁ hm₂ h)
    (fun j hj ↦ by rcases hsurj j hj with ⟨m, hm, hEq⟩; exact ⟨m, hm, hEq.symm⟩) (fun _ _ ↦ rfl)

private lemma sum_gridSaw_mul_gridSaw_coprime {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : Nat.Coprime b c) :
    ∑ k ∈ Finset.range (a * b * c), gridSaw (c * a) k * gridSaw (a * b) k =
      ((a : ℚ) ^ 2 + 2) / (12 * (a : ℚ)) := by
  have hreidx : ∑ k ∈ Finset.range (a * b * c), gridSaw (c * a) k * gridSaw (a * b) k =
      ∑ p ∈ Finset.range a ×ˢ Finset.range (b * c),
        gridSaw (c * a) (p.1 + a * p.2) * gridSaw (a * b) (p.1 + a * p.2) := by
    refine Finset.sum_nbij' (fun k ↦ (k % a, k / a)) (fun p ↦ p.1 + a * p.2)
      (fun k hk ↦ ?_) (fun p hp ↦ ?_) (fun k _ ↦ Nat.mod_add_div k a)
      (fun p hp ↦ ?_) (fun k _ ↦ by simp only [Nat.mod_add_div])
    · rw [mem_product, mem_range, mem_range]
      exact ⟨Nat.mod_lt k ha, Nat.div_lt_of_lt_mul (by have := mem_range.mp hk; nlinarith)⟩
    · rw [mem_product, mem_range, mem_range] at hp; rw [mem_range]; nlinarith
    · rw [mem_product, mem_range, mem_range] at hp; ext
      · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt hp.1)
      · exact (Nat.add_mul_div_left _ _ ha).trans (by rw [Nat.div_eq_of_lt hp.1, zero_add])
  rw [hreidx, Finset.sum_product]
  have hinner : ∀ r ∈ Finset.range a,
      ∑ q ∈ Finset.range (b * c),
        gridSaw (c * a) (r + a * q) * gridSaw (a * b) (r + a * q) = gridSaw a r ^ 2 := by
    intro r hr; have hrlt : r < a := Finset.mem_range.mp hr
    have hmaps : ∀ q ∈ Finset.range (b * c),
        (q % c, q % b) ∈ Finset.range c ×ˢ Finset.range b :=
      fun q _ ↦ by simp [Nat.mod_lt q hc, Nat.mod_lt q hb]
    have hinj : ∀ q₁ q₂, q₁ ∈ Finset.range (b * c) → q₂ ∈ Finset.range (b * c) →
        (q₁ % c, q₁ % b) = (q₂ % c, q₂ % b) → q₁ = q₂ := by
      have hmod : ∀ x y, x < b * c → y < b * c → x % c = y % c → x % b = y % b →
          x ≤ y → x = y := fun x y _ _ hxc hxb hle ↦ by
        have hd := hbc.mul_dvd_of_dvd_of_dvd
          ((Nat.modEq_iff_dvd' hle).mp hxb) ((Nat.modEq_iff_dvd' hle).mp hxc)
        have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega
      intro q₁ q₂ hq₁ hq₂ heq
      rcases le_total q₁ q₂ with hle | hle
      · exact hmod q₁ q₂ (Finset.mem_range.mp hq₁) (Finset.mem_range.mp hq₂)
          (congrArg Prod.fst heq) (congrArg Prod.snd heq) hle
      · exact (hmod q₂ q₁ (Finset.mem_range.mp hq₂) (Finset.mem_range.mp hq₁)
          (congrArg Prod.fst heq).symm (congrArg Prod.snd heq).symm hle).symm
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (fun q _ ↦ (q % c, q % b)) hmaps hinj
      (by simp [mul_comm])
    have hcrt : ∑ q ∈ Finset.range (b * c),
        gridSaw (c * a) (r + a * q) * gridSaw (a * b) (r + a * q) =
        ∑ uv ∈ Finset.range c ×ˢ Finset.range b,
          ((((r + a * uv.1 : ℕ) : ℚ) / ((c * a : ℕ) : ℚ) - 1 / 2) *
           (((r + a * uv.2 : ℕ) : ℚ) / ((a * b : ℕ) : ℚ) - 1 / 2)) :=
      Finset.sum_bij (fun q _ ↦ (q % c, q % b)) hmaps (fun q₁ hq₁ q₂ hq₂ h ↦ hinj q₁ q₂ hq₁ hq₂ h)
        (fun uv huv ↦ by rcases hsurj uv huv with ⟨q, hq, hEq⟩; exact ⟨q, hq, hEq.symm⟩)
        (fun q _ ↦ by
          have h1 : (r + a * q) % (c * a) = r + a * (q % c) := by
            rw [mul_comm c a]; exact add_mul_mod_mul_of_lt hrlt
          simp only [gridSaw, h1, add_mul_mod_mul_of_lt hrlt])
    rw [hcrt, Finset.sum_product]; dsimp only
    rw [← Finset.sum_mul_sum, sum_linear_gridSaw ha hc hrlt,
      show ∑ v ∈ Finset.range b, (((r + a * v : ℕ) : ℚ) / ((a * b : ℕ) : ℚ) - 1 / 2) =
        gridSaw a r by simpa [mul_comm a b] using sum_linear_gridSaw ha hb hrlt, sq]
  rw [Finset.sum_congr rfl hinner, sum_sq_gridSaw_range ha]

private lemma sum_poly_diff_expand {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hbc : Nat.Coprime b c) (hca : Nat.Coprime c a) :
    ∑ k ∈ Finset.range (a * b * c),
      ((gridSaw (b * c) k + 1 / ((b * c : ℕ) : ℚ)) *
       (gridSaw (c * a) k + 1 / ((c * a : ℕ) : ℚ)) *
       (gridSaw (a * b) k + 1 / ((a * b : ℕ) : ℚ)) -
       gridSaw (b * c) k * gridSaw (c * a) k * gridSaw (a * b) k) =
      ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2) / (12 * (a : ℚ) * (b : ℚ) * (c : ℚ)) := by
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  set δa : ℚ := 1 / ((b * c : ℕ) : ℚ)
  set δb : ℚ := 1 / ((c * a : ℕ) : ℚ)
  set δc : ℚ := 1 / ((a * b : ℕ) : ℚ)
  have hexp : ∀ k : ℕ,
      (gridSaw (b * c) k + δa) * (gridSaw (c * a) k + δb) * (gridSaw (a * b) k + δc) -
        gridSaw (b * c) k * gridSaw (c * a) k * gridSaw (a * b) k =
      δa * (gridSaw (c * a) k * gridSaw (a * b) k) +
      δb * (gridSaw (a * b) k * gridSaw (b * c) k) +
      δc * (gridSaw (b * c) k * gridSaw (c * a) k) + (δb * δc) * gridSaw (b * c) k +
      (δc * δa) * gridSaw (c * a) k + (δa * δb) * gridSaw (a * b) k + δa * δb * δc := fun _ ↦ by
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_gridSaw_mul_gridSaw_coprime ha hb hc hbc,
    show ∑ k ∈ Finset.range (a * b * c), gridSaw (a * b) k * gridSaw (b * c) k =
      ((b : ℚ) ^ 2 + 2) / (12 * (b : ℚ)) by
      rw [show a * b * c = b * c * a by ring]; exact sum_gridSaw_mul_gridSaw_coprime hb hc ha hca,
    show ∑ k ∈ Finset.range (a * b * c), gridSaw (b * c) k * gridSaw (c * a) k =
      ((c : ℚ) ^ 2 + 2) / (12 * (c : ℚ)) by
      rw [show a * b * c = c * a * b by ring]; exact sum_gridSaw_mul_gridSaw_coprime hc ha hb hab,
    show ∑ k ∈ Finset.range (a * b * c), gridSaw (b * c) k = -(a : ℚ) / 2 by
      rw [mul_assoc]; exact sum_gridSaw_range_mul (Nat.mul_pos hb hc),
    show ∑ k ∈ Finset.range (a * b * c), gridSaw (c * a) k = -(b : ℚ) / 2 by
      rw [show a * b * c = b * (c * a) by ring]; exact sum_gridSaw_range_mul (Nat.mul_pos hc ha),
    show ∑ k ∈ Finset.range (a * b * c), gridSaw (a * b) k = -(c : ℚ) / 2 by
      rw [show a * b * c = c * (a * b) by ring]; exact sum_gridSaw_range_mul (Nat.mul_pos ha hb),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [δa, δb, δc]; push_cast; field_simp [haq, hbq, hcq]; ring

private lemma mul_mul_dvd_of_coprime_dvd {a b c x : ℕ}
    (hab : Nat.Coprime a b) (h1 : b * c ∣ x) (h2 : c * a ∣ x) : a * b * c ∣ x := by
  rcases h1 with ⟨u, hu⟩; rcases h2 with ⟨v, hv⟩
  rcases Nat.eq_zero_or_pos c with rfl | hc; · simp [hu]
  have hbu : b * u = a * v := Nat.eq_of_mul_eq_mul_left hc (by linarith)
  rcases hab.dvd_of_dvd_mul_left ⟨v, hbu⟩ with ⟨w, hw⟩; exact ⟨w, by rw [hu, hw]; ring⟩

private lemma sum_sawtooth_mul_eq_dedekindSawtoothSum {a b c : ℕ} {c' : ℤ}
    (ha : 0 < a) (hca : Nat.Coprime c a) (hcc' : (c : ℤ) * c' ≡ 1 [ZMOD (a : ℤ)]) :
    ∑ m ∈ Finset.Ico 1 a,
      sawtooth (((m * b : ℕ) : ℚ) / (a : ℚ)) * sawtooth (((m * c : ℕ) : ℚ) / (a : ℚ)) =
      dedekindSawtoothSum ((b : ℤ) * c') a := by
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hterm : ∀ m ∈ Finset.Ico 1 a,
      sawtooth (((m * b : ℕ) : ℚ) / (a : ℚ)) * sawtooth (((m * c : ℕ) : ℚ) / (a : ℚ)) =
      sawtooth ((((m * c) % a : ℕ) : ℚ) / (a : ℚ)) *
        sawtooth (((((m * c) % a : ℕ) : ℚ) * ((b : ℤ) * c' : ℚ)) / (a : ℚ)) := by
    intro m _; rw [mul_comm (sawtooth (((m * b : ℕ) : ℚ) / (a : ℚ)))]; congr 1
    · have hnat : ((m * c : ℕ) : ℚ) =
          (((m * c) % a : ℕ) : ℚ) + (a : ℚ) * (((m * c) / a : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mod_add_div (m * c) a).symm
      rw [show ((m * c : ℕ) : ℚ) / (a : ℚ) =
          (((m * c) % a : ℕ) : ℚ) / (a : ℚ) + ((((m * c) / a : ℕ) : ℤ) : ℚ) by
          rw [hnat, add_div, mul_div_cancel_left₀ _ haq]; norm_cast, sawtooth_add_int]
    · have hmod1 : ((((m * c) % a : ℕ) : ℤ)) ≡ (m : ℤ) * (c : ℤ) [ZMOD (a : ℤ)] := by
        exact_mod_cast Nat.mod_modEq (m * c) a
      have hmod2 : ((((m * c) % a : ℕ) : ℤ)) * ((b : ℤ) * c') ≡ (m : ℤ) * (b : ℤ) [ZMOD (a : ℤ)] :=
        calc ((((m * c) % a : ℕ) : ℤ)) * ((b : ℤ) * c')
            ≡ ((m : ℤ) * (c : ℤ)) * ((b : ℤ) * c') [ZMOD (a : ℤ)] := hmod1.mul_right _
          _ = (m : ℤ) * (b : ℤ) * ((c : ℤ) * c') := by ring
          _ ≡ (m : ℤ) * (b : ℤ) * 1 [ZMOD (a : ℤ)] := hcc'.mul_left _
          _ = (m : ℤ) * (b : ℤ) := mul_one _
      rcases Int.modEq_iff_dvd.mp hmod2 with ⟨t, ht⟩
      have hq : ((m * b : ℕ) : ℚ) =
          (((m * c) % a : ℕ) : ℚ) * ((b : ℤ) * c' : ℚ) + (a : ℚ) * (t : ℚ) := by
        have h1 := congrArg (Int.cast : ℤ → ℚ)
          (by linarith : (m : ℤ) * (b : ℤ) = (((m * c) % a : ℕ) : ℤ) * ((b : ℤ) * c') + a * t)
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h1
        rw [Nat.cast_mul]; exact h1
      rw [show ((m * b : ℕ) : ℚ) / (a : ℚ) =
          ((((m * c) % a : ℕ) : ℚ) * ((b : ℤ) * c' : ℚ)) / (a : ℚ) + (t : ℚ) by
          rw [hq, add_div, mul_div_cancel_left₀ _ haq], sawtooth_add_int]
  rw [Finset.sum_congr rfl hterm, dedekindSawtoothSum_def]
  simpa [Int.cast_mul] using sum_Ico_mod_mul_coprime ha hca.symm fun j ↦
    sawtooth ((j : ℚ) / (a : ℚ)) * sawtooth (((j : ℚ) * ((b : ℤ) * c' : ℚ)) / (a : ℚ))

private lemma sum_jump_term {a b c : ℕ} {c' : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hca : Nat.Coprime c a)
    (hcc' : (c : ℤ) * c' ≡ 1 [ZMOD (a : ℤ)]) :
    ∑ k ∈ Finset.range (a * b * c - 1),
      (if b * c ∣ k + 1 then gridSaw (c * a) (k + 1) * gridSaw (a * b) (k + 1) else 0) =
      dedekindSawtoothSum ((b : ℤ) * c') a := by
  rw [← Finset.sum_filter, ← sum_sawtooth_mul_eq_dedekindSawtoothSum ha hca hcc']
  have hbc_pos : 0 < b * c := Nat.mul_pos hb hc
  have hmul_lt : ∀ k m, k < a * b * c - 1 → k + 1 = b * c * m → 1 ≤ m ∧ m < a := fun k m hk hm ↦
    ⟨Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm, by
      by_contra hge
      have h1 : a * (b * c) ≤ m * (b * c) := Nat.mul_le_mul_right (b * c) (by omega)
      rw [← Nat.mul_assoc, mul_comm m (b * c), ← hm] at h1; omega⟩
  refine Finset.sum_nbij' (fun k ↦ (k + 1) / (b * c)) (fun m ↦ m * (b * c) - 1)
    (fun k hk ↦ ?_) (fun m hm ↦ ?_) (fun k hk ↦ ?_) (fun m hm ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at hk; rcases hk.2 with ⟨m, hm⟩
    rw [Finset.mem_Ico, hm, Nat.mul_div_cancel_left m hbc_pos]; exact hmul_lt k m hk.1 hm
  · rw [Finset.mem_Ico] at hm; rw [Finset.mem_filter, Finset.mem_range]
    have hpos : 0 < m * (b * c) := Nat.mul_pos (by omega) hbc_pos
    have hlt : m * (b * c) < a * b * c := by
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hm.2 hbc_pos
    exact ⟨by omega, ⟨m, by rw [Nat.sub_add_cancel hpos, mul_comm]⟩⟩
  · rw [Finset.mem_filter] at hk; rcases hk.2 with ⟨m, hm⟩
    rw [hm, Nat.mul_div_cancel_left m hbc_pos, mul_comm m (b * c), ← hm]; omega
  · rw [Finset.mem_Ico] at hm
    rw [Nat.sub_add_cancel (Nat.mul_pos (by omega) hbc_pos), Nat.mul_div_cancel m hbc_pos]
  · rw [Finset.mem_filter, Finset.mem_range] at hk; rcases hk.2 with ⟨m, hm⟩
    rw [hm, Nat.mul_div_cancel_left m hbc_pos]
    rcases hmul_lt k m hk.1 hm with ⟨hm1, hma⟩
    have hnot_b : ¬ a ∣ m * b := fun hd ↦ by
      have := Nat.le_of_dvd (by omega) (hab.dvd_of_dvd_mul_right hd); omega
    have hnot_c : ¬ a ∣ m * c := fun hd ↦ by
      have := Nat.le_of_dvd (by omega) (hca.symm.dvd_of_dvd_mul_right hd); omega
    rw [sawtooth_div_nat_of_not_dvd ha hnot_b, sawtooth_div_nat_of_not_dvd ha hnot_c]
    have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
    have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
    have hmod1 : b * c * m % (c * a) = c * ((m * b) % a) := by
      rw [show b * c * m = c * (m * b) by ring, Nat.mul_mod_mul_left]
    have hmod2 : b * c * m % (a * b) = b * ((m * c) % a) := by
      rw [show b * c * m = b * (m * c) by ring, mul_comm a b, Nat.mul_mod_mul_left]
    simp only [gridSaw, hmod1, hmod2]; push_cast
    rw [mul_div_mul_left _ _ hcq, mul_comm (a : ℚ) (b : ℚ), mul_div_mul_left _ _ hbq]

private lemma sum_poly_diff_telescope {a b c : ℕ} {a' b' c' : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hbc : Nat.Coprime b c) (hca : Nat.Coprime c a)
    (haa' : (a : ℤ) * a' ≡ 1 [ZMOD (b : ℤ)])
    (hbb' : (b : ℤ) * b' ≡ 1 [ZMOD (c : ℤ)])
    (hcc' : (c : ℤ) * c' ≡ 1 [ZMOD (a : ℤ)]) :
    ∑ k ∈ Finset.range (a * b * c),
      ((gridSaw (b * c) k + 1 / ((b * c : ℕ) : ℚ)) *
       (gridSaw (c * a) k + 1 / ((c * a : ℕ) : ℚ)) *
       (gridSaw (a * b) k + 1 / ((a * b : ℕ) : ℚ)) -
       gridSaw (b * c) k * gridSaw (c * a) k * gridSaw (a * b) k) =
      1 / 4 + dedekindSawtoothSum ((b : ℤ) * c') a +
        dedekindSawtoothSum ((c : ℤ) * a') b + dedekindSawtoothSum ((a : ℤ) * b') c := by
  set N := a * b * c
  have hNpos : 0 < N := Nat.mul_pos (Nat.mul_pos ha hb) hc
  let f : ℕ → ℚ := fun k ↦ gridSaw (b * c) k * gridSaw (c * a) k * gridSaw (a * b) k
  let g : ℕ → ℚ := fun k ↦
    (gridSaw (b * c) k + 1 / ((b * c : ℕ) : ℚ)) *
    (gridSaw (c * a) k + 1 / ((c * a : ℕ) : ℚ)) *
    (gridSaw (a * b) k + 1 / ((a * b : ℕ) : ℚ))
  have hd1 : b * c ∣ N := ⟨a, by dsimp [N]; ring⟩
  have hd2 : c * a ∣ N := ⟨b, by dsimp [N]; ring⟩
  have hd3 : a * b ∣ N := ⟨c, rfl⟩
  have htele : ∑ k ∈ Finset.range N, (f (k + 1) - f k) = 0 := by
    rw [Finset.sum_range_sub f N]
    simp [f, gridSaw_of_dvd hd1, gridSaw_of_dvd hd2, gridSaw_of_dvd hd3, gridSaw_zero]
  change ∑ k ∈ Finset.range N, (g k - f k) = _
  have hshift : ∑ k ∈ Finset.range N, (g k - f k) = ∑ k ∈ Finset.range N, (g k - f (k + 1)) := by
    rw [← sub_zero (∑ k ∈ Finset.range N, (g k - f k)), ← htele, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hNsucc : N = (N - 1) + 1 := (Nat.sub_add_cancel hNpos).symm
  rw [hshift]; nth_rw 1 [hNsucc]; rw [Finset.sum_range_succ, ← hNsucc]
  have hlast : g (N - 1) - f N = 1 / 4 := by
    simp only [g, gridSaw_add_inv (Nat.mul_pos hb hc), gridSaw_add_inv (Nat.mul_pos hc ha),
      gridSaw_add_inv (Nat.mul_pos ha hb), Nat.sub_add_cancel hNpos, hd1, hd2, hd3, ↓reduceIte, f,
      gridSaw_of_dvd hd1, gridSaw_of_dvd hd2, gridSaw_of_dvd hd3]
    norm_num
  have hbody : ∀ k ∈ Finset.range (N - 1), g k - f (k + 1) =
      (if b * c ∣ k + 1 then gridSaw (c * a) (k + 1) * gridSaw (a * b) (k + 1) else 0) +
      (if c * a ∣ k + 1 then gridSaw (a * b) (k + 1) * gridSaw (b * c) (k + 1) else 0) +
      (if a * b ∣ k + 1 then gridSaw (b * c) (k + 1) * gridSaw (c * a) (k + 1) else 0) := by
    intro k hk; have hklt : k + 1 < N := by have := Finset.mem_range.mp hk; omega
    simp only [g, gridSaw_add_inv (Nat.mul_pos hb hc), gridSaw_add_inv (Nat.mul_pos hc ha),
      gridSaw_add_inv (Nat.mul_pos ha hb)]
    by_cases h1 : b * c ∣ k + 1
    · have h2 : ¬ c * a ∣ k + 1 := fun h2 ↦ by
        have := Nat.le_of_dvd (Nat.succ_pos k) (mul_mul_dvd_of_coprime_dvd hab h1 h2); omega
      have h3 : ¬ a * b ∣ k + 1 := fun h3 ↦ by
        have hN := mul_mul_dvd_of_coprime_dvd hca.symm
          (show c * b ∣ k + 1 by rwa [mul_comm]) (show b * a ∣ k + 1 by rwa [mul_comm])
        rw [show a * c * b = N by dsimp [N]; ring] at hN
        have := Nat.le_of_dvd (Nat.succ_pos k) hN; omega
      simp only [h1, h2, h3, ↓reduceIte, f]; ring
    · by_cases h2 : c * a ∣ k + 1
      · have h3 : ¬ a * b ∣ k + 1 := fun h3 ↦ by
          have hN := mul_mul_dvd_of_coprime_dvd hbc h2 h3
          rw [show b * c * a = N by dsimp [N]; ring] at hN
          have := Nat.le_of_dvd (Nat.succ_pos k) hN; omega
        simp only [h1, h2, h3, ↓reduceIte, f]; ring
      · by_cases h3 : a * b ∣ k + 1 <;> (simp only [h1, h2, h3, ↓reduceIte, f]; ring)
  rw [hlast, Finset.sum_congr rfl hbody, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_jump_term ha hb hc hab hca hcc',
    show ∑ k ∈ Finset.range (N - 1),
        (if c * a ∣ k + 1 then gridSaw (a * b) (k + 1) * gridSaw (b * c) (k + 1) else 0) =
      dedekindSawtoothSum ((c : ℤ) * a') b by
      rw [show N = b * c * a by dsimp [N]; ring]; exact sum_jump_term hb hc ha hbc hab haa',
    show ∑ k ∈ Finset.range (N - 1),
        (if a * b ∣ k + 1 then gridSaw (b * c) (k + 1) * gridSaw (c * a) (k + 1) else 0) =
      dedekindSawtoothSum ((a : ℤ) * b') c by
      rw [show N = c * a * b by dsimp [N]; ring]; exact sum_jump_term hc ha hb hca hbc hbb']
  ring

/-- **Rademacher's three-term reciprocity law**: for pairwise coprime positive integers `a, b, c`
and modular inverses `a', b', c'` satisfying `a * a' ≡ 1 [ZMOD b]`, `b * b' ≡ 1 [ZMOD c]`, and
`c * c' ≡ 1 [ZMOD a]`,
`s(b * c', a) + s(c * a', b) + s(a * b', c) = -1/4 + (a^2 + b^2 + c^2) / (12 * a * b * c)`. -/
theorem rademacher_threeTerm_dedekindReciprocity {a b c : ℕ} {a' b' c' : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hbc : Nat.Coprime b c) (hca : Nat.Coprime c a)
    (haa' : (a : ℤ) * a' ≡ 1 [ZMOD (b : ℤ)])
    (hbb' : (b : ℤ) * b' ≡ 1 [ZMOD (c : ℤ)])
    (hcc' : (c : ℤ) * c' ≡ 1 [ZMOD (a : ℤ)]) :
    dedekindSawtoothSum ((b : ℤ) * c') a + dedekindSawtoothSum ((c : ℤ) * a') b +
      dedekindSawtoothSum ((a : ℤ) * b') c =
      -1 / 4 + ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2) / (12 * (a : ℚ) * (b : ℚ) * (c : ℚ)) := by
  linarith [sum_poly_diff_expand ha hb hc hab hbc hca,
    sum_poly_diff_telescope ha hb hc hab hbc hca haa' hbb' hcc']

/-- **Dedekind's two-term reciprocity law**, deduced as the `c = 1` specialization of
`rademacher_threeTerm_dedekindReciprocity`. -/
theorem dedekindSawtoothSum_twoTerm_reciprocity {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) :
    dedekindSawtoothSum (q : ℤ) p + dedekindSawtoothSum (p : ℤ) q =
      -1 / 4 + ((p : ℚ) ^ 2 + (q : ℚ) ^ 2 + 1) / (12 * (p : ℚ) * (q : ℚ)) := by
  let p' : ℤ := Nat.gcdA p q
  have hpp' : (p : ℤ) * p' ≡ 1 [ZMOD (q : ℤ)] := by
    have hbez : (1 : ℤ) = (p : ℤ) * p' + (q : ℤ) * Nat.gcdB p q := by
      have h := Nat.gcd_eq_gcd_ab p q; rw [hcop.gcd_eq_one] at h; simpa [p', mul_comm] using h
    exact Int.modEq_iff_dvd.mpr ⟨Nat.gcdB p q, by linarith⟩
  have h3 := rademacher_threeTerm_dedekindReciprocity (a := p) (b := q) (c := 1)
    (a' := p') (b' := 0) (c' := 1) hp hq zero_lt_one hcop
    (Nat.coprime_one_right q) (Nat.coprime_one_left p) hpp'
    (Int.modEq_one (a := (q : ℤ) * 0) (b := 1)) (by simp)
  simp only [Nat.cast_one, mul_one, one_mul, mul_zero, dedekindSawtoothSum_zero_left, add_zero,
    one_pow] at h3
  rwa [(dedekindSawtoothSum_inv_mod hpp').symm] at h3

/-- Cleared-denominator form of Dedekind's two-term reciprocity law. -/
theorem dedekindSawtoothSum_twoTerm_reciprocity_cleared {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) :
    12 * (p : ℚ) * (q : ℚ) *
      (dedekindSawtoothSum (q : ℤ) p + dedekindSawtoothSum (p : ℤ) q) =
      (p : ℚ) ^ 2 + (q : ℚ) ^ 2 + 1 - 3 * (p : ℚ) * (q : ℚ) := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hqq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  rw [dedekindSawtoothSum_twoTerm_reciprocity hp hq hcop]; field_simp [hpq, hqq]; ring

/-! ## Section 3: Twelve-Denominator and Six-Denominator Integrality -/

private lemma sum_Ico_one_nat (p : ℕ) :
    ∑ k ∈ Finset.Ico 1 p, (k : ℚ) = (p : ℚ) * ((p : ℚ) - 1) / 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp; · simp
  rw [← sum_natCast_range p, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp]; simp

/-- For coprime `p > 0` and `r : ℕ`, `4 p^2 s(r, p) = 4 ∑_{k=1}^{p-1} k (k r % p) - p^2 (p - 1)`. -/
theorem four_mul_sq_mul_dedekindSawtoothSum {p r : ℕ}
    (hp : 0 < p) (hcop : Nat.Coprime p r) :
    4 * (p : ℚ) ^ 2 * dedekindSawtoothSum (r : ℤ) p =
      4 * ∑ k ∈ Finset.Ico 1 p, (k : ℚ) * (((k * r) % p : ℕ) : ℚ) -
        (p : ℚ) ^ 2 * ((p : ℚ) - 1) := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  rw [dedekindSawtoothSum_def, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.Ico 1 p,
      4 * (p : ℚ) ^ 2 * (sawtooth ((k : ℚ) / (p : ℚ)) * sawtooth ((k * (r : ℤ) : ℚ) / (p : ℚ))) =
      4 * ((k : ℚ) * (((k * r) % p : ℕ) : ℚ)) -
        2 * (p : ℚ) * (k : ℚ) - 2 * (p : ℚ) * (((k * r) % p : ℕ) : ℚ) + (p : ℚ) ^ 2 := by
    intro k hk; rw [Finset.mem_Ico] at hk
    have hnot1 : ¬ p ∣ k := fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega
    have hnot2 : ¬ p ∣ k * r := fun hd ↦ hnot1 (hcop.dvd_of_dvd_mul_right hd)
    rw [show (k * (r : ℤ) : ℚ) = ((k * r : ℕ) : ℚ) by push_cast; ring,
      sawtooth_div_nat_of_not_dvd hp hnot1, sawtooth_div_nat_of_not_dvd hp hnot2,
      Nat.mod_eq_of_lt hk.2]
    field_simp [hpq]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_Ico_mod_mul_coprime hp hcop (fun j ↦ (j : ℚ)), sum_Ico_one_nat p, Finset.sum_const,
    Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hp, Nat.cast_one]
  ring

private lemma exists_nat_mod_coprime {p : ℕ} {q : ℤ} (hp : 0 < p) (hgcd : Int.gcd q p = 1) :
    ∃ r : ℕ, r < p ∧ (r : ℤ) ≡ q [ZMOD (p : ℤ)] ∧ Nat.Coprime p r := by
  let r : ℕ := Int.toNat (q % (p : ℤ))
  have hrcast : (r : ℤ) = q % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg q (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hp)))
  have hr_lt : r < p := by have := Int.emod_lt_of_pos q (Int.natCast_pos.mpr hp); omega
  have hcop : Nat.Coprime p r := by
    have hgcd_r : Int.gcd (r : ℤ) p = 1 := by rw [hrcast, ← hgcd]; exact Int.gcd_emod q (p : ℤ)
    rw [Int.gcd_natCast_natCast] at hgcd_r; exact (Nat.coprime_iff_gcd_eq_one.mpr hgcd_r).symm
  exact ⟨r, hr_lt, by rw [hrcast]; exact Int.mod_modEq q (p : ℤ), hcop⟩

/-- For positive `p` and `q : ℤ` with `Int.gcd q p = 1`, `2 * p^2 * s(q, p)` is an integer. -/
theorem exists_int_two_mul_sq_mul_dedekindSawtoothSum {p : ℕ} {q : ℤ}
    (hp : 0 < p) (hgcd : Int.gcd q p = 1) :
    ∃ m : ℤ, (m : ℚ) = 2 * (p : ℚ) ^ 2 * dedekindSawtoothSum q p := by
  rcases exists_nat_mod_coprime hp hgcd with ⟨r, _, hr_mod, hcop⟩
  rw [dedekindSawtoothSum_congr hr_mod.symm]
  have h4 := four_mul_sq_mul_dedekindSawtoothSum hp hcop
  have heven : 2 ∣ p * (p - 1) := by
    rcases Nat.even_or_odd p with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (p - 1), by rw [ht]; ring⟩
    · exact ⟨p * t, by rw [show p - 1 = 2 * t by omega]; ring⟩
  rcases heven with ⟨e, he⟩
  refine ⟨2 * ∑ k ∈ Finset.Ico 1 p, (k : ℤ) * (((k * r) % p : ℕ) : ℤ) - (p : ℤ) * (e : ℤ), ?_⟩
  have hpe : (p : ℚ) ^ 2 * ((p : ℚ) - 1) = 2 * ((p : ℚ) * (e : ℚ)) := by
    have h1 : (p : ℚ) * ((p : ℚ) - 1) = 2 * (e : ℚ) := by
      rw [← Nat.cast_one, ← Nat.cast_sub hp]; exact_mod_cast he
    linear_combination (p : ℚ) * h1
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast, Int.cast_ofNat]
  linarith [h4, hpe]

private lemma even_sq_add_sq_add_one_sub_three_mul {p r : ℕ} (hcop : Nat.Coprime p r) :
    Even ((p : ℤ) ^ 2 + (r : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (r : ℤ)) := by
  have hnot : ¬ (Even p ∧ Even r) := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
    have h2 : 2 ∣ Nat.gcd p r := Nat.dvd_gcd ⟨a, by omega⟩ ⟨b, by omega⟩
    rw [hcop.gcd_eq_one] at h2; omega
  rcases Nat.even_or_odd p with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Nat.even_or_odd r with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact absurd ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hnot
  · exact ⟨2 * a ^ 2 + 2 * b ^ 2 + 2 * b + 1 - 6 * a * b - 3 * a, by
      rw [show (p : ℤ) = 2 * a by omega, show (r : ℤ) = 2 * b + 1 by omega]; ring⟩
  · exact ⟨2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 1 - 6 * a * b - 3 * b, by
      rw [show (p : ℤ) = 2 * a + 1 by omega, show (r : ℤ) = 2 * b by omega]; ring⟩
  · exact ⟨2 * a ^ 2 + 2 * b ^ 2 - 6 * a * b - a - b, by
      rw [show (p : ℤ) = 2 * a + 1 by omega, show (r : ℤ) = 2 * b + 1 by omega]; ring⟩

/-- **Six-denominator integrality theorem**: for every positive `p : ℕ` and `q : ℤ` with
`Int.gcd q p = 1`, `6 * p * s(q, p)` is an integer. -/
theorem exists_int_six_mul_dedekindSawtoothSum :
    ∀ (p : ℕ) {q : ℤ}, 0 < p → Int.gcd q p = 1 →
      ∃ m : ℤ, (m : ℚ) = 6 * (p : ℚ) * dedekindSawtoothSum q p := by
  intro p; induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro q hp hgcd
    by_cases hp1 : p = 1
    · subst hp1; exact ⟨0, by simp⟩
    · rcases exists_nat_mod_coprime hp hgcd with ⟨r, hr_lt, hr_mod, hcop⟩
      have hr_pos : 0 < r := by
        by_contra hr0; rw [show r = 0 by omega, Nat.coprime_zero_right] at hcop; omega
      rw [dedekindSawtoothSum_congr hr_mod.symm]
      rcases ih r hr_lt hr_pos (by rw [Int.gcd_natCast_natCast]; exact hcop.gcd_eq_one)
        with ⟨mIH, hmIH⟩
      rcases exists_int_two_mul_sq_mul_dedekindSawtoothSum hp
        (by rw [Int.gcd_natCast_natCast]; exact hcop.symm.gcd_eq_one) with ⟨m0, hm0⟩
      have hm1 : 3 * (m0 : ℚ) = (p : ℚ) * (6 * (p : ℚ) * dedekindSawtoothSum (r : ℤ) p) := by
        linarith [hm0]
      rcases even_sq_add_sq_add_one_sub_three_mul hcop with ⟨k, hk⟩
      have hrec := dedekindSawtoothSum_twoTerm_reciprocity_cleared hp hr_pos hcop
      have hkQ : (p : ℚ) ^ 2 + (r : ℚ) ^ 2 + 1 - 3 * (p : ℚ) * (r : ℚ) = 2 * (k : ℚ) := by
        exact_mod_cast (show (p : ℤ) ^ 2 + (r : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (r : ℤ) = 2 * k by
          linarith)
      have hm2 : (k : ℚ) - (p : ℚ) * (mIH : ℚ) =
          (r : ℚ) * (6 * (p : ℚ) * dedekindSawtoothSum (r : ℤ) p) := by
        linear_combination -(1 / 2 : ℚ) * hrec - (1 / 2 : ℚ) * hkQ - (p : ℚ) * hmIH
      have hbez : (Nat.gcdA p r : ℚ) * (p : ℚ) + (Nat.gcdB p r : ℚ) * (r : ℚ) = 1 := by
        have h := Nat.gcd_eq_gcd_ab p r; simp only [hcop.gcd_eq_one, Nat.cast_one] at h
        exact_mod_cast (by linarith : Nat.gcdA p r * (p : ℤ) + Nat.gcdB p r * (r : ℤ) = 1)
      refine ⟨Nat.gcdA p r * (3 * m0) + Nat.gcdB p r * (k - (p : ℤ) * mIH), ?_⟩
      push_cast; linear_combination (Nat.gcdA p r : ℚ) * hm1 + (Nat.gcdB p r : ℚ) * hm2 +
        (6 * (p : ℚ) * dedekindSawtoothSum (r : ℤ) p) * hbez

/-- **Twelve-denominator integrality theorem**: for positive `p` and `Int.gcd q p = 1`,
`12 * p * s(q, p)` is an integer. -/
theorem exists_int_twelve_mul_dedekindSawtoothSum {p : ℕ} {q : ℤ}
    (hp : 0 < p) (hgcd : Int.gcd q p = 1) :
    ∃ m : ℤ, (m : ℚ) = 12 * (p : ℚ) * dedekindSawtoothSum q p := by
  rcases exists_int_six_mul_dedekindSawtoothSum p hp hgcd with ⟨m, hm⟩
  exact ⟨2 * m, by push_cast; linarith⟩

/-- Any integer equal to `12 * p * s(q, p)` (with `Int.gcd q p = 1`) is even. -/
theorem even_of_intCast_eq_twelve_mul_dedekindSawtoothSum {p : ℕ} {q m : ℤ}
    (hp : 0 < p) (hgcd : Int.gcd q p = 1)
    (hm : (m : ℚ) = 12 * (p : ℚ) * dedekindSawtoothSum q p) : Even m := by
  rcases exists_int_six_mul_dedekindSawtoothSum p hp hgcd with ⟨k, hk⟩
  exact ⟨k, by exact_mod_cast (by push_cast; linarith : (m : ℚ) = ((k + k : ℤ) : ℚ))⟩

/-- The reduced rational denominator of `s(q, p)` divides `6 * p` whenever `Int.gcd q p = 1`. -/
theorem den_dedekindSawtoothSum_dvd_six_mul {p : ℕ} {q : ℤ}
    (hp : 0 < p) (hgcd : Int.gcd q p = 1) :
    (dedekindSawtoothSum q p).den ∣ 6 * p := by
  rcases exists_int_six_mul_dedekindSawtoothSum p hp hgcd with ⟨m, hm⟩
  set x : ℚ := dedekindSawtoothSum q p
  have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hnum : x.num * ((6 * p : ℕ) : ℤ) = m * (x.den : ℤ) := by
    have hcast : ((6 * p : ℕ) : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) = (m : ℚ) := by
      rw [Rat.num_div_den x]; push_cast; linarith
    exact_mod_cast (by field_simp [hden_ne] at hcast; linarith :
      (x.num : ℚ) * ((6 * p : ℕ) : ℚ) = (m : ℚ) * (x.den : ℚ))
  exact x.reduced.symm.dvd_of_dvd_mul_left (by
    simpa [Int.natAbs_mul] using
      Int.natAbs_dvd_natAbs.mpr (⟨m, by linarith⟩ : (x.den : ℤ) ∣ x.num * ((6 * p : ℕ) : ℤ)))

/-! ## Section 4: Boyer–Lines Casson–Walker Surgery Jump Formula -/

/-- The Boyer–Lines Casson–Walker rational surgery jump for `p / q`-Dehn surgery on a knot with
second Conway coefficient `c₂`: `(q / p) * c₂ - (1 / 2) * s(q, p)`. -/
def cassonWalkerSurgeryJump (p : ℕ) (q : ℤ) (c₂ : ℤ) : ℚ :=
  (q : ℚ) / (p : ℚ) * (c₂ : ℚ) - (1 / 2 : ℚ) * dedekindSawtoothSum q p

/-- Definitional expansion of `cassonWalkerSurgeryJump`. -/
theorem cassonWalkerSurgeryJump_def (p : ℕ) (q : ℤ) (c₂ : ℤ) :
    cassonWalkerSurgeryJump p q c₂ =
      (q : ℚ) / (p : ℚ) * (c₂ : ℚ) - (1 / 2 : ℚ) * dedekindSawtoothSum q p := by
  unfold cassonWalkerSurgeryJump; rfl

/-- Orientation reversal anti-symmetry `q ↦ -q` of the Casson–Walker surgery jump. -/
@[simp] theorem cassonWalkerSurgeryJump_neg_q (p : ℕ) (q : ℤ) (c₂ : ℤ) :
    cassonWalkerSurgeryJump p (-q) c₂ = -cassonWalkerSurgeryJump p q c₂ := by
  simp only [cassonWalkerSurgeryJump_def, Int.cast_neg, dedekindSawtoothSum_neg_left]; ring

/-- Integral surgery reduction (`p = 1`): `1 / q`-surgery jump equals `q * c₂`. -/
@[simp] theorem cassonWalkerSurgeryJump_one_left (q : ℤ) (c₂ : ℤ) :
    cassonWalkerSurgeryJump 1 q c₂ = (q : ℚ) * (c₂ : ℚ) := by simp [cassonWalkerSurgeryJump_def]

/-- Unknot (`c₂ = 0`) surgery jump reduces to `-(1 / 2) * s(q, p)`. -/
@[simp] theorem cassonWalkerSurgeryJump_zero_conway (p : ℕ) (q : ℤ) :
    cassonWalkerSurgeryJump p q 0 = -(1 / 2 : ℚ) * dedekindSawtoothSum q p := by
  simp [cassonWalkerSurgeryJump_def]

/-- Additivity in the integral surgery slope `q` at `p = 1`. -/
theorem cassonWalkerSurgeryJump_one_left_add_q (q₁ q₂ c₂ : ℤ) :
    cassonWalkerSurgeryJump 1 (q₁ + q₂) c₂ =
      cassonWalkerSurgeryJump 1 q₁ c₂ + cassonWalkerSurgeryJump 1 q₂ c₂ := by
  simp only [cassonWalkerSurgeryJump_one_left, Int.cast_add]; ring

/-- Connected-sum additivity in `c₂` at `p = 1`. -/
theorem cassonWalkerSurgeryJump_one_left_add_conway (q c₂₁ c₂₂ : ℤ) :
    cassonWalkerSurgeryJump 1 q (c₂₁ + c₂₂) =
      cassonWalkerSurgeryJump 1 q c₂₁ + cassonWalkerSurgeryJump 1 q c₂₂ := by
  simp only [cassonWalkerSurgeryJump_one_left, Int.cast_add]; ring

/-- Lens-space reciprocity (`c₂ = 0`): for positive coprime `p, q`,
`λ(L(p, q)) + λ(L(q, p)) = 1 / 8 - (p^2 + q^2 + 1) / (24 * p * q)`. -/
theorem cassonWalkerSurgeryJump_lens_reciprocity {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) :
    cassonWalkerSurgeryJump p (q : ℤ) 0 + cassonWalkerSurgeryJump q (p : ℤ) 0 =
      1 / 8 - ((p : ℚ) ^ 2 + (q : ℚ) ^ 2 + 1) / (24 * (p : ℚ) * (q : ℚ)) := by
  simp only [cassonWalkerSurgeryJump_zero_conway, ← mul_add,
    dedekindSawtoothSum_twoTerm_reciprocity hp hq hcop]; ring

private lemma eval₂_one_derivative_derivative_alexander_eq
    {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ)
      (LaurentPolynomial.derivative
        (LaurentPolynomial.derivative (TauCeti.KnotTheory.alexander V))) =
      2 * V.conwayPolynomial.coeff 2 := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨q, hq⟩ := V.exists_polynomial_eval₂_eq_alexander (by omega : Fintype.card ι = 2 * g)
  have hq_eq : q.comp (Polynomial.X ^ 2) = V.conwayPolynomial := by
    apply LaurentPolynomial.eval₂_C_T_neg_sub_T_injective (R := R)
    have hu := TauCeti.val_isUnit_T_unit_inv_pow (R := R) 1 1
    simp only [pow_one, one_mul, Nat.cast_one] at hu
    have h1 := Polynomial.eval₂_comp_X_sq_eq_laurent_eval₂ q
      (LaurentPolynomial.C : R →+* R[T;T⁻¹]) (LaurentPolynomial.isUnit_T (R := R) 1).unit
    have h2 := V.eval₂_conwayPolynomial_eq_alexander ⟨g, hg⟩
      (LaurentPolynomial.C : R →+* R[T;T⁻¹]) (LaurentPolynomial.isUnit_T (R := R) 1).unit
    rw [hq] at h1
    simpa only [hu, IsUnit.unit_spec] using h1.trans h2.symm
  have hcoeff : V.conwayPolynomial.coeff 2 = q.coeff 1 := by
    rw [← hq_eq, ← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand (by norm_num : 0 < 2)]
    simp
  rw [← hq, hcoeff]
  let u : R[T;T⁻¹] := LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2
  let e : R[T;T⁻¹] →+* R := LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ)
  let D := LaurentPolynomial.derivative (R := R)
  have h2C : (2 : R[T;T⁻¹]) = LaurentPolynomial.C (2 : R) := by rw [map_ofNat]
  have hDu : D u = 1 - LaurentPolynomial.T (-2) := by
    dsimp [D, u]; rw [h2C, map_sub, map_add, LaurentPolynomial.derivative_T,
      LaurentPolynomial.derivative_T, LaurentPolynomial.derivative_C]; norm_num; ring
  have hDDu : D (D u) = 2 * LaurentPolynomial.T (-3) := by
    dsimp [D]; rw [hDu, map_sub, LaurentPolynomial.derivative_one, LaurentPolynomial.derivative_T]
    norm_num
  have he_u : e u = 0 := by simp [e, u, map_ofNat]; ring
  have he_Du : e (D u) = 0 := by simp [e, hDu]
  have he_DDu : e (D (D u)) = 2 := by simp [e, hDDu, map_ofNat]
  have hDC (a : R) (f : R[T;T⁻¹]) :
      D (LaurentPolynomial.C a * f) = LaurentPolynomial.C a * D f := by
    dsimp [D]; rw [LaurentPolynomial.derivative_mul, LaurentPolynomial.derivative_C]; simp
  have hmain (r : R[X]) :
      e (D (D (Polynomial.eval₂ LaurentPolynomial.C u r))) = 2 * r.coeff 1 := by
    induction r using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [Polynomial.eval₂_add, map_add, Polynomial.coeff_add, hp₁, hp₂]; ring
    | monomial n a =>
      simp only [Polynomial.eval₂_monomial, Polynomial.coeff_monomial_apply]
      rcases n with _ | _ | k
      · simp [D, LaurentPolynomial.derivative_C]
      · simp only [zero_add, pow_one, hDC, map_mul, e, LaurentPolynomial.eval₂_C, RingHom.id_apply,
          ↓reduceIte]
        rw [show LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ) (D (D u)) = 2 from he_DDu]; ring
      · have hDD : D (D (u * u ^ (k + 1))) = D (D u) * u ^ (k + 1) + D u * D (u ^ (k + 1)) +
            (D u * D (u ^ (k + 1)) + u * D (D (u ^ (k + 1)))) := by
          dsimp [D]; simp only [LaurentPolynomial.derivative_mul, map_add]
        rw [show u ^ (k + 2) = u * u ^ (k + 1) by ring, hDC, hDC, hDD]
        simp only [map_mul, map_add, map_pow, he_u, he_Du, he_DDu, zero_pow (Nat.succ_ne_zero k),
          mul_zero, zero_mul, add_zero]
        rw [ite_eq_right_iff.mpr (by omega), mul_zero]
  exact hmain q

private lemma conwayPolynomial_neg_even
    {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    (-V).conwayPolynomial = V.conwayPolynomial := by
  symm; rw [Matrix.conwayPolynomial_eq_iff, Matrix.seifertConwayDeterminant_def]
  have hmat : (-V).seifertConwayMatrix = -V.seifertConwayMatrix := by
    ext i j; simp [Matrix.seifertConwayMatrix_apply]; ring
  rw [hmat, Matrix.det_neg, h.neg_one_pow, one_mul, ← Matrix.seifertConwayDeterminant_def]
  exact V.eval₂_C_conwayPolynomial

private lemma conwayPolynomial_enlargeColumn {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι R) (ξ : ι → R) :
    (TauCeti.KnotTheory.enlargeColumn V ξ).conwayPolynomial = V.conwayPolynomial :=
  Matrix.conwayPolynomial_eq_of_alexander_eq _ _ (by simp)
    (TauCeti.KnotTheory.alexander_enlargeColumn V ξ)

private lemma conwayPolynomial_enlargeRow {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι R) (η : ι → R) :
    (TauCeti.KnotTheory.enlargeRow V η).conwayPolynomial = V.conwayPolynomial :=
  Matrix.conwayPolynomial_eq_of_alexander_eq _ _ (by simp)
    (TauCeti.KnotTheory.alexander_enlargeRow V η)

private lemma conwayPolynomial_fromBlocks_zero {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (W : Matrix κ κ R) :
    (Matrix.fromBlocks V 0 0 W).conwayPolynomial = V.conwayPolynomial * W.conwayPolynomial := by
  symm; rw [Matrix.conwayPolynomial_eq_iff, Polynomial.eval₂_mul, Matrix.eval₂_C_conwayPolynomial,
    Matrix.eval₂_C_conwayPolynomial]; simp only [Matrix.seifertConwayDeterminant_def]
  have hmat : (Matrix.fromBlocks V 0 0 W).seifertConwayMatrix =
      Matrix.fromBlocks V.seifertConwayMatrix 0 0 W.seifertConwayMatrix := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.seifertConwayMatrix_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂]

private lemma coeff_two_conwayPolynomial_fromBlocks_zero {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (W : Matrix κ κ R) (hV : Even (Fintype.card ι)) (hW : Even (Fintype.card κ))
    (hdetV : (V - Vᵀ).det = 1) (hdetW : (W - Wᵀ).det = 1) :
    (Matrix.fromBlocks V 0 0 W).conwayPolynomial.coeff 2 =
      V.conwayPolynomial.coeff 2 + W.conwayPolynomial.coeff 2 := by
  have h0V : V.conwayPolynomial.coeff 0 = 1 := by
    have h := V.eval₂_conwayPolynomial (RingHom.id R) (1 : Rˣ)
    simp at h; exact h.trans hdetV
  have h0W : W.conwayPolynomial.coeff 0 = 1 := by
    have h := W.eval₂_conwayPolynomial (RingHom.id R) (1 : Rˣ)
    simp at h; exact h.trans hdetW
  have h1V : V.conwayPolynomial.coeff 1 = 0 := V.coeff_conwayPolynomial_eq_zero_of_odd hV 1 odd_one
  have h1W : W.conwayPolynomial.coeff 1 = 0 := W.coeff_conwayPolynomial_eq_zero_of_odd hW 1 odd_one
  rw [conwayPolynomial_fromBlocks_zero, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp [h0V, h0W, h1V, h1W]; ring

private lemma conwayPolynomial_stevedoreSeifertMatrix :
    TauCeti.KnotTheory.stevedoreSeifertMatrix.conwayPolynomial = 1 - 2 * Polynomial.X ^ 2 := by
  symm; apply LaurentPolynomial.eval₂_C_T_neg_sub_T_injective (R := ℤ)
  have he := TauCeti.KnotTheory.stevedoreSeifertMatrix.eval₂_conwayPolynomial_eq_alexander
    (by norm_num) LaurentPolynomial.C (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  have hu := TauCeti.val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
  simp only [pow_one, one_mul, Nat.cast_one] at hu
  have hp : (1 - 2 * Polynomial.X ^ 2 : ℤ[X]) =
      (1 - 2 * Polynomial.X : ℤ[X]).comp (Polynomial.X ^ 2) := by simp
  have hs := Polynomial.eval₂_comp_X_sq_eq_laurent_eval₂ (1 - 2 * Polynomial.X : ℤ[X])
    (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]) (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  rw [← hp] at hs; rw [hu, IsUnit.unit_spec] at hs he
  rw [hs, he]; congr 1; rw [TauCeti.KnotTheory.alexander_stevedoreSeifertMatrix]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_X]; ring

/-- The Boyer–Lines Casson–Walker surgery jump evaluated on a knot Seifert matrix `V`. -/
noncomputable def cassonWalkerSeifertSurgeryJump {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (q : ℤ) (V : Matrix ι ι ℤ) : ℚ :=
  cassonWalkerSurgeryJump p q (V.conwayPolynomial.coeff 2)

/-- Definitional expansion of `cassonWalkerSeifertSurgeryJump`. -/
theorem cassonWalkerSeifertSurgeryJump_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (q : ℤ) (V : Matrix ι ι ℤ) :
    cassonWalkerSeifertSurgeryJump p q V =
      (q : ℚ) / (p : ℚ) * ((V.conwayPolynomial.coeff 2 : ℤ) : ℚ) -
        (1 / 2 : ℚ) * dedekindSawtoothSum q p := by
  unfold cassonWalkerSeifertSurgeryJump; exact cassonWalkerSurgeryJump_def p q _

/-- **Boyer–Lines second-derivative surgery formula**: for any even-size Seifert matrix `V`,
`(q / (2 * p)) * Δ_V''(1) - (1 / 2) * s(q, p)` coincides with the Conway-coefficient surgery jump
`(q / p) * c₂(V) - (1 / 2) * s(q, p)`. -/
theorem cassonWalker_surgeryFormula_conwayDerivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (q : ℤ) (V : Matrix ι ι ℤ) (h : Even (Fintype.card ι)) :
    (q : ℚ) / (2 * (p : ℚ)) *
        ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)
          (LaurentPolynomial.derivative
            (LaurentPolynomial.derivative (TauCeti.KnotTheory.alexander V))) : ℤ) : ℚ) -
        (1 / 2 : ℚ) * dedekindSawtoothSum q p =
      cassonWalkerSeifertSurgeryJump p q V := by
  rw [eval₂_one_derivative_derivative_alexander_eq V h, cassonWalkerSeifertSurgeryJump_def]
  push_cast; ring

/-- S-equivalence invariance of `cassonWalkerSeifertSurgeryJump`. -/
theorem cassonWalkerSeifertSurgeryJump_eq_of_sEquivalent
    (p : ℕ) (q : ℤ) {V W : TauCeti.KnotTheory.IntegralSquareMatrix} (h : V.SEquivalent W) :
    cassonWalkerSeifertSurgeryJump p q V.2 = cassonWalkerSeifertSurgeryJump p q W.2 := by
  simp only [cassonWalkerSeifertSurgeryJump_def, h.conwayPolynomial_eq]

/-- Orientation reversal anti-symmetry `q ↦ -q` on a Seifert matrix. -/
@[simp] theorem cassonWalkerSeifertSurgeryJump_neg_q {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (q : ℤ) (V : Matrix ι ι ℤ) :
    cassonWalkerSeifertSurgeryJump p (-q) V = -cassonWalkerSeifertSurgeryJump p q V := by
  unfold cassonWalkerSeifertSurgeryJump; exact cassonWalkerSurgeryJump_neg_q p q _

/-- Integral surgery reduction (`p = 1`) on a Seifert matrix. -/
@[simp] theorem cassonWalkerSeifertSurgeryJump_one_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℤ) (V : Matrix ι ι ℤ) :
    cassonWalkerSeifertSurgeryJump 1 q V = (q : ℚ) * ((V.conwayPolynomial.coeff 2 : ℤ) : ℚ) := by
  unfold cassonWalkerSeifertSurgeryJump; exact cassonWalkerSurgeryJump_one_left q _

/-- Empty Seifert matrix (unknot) gives `-(1 / 2) * s(q, p)`. -/
@[simp] theorem cassonWalkerSeifertSurgeryJump_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] (p : ℕ) (q : ℤ) (V : Matrix ι ι ℤ) :
    cassonWalkerSeifertSurgeryJump p q V = -(1 / 2 : ℚ) * dedekindSawtoothSum q p := by
  simp [cassonWalkerSeifertSurgeryJump_def, Matrix.conwayPolynomial_of_isEmpty,
    Polynomial.coeff_one]

/-- Transpose invariance of the Seifert surgery jump. -/
@[simp] theorem cassonWalkerSeifertSurgeryJump_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (q : ℤ) (V : Matrix ι ι ℤ) :
    cassonWalkerSeifertSurgeryJump p q Vᵀ = cassonWalkerSeifertSurgeryJump p q V := by
  simp only [cassonWalkerSeifertSurgeryJump_def, Matrix.conwayPolynomial_transpose]

/-- Matrix negation invariance (mirror image) for even-size Seifert matrices. -/
theorem cassonWalkerSeifertSurgeryJump_neg_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (q : ℤ) (V : Matrix ι ι ℤ) (h : Even (Fintype.card ι)) :
    cassonWalkerSeifertSurgeryJump p q (-V) = cassonWalkerSeifertSurgeryJump p q V := by
  simp only [cassonWalkerSeifertSurgeryJump_def, conwayPolynomial_neg_even V h]

/-- Elementary column enlargement invariance of the Seifert surgery jump. -/
theorem cassonWalkerSeifertSurgeryJump_enlargeColumn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (q : ℤ) (V : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    cassonWalkerSeifertSurgeryJump p q (TauCeti.KnotTheory.enlargeColumn V ξ) =
      cassonWalkerSeifertSurgeryJump p q V := by
  simp only [cassonWalkerSeifertSurgeryJump_def, conwayPolynomial_enlargeColumn]

/-- Elementary row enlargement invariance of the Seifert surgery jump. -/
theorem cassonWalkerSeifertSurgeryJump_enlargeRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (q : ℤ) (V : Matrix ι ι ℤ) (η : ι → ℤ) :
    cassonWalkerSeifertSurgeryJump p q (TauCeti.KnotTheory.enlargeRow V η) =
      cassonWalkerSeifertSurgeryJump p q V := by
  simp only [cassonWalkerSeifertSurgeryJump_def, conwayPolynomial_enlargeRow]

/-- Connected-sum additivity of the integral (`p = 1`) surgery jump on block-diagonal knot
Seifert matrices. -/
theorem cassonWalkerSeifertSurgeryJump_fromBlocks_zero_one_left
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (q : ℤ) (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ)
    (hV : Even (Fintype.card ι)) (hW : Even (Fintype.card κ))
    (hdetV : (V - Vᵀ).det = 1) (hdetW : (W - Wᵀ).det = 1) :
    cassonWalkerSeifertSurgeryJump 1 q (Matrix.fromBlocks V 0 0 W) =
      cassonWalkerSeifertSurgeryJump 1 q V + cassonWalkerSeifertSurgeryJump 1 q W := by
  simp only [cassonWalkerSeifertSurgeryJump_one_left,
    coeff_two_conwayPolynomial_fromBlocks_zero V W hV hW hdetV hdetW, Int.cast_add]; ring

/-- General-slope connected-sum relation on block-diagonal knot Seifert matrices. -/
theorem cassonWalkerSeifertSurgeryJump_fromBlocks_zero
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (p : ℕ) (q : ℤ) (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ)
    (hV : Even (Fintype.card ι)) (hW : Even (Fintype.card κ))
    (hdetV : (V - Vᵀ).det = 1) (hdetW : (W - Wᵀ).det = 1) :
    cassonWalkerSeifertSurgeryJump p q (Matrix.fromBlocks V 0 0 W) =
      cassonWalkerSeifertSurgeryJump p q V + cassonWalkerSeifertSurgeryJump p q W +
        (1 / 2 : ℚ) * dedekindSawtoothSum q p := by
  simp only [cassonWalkerSeifertSurgeryJump_def,
    coeff_two_conwayPolynomial_fromBlocks_zero V W hV hW hdetV hdetW, Int.cast_add]; ring

/-- Lens-space reciprocity instantiated on the empty (unknot) Seifert matrix. -/
theorem cassonWalkerSeifertSurgeryJump_lens_reciprocity
    {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (V : Matrix ι ι ℤ) :
    cassonWalkerSeifertSurgeryJump p (q : ℤ) V + cassonWalkerSeifertSurgeryJump q (p : ℤ) V =
      1 / 8 - ((p : ℚ) ^ 2 + (q : ℚ) ^ 2 + 1) / (24 * (p : ℚ) * (q : ℚ)) := by
  simp only [cassonWalkerSeifertSurgeryJump_of_isEmpty, ← mul_add,
    dedekindSawtoothSum_twoTerm_reciprocity hp hq hcop]; ring

/-- Concrete surgery jump evaluation on the trefoil Seifert matrix (`c₂ = 1`). -/
theorem cassonWalkerSeifertSurgeryJump_trefoil (p : ℕ) (q : ℤ) :
    cassonWalkerSeifertSurgeryJump p q TauCeti.KnotTheory.trefoilSeifertMatrix =
      (q : ℚ) / (p : ℚ) - (1 / 2 : ℚ) * dedekindSawtoothSum q p := by
  rw [cassonWalkerSeifertSurgeryJump_def, TauCeti.KnotTheory.conwayPolynomial_trefoilSeifertMatrix]
  simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]

/-- Concrete surgery jump evaluation on the figure-eight Seifert matrix (`c₂ = -1`). -/
theorem cassonWalkerSeifertSurgeryJump_figureEight (p : ℕ) (q : ℤ) :
    cassonWalkerSeifertSurgeryJump p q TauCeti.KnotTheory.figureEightSeifertMatrix =
      -(q : ℚ) / (p : ℚ) - (1 / 2 : ℚ) * dedekindSawtoothSum q p := by
  rw [cassonWalkerSeifertSurgeryJump_def,
    TauCeti.KnotTheory.conwayPolynomial_figureEightSeifertMatrix]
  simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]; ring

/-- Concrete surgery jump evaluation on the stevedore Seifert matrix (`c₂ = -2`). -/
theorem cassonWalkerSeifertSurgeryJump_stevedore (p : ℕ) (q : ℤ) :
    cassonWalkerSeifertSurgeryJump p q TauCeti.KnotTheory.stevedoreSeifertMatrix =
      -2 * ((q : ℚ) / (p : ℚ)) - (1 / 2 : ℚ) * dedekindSawtoothSum q p := by
  rw [cassonWalkerSeifertSurgeryJump_def, conwayPolynomial_stevedoreSeifertMatrix]
  simp [Polynomial.coeff_one, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]; ring

/-! ## Section 5: Brieskorn Homology Spheres and Exact Surgery Realizations -/

/-- For coprime `a, b : ℕ`, `24` divides `(a^2 - 1) * (b^2 - 1)` in `ℤ`. -/
theorem twentyFour_dvd_sq_sub_one_mul_sq_sub_one {a b : ℕ} (hab : Nat.Coprime a b) :
    (24 : ℤ) ∣ ((a : ℤ) ^ 2 - 1) * ((b : ℤ) ^ 2 - 1) := by
  have hodd : ∀ n : ℕ, ¬ (2 ∣ n) → (8 : ℤ) ∣ (n : ℤ) ^ 2 - 1 := fun n _ ↦ by
    rcases Nat.even_or_odd (n / 2) with ⟨t, _⟩ | ⟨t, _⟩
    · exact ⟨2 * (t : ℤ) ^ 2 + t, by rw [show (n : ℤ) = 4 * t + 1 by omega]; ring⟩
    · exact ⟨2 * (t : ℤ) ^ 2 + 3 * t + 1, by rw [show (n : ℤ) = 4 * t + 3 by omega]; ring⟩
  have hnd3 : ∀ n : ℕ, ¬ (3 ∣ n) → (3 : ℤ) ∣ (n : ℤ) ^ 2 - 1 := fun n _ ↦ by
    rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with _ | _
    · exact ⟨3 * ((n / 3 : ℕ) : ℤ) ^ 2 + 2 * ((n / 3 : ℕ) : ℤ), by
        rw [show (n : ℤ) = 3 * ((n / 3 : ℕ) : ℤ) + 1 by omega]; ring⟩
    · exact ⟨3 * ((n / 3 : ℕ) : ℤ) ^ 2 + 4 * ((n / 3 : ℕ) : ℤ) + 1, by
        rw [show (n : ℤ) = 3 * ((n / 3 : ℕ) : ℤ) + 2 by omega]; ring⟩
  have h8 : (8 : ℤ) ∣ ((a : ℤ) ^ 2 - 1) * ((b : ℤ) ^ 2 - 1) := by
    by_cases ha2 : 2 ∣ a
    · exact dvd_mul_of_dvd_right (hodd b fun hb2 ↦ by
        have := Nat.dvd_gcd ha2 hb2; rw [hab.gcd_eq_one] at this; omega) _
    · exact dvd_mul_of_dvd_left (hodd a ha2) _
  have h3 : (3 : ℤ) ∣ ((a : ℤ) ^ 2 - 1) * ((b : ℤ) ^ 2 - 1) := by
    by_cases ha3 : 3 ∣ a
    · exact dvd_mul_of_dvd_right (hnd3 b fun hb3 ↦ by
        have := Nat.dvd_gcd ha3 hb3; rw [hab.gcd_eq_one] at this; omega) _
    · exact dvd_mul_of_dvd_left (hnd3 a ha3) _
  rcases h8 with ⟨u, hu⟩; rcases h3 with ⟨v, hv⟩; exact ⟨3 * u - v, by linarith⟩

/-- Second Conway coefficient `c₂(T(a, b)) = (a^2 - 1)(b^2 - 1) / 24` of the `(a, b)`-torus
knot. -/
def torusKnotCassonConwayCoeff (a b : ℕ) : ℤ :=
  (((a : ℤ) ^ 2 - 1) * ((b : ℤ) ^ 2 - 1)) / 24

/-- Definitional expansion of `torusKnotCassonConwayCoeff`. -/
theorem torusKnotCassonConwayCoeff_def (a b : ℕ) :
    torusKnotCassonConwayCoeff a b = (((a : ℤ) ^ 2 - 1) * ((b : ℤ) ^ 2 - 1)) / 24 := by
  unfold torusKnotCassonConwayCoeff; rfl

/-- Rational cast of `torusKnotCassonConwayCoeff a b` for coprime `a, b`. -/
theorem torusKnotCassonConwayCoeff_ratCast {a b : ℕ} (hab : Nat.Coprime a b) :
    (torusKnotCassonConwayCoeff a b : ℚ) = (((a : ℚ) ^ 2 - 1) * ((b : ℚ) ^ 2 - 1)) / 24 := by
  rcases twentyFour_dvd_sq_sub_one_mul_sq_sub_one hab with ⟨k, hk⟩
  rw [torusKnotCassonConwayCoeff_def, hk, Int.mul_ediv_cancel_left k (by decide)]
  have hkQ : ((a : ℚ) ^ 2 - 1) * ((b : ℚ) ^ 2 - 1) = 24 * (k : ℚ) := by exact_mod_cast hk
  linarith

/-- The trefoil `(2, 3)`-torus knot has `c₂(T(2, 3)) = 1`. -/
@[simp] theorem torusKnotCassonConwayCoeff_two_three : torusKnotCassonConwayCoeff 2 3 = 1 := by
  rw [torusKnotCassonConwayCoeff_def]; norm_num

/-- The Lescop–Walker–Neumann–Wahl Casson invariant of the Brieskorn homology sphere `Σ(a, b, c)`
for pairwise coprime positive integers `a, b, c`. -/
def brieskornCassonInvariant (a b c : ℕ) : ℚ :=
  -(1 / 8 : ℚ) *
      (1 - (1 - ((a * b * c : ℚ) ^ 2) + (a * b : ℚ) ^ 2 +
        (b * c : ℚ) ^ 2 + (c * a : ℚ) ^ 2) / (3 * (a : ℚ) * (b : ℚ) * (c : ℚ))) -
    (1 / 2 : ℚ) *
      (dedekindSawtoothSum ((b : ℤ) * (c : ℤ)) a +
        dedekindSawtoothSum ((c : ℤ) * (a : ℤ)) b +
        dedekindSawtoothSum ((a : ℤ) * (b : ℤ)) c)

/-- Definitional expansion of `brieskornCassonInvariant`. -/
theorem brieskornCassonInvariant_def (a b c : ℕ) :
    brieskornCassonInvariant a b c =
      -(1 / 8 : ℚ) *
          (1 - (1 - ((a * b * c : ℚ) ^ 2) + (a * b : ℚ) ^ 2 +
            (b * c : ℚ) ^ 2 + (c * a : ℚ) ^ 2) / (3 * (a : ℚ) * (b : ℚ) * (c : ℚ))) -
        (1 / 2 : ℚ) *
          (dedekindSawtoothSum ((b : ℤ) * (c : ℤ)) a +
            dedekindSawtoothSum ((c : ℤ) * (a : ℤ)) b +
            dedekindSawtoothSum ((a : ℤ) * (b : ℤ)) c) := by
  unfold brieskornCassonInvariant; rfl

/-- Symmetry of `brieskornCassonInvariant` under swapping the first two arguments. -/
theorem brieskornCassonInvariant_comm_left (a b c : ℕ) :
    brieskornCassonInvariant b a c = brieskornCassonInvariant a b c := by
  simp only [brieskornCassonInvariant_def, mul_comm (a : ℤ) (c : ℤ),
    mul_comm (c : ℤ) (b : ℤ), mul_comm (b : ℤ) (a : ℤ)]; ring

/-- Symmetry of `brieskornCassonInvariant` under swapping the last two arguments. -/
theorem brieskornCassonInvariant_comm_right (a b c : ℕ) :
    brieskornCassonInvariant a c b = brieskornCassonInvariant a b c := by
  simp only [brieskornCassonInvariant_def, mul_comm (c : ℤ) (b : ℤ),
    mul_comm (b : ℤ) (a : ℤ), mul_comm (a : ℤ) (c : ℤ)]; ring

/-- Normalization on the 3-sphere `Σ(1, b, c) ≅ S^3`: `brieskornCassonInvariant 1 b c = 0` for all
positive coprime `b, c`. -/
theorem brieskornCassonInvariant_one_left {b c : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hbc : Nat.Coprime b c) : brieskornCassonInvariant 1 b c = 0 := by
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  rw [brieskornCassonInvariant_def]
  simp only [Nat.cast_one, one_mul, mul_one, dedekindSawtoothSum_one_right, zero_add]
  rw [dedekindSawtoothSum_twoTerm_reciprocity hb hc hbc]; field_simp [hbq, hcq]; ring

private lemma brieskornCassonInvariant_of_mul_add_sign {a b c n : ℕ} {ε : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : Nat.Coprime a b)
    (hε : ε = 1 ∨ ε = -1) (hce : (c : ℤ) = (a : ℤ) * (b : ℤ) * (n : ℤ) + ε) :
    brieskornCassonInvariant a b c = -(n : ℚ) * (torusKnotCassonConwayCoeff a b : ℚ) := by
  have hab_pos : 0 < a * b := Nat.mul_pos ha hb
  have hcop_ab_c : Nat.Coprime (a * b) c := by
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have h1 : (Nat.gcd (a * b) c : ℤ) ∣ (a : ℤ) * (b : ℤ) * (n : ℤ) :=
      dvd_mul_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_left (a * b) c) (n : ℤ)
    have h2 : (Nat.gcd (a * b) c : ℤ) ∣ (c : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hdiv : (Nat.gcd (a * b) c : ℤ) ∣ ε := by
      rw [show ε = (c : ℤ) - (a : ℤ) * (b : ℤ) * (n : ℤ) by linarith]; exact dvd_sub h2 h1
    rcases hε with rfl | rfl
    · exact Int.ofNat_dvd.mp hdiv
    · exact Int.ofNat_dvd.mp (dvd_neg.mp hdiv)
  have hodd_s : ∀ q p, dedekindSawtoothSum (ε * q) p = (ε : ℚ) * dedekindSawtoothSum q p :=
    fun q p ↦ by rcases hε with rfl | rfl <;> simp
  have hs1 : dedekindSawtoothSum ((b : ℤ) * (c : ℤ)) a =
      (ε : ℚ) * dedekindSawtoothSum (b : ℤ) a := by
    rw [← hodd_s]
    exact dedekindSawtoothSum_congr (Int.modEq_iff_dvd.mpr ⟨-(b : ℤ) ^ 2 * n, by rw [hce]; ring⟩)
  have hs2 : dedekindSawtoothSum ((c : ℤ) * (a : ℤ)) b =
      (ε : ℚ) * dedekindSawtoothSum (a : ℤ) b := by
    rw [← hodd_s]
    exact dedekindSawtoothSum_congr (Int.modEq_iff_dvd.mpr ⟨-(a : ℤ) ^ 2 * n, by rw [hce]; ring⟩)
  have hs3_mod : dedekindSawtoothSum (c : ℤ) (a * b) =
      (ε : ℚ) * dedekindSawtoothSum 1 (a * b) := by
    rw [← hodd_s]
    exact dedekindSawtoothSum_congr (Int.modEq_iff_dvd.mpr ⟨-(n : ℤ), by rw [hce]; push_cast; ring⟩)
  have hrec_abc := dedekindSawtoothSum_twoTerm_reciprocity hab_pos hc hcop_ab_c
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  have hs3 : dedekindSawtoothSum ((a : ℤ) * (b : ℤ)) c =
      -1 / 4 + (((a * b : ℕ) : ℚ) ^ 2 + (c : ℚ) ^ 2 + 1) / (12 * ((a * b : ℕ) : ℚ) * (c : ℚ)) -
        (ε : ℚ) * ((((a * b : ℕ) : ℚ) - 1) * (((a * b : ℕ) : ℚ) -
          2) / (12 * ((a * b : ℕ) : ℚ))) := by
    rw [← Nat.cast_mul a b]
    rw [hs3_mod, dedekindSawtoothSum_one_left hab_pos] at hrec_abc; linarith
  rw [brieskornCassonInvariant_def, hs1, hs2, hs3, torusKnotCassonConwayCoeff_ratCast hab,
    show (ε : ℚ) * dedekindSawtoothSum (b : ℤ) a + (ε : ℚ) * dedekindSawtoothSum (a : ℤ) b =
      (ε : ℚ) * (-1 / 4 + ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1) / (12 * (a : ℚ) * (b : ℚ))) by
      rw [← mul_add, dedekindSawtoothSum_twoTerm_reciprocity ha hb hab]]
  push_cast; field_simp [haq, hbq, hcq]
  rw [show (c : ℚ) = (a : ℚ) * (b : ℚ) * (n : ℚ) + (ε : ℚ) by exact_mod_cast hce]
  rcases hε with rfl | rfl <;> (push_cast; ring)

/-- General torus-knot surgery formula for `Σ(a, b, a * b * n + 1)`:
`λ(Σ(a, b, a * b * n + 1)) = -n * c₂(T(a, b))` for coprime positive `a, b`. -/
theorem brieskornCassonInvariant_mul_add_one {a b : ℕ} (n : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    brieskornCassonInvariant a b (a * b * n + 1) =
      -(n : ℚ) * (torusKnotCassonConwayCoeff a b : ℚ) :=
  brieskornCassonInvariant_of_mul_add_sign ha hb (Nat.succ_pos _) hab (Or.inl rfl)
    (by push_cast; ring)

/-- General torus-knot surgery formula for `Σ(a, b, a * b * n - 1)`:
`λ(Σ(a, b, a * b * n - 1)) = -n * c₂(T(a, b))` for coprime `a, b` with `2 ≤ a * b` and `1 ≤ n`. -/
theorem brieskornCassonInvariant_mul_sub_one {a b n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hab2 : 2 ≤ a * b) (hn : 1 ≤ n) :
    brieskornCassonInvariant a b (a * b * n - 1) =
      -(n : ℚ) * (torusKnotCassonConwayCoeff a b : ℚ) := by
  have habn : 2 ≤ a * b * n := by nlinarith
  exact brieskornCassonInvariant_of_mul_add_sign ha hb (by omega) hab (Or.inr rfl)
    (by zify [show 1 ≤ a * b * n by omega]; ring)

/-- Exact closed form for `Σ(2, 3, 6n - 1)`: `λ(Σ(2, 3, 6n - 1)) = -n` for all `n ≥ 1`. -/
theorem brieskornCassonInvariant_two_three_six_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    brieskornCassonInvariant 2 3 (6 * n - 1) = -(n : ℚ) := by
  simpa [torusKnotCassonConwayCoeff_two_three] using
    brieskornCassonInvariant_mul_sub_one (a := 2) (b := 3) (n := n)
      (by omega) (by omega) (by decide) (by omega) hn

/-- Exact closed form for `Σ(2, 3, 6n + 1)`: `λ(Σ(2, 3, 6n + 1)) = -n` for all `n : ℕ`. -/
theorem brieskornCassonInvariant_two_three_six_mul_add_one (n : ℕ) :
    brieskornCassonInvariant 2 3 (6 * n + 1) = -(n : ℚ) := by
  simpa [torusKnotCassonConwayCoeff_two_three] using
    brieskornCassonInvariant_mul_add_one (a := 2) (b := 3) n (by omega) (by omega) (by decide)

/-- Exact Casson invariant of the Poincaré homology sphere `Σ(2, 3, 5)`: `λ(Σ(2, 3, 5)) = -1`. -/
theorem brieskornCassonInvariant_poincare : brieskornCassonInvariant 2 3 5 = -1 := by
  simpa using brieskornCassonInvariant_two_three_six_mul_sub_one (n := 1) le_rfl

/-- Exact Casson invariant of `Σ(2, 3, 7)`: `λ(Σ(2, 3, 7)) = -1`. -/
theorem brieskornCassonInvariant_two_three_seven : brieskornCassonInvariant 2 3 7 = -1 := by
  simpa using brieskornCassonInvariant_two_three_six_mul_add_one 1

/-- Exact Casson invariant of `Σ(2, 3, 11)`: `λ(Σ(2, 3, 11)) = -2`. -/
theorem brieskornCassonInvariant_two_three_eleven : brieskornCassonInvariant 2 3 11 = -2 := by
  simpa using brieskornCassonInvariant_two_three_six_mul_sub_one (n := 2) (by omega)

/-- Exact Casson invariant of `Σ(2, 5, 7)`: `λ(Σ(2, 5, 7)) = -2`. -/
theorem brieskornCassonInvariant_two_five_seven : brieskornCassonInvariant 2 5 7 = -2 := by
  rw [brieskornCassonInvariant_def]
  have hs1 : dedekindSawtoothSum (((5 : ℕ) : ℤ) * ((7 : ℕ) : ℤ)) 2 = 0 := by
    rw [dedekindSawtoothSum_congr (q₂ := 1) (by decide), dedekindSawtoothSum_one_two]
  have hs2 : dedekindSawtoothSum (((7 : ℕ) : ℤ) * ((2 : ℕ) : ℤ)) 5 = -1 / 5 := by
    rw [dedekindSawtoothSum_congr (q₂ := -1) (by decide), dedekindSawtoothSum_neg_left,
      dedekindSawtoothSum_one_five]; norm_num
  have hs3 : dedekindSawtoothSum (((2 : ℕ) : ℤ) * ((5 : ℕ) : ℤ)) 7 = -1 / 14 := by
    have hrec := dedekindSawtoothSum_twoTerm_reciprocity (p := 7) (q := 3)
      (by omega) (by omega) (by decide)
    rw [dedekindSawtoothSum_congr (q₁ := ((7 : ℕ) : ℤ)) (q₂ := 1) (by decide),
      dedekindSawtoothSum_one_three] at hrec
    rw [dedekindSawtoothSum_congr (q₂ := (3 : ℤ)) (by decide)]; linarith
  rw [hs1, hs2, hs3]; norm_num

/-- Surgery realization `S^3_{-1/n}(3_1) = Σ(2, 3, 6n + 1)` on the trefoil Seifert matrix. -/
theorem brieskornCassonInvariant_two_three_six_mul_add_one_eq_trefoil_surgery (n : ℕ) :
    brieskornCassonInvariant 2 3 (6 * n + 1) =
      cassonWalkerSeifertSurgeryJump 1 (-(n : ℤ)) TauCeti.KnotTheory.trefoilSeifertMatrix := by
  rw [brieskornCassonInvariant_two_three_six_mul_add_one n,
    cassonWalkerSeifertSurgeryJump_trefoil]; simp

/-- Surgery realization `S^3_{-1/n}(3_1^*) = Σ(2, 3, 6n - 1)` on the trefoil Seifert matrix. -/
theorem brieskornCassonInvariant_two_three_six_mul_sub_one_eq_trefoil_surgery
    {n : ℕ} (hn : 1 ≤ n) :
    brieskornCassonInvariant 2 3 (6 * n - 1) =
      cassonWalkerSeifertSurgeryJump 1 (-(n : ℤ)) TauCeti.KnotTheory.trefoilSeifertMatrix := by
  rw [brieskornCassonInvariant_two_three_six_mul_sub_one hn,
    cassonWalkerSeifertSurgeryJump_trefoil]; simp

/-- Opposite-orientation surgery realization `S^3_{+1/n}(3_1) = -Σ(2, 3, 6n - 1)` on the trefoil
Seifert matrix. -/
theorem neg_brieskornCassonInvariant_two_three_six_mul_sub_one_eq_pos_trefoil_surgery
    {n : ℕ} (hn : 1 ≤ n) :
    -brieskornCassonInvariant 2 3 (6 * n - 1) =
      cassonWalkerSeifertSurgeryJump 1 (n : ℤ) TauCeti.KnotTheory.trefoilSeifertMatrix := by
  rw [brieskornCassonInvariant_two_three_six_mul_sub_one hn,
    cassonWalkerSeifertSurgeryJump_trefoil]; simp

/-- Splice additivity along the trefoil Brieskorn family `Σ(2, 3, 6(m + n) + 1)`. -/
theorem brieskornCassonInvariant_two_three_six_mul_add_one_add (m n : ℕ) :
    brieskornCassonInvariant 2 3 (6 * (m + n) + 1) =
      brieskornCassonInvariant 2 3 (6 * m + 1) + brieskornCassonInvariant 2 3 (6 * n + 1) := by
  rw [brieskornCassonInvariant_two_three_six_mul_add_one,
    brieskornCassonInvariant_two_three_six_mul_add_one,
    brieskornCassonInvariant_two_three_six_mul_add_one]; push_cast; ring

/-- Connected-sum Casson invariant of a finite list of Brieskorn homology sphere triples
`(a, b, c)`. -/
def brieskornConnectedSumCasson (triples : List (ℕ × ℕ × ℕ)) : ℚ :=
  (triples.map fun t ↦ brieskornCassonInvariant t.1 t.2.1 t.2.2).sum

/-- Definitional expansion of `brieskornConnectedSumCasson`. -/
theorem brieskornConnectedSumCasson_def (triples : List (ℕ × ℕ × ℕ)) :
    brieskornConnectedSumCasson triples =
      (triples.map fun t ↦ brieskornCassonInvariant t.1 t.2.1 t.2.2).sum := by
  unfold brieskornConnectedSumCasson; rfl

/-- Empty connected sum (`S^3`) has Casson invariant `0`. -/
@[simp] theorem brieskornConnectedSumCasson_nil : brieskornConnectedSumCasson [] = 0 := by
  simp [brieskornConnectedSumCasson_def]

/-- Singleton evaluation of `brieskornConnectedSumCasson`. -/
@[simp] theorem brieskornConnectedSumCasson_singleton (a b c : ℕ) :
    brieskornConnectedSumCasson [(a, b, c)] = brieskornCassonInvariant a b c := by
  simp [brieskornConnectedSumCasson_def]

/-- Connected-sum additivity of `brieskornConnectedSumCasson` under list concatenation. -/
@[simp] theorem brieskornConnectedSumCasson_append (L₁ L₂ : List (ℕ × ℕ × ℕ)) :
    brieskornConnectedSumCasson (L₁ ++ L₂) =
      brieskornConnectedSumCasson L₁ + brieskornConnectedSumCasson L₂ := by
  simp [brieskornConnectedSumCasson_def]

end PaperLib.LowDimTopology.Casson.DedekindSurgery
