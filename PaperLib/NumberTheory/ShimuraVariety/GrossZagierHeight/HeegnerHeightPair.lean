/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gross–Zagier Local Height Pairings and Heegner Point Height Algebra

Textbook local archimedean and non-archimedean Néron–Tate height pairings of Heegner points
following Gross–Zagier (1986, Chapters II–III), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Discriminants, Kronecker characters, and the Heegner hypothesis**: `kroneckerPrime`,
   `kroneckerChar` (complete multiplicativity), `ImaginaryQuadDiscr`, `quadHalfUnits` (`u_K`),
   and `HeegnerHypothesis D N` (`χ_D(p) = 1` for all primes `p ∣ N`).
2. **Binary quadratic forms and genus Dirichlet convolutions**: `qformEval`, `IsPosDefQForm`
   (including `D < 0`), `qformRepList` (with `qformRepList_nodup`), `qformRepCount`,
   `idealClassRepCount` (`r_A(n)`), `kroneckerDivisorSum` (`r_D(n)`), `genusRepSum`
   (`r_{D₁,D₂}(n)`), and `classCharRepSum` (`r_χ(n)`), with coprime multiplicativity, prime-power
   formulas, nonnegativity, odd-inert vanishing, and divisor bounds.
3. **Inert-prime non-archimedean local intersection multiplicities (Ch. III, Prop. 5.1)**:
   `gzLocalMult` (restricted to inert primes `χ_D(p) = -1`), `gzLocalIntersection`,
   `gzLocalGenusIntersection` (with symmetry, `D₁ = 1` specialization, and split/ramified/even
   vanishing), and `gzFiniteHeightTerm`, with split, ramified, level-prime, and even-valuation
   vanishing, strict positivity at odd inert valuations, and two-inert-prime cancellation.
4. **Archimedean Green function `G_s(z₁, z₂)` and Legendre-`Q_{s-1}` kernel (Ch. II, §2)**:
   `hyperbolicPairInv`, `legendreQ`, and `archGreen`, with integrability, positivity,
   `SL(2, ℝ)`-invariance, symmetry, monotonicity, decay, closed forms for `Q_0` and `Q_1`, and
   the logarithmic singularity `archGreen 1 z₁ z₂ ~ -2 log ‖z₁ - z₂‖` as `z₁ → z₂`.
5. **Global Néron–Tate height pairing and Hecke equivariance**: `localHeightPairing`,
   `globalNeronHeight`, `heckeAct`, `heckeActℂ`, `classGroupHeightPairing`, and
   `globalClassGroupHeight`, with additivity, symmetry, Hecke commutativity, self-adjointness
   `⟨T_m y₁, y₂⟩_NT = ⟨y₁, T_m y₂⟩_NT`, and character diagonalization.
6. **Closed `0`-binder realizations (`D = -3, -4, -7, -8`) and `4` sharp counterexamples**.

## References

* B. H. Gross and D. B. Zagier, *Heegner points and derivatives of L-series*, Invent. Math.
  **84** (1986), no. 2, 225–320.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of
  the Mathematical Society of Japan **11**, Princeton University Press (1971).
* D. Zagier, *Modular points, modular curves, modular surfaces and modular forms*, in *Workshop
  Bonn 1984*, Lecture Notes in Math. **1111**, Springer (1985), 225–248.

## Tags

Heegner points, Gross-Zagier, Kronecker character, Heegner hypothesis, local height pairing,
Legendre function, archimedean Green function, Neron-Tate height, Shimura variety
-/

open Asymptotics Finset Filter MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate MatrixGroups Topology

namespace PaperLib.NumberTheory.ShimuraVariety.GrossZagierHeight

/-! ### 1. Imaginary Quadratic Discriminants, Kronecker Character, and Heegner Hypothesis -/

public section KroneckerHeegner

/-- Prime Kronecker symbol `(D / p)`: at `p = 2` gives `0` if `2 ∣ D`, `1` if `D ≡ ±1 (mod 8)`,
and `-1` otherwise; at odd `p` agrees with `jacobiSym D p`. -/
@[expose] def kroneckerPrime (D : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then if D % 2 = 0 then 0 else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1
  else jacobiSym D p

/-- Completely multiplicative Kronecker character `χ_D(n)` on `ℕ` (`χ_D(0) = 0`, `χ_D(1) = 1`). -/
@[expose] def kroneckerChar (D : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else (n.primeFactorsList.map (kroneckerPrime D)).prod

/-- Value `kroneckerChar D 0 = 0`. -/
@[simp] theorem kroneckerChar_zero (D : ℤ) : kroneckerChar D 0 = 0 := rfl

/-- Value `kroneckerChar D 1 = 1`. -/
@[simp] theorem kroneckerChar_one (D : ℤ) : kroneckerChar D 1 = 1 := by simp [kroneckerChar]

/-- On any prime `p`, `kroneckerChar D p = kroneckerPrime D p`. -/
theorem kroneckerChar_prime (D : ℤ) {p : ℕ} (hp : p.Prime) :
    kroneckerChar D p = kroneckerPrime D p := by
  simp [kroneckerChar, hp.ne_zero, Nat.primeFactorsList_prime hp]

/-- Complete multiplicativity `χ_D(m * n) = χ_D(m) * χ_D(n)`. -/
theorem kroneckerChar_mul (D : ℤ) (m n : ℕ) :
    kroneckerChar D (m * n) = kroneckerChar D m * kroneckerChar D n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [kroneckerChar, hm, hn, hmn, ↓reduceIte]
  rw [((Nat.perm_primeFactorsList_mul hm hn).map (kroneckerPrime D)).prod_eq,
    List.map_append, List.prod_append]

/-- Power formula `χ_D(n ^ k) = χ_D(n) ^ k`. -/
theorem kroneckerChar_pow (D : ℤ) (n k : ℕ) :
    kroneckerChar D (n ^ k) = (kroneckerChar D n) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, kroneckerChar_mul, ih]

/-- Prime Kronecker symbol values lie in `{-1, 0, 1}`. -/
theorem kroneckerPrime_mem (D : ℤ) (p : ℕ) :
    kroneckerPrime D p = -1 ∨ kroneckerPrime D p = 0 ∨ kroneckerPrime D p = 1 := by
  unfold kroneckerPrime; split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · rcases jacobiSym.trichotomy D p with h | h | h <;> simp [h]
/-- The Kronecker character takes values in `{-1, 0, 1}`. -/
theorem kroneckerChar_mem (D : ℤ) (n : ℕ) :
    kroneckerChar D n = -1 ∨ kroneckerChar D n = 0 ∨ kroneckerChar D n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn; · exact Or.inr (Or.inl rfl)
  simp only [kroneckerChar, hn, ↓reduceIte]
  induction n.primeFactorsList with
  | nil => exact Or.inr (Or.inr rfl)
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases kroneckerPrime_mem D p with hp | hp | hp <;> rcases ih with h | h | h <;> simp [hp, h]
/-- Uniform bound `|χ_D(n)| ≤ 1`. -/
theorem abs_kroneckerChar_le_one (D : ℤ) (n : ℕ) : |kroneckerChar D n| ≤ 1 := by
  rcases kroneckerChar_mem D n with h | h | h <;> simp [h]
/-- For `D = 1`, `kroneckerChar 1 n = 1` for every `n ≠ 0`. -/
theorem kroneckerChar_one_left {n : ℕ} (hn : n ≠ 0) : kroneckerChar 1 n = 1 := by
  simp only [kroneckerChar, hn, ↓reduceIte]
  refine List.prod_eq_one fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
  exact if hp2 : p = 2 then by subst hp2; rfl else by simp [kroneckerPrime, hp2]
/-- Imaginary quadratic fundamental discriminant `D < 0`. -/
@[expose] def ImaginaryQuadDiscr (D : ℤ) : Prop := D < 0 ∧ Int.IsFundamentalDiscr D
/-- Unit-group half-order `u_K = |O_K^×| / 2` (`3` for `-3`, `2` for `-4`, else `1`). -/
@[expose] def quadHalfUnits (D : ℤ) : ℕ := if D = -3 then 3 else if D = -4 then 2 else 1

/-- Positivity `0 < quadHalfUnits D`. -/
theorem quadHalfUnits_pos (D : ℤ) : 0 < quadHalfUnits D := by
  unfold quadHalfUnits; split_ifs <;> omega
/-- Value `quadHalfUnits (-3) = 3`. -/
@[simp] theorem quadHalfUnits_neg_three : quadHalfUnits (-3) = 3 := by simp [quadHalfUnits]
/-- Value `quadHalfUnits (-4) = 2`. -/
@[simp] theorem quadHalfUnits_neg_four : quadHalfUnits (-4) = 2 := by simp [quadHalfUnits]
/-- For every discriminant `D < -4`, `quadHalfUnits D = 1`. -/
theorem quadHalfUnits_of_lt_neg_four {D : ℤ} (hD : D < -4) : quadHalfUnits D = 1 := by
  unfold quadHalfUnits; split_ifs <;> omega

/-- Heegner hypothesis for `(D, N)`: `D < 0` fundamental, `0 < N`, and `χ_D(p) = 1` for all
primes `p ∣ N`. -/
@[expose] def HeegnerHypothesis (D : ℤ) (N : ℕ) : Prop :=
  ImaginaryQuadDiscr D ∧ 0 < N ∧ ∀ p : ℕ, p.Prime → p ∣ N → kroneckerChar D p = 1

/-- Under `HeegnerHypothesis D N`, `χ_D(d) = 1` for every divisor `d ∣ N`. -/
theorem HeegnerHypothesis.kroneckerChar_eq_one_of_dvd {D : ℤ} {N d : ℕ}
    (hH : HeegnerHypothesis D N) (hdN : d ∣ N) : kroneckerChar D d = 1 := by
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdN hH.2.1).ne'
  simp only [kroneckerChar, hd0, ↓reduceIte]
  refine List.prod_eq_one fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  have hpp := Nat.prime_of_mem_primeFactorsList hp
  have hval := hH.2.2 p hpp ((Nat.dvd_of_mem_primeFactorsList hp).trans hdN)
  rwa [kroneckerChar_prime D hpp] at hval

/-- Under `HeegnerHypothesis D N`, `χ_D(N) = 1`. -/
theorem HeegnerHypothesis.kroneckerChar_level {D : ℤ} {N : ℕ}
    (hH : HeegnerHypothesis D N) : kroneckerChar D N = 1 :=
  hH.kroneckerChar_eq_one_of_dvd dvd_rfl

/-- Product stability of `HeegnerHypothesis`. -/
theorem HeegnerHypothesis.mul {D : ℤ} {N₁ N₂ : ℕ}
    (h₁ : HeegnerHypothesis D N₁) (h₂ : HeegnerHypothesis D N₂) :
    HeegnerHypothesis D (N₁ * N₂) :=
  ⟨h₁.1, Nat.mul_pos h₁.2.1 h₂.2.1, fun p hp h =>
    (hp.dvd_mul.mp h).elim (h₁.2.2 p hp) (h₂.2.2 p hp)⟩
/-- Divisor stability of `HeegnerHypothesis`. -/
theorem HeegnerHypothesis.of_dvd {D : ℤ} {M N : ℕ}
    (hH : HeegnerHypothesis D N) (hM : 0 < M) (hMN : M ∣ N) : HeegnerHypothesis D M :=
  ⟨hH.1, hM, fun p hp hpM => hH.2.2 p hp (hpM.trans hMN)⟩

/-! ### 2. Binary Quadratic Forms, Ideal-Class Representation Numbers, and Genus Convolutions -/

/-- Binary quadratic form evaluation `Q(x, y) = a x^2 + b x y + c y^2`. -/
@[expose] def qformEval (a b c x y : ℤ) : ℤ := a * x ^ 2 + b * x * y + c * y ^ 2

/-- Positive-definite binary quadratic form predicate of negative discriminant
`D = b^2 - 4 a c < 0`. -/
@[expose] def IsPosDefQForm (D a b c : ℤ) : Prop := D < 0 ∧ 0 < a ∧ b ^ 2 - 4 * a * c = D

/-- Completion-of-the-square identity `4 a Q(x, y) = (2 a x + b y)^2 + (-D) y^2`. -/
theorem four_mul_qformEval {D a b c : ℤ} (hQ : IsPosDefQForm D a b c) (x y : ℤ) :
    4 * a * qformEval a b c x y = (2 * a * x + b * y) ^ 2 + (-D) * y ^ 2 := by
  have := hQ.2.2; unfold qformEval; nlinarith

/-- Computable list of integer pairs `(x, y)` in the bounding box `|y| ≤ a n + 1`,
`|x| ≤ (1 + |b|)(a n + 1)` satisfying `a x^2 + b x y + c y^2 = n`. -/
@[expose] def qformRepList (a b c : ℤ) (n : ℕ) : List (ℤ × ℤ) :=
  let B : ℕ := a.toNat * n + 1
  let X : ℕ := B + b.natAbs * B
  let xs : List ℤ := (List.range (2 * X + 1)).map fun (i : ℕ) => (i : ℤ) - (X : ℤ)
  let ys : List ℤ := (List.range (2 * B + 1)).map fun (j : ℕ) => (j : ℤ) - (B : ℤ)
  (xs.flatMap fun x => ys.map fun y => (x, y)).filter fun p =>
    decide (qformEval a b c p.1 p.2 = (n : ℤ))

/-- Representation count `R_Q(n) = #{(x, y) ∈ ℤ × ℤ | Q(x, y) = n}`. -/
@[expose] def qformRepCount (a b c : ℤ) (n : ℕ) : ℕ := (qformRepList a b c n).length

/-- `qformRepList a b c n` is duplicate-free, so `qformRepCount a b c n` equals the exact
cardinality of the finite representation set. -/
theorem qformRepList_nodup (a b c : ℤ) (n : ℕ) : (qformRepList a b c n).Nodup := by
  unfold qformRepList
  refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨fun _ _ => ?_, ?_⟩)
  · exact (List.nodup_range.map fun _ _ h => by omega).map fun _ _ h => (Prod.mk.inj h).2
  · exact (List.nodup_range.map fun _ _ h => by omega).imp fun {_ _} hne _ hp₁ hp₂ => by
      rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm

/-- Completeness of `qformRepList`: for positive-definite `(a, b, c)` of negative discriminant
`D`, `(x, y) ∈ qformRepList a b c n ↔ qformEval a b c x y = n`. -/
theorem mem_qformRepList_iff {D a b c x y : ℤ} {n : ℕ} (hQ : IsPosDefQForm D a b c) :
    (x, y) ∈ qformRepList a b c n ↔ qformEval a b c x y = (n : ℤ) := by
  constructor
  · intro hmem; simp only [qformRepList, List.mem_filter, decide_eq_true_eq] at hmem; exact hmem.2
  · intro heq
    have hD : D < 0 := hQ.1; have ha : 0 < a := hQ.2.1
    have hsq := four_mul_qformEval hQ x y; rw [heq] at hsq
    let B : ℕ := a.toNat * n + 1; let X : ℕ := B + b.natAbs * B
    have hB_eq : (B : ℤ) = a * (n : ℤ) + 1 := by
      simp only [B, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Int.toNat_of_nonneg ha.le]
    have h4B : 4 * a * (n : ℤ) ≤ (B : ℤ) ^ 2 := by rw [hB_eq]; nlinarith [sq_nonneg (a * n - 1)]
    have hy_abs : |y| ≤ (B : ℤ) := by
      have : y ^ 2 ≤ (B : ℤ) ^ 2 := by nlinarith [sq_nonneg (2 * a * x + b * y), sq_nonneg y]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hlin_abs : |2 * a * x + b * y| ≤ (B : ℤ) := by
      have : (2 * a * x + b * y) ^ 2 ≤ (B : ℤ) ^ 2 := by nlinarith [sq_nonneg y]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hx_abs : |x| ≤ (X : ℤ) := by
      have h1 : |2 * a * x| ≤ |2 * a * x + b * y| + |b * y| := by
        simpa [add_assoc] using abs_add_le (2 * a * x + b * y) (-(b * y))
      have h2 : |2 * a * x| = 2 * a * |x| := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℤ) < 2 * a)]
      have h3 : |b * y| ≤ |b| * (B : ℤ) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy_abs (abs_nonneg b)
      have hX : (X : ℤ) = (B : ℤ) + |b| * (B : ℤ) := by simp [X]
      rw [hX]; nlinarith [abs_nonneg x]
    have hmem_range : ∀ (M : ℕ) (z : ℤ), |z| ≤ (M : ℤ) →
        z ∈ (List.range (2 * M + 1)).map fun (i : ℕ) => (i : ℤ) - (M : ℤ) := fun M z hz => by
      rcases abs_le.mp hz with ⟨hlo, hhi⟩; have hnn : 0 ≤ z + (M : ℤ) := by linarith
      refine List.mem_map.mpr ⟨(z + (M : ℤ)).toNat, List.mem_range.mpr (Int.ofNat_lt.mp ?_), ?_⟩
      · rw [Int.toNat_of_nonneg hnn]; push_cast; linarith
      · rw [Int.toNat_of_nonneg hnn]; ring
    change (x, y) ∈ (((List.range (2 * X + 1)).map fun (i : ℕ) => (i : ℤ) - (X : ℤ)).flatMap
      fun x' => ((List.range (2 * B + 1)).map fun (j : ℕ) => (j : ℤ) - (B : ℤ)).map
        fun y' => (x', y')).filter fun p => decide (qformEval a b c p.1 p.2 = (n : ℤ))
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨List.mem_flatMap.mpr ⟨x, hmem_range X x hx_abs,
      List.mem_map.mpr ⟨y, hmem_range B y hy_abs, rfl⟩⟩, heq⟩

/-- Kronecker–Dirichlet convolution `r_D(n) = ∑_{d ∣ n} χ_D(d)`. -/
@[expose] def kroneckerDivisorSum (D : ℤ) (n : ℕ) : ℤ := ∑ d ∈ n.divisors, kroneckerChar D d

/-- Value `kroneckerDivisorSum D 0 = 0`. -/
@[simp] theorem kroneckerDivisorSum_zero (D : ℤ) : kroneckerDivisorSum D 0 = 0 := by
  simp [kroneckerDivisorSum]

/-- Value `kroneckerDivisorSum D 1 = 1`. -/
@[simp] theorem kroneckerDivisorSum_one (D : ℤ) : kroneckerDivisorSum D 1 = 1 := by
  simp [kroneckerDivisorSum]

/-- Genus-character Dirichlet convolution `r_{D₁, D₂}(n) = ∑_{d ∣ n} χ_{D₁}(d) χ_{D₂}(n / d)`. -/
@[expose] def genusRepSum (D₁ D₂ : ℤ) (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, kroneckerChar D₁ d * kroneckerChar D₂ (n / d)

/-- Value `genusRepSum D₁ D₂ 0 = 0`. -/
@[simp] theorem genusRepSum_zero (D₁ D₂ : ℤ) : genusRepSum D₁ D₂ 0 = 0 := by simp [genusRepSum]

/-- Value `genusRepSum D₁ D₂ 1 = 1`. -/
@[simp] theorem genusRepSum_one (D₁ D₂ : ℤ) : genusRepSum D₁ D₂ 1 = 1 := by simp [genusRepSum]

/-- Symmetry `r_{D₁, D₂}(n) = r_{D₂, D₁}(n)`. -/
theorem genusRepSum_symm (D₁ D₂ : ℤ) (n : ℕ) : genusRepSum D₁ D₂ n = genusRepSum D₂ D₁ n := by
  unfold genusRepSum
  refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd; rcases Nat.mem_divisors.mp hd with ⟨h, hn0⟩
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h, hn0⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (Nat.mem_divisors.mp hd₁).1; have h2 := (Nat.mem_divisors.mp hd₂).1
    have hn0 := (Nat.mem_divisors.mp hd₁).2
    have hmul : d₁ * (n / d₁) = d₂ * (n / d₂) := by
      rw [Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
    have hqne : n / d₁ ≠ 0 := Nat.div_ne_zero_iff.mpr
      ⟨(Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero hn0)).ne',
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h1⟩
    rw [heq] at hmul; exact mul_right_cancel₀ (heq ▸ hqne) hmul
  · intro d hd; rcases Nat.mem_divisors.mp hd with ⟨h, hn0⟩
    exact ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h, hn0⟩, Nat.div_div_self h hn0⟩
  · intro d hd; rcases Nat.mem_divisors.mp hd with ⟨h, hn0⟩
    rw [Nat.div_div_self h hn0, mul_comm]

/-- Specialization `genusRepSum 1 D n = kroneckerDivisorSum D n`. -/
theorem genusRepSum_one_left (D : ℤ) (n : ℕ) : genusRepSum 1 D n = kroneckerDivisorSum D n := by
  rw [genusRepSum_symm]; unfold genusRepSum kroneckerDivisorSum
  refine Finset.sum_congr rfl fun d hd => ?_
  rcases Nat.mem_divisors.mp hd with ⟨h, hn0⟩
  have hnd : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
    ⟨(Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hn0)).ne',
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h⟩
  rw [kroneckerChar_one_left hnd, mul_one]

/-- Divisor-sum factorization on coprime products `m * n`. -/
theorem sum_divisors_mul_coprime {R : Type*} [AddCommMonoid R] {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) (f : ℕ → ℕ → R) :
    ∑ d ∈ (m * n).divisors, f d (m * n / d) =
      ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, f (a * b) ((m / a) * (n / b)) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.mem_divisors.mp hp1).1 (Nat.mem_divisors.mp hp2).1, mul_ne_zero hm hn⟩
  · intro p hp q hq heq
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    have h1 := (Nat.mem_divisors.mp hp1).1; have h2 := (Nat.mem_divisors.mp hp2).1
    have h3 := (Nat.mem_divisors.mp hq1).1; have h4 := (Nat.mem_divisors.mp hq2).1
    have h13 : p.1 = q.1 := Nat.dvd_antisymm
      (((hcop.coprime_dvd_left h1).coprime_dvd_right h4).dvd_of_dvd_mul_right ⟨p.2, heq.symm⟩)
      (((hcop.coprime_dvd_left h3).coprime_dvd_right h2).dvd_of_dvd_mul_right ⟨q.2, heq⟩)
    exact Prod.ext h13 (mul_left_cancel₀
      (Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero hm)).ne' (h13 ▸ heq))
  · intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    refine ⟨(Nat.gcd d m, Nat.gcd d n), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d m, hm⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d n, hn⟩⟩, ?_⟩
    have hcop_g : Nat.Coprime (Nat.gcd d m) (Nat.gcd d n) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right d m)).coprime_dvd_right (Nat.gcd_dvd_right d n)
    refine Nat.dvd_antisymm
      (hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)) ?_
    have hd1 : d ∣ Nat.gcd d m * n := by
      rw [← Nat.gcd_mul_right]; exact Nat.dvd_gcd (dvd_mul_right d n) hdvd
    have hdiv : d / Nat.gcd d m ∣ n :=
      (mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero hm)).ne').mp
        (by rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)])
    have hmul := mul_dvd_mul_left (Nat.gcd d m)
      (Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d m)) hdiv)
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)] at hmul
  · intro p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Nat.mul_div_mul_comm (Nat.mem_divisors.mp hp1).1 (Nat.mem_divisors.mp hp2).1]

/-- Coprime multiplicativity `r_{D₁, D₂}(m * n) = r_{D₁, D₂}(m) * r_{D₁, D₂}(n)`. -/
theorem genusRepSum_mul_coprime (D₁ D₂ : ℤ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    genusRepSum D₁ D₂ (m * n) = genusRepSum D₁ D₂ m * genusRepSum D₁ D₂ n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  unfold genusRepSum
  rw [sum_divisors_mul_coprime (R := ℤ) hm hn hcop
    (fun d e => kroneckerChar D₁ d * kroneckerChar D₂ e), Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [kroneckerChar_mul, kroneckerChar_mul]; ring

/-- Coprime multiplicativity of `kroneckerDivisorSum D`. -/
theorem kroneckerDivisorSum_mul_coprime (D : ℤ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    kroneckerDivisorSum D (m * n) = kroneckerDivisorSum D m * kroneckerDivisorSum D n := by
  simpa only [← genusRepSum_one_left] using genusRepSum_mul_coprime 1 D hcop

/-- Prime-power evaluation of `kroneckerDivisorSum D (p ^ k)`. -/
theorem kroneckerDivisorSum_prime_pow (D : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    kroneckerDivisorSum D (p ^ k) = ∑ j ∈ Finset.range (k + 1), (kroneckerChar D p) ^ j := by
  unfold kroneckerDivisorSum; rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ => by simpa using kroneckerChar_pow D p j

/-- Evaluation `kroneckerDivisorSum D p = 1 + kroneckerChar D p` for prime `p`. -/
theorem kroneckerDivisorSum_prime (D : ℤ) {p : ℕ} (hp : p.Prime) :
    kroneckerDivisorSum D p = 1 + kroneckerChar D p := by
  simpa [Finset.sum_range_succ] using kroneckerDivisorSum_prime_pow D hp 1

/-- Split prime-power formula: `χ_D(p) = 1 → r_D(p ^ k) = k + 1`. -/
theorem kroneckerDivisorSum_prime_pow_split {D : ℤ} {p : ℕ} (hp : p.Prime)
    (hsp : kroneckerChar D p = 1) (k : ℕ) : kroneckerDivisorSum D (p ^ k) = (k : ℤ) + 1 := by
  rw [kroneckerDivisorSum_prime_pow D hp, hsp]; simp

/-- Ramified prime-power formula: `χ_D(p) = 0 → r_D(p ^ k) = 1`. -/
theorem kroneckerDivisorSum_prime_pow_ramified {D : ℤ} {p : ℕ} (hp : p.Prime)
    (hram : kroneckerChar D p = 0) (k : ℕ) : kroneckerDivisorSum D (p ^ k) = 1 := by
  rw [kroneckerDivisorSum_prime_pow D hp, hram, Finset.sum_range_succ']; simp

/-- Inert prime-power formula: `χ_D(p) = -1 → r_D(p ^ k) = if Even k then 1 else 0`. -/
theorem kroneckerDivisorSum_prime_pow_inert {D : ℤ} {p : ℕ} (hp : p.Prime)
    (hin : kroneckerChar D p = -1) (k : ℕ) :
    kroneckerDivisorSum D (p ^ k) = if Even k then 1 else 0 := by
  rw [kroneckerDivisorSum_prime_pow D hp, hin]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : Even k
    · rcases hk with ⟨m, rfl⟩; simp [← two_mul, pow_succ, pow_mul]
    · rcases Nat.not_even_iff_odd.mp hk with ⟨m, rfl⟩
      have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      simp [hev, hk, pow_succ, pow_mul]

/-- Prime-power Euler product factorization of any coprime-multiplicative function on `ℕ`. -/
theorem mult_eq_prod_primeFactors {R : Type*} [CommMonoid R] {f : ℕ → R}
    (hf1 : f 1 = 1) (hfmul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b)
    {n : ℕ} (hn : n ≠ 0) :
    f n = ∏ p ∈ n.primeFactors, f (p ^ (n.factorization p)) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  have hgo : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      f (∏ p ∈ S, p ^ (n.factorization p)) = ∏ p ∈ S, f (p ^ (n.factorization p)) := by
    intro S; induction S using Finset.cons_induction with
    | empty => intro _; simpa using hf1
    | cons a s ha ih =>
      intro hpr; rw [Finset.prod_cons, Finset.prod_cons]
      have ha_pr := hpr a (Finset.mem_cons_self a s)
      have hcop : Nat.Coprime (a ^ n.factorization a) (∏ p ∈ s, p ^ n.factorization p) :=
        Nat.Coprime.prod_right fun p hp =>
          ((Nat.coprime_primes ha_pr (hpr p (Finset.mem_cons_of_mem hp))).mpr
            (fun h => ha (h ▸ hp))).pow _ _
      rw [hfmul _ _ hcop, ih (fun p hp => hpr p (Finset.mem_cons_of_mem hp))]
  exact hgo n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

/-- Prime-power factorization of `kroneckerDivisorSum D n` for `n ≠ 0`. -/
theorem kroneckerDivisorSum_eq_prod_primeFactors (D : ℤ) {n : ℕ} (hn : n ≠ 0) :
    kroneckerDivisorSum D n =
      ∏ p ∈ n.primeFactors, kroneckerDivisorSum D (p ^ (n.factorization p)) :=
  mult_eq_prod_primeFactors (kroneckerDivisorSum_one D)
    (fun _ _ h => kroneckerDivisorSum_mul_coprime D h) hn

/-- Nonnegativity `0 ≤ kroneckerDivisorSum D n`. -/
theorem kroneckerDivisorSum_nonneg (D : ℤ) (n : ℕ) : 0 ≤ kroneckerDivisorSum D n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [kroneckerDivisorSum_eq_prod_primeFactors D hn]
  refine Finset.prod_nonneg fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  rcases kroneckerChar_mem D p with h | h | h
  · rw [kroneckerDivisorSum_prime_pow_inert hpr h]; split_ifs <;> norm_num
  · rw [kroneckerDivisorSum_prime_pow_ramified hpr h]; norm_num
  · rw [kroneckerDivisorSum_prime_pow_split hpr h]; positivity

/-- Odd inert prime valuation forces `kroneckerDivisorSum D n = 0`. -/
theorem kroneckerDivisorSum_eq_zero_of_inert_odd {D : ℤ} {p n : ℕ}
    (hp : p.Prime) (hin : kroneckerChar D p = -1) (hodd : Odd (n.factorization p)) :
    kroneckerDivisorSum D n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [kroneckerDivisorSum_eq_prod_primeFactors D hn]
  have hpos : 0 < n.factorization p := by rcases hodd with ⟨k, hk⟩; omega
  have hmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_iff_one_le_factorization hn).mpr hpos, hn⟩
  refine Finset.prod_eq_zero hmem ?_
  rw [kroneckerDivisorSum_prime_pow_inert hp hin]
  simp [Nat.not_even_iff_odd.mpr hodd]

end KroneckerHeegner

public noncomputable section AnalyticAndHeightTheory

/-- Ideal-class representation number `r_A(n) = R_{Q_A}(n) / (2 u_K)`. -/
@[expose] def idealClassRepCount (D a b c : ℤ) (n : ℕ) : ℝ :=
  (qformRepCount a b c n : ℝ) / (2 * (quadHalfUnits D : ℝ))

/-- Nonnegativity of `idealClassRepCount`. -/
theorem idealClassRepCount_nonneg (D a b c : ℤ) (n : ℕ) : 0 ≤ idealClassRepCount D a b c n := by
  unfold idealClassRepCount; positivity

/-- Divisor upper bound `(kroneckerDivisorSum D n : ℝ) ≤ (n.divisors.card : ℝ)`. -/
theorem kroneckerDivisorSum_le_divisors_card (D : ℤ) (n : ℕ) :
    (kroneckerDivisorSum D n : ℝ) ≤ (n.divisors.card : ℝ) := by
  unfold kroneckerDivisorSum; push_cast
  calc ∑ d ∈ n.divisors, (kroneckerChar D d : ℝ)
      ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
        exact_mod_cast (abs_le.mp (abs_kroneckerChar_le_one D d)).2
    _ = (n.divisors.card : ℝ) := by simp

/-- Class-group character weighted representation sum `r_χ(n) = ∑_{A ∈ ι} χ(A) * r_A(n)`. -/
@[expose] def classCharRepSum {ι : Type*} [Fintype ι] (χ : ι → ℂ) (rClass : ι → ℕ → ℝ) (n : ℕ) :
    ℂ := ∑ A : ι, χ A * (rClass A n : ℂ)

/-- Additivity of `classCharRepSum` in `χ`. -/
theorem classCharRepSum_add {ι : Type*} [Fintype ι] (χ₁ χ₂ : ι → ℂ)
    (rClass : ι → ℕ → ℝ) (n : ℕ) :
    classCharRepSum (fun A => χ₁ A + χ₂ A) rClass n =
      classCharRepSum χ₁ rClass n + classCharRepSum χ₂ rClass n := by
  simp [classCharRepSum, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `classCharRepSum` in `χ`. -/
theorem classCharRepSum_smul {ι : Type*} [Fintype ι] (c : ℂ) (χ : ι → ℂ)
    (rClass : ι → ℕ → ℝ) (n : ℕ) :
    classCharRepSum (fun A => c * χ A) rClass n = c * classCharRepSum χ rClass n := by
  simp [classCharRepSum, mul_assoc, Finset.mul_sum]

/-- Norm bound `‖r_χ(n)‖ ≤ ∑ A, ‖χ A‖ * |r_A(n)|`. -/
theorem norm_classCharRepSum_le {ι : Type*} [Fintype ι] (χ : ι → ℂ)
    (rClass : ι → ℕ → ℝ) (n : ℕ) :
    ‖classCharRepSum χ rClass n‖ ≤ ∑ A : ι, ‖χ A‖ * |rClass A n| := by
  calc ‖∑ A : ι, χ A * (rClass A n : ℂ)‖
      ≤ ∑ A : ι, ‖χ A * (rClass A n : ℂ)‖ := norm_sum_le _ _
    _ = ∑ A : ι, ‖χ A‖ * |rClass A n| :=
        Finset.sum_congr rfl fun _ _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-! ### 3. Inert-Prime Gross–Zagier Local Intersection Multiplicity (Ch. III, Prop. 5.1) -/

/-- Inert-prime non-archimedean Gross–Zagier intersection multiplicity weight at prime `p` and
index `m` (Gross–Zagier 1986, Ch. III, Prop. 5.1): returns `((ord_p(m) + 1) / 2) * log p` when
`p` is prime, `p` is inert in `ℚ(√D)` (`χ_D(p) = -1`), and `ord_p(m)` is odd; returns `0`
otherwise (including split primes `χ_D(p) = 1`, ramified primes `χ_D(p) = 0`, and even
valuations). -/
@[expose] def gzLocalMult (D : ℤ) (p m : ℕ) : ℝ :=
  if p.Prime ∧ kroneckerChar D p = -1 ∧ Odd (m.factorization p) then
    ((((m.factorization p + 1) / 2 : ℕ) : ℝ)) * Real.log p
  else 0

/-- Vanishing of `gzLocalMult` at `m = 0`. -/
@[simp] theorem gzLocalMult_zero (D : ℤ) (p : ℕ) : gzLocalMult D p 0 = 0 := by simp [gzLocalMult]

/-- Vanishing of `gzLocalMult` at every split prime (`χ_D(p) = 1`). -/
theorem gzLocalMult_eq_zero_of_split {D : ℤ} {p : ℕ} (hsp : kroneckerChar D p = 1) (m : ℕ) :
    gzLocalMult D p m = 0 := by unfold gzLocalMult; rw [hsp]; simp

/-- Vanishing of `gzLocalMult` at every ramified prime (`χ_D(p) = 0`). -/
theorem gzLocalMult_eq_zero_of_ramified {D : ℤ} {p : ℕ} (hram : kroneckerChar D p = 0) (m : ℕ) :
    gzLocalMult D p m = 0 := by unfold gzLocalMult; rw [hram]; simp

/-- Under `HeegnerHypothesis D N`, `gzLocalMult` vanishes at every prime `p ∣ N`. -/
theorem gzLocalMult_eq_zero_of_heegner_dvd {D : ℤ} {N p : ℕ}
    (hH : HeegnerHypothesis D N) (hp : p.Prime) (hpN : p ∣ N) (m : ℕ) :
    gzLocalMult D p m = 0 := gzLocalMult_eq_zero_of_split (hH.2.2 p hp hpN) m

/-- Vanishing of `gzLocalMult` whenever `ord_p(m)` is even. -/
theorem gzLocalMult_eq_zero_of_even {D : ℤ} {p m : ℕ} (hev : Even (m.factorization p)) :
    gzLocalMult D p m = 0 := by simp [gzLocalMult, Nat.not_odd_iff_even.mpr hev]

/-- Exact value of `gzLocalMult` at an inert prime (`χ_D(p) = -1`) with odd valuation `ord_p(m)`. -/
theorem gzLocalMult_of_odd {D : ℤ} {p m : ℕ} (hp : p.Prime)
    (hin : kroneckerChar D p = -1) (hodd : Odd (m.factorization p)) :
    gzLocalMult D p m = (((m.factorization p : ℝ) + 1) / 2) * Real.log p := by
  unfold gzLocalMult; split_ifs with h
  · rcases hodd with ⟨k, hk⟩
    rw [show (m.factorization p + 1) / 2 = k + 1 by omega, hk]; push_cast; ring
  · exact absurd ⟨hp, hin, hodd⟩ h

/-- Nonnegativity `0 ≤ gzLocalMult D p m`. -/
theorem gzLocalMult_nonneg (D : ℤ) (p m : ℕ) : 0 ≤ gzLocalMult D p m := by
  unfold gzLocalMult; split_ifs with h
  · have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast h.1.one_le); positivity
  · exact le_rfl

/-- Strict positivity of `gzLocalMult D p m` for an inert prime `p` (`χ_D(p) = -1`) with odd
valuation `ord_p(m)`. -/
theorem gzLocalMult_pos {D : ℤ} {p m : ℕ} (hp : p.Prime)
    (hin : kroneckerChar D p = -1) (hodd : Odd (m.factorization p)) :
    0 < gzLocalMult D p m := by
  rw [gzLocalMult_of_odd hp hin hodd]
  have : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt); positivity

/-- `gzLocalMult D p m` depends on `m` only through `m.factorization p`. -/
theorem gzLocalMult_eq_of_factorization_eq {D : ℤ} {p m₁ m₂ : ℕ}
    (hfac : m₁.factorization p = m₂.factorization p) :
    gzLocalMult D p m₁ = gzLocalMult D p m₂ := by
  unfold gzLocalMult; rw [hfac]

/-- Inert-prime local non-archimedean Gross–Zagier intersection pairing weighted by
`r_D(m / p^{v_p(m)})`. -/
@[expose] def gzLocalIntersection (D : ℤ) (p m : ℕ) : ℝ :=
  gzLocalMult D p m * (kroneckerDivisorSum D (m / p ^ (m.factorization p)) : ℝ)

/-- Prime-weighted product expansion of `gzLocalIntersection D p m`. -/
theorem gzLocalIntersection_eq (D : ℤ) (p m : ℕ) :
    gzLocalIntersection D p m =
      gzLocalMult D p m * (kroneckerDivisorSum D (m / p ^ (m.factorization p)) : ℝ) := rfl

/-- Genus-weighted inert-prime local non-archimedean Gross–Zagier intersection term for
`D = D₁ D₂ < 0`, carrying the local quaternion-class sign `χ_{max(D₁, D₂)}(p) = χ([B_p])`
(Gross–Zagier 1986, Ch. III, Prop. 5.1). -/
@[expose] def gzLocalGenusIntersection (D₁ D₂ : ℤ) (p m : ℕ) : ℝ :=
  (kroneckerChar (max D₁ D₂) p : ℝ) * gzLocalMult (D₁ * D₂) p m *
    (genusRepSum D₁ D₂ (m / p ^ (m.factorization p)) : ℝ)

/-- Symmetry `gzLocalGenusIntersection D₁ D₂ p m = gzLocalGenusIntersection D₂ D₁ p m`. -/
theorem gzLocalGenusIntersection_symm (D₁ D₂ : ℤ) (p m : ℕ) :
    gzLocalGenusIntersection D₁ D₂ p m = gzLocalGenusIntersection D₂ D₁ p m := by
  unfold gzLocalGenusIntersection; rw [max_comm D₁ D₂, mul_comm D₁ D₂, genusRepSum_symm]

/-- Specialization `gzLocalGenusIntersection 1 D p m = gzLocalIntersection D p m` for `D < 0`. -/
theorem gzLocalGenusIntersection_one_left {D : ℤ} (hD : D < 0) (p m : ℕ) :
    gzLocalGenusIntersection 1 D p m = gzLocalIntersection D p m := by
  unfold gzLocalGenusIntersection gzLocalIntersection
  rw [max_eq_left (by omega : D ≤ 1), one_mul, genusRepSum_one_left]
  by_cases hp : p = 0
  · subst hp; simp [gzLocalMult]
  · rw [kroneckerChar_one_left hp]; norm_num

/-- Vanishing of `gzLocalGenusIntersection` at split primes (`χ_{D₁ D₂}(p) = 1`). -/
theorem gzLocalGenusIntersection_eq_zero_of_split {D₁ D₂ : ℤ} {p : ℕ}
    (hsp : kroneckerChar (D₁ * D₂) p = 1) (m : ℕ) : gzLocalGenusIntersection D₁ D₂ p m = 0 := by
  unfold gzLocalGenusIntersection; rw [gzLocalMult_eq_zero_of_split hsp, mul_zero, zero_mul]

/-- Vanishing of `gzLocalGenusIntersection` at ramified primes (`χ_{D₁ D₂}(p) = 0`). -/
theorem gzLocalGenusIntersection_eq_zero_of_ramified {D₁ D₂ : ℤ} {p : ℕ}
    (hram : kroneckerChar (D₁ * D₂) p = 0) (m : ℕ) : gzLocalGenusIntersection D₁ D₂ p m = 0 := by
  unfold gzLocalGenusIntersection; rw [gzLocalMult_eq_zero_of_ramified hram, mul_zero, zero_mul]

/-- Vanishing of `gzLocalGenusIntersection` at even valuations `ord_p(m)`. -/
theorem gzLocalGenusIntersection_eq_zero_of_even {D₁ D₂ : ℤ} {p m : ℕ}
    (hev : Even (m.factorization p)) : gzLocalGenusIntersection D₁ D₂ p m = 0 := by
  unfold gzLocalGenusIntersection; rw [gzLocalMult_eq_zero_of_even hev, mul_zero, zero_mul]

/-- Global inert-prime finite (non-archimedean) Gross–Zagier intersection sum over all primes
`p ∣ m` (matches `-deriv (twistedKroneckerSum D m) 0` whenever `(m, D) = 1`). -/
@[expose] def gzFiniteHeightTerm (D : ℤ) (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors, gzLocalIntersection D p m

/-- Prime-factor sum expansion of `gzFiniteHeightTerm D m`. -/
theorem gzFiniteHeightTerm_eq_sum (D : ℤ) (m : ℕ) :
    gzFiniteHeightTerm D m = ∑ p ∈ m.primeFactors, gzLocalIntersection D p m := rfl

/-- Value `gzFiniteHeightTerm D 0 = 0`. -/
@[simp] theorem gzFiniteHeightTerm_zero (D : ℤ) : gzFiniteHeightTerm D 0 = 0 := by
  simp [gzFiniteHeightTerm]

/-- Value `gzFiniteHeightTerm D 1 = 0`. -/
@[simp] theorem gzFiniteHeightTerm_one (D : ℤ) : gzFiniteHeightTerm D 1 = 0 := by
  simp [gzFiniteHeightTerm]

/-- Nonnegativity of `gzLocalIntersection D p m`. -/
theorem gzLocalIntersection_nonneg (D : ℤ) (p m : ℕ) : 0 ≤ gzLocalIntersection D p m :=
  mul_nonneg (gzLocalMult_nonneg D p m) (by exact_mod_cast kroneckerDivisorSum_nonneg D _)

/-- Nonnegativity of `gzFiniteHeightTerm D m`. -/
theorem gzFiniteHeightTerm_nonneg (D : ℤ) (m : ℕ) : 0 ≤ gzFiniteHeightTerm D m :=
  Finset.sum_nonneg fun p _ => gzLocalIntersection_nonneg D p m

/-- Two distinct inert primes of odd valuation cancel the entire finite Gross–Zagier term. -/
theorem gzFiniteHeightTerm_eq_zero_of_two_inert_odd {D : ℤ} {p₁ p₂ m : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hi₁ : kroneckerChar D p₁ = -1) (hi₂ : kroneckerChar D p₂ = -1)
    (ho₁ : Odd (m.factorization p₁)) (ho₂ : Odd (m.factorization p₂)) :
    gzFiniteHeightTerm D m = 0 := by
  rcases eq_or_ne m 0 with rfl | _; · simp
  unfold gzFiniteHeightTerm; refine Finset.sum_eq_zero fun q hq => ?_
  unfold gzLocalIntersection
  have hqpr := Nat.prime_of_mem_primeFactors hq; have hdvd := Nat.ordProj_dvd m q
  have hfac : ∀ r : ℕ, r ≠ q →
      (m / q ^ (m.factorization q)).factorization r = m.factorization r := fun r hr => by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, Nat.factorization_pow, Finsupp.smul_apply,
      hqpr.factorization, Finsupp.single_eq_of_ne hr, smul_zero, Nat.sub_zero]
  by_cases hq1 : q = p₁
  · subst hq1
    rw [kroneckerDivisorSum_eq_zero_of_inert_odd hp₂ hi₂ (by rwa [hfac p₂ hne.symm])]; simp
  · rw [kroneckerDivisorSum_eq_zero_of_inert_odd hp₁ hi₁ (by rwa [hfac p₁ (Ne.symm hq1)])]; simp

/-! ### 4. Archimedean Green Function `G_s(z₁, z₂)` and Legendre-`Q_{s-1}` Kernel (Ch. II, §2) -/

/-- Hyperbolic point-pair invariant `1 + ‖z₁ - z₂‖^2 / (2 Im z₁ Im z₂) = cosh (dist z₁ z₂)`. -/
@[expose] def hyperbolicPairInv (z₁ z₂ : ℍ) : ℝ :=
  1 + ‖(z₁ : ℂ) - (z₂ : ℂ)‖ ^ 2 / (2 * z₁.im * z₂.im)

/-- Identification `hyperbolicPairInv z₁ z₂ = Real.cosh (dist z₁ z₂)`. -/
theorem hyperbolicPairInv_eq_cosh_dist (z₁ z₂ : ℍ) :
    hyperbolicPairInv z₁ z₂ = Real.cosh (dist z₁ z₂) := by
  have h1 : Real.cosh (dist z₁ z₂) = 1 + 2 * Real.sinh (dist z₁ z₂ / 2) ^ 2 := by
    have := Real.cosh_two_mul (dist z₁ z₂ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this
    linarith [Real.cosh_sq_sub_sinh_sq (dist z₁ z₂ / 2)]
  rw [h1, UpperHalfPlane.sinh_half_dist, Complex.dist_eq, hyperbolicPairInv, div_pow, mul_pow,
    Real.sq_sqrt (mul_pos z₁.im_pos z₂.im_pos).le]
  have hy₁ := z₁.im_pos.ne'; have hy₂ := z₂.im_pos.ne'; field_simp

/-- Lower bound `1 ≤ hyperbolicPairInv z₁ z₂`. -/
theorem one_le_hyperbolicPairInv (z₁ z₂ : ℍ) : 1 ≤ hyperbolicPairInv z₁ z₂ := by
  rw [hyperbolicPairInv_eq_cosh_dist]; exact Real.one_le_cosh _

/-- Strict inequality `1 < hyperbolicPairInv z₁ z₂ ↔ z₁ ≠ z₂`. -/
theorem one_lt_hyperbolicPairInv_iff (z₁ z₂ : ℍ) : 1 < hyperbolicPairInv z₁ z₂ ↔ z₁ ≠ z₂ := by
  unfold hyperbolicPairInv
  have hden : 0 < 2 * z₁.im * z₂.im := by positivity [z₁.im_pos, z₂.im_pos]
  refine ⟨fun h heq => by subst heq; simp at h, fun hne => ?_⟩
  have hdiff : (z₁ : ℂ) - (z₂ : ℂ) ≠ 0 := sub_ne_zero.mpr fun h => hne (UpperHalfPlane.ext h)
  linarith [div_pos (sq_pos_of_pos (norm_pos_iff.mpr hdiff)) hden]

/-- Symmetry `hyperbolicPairInv z₁ z₂ = hyperbolicPairInv z₂ z₁`. -/
theorem hyperbolicPairInv_symm (z₁ z₂ : ℍ) :
    hyperbolicPairInv z₁ z₂ = hyperbolicPairInv z₂ z₁ := by
  rw [hyperbolicPairInv_eq_cosh_dist, hyperbolicPairInv_eq_cosh_dist, dist_comm]

/-- Exact `SL(2, ℝ)`-invariance `hyperbolicPairInv (g • z₁) (g • z₂) = hyperbolicPairInv z₁ z₂`. -/
theorem hyperbolicPairInv_smul (g : SL(2, ℝ)) (z₁ z₂ : ℍ) :
    hyperbolicPairInv (g • z₁) (g • z₂) = hyperbolicPairInv z₁ z₂ := by
  rw [hyperbolicPairInv_eq_cosh_dist, hyperbolicPairInv_eq_cosh_dist, dist_smul]

/-- Legendre function of the second kind `Q_{s-1}(t)` (Gross–Zagier 1986, Ch. II, §2) via its
Laplace integral `∫ u in Ioi 0, (t + √(t^2 - 1) cosh u)^(-s)`. -/
@[expose] def legendreQ (s t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), (t + Real.sqrt (t ^ 2 - 1) * Real.cosh u) ^ (-s)

/-- Laplace integral representation of `legendreQ s t`. -/
theorem legendreQ_eq_integral (s t : ℝ) :
    legendreQ s t =
      ∫ u in Set.Ioi (0 : ℝ), (t + Real.sqrt (t ^ 2 - 1) * Real.cosh u) ^ (-s) := rfl

private theorem legendreQ_base_pos {t : ℝ} (ht : 1 < t) (u : ℝ) :
    0 < t + Real.sqrt (t ^ 2 - 1) * Real.cosh u := by
  linarith [mul_nonneg (Real.sqrt_nonneg (t ^ 2 - 1)) (Real.cosh_pos u).le]

private theorem legendreQ_integrand_le_exp {s t : ℝ} (hs : 0 < s) (ht : 1 < t) (u : ℝ) :
    (t + Real.sqrt (t ^ 2 - 1) * Real.cosh u) ^ (-s) ≤
      (Real.sqrt (t ^ 2 - 1) / 2) ^ (-s) * Real.exp ((-s) * u) := by
  have hc : 0 < Real.sqrt (t ^ 2 - 1) / 2 := div_pos (Real.sqrt_pos.mpr (by nlinarith)) two_pos
  have hcosh : Real.exp u / 2 ≤ Real.cosh u := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  have hle : Real.sqrt (t ^ 2 - 1) / 2 * Real.exp u ≤
      t + Real.sqrt (t ^ 2 - 1) * Real.cosh u := by
    rw [show Real.sqrt (t ^ 2 - 1) / 2 * Real.exp u = Real.sqrt (t ^ 2 - 1) * (Real.exp u / 2) by
      ring]
    linarith [mul_le_mul_of_nonneg_left hcosh (Real.sqrt_nonneg (t ^ 2 - 1))]
  calc (t + Real.sqrt (t ^ 2 - 1) * Real.cosh u) ^ (-s)
      ≤ (Real.sqrt (t ^ 2 - 1) / 2 * Real.exp u) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hc (Real.exp_pos u)) hle (neg_nonpos.mpr hs.le)
    _ = (Real.sqrt (t ^ 2 - 1) / 2) ^ (-s) * Real.exp ((-s) * u) := by
        rw [Real.mul_rpow hc.le (Real.exp_pos u).le, ← Real.exp_mul, mul_comm u (-s)]

/-- Integrability of the Laplace integrand of `legendreQ s t` on `(0, ∞)` (`t > 1`, `s > 0`). -/
theorem integrableOn_legendreQ_integrand {s t : ℝ} (hs : 0 < s) (ht : 1 < t) :
    IntegrableOn (fun u : ℝ => (t + Real.sqrt (t ^ 2 - 1) * Real.cosh u) ^ (-s)) (Ioi 0) := by
  have hdom : IntegrableOn
      (fun u : ℝ => (Real.sqrt (t ^ 2 - 1) / 2) ^ (-s) * Real.exp ((-s) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul _
  refine hdom.mono' (((continuous_const.add (continuous_const.mul Real.continuous_cosh)).rpow_const
      fun u => Or.inl (legendreQ_base_pos ht u).ne').aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (legendreQ_base_pos ht u).le _)]
  exact legendreQ_integrand_le_exp hs ht u

/-- Quantitative decay bound `legendreQ s t ≤ (2 ^ s / s) * (t ^ 2 - 1) ^ (-(s / 2))`. -/
theorem legendreQ_le_bound {s t : ℝ} (hs : 0 < s) (ht : 1 < t) :
    legendreQ s t ≤ (2 ^ s / s) * (t ^ 2 - 1) ^ (-(s / 2)) := by
  have hdom : IntegrableOn
      (fun u : ℝ => (Real.sqrt (t ^ 2 - 1) / 2) ^ (-s) * Real.exp ((-s) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul _
  have hle := setIntegral_mono_on (integrableOn_legendreQ_integrand hs ht) hdom measurableSet_Ioi
    fun u _ => legendreQ_integrand_le_exp hs ht u
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0] at hle
  have ht2 : 0 < t ^ 2 - 1 := by nlinarith
  have hcs : (Real.sqrt (t ^ 2 - 1) / 2) ^ (-s) = 2 ^ s * (t ^ 2 - 1) ^ (-(s / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow (Real.rpow_nonneg ht2.le _) two_pos.le,
      ← Real.rpow_mul ht2.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
    congr 2; ring
  refine hle.trans_eq ?_; rw [hcs, mul_zero, Real.exp_zero]; ring

/-- Closed form `Q_0(t) = legendreQ 1 t = (1 / 2) * Real.log ((t + 1) / (t - 1))` for `t > 1`. -/
theorem legendreQ_one {t : ℝ} (ht : 1 < t) :
    legendreQ 1 t = (1 / 2 : ℝ) * Real.log ((t + 1) / (t - 1)) := by
  set sq : ℝ := Real.sqrt (t ^ 2 - 1); set r : ℝ := t - sq
  have hsq_sq : sq ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr (by nlinarith)
  have hr_pos : 0 < r := by nlinarith
  have hr_lt : r < 1 := by nlinarith
  have hinv_sum : 1 + r ^ 2 = 2 * t * r := by nlinarith
  have hinv_diff : 1 - r ^ 2 = 2 * sq * r := by nlinarith
  let F : ℝ → ℝ := fun u =>
    Real.log (((1 + r) * Real.exp u + (1 - r)) / ((1 - r) * Real.exp u + (1 + r)))
  have hnum_pos : ∀ u : ℝ, 0 < (1 + r) * Real.exp u + (1 - r) := fun u => by
    have := Real.exp_pos u; nlinarith
  have hden_pos : ∀ u : ℝ, 0 < (1 - r) * Real.exp u + (1 + r) := fun u => by
    have := Real.exp_pos u; nlinarith
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F ((t + sq * Real.cosh u) ^ (-(1 : ℝ))) u := by
    intro u _
    have hn := ((Real.hasDerivAt_exp u).const_mul (1 + r)).add_const (1 - r)
    have hd := ((Real.hasDerivAt_exp u).const_mul (1 - r)).add_const (1 + r)
    refine ((hn.div hd (hden_pos u).ne').log (div_pos (hnum_pos u) (hden_pos u)).ne').congr_deriv ?_
    dsimp only [Pi.div_apply]; rw [Real.rpow_neg_one, Real.cosh_eq]
    have hbase : t + sq * ((Real.exp u + Real.exp (-u)) / 2) ≠ 0 := by
      rw [← Real.cosh_eq]; exact (legendreQ_base_pos ht u).ne'
    have hexp : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have hprod : ((1 + r) * Real.exp u + (1 - r)) * ((1 - r) * Real.exp u + (1 + r)) =
        2 * r * Real.exp u * (2 * t + sq * (Real.exp u + Real.exp (-u))) := by
      rw [show ((1 + r) * Real.exp u + (1 - r)) * ((1 - r) * Real.exp u + (1 + r)) =
          (1 - r ^ 2) * (Real.exp u) ^ 2 + 2 * (1 + r ^ 2) * Real.exp u + (1 - r ^ 2) by ring,
        hinv_diff, hinv_sum]
      nlinarith [show Real.exp u * (Real.exp u + Real.exp (-u)) = (Real.exp u) ^ 2 + 1 by
        nlinarith [hexp]]
    have hdiff : (1 + r) * Real.exp u * ((1 - r) * Real.exp u + (1 + r)) -
        ((1 + r) * Real.exp u + (1 - r)) * ((1 - r) * Real.exp u) = 4 * r * Real.exp u := by ring
    rw [hdiff, div_div_eq_mul_div, div_mul_eq_mul_div, div_div, inv_eq_one_div,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 (hden_pos u).ne') (hnum_pos u).ne') hbase]
    rw [show 4 * r * Real.exp u * ((1 - r) * Real.exp u + (1 + r)) *
        (t + sq * ((Real.exp u + Real.exp (-u)) / 2)) =
        ((1 - r) * Real.exp u + (1 + r)) *
          (2 * r * Real.exp u * (2 * t + sq * (Real.exp u + Real.exp (-u)))) by ring, ← hprod]
    ring
  have htend : Tendsto F atTop (𝓝 (Real.log ((1 + r) / (1 - r)))) := by
    have hrew : ∀ u : ℝ,
        ((1 + r) + (1 - r) * Real.exp (-u)) / ((1 - r) + (1 + r) * Real.exp (-u)) =
          ((1 + r) * Real.exp u + (1 - r)) / ((1 - r) * Real.exp u + (1 + r)) := fun u => by
      have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      have h1 : (1 - r) + (1 + r) * Real.exp (-u) ≠ 0 := by have := Real.exp_pos (-u); nlinarith
      rw [div_eq_div_iff h1 (hden_pos u).ne']; nlinarith
    have he := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    exact (Real.continuousAt_log (div_pos (by linarith) (by linarith)).ne').tendsto.comp
      (((by simpa using (tendsto_const_nhds (x := 1 + r)).add (he.const_mul (1 - r)) :
          Tendsto _ atTop (𝓝 (1 + r))).div
        (by simpa using (tendsto_const_nhds (x := 1 - r)).add (he.const_mul (1 + r)) :
          Tendsto _ atTop (𝓝 (1 - r))) (sub_ne_zero.mpr hr_lt.ne')).congr hrew)
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_legendreQ_integrand one_pos ht) htend
  have hF0 : F 0 = 0 := by
    simp only [F, Real.exp_zero, mul_one]
    rw [show (1 + r) + (1 - r) = 2 by ring, show (1 - r) + (1 + r) = 2 by ring,
      div_self two_ne_zero, Real.log_one]
  rw [hF0, sub_zero] at hint
  refine hint.trans ?_
  have hratio : ((1 + r) / (1 - r)) ^ 2 = (t + 1) / (t - 1) := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero 2 (by linarith)) (by linarith)]; nlinarith
  rw [← hratio, Real.log_pow]; push_cast; ring

/-- Closed form `Q_1(t) = legendreQ 2 t = t * legendreQ 1 t - 1` for `t > 1`. -/
theorem legendreQ_two {t : ℝ} (ht : 1 < t) : legendreQ 2 t = t * legendreQ 1 t - 1 := by
  set sq : ℝ := Real.sqrt (t ^ 2 - 1)
  have hsq_sq : sq ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr (by nlinarith)
  let G : ℝ → ℝ := fun u => sq * Real.sinh u / (t + sq * Real.cosh u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt G
      (t * (t + sq * Real.cosh u) ^ (-(1 : ℝ)) - (t + sq * Real.cosh u) ^ (-(2 : ℝ))) u := by
    intro u _
    have hbase : 0 < t + sq * Real.cosh u := legendreQ_base_pos ht u
    refine (((Real.hasDerivAt_sinh u).const_mul sq).div
      (((Real.hasDerivAt_cosh u).const_mul sq).const_add t) hbase.ne').congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq u
    rw [Real.rpow_neg_one, show (-(2 : ℝ)) = (-((2 : ℕ) : ℝ)) by norm_num,
      Real.rpow_neg hbase.le, Real.rpow_natCast]
    field_simp [hbase.ne']; nlinarith
  have htend : Tendsto G atTop (𝓝 1) := by
    have hrew : ∀ u : ℝ,
        (sq * (1 - Real.exp (-2 * u))) /
          (2 * t * Real.exp (-u) + sq * (1 + Real.exp (-2 * u))) = G u := fun u => by
      simp only [G, Real.sinh_eq, Real.cosh_eq]
      have h1 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      have h2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-2 * u) := by
        rw [← Real.exp_add]; congr 1; ring
      conv_rhs => rw [← mul_div_mul_left _ _ (show 2 * Real.exp (-u) ≠ 0 by positivity)]
      congr 1
      · calc sq * (1 - Real.exp (-2 * u))
            = sq * (Real.exp u * Real.exp (-u) - Real.exp (-u) * Real.exp (-u)) := by rw [h1, h2]
          _ = 2 * Real.exp (-u) * (sq * ((Real.exp u - Real.exp (-u)) / 2)) := by ring
      · calc 2 * t * Real.exp (-u) + sq * (1 + Real.exp (-2 * u))
            = 2 * t * Real.exp (-u) + sq * (Real.exp u * Real.exp (-u) +
                Real.exp (-u) * Real.exp (-u)) := by rw [h1, h2]
          _ = 2 * Real.exp (-u) * (t + sq * ((Real.exp u + Real.exp (-u)) / 2)) := by ring
    have he1 := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have he2 : Tendsto (fun u : ℝ => Real.exp (-2 * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
    have hnum : Tendsto (fun u : ℝ => sq * (1 - Real.exp (-2 * u))) atTop (𝓝 sq) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub he2).const_mul sq
    have hden : Tendsto (fun u : ℝ => 2 * t * Real.exp (-u) + sq * (1 + Real.exp (-2 * u)))
        atTop (𝓝 sq) := by
      simpa using (he1.const_mul (2 * t)).add
        (((tendsto_const_nhds (x := (1 : ℝ))).add he2).const_mul sq)
    simpa only [div_self hsq_pos.ne'] using (hnum.div hden hsq_pos.ne').congr hrew
  have hi1 : IntegrableOn (fun u => t * (t + sq * Real.cosh u) ^ (-(1 : ℝ))) (Ioi 0) :=
    (integrableOn_legendreQ_integrand one_pos ht).const_mul t
  have hi2 : IntegrableOn (fun u => (t + sq * Real.cosh u) ^ (-(2 : ℝ))) (Ioi 0) :=
    integrableOn_legendreQ_integrand two_pos ht
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hi1.sub hi2) htend
  rw [show G 0 = 0 by simp [G], sub_zero, integral_sub hi1 hi2, integral_const_mul] at hftc
  unfold legendreQ; linarith

/-- Strict positivity `0 < legendreQ s t` for `s > 0` and `t > 1`. -/
theorem legendreQ_pos {s t : ℝ} (hs : 0 < s) (ht : 1 < t) : 0 < legendreQ s t := by
  have hint := integrableOn_legendreQ_integrand hs ht
  have hle : ∫ u in Ioc (0 : ℝ) 1, (t + Real.sqrt (t ^ 2 - 1) * Real.cosh u) ^ (-s) ≤
      legendreQ s t := setIntegral_mono_set hint
    (ae_of_all _ fun u => Real.rpow_nonneg (legendreQ_base_pos ht u).le _)
    (Eventually.of_forall fun _ hu => hu.1)
  have hlow : (0 : ℝ) < (t + Real.sqrt (t ^ 2 - 1) * Real.cosh 1) ^ (-s) :=
    Real.rpow_pos_of_pos (legendreQ_base_pos ht 1) _
  have hconst : ∫ _u in Ioc (0 : ℝ) 1, (t + Real.sqrt (t ^ 2 - 1) * Real.cosh 1) ^ (-s) ≤
      ∫ u in Ioc (0 : ℝ) 1, (t + Real.sqrt (t ^ 2 - 1) * Real.cosh u) ^ (-s) :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set fun _ hu => hu.1)
      measurableSet_Ioc fun u hu => Real.rpow_le_rpow_of_nonpos (legendreQ_base_pos ht u)
        (by
          have hch : Real.cosh u ≤ Real.cosh 1 :=
            Real.cosh_le_cosh.mpr (by rw [abs_of_pos hu.1, abs_of_pos one_pos]; exact hu.2)
          linarith [mul_le_mul_of_nonneg_left hch (Real.sqrt_nonneg (t ^ 2 - 1))])
        (neg_nonpos.mpr hs.le)
  rw [MeasureTheory.integral_const] at hconst; simp at hconst; linarith

/-- Monotonicity `legendreQ s₂ t ≤ legendreQ s₁ t` for `0 < s₁ ≤ s₂` and `t > 1`. -/
theorem legendreQ_antitone_s {s₁ s₂ t : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) (ht : 1 < t) :
    legendreQ s₂ t ≤ legendreQ s₁ t := by
  refine setIntegral_mono_on (integrableOn_legendreQ_integrand (hs₁.trans_le hle) ht)
    (integrableOn_legendreQ_integrand hs₁ ht) measurableSet_Ioi fun u _ => ?_
  have hge1 : 1 ≤ t + Real.sqrt (t ^ 2 - 1) * Real.cosh u := by
    linarith [mul_nonneg (Real.sqrt_nonneg (t ^ 2 - 1)) (Real.cosh_pos u).le]
  exact Real.rpow_le_rpow_of_exponent_le hge1 (neg_le_neg hle)

/-- Archimedean Green function `G_s(z₁, z₂) = 2 Q_{s-1}(cosh d(z₁, z₂))` on `ℍ × ℍ`. -/
@[expose] def archGreen (s : ℝ) (z₁ z₂ : ℍ) : ℝ := 2 * legendreQ s (hyperbolicPairInv z₁ z₂)

/-- Symmetry `G_s(z₁, z₂) = G_s(z₂, z₁)`. -/
theorem archGreen_symm (s : ℝ) (z₁ z₂ : ℍ) : archGreen s z₁ z₂ = archGreen s z₂ z₁ := by
  simp only [archGreen, hyperbolicPairInv_symm]

/-- Exact `SL(2, ℝ)`-invariance `G_s(g • z₁, g • z₂) = G_s(z₁, z₂)`. -/
theorem archGreen_smul (s : ℝ) (g : SL(2, ℝ)) (z₁ z₂ : ℍ) :
    archGreen s (g • z₁) (g • z₂) = archGreen s z₁ z₂ := by
  simp only [archGreen, hyperbolicPairInv_smul]

/-- Strict positivity `0 < G_s(z₁, z₂)` for `s > 0` and `z₁ ≠ z₂`. -/
theorem archGreen_pos {s : ℝ} (hs : 0 < s) {z₁ z₂ : ℍ} (hne : z₁ ≠ z₂) :
    0 < archGreen s z₁ z₂ :=
  mul_pos two_pos (legendreQ_pos hs ((one_lt_hyperbolicPairInv_iff z₁ z₂).mpr hne))

/-- Closed form `G_1(z₁, z₂) = -2 log ‖z₁ - z₂‖ + 2 log ‖z₁ - conj z₂‖` for `z₁ ≠ z₂`. -/
theorem archGreen_one_eq_log {z₁ z₂ : ℍ} (hne : z₁ ≠ z₂) :
    archGreen 1 z₁ z₂ =
      -2 * Real.log ‖(z₁ : ℂ) - (z₂ : ℂ)‖ +
        2 * Real.log ‖(z₁ : ℂ) - starRingEnd ℂ (z₂ : ℂ)‖ := by
  rw [archGreen, legendreQ_one ((one_lt_hyperbolicPairInv_iff z₁ z₂).mpr hne)]
  have hnorm1 : 0 < ‖(z₁ : ℂ) - (z₂ : ℂ)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hne (UpperHalfPlane.ext h))
  have hnorm2 : 0 < ‖(z₁ : ℂ) - starRingEnd ℂ (z₂ : ℂ)‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    have him := congr_arg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add,
      UpperHalfPlane.coe_im] at him
    linarith [z₁.im_pos, z₂.im_pos]
  have hsq_id : ‖(z₁ : ℂ) - starRingEnd ℂ (z₂ : ℂ)‖ ^ 2 =
      ‖(z₁ : ℂ) - (z₂ : ℂ)‖ ^ 2 + 4 * z₁.im * z₂.im := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_im]; ring
  have hratio : (hyperbolicPairInv z₁ z₂ + 1) / (hyperbolicPairInv z₁ z₂ - 1) =
      ‖(z₁ : ℂ) - starRingEnd ℂ (z₂ : ℂ)‖ ^ 2 / ‖(z₁ : ℂ) - (z₂ : ℂ)‖ ^ 2 := by
    unfold hyperbolicPairInv
    have hden : 2 * z₁.im * z₂.im ≠ 0 := by positivity [z₁.im_pos, z₂.im_pos]
    have hnum_ne : ‖(z₁ : ℂ) - (z₂ : ℂ)‖ ^ 2 ≠ 0 := (sq_pos_of_pos hnorm1).ne'
    have hsub1 : 1 + ‖(z₁ : ℂ) - (z₂ : ℂ)‖ ^ 2 / (2 * z₁.im * z₂.im) - 1 =
        ‖(z₁ : ℂ) - (z₂ : ℂ)‖ ^ 2 / (2 * z₁.im * z₂.im) := by ring
    rw [hsub1, div_eq_div_iff (div_ne_zero hnum_ne hden) hnum_ne]
    field_simp [hden]; linarith
  rw [hratio, Real.log_div (sq_pos_of_pos hnorm2).ne' (sq_pos_of_pos hnorm1).ne',
    Real.log_pow, Real.log_pow]; push_cast; ring

/-- Regularized diagonal limit `G_1(z₁, z₂) + 2 log ‖z₁ - z₂‖ → 2 log (2 Im z₂)`. -/
theorem tendsto_archGreen_one_add_two_log (z₂ : ℍ) :
    Tendsto (fun z₁ : ℍ => archGreen 1 z₁ z₂ + 2 * Real.log ‖(z₁ : ℂ) - (z₂ : ℂ)‖)
      (𝓝[≠] z₂) (𝓝 (2 * Real.log (2 * z₂.im))) := by
  have heq : (fun z₁ : ℍ => archGreen 1 z₁ z₂ + 2 * Real.log ‖(z₁ : ℂ) - (z₂ : ℂ)‖) =ᶠ[𝓝[≠] z₂]
      (fun z₁ : ℍ => 2 * Real.log ‖(z₁ : ℂ) - starRingEnd ℂ (z₂ : ℂ)‖) := by
    filter_upwards [self_mem_nhdsWithin] with z₁ hne; rw [archGreen_one_eq_log hne]; ring
  rw [tendsto_congr' heq]
  have hval : ‖(z₂ : ℂ) - starRingEnd ℂ (z₂ : ℂ)‖ = 2 * z₂.im := by
    have hsub : (z₂ : ℂ) - starRingEnd ℂ (z₂ : ℂ) = ((2 * z₂.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [UpperHalfPlane.coe_im, two_mul]
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [z₂.im_pos])]
  have ht1 : Tendsto (fun z₁ : ℍ => ‖(z₁ : ℂ) - starRingEnd ℂ (z₂ : ℂ)‖)
      (𝓝[≠] z₂) (𝓝 (2 * z₂.im)) := by
    rw [← hval]
    exact ((UpperHalfPlane.continuous_coe.sub continuous_const).norm.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  exact ((Real.continuousAt_log (mul_pos two_pos z₂.im_pos).ne').tendsto.comp ht1).const_mul 2

/-- Divergence `-2 log ‖z₁ - z₂‖ → +∞` as `z₁ → z₂` (`z₁ ≠ z₂`). -/
theorem tendsto_neg_two_log_atTop (z₂ : ℍ) :
    Tendsto (fun z₁ : ℍ => -2 * Real.log ‖(z₁ : ℂ) - (z₂ : ℂ)‖) (𝓝[≠] z₂) atTop := by
  have hcont : Tendsto (fun z₁ : ℍ => ‖(z₁ : ℂ) - (z₂ : ℂ)‖) (𝓝[≠] z₂) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun z₁ : ℍ => ‖(z₁ : ℂ) - (z₂ : ℂ)‖) (𝓝 z₂) (𝓝 0) := by
        simpa using ((UpperHalfPlane.continuous_coe.sub continuous_const).norm.continuousAt :
          ContinuousAt (fun z₁ : ℍ => ‖(z₁ : ℂ) - (z₂ : ℂ)‖) z₂).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z₁ hne
      exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hne (UpperHalfPlane.ext h))
  simpa using Tendsto.const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)
    (Real.tendsto_log_nhdsGT_zero.comp hcont)

/-- Exact logarithmic singularity `G_1(z₁, z₂) ~ -2 log ‖z₁ - z₂‖` as `z₁ → z₂`. -/
theorem archGreen_one_isEquivalent_neg_two_log (z₂ : ℍ) :
    (fun z₁ : ℍ => archGreen 1 z₁ z₂) ~[𝓝[≠] z₂]
      (fun z₁ : ℍ => -2 * Real.log ‖(z₁ : ℂ) - (z₂ : ℂ)‖) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv := (tendsto_archGreen_one_add_two_log z₂).div_atTop (tendsto_neg_two_log_atTop z₂)
    have hadd : Tendsto
        (fun z₁ : ℍ => 1 + (archGreen 1 z₁ z₂ + 2 * Real.log ‖(z₁ : ℂ) - (z₂ : ℂ)‖) /
          (-2 * Real.log ‖(z₁ : ℂ) - (z₂ : ℂ)‖)) (𝓝[≠] z₂) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    refine hadd.congr' ?_
    filter_upwards [(tendsto_neg_two_log_atTop z₂).eventually_gt_atTop 0] with z₁ hpos
    change 1 + (archGreen 1 z₁ z₂ + 2 * Real.log ‖(z₁ : ℂ) - (z₂ : ℂ)‖) /
        (-2 * Real.log ‖(z₁ : ℂ) - (z₂ : ℂ)‖) =
      archGreen 1 z₁ z₂ / (-2 * Real.log ‖(z₁ : ℂ) - (z₂ : ℂ)‖)
    rw [one_add_div hpos.ne']; congr 1; ring
  · filter_upwards [(tendsto_neg_two_log_atTop z₂).eventually_gt_atTop 0] with _ hpos
    exact hpos.ne'

/-- Divergence `G_1(z₁, z₂) → +∞` on the diagonal `z₁ → z₂`. -/
theorem tendsto_archGreen_one_atTop (z₂ : ℍ) :
    Tendsto (fun z₁ : ℍ => archGreen 1 z₁ z₂) (𝓝[≠] z₂) atTop :=
  (archGreen_one_isEquivalent_neg_two_log z₂).tendsto_atTop_iff.mpr (tendsto_neg_two_log_atTop z₂)

/-! ### 5. Global Néron–Tate Height Pairing, Additivity, Symmetry, and Hecke Equivariance -/

/-- Local bilinear height pairing `⟨y₁, y₂⟩_K = ∑_{i, j} y₁(i) y₂(j) K(i, j)`. -/
@[expose] def localHeightPairing {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (y₁ y₂ : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, y₁ i * y₂ j * K i j

/-- Left additivity of `localHeightPairing`. -/
theorem localHeightPairing_add_left {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (y₁ y₂ y₃ : ι → ℝ) :
    localHeightPairing K (fun i => y₁ i + y₂ i) y₃ =
      localHeightPairing K y₁ y₃ + localHeightPairing K y₂ y₃ := by
  simp only [localHeightPairing, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `localHeightPairing`. -/
theorem localHeightPairing_add_right {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (y₁ y₂ y₃ : ι → ℝ) :
    localHeightPairing K y₁ (fun j => y₂ j + y₃ j) =
      localHeightPairing K y₁ y₂ + localHeightPairing K y₁ y₃ := by
  simp only [localHeightPairing, mul_add, add_mul, Finset.sum_add_distrib]

/-- Symmetry of `localHeightPairing` for symmetric local kernel `K`. -/
theorem localHeightPairing_symm {ι : Type*} [Fintype ι] {K : ι → ι → ℝ}
    (hsym : ∀ i j, K i j = K j i) (y₁ y₂ : ι → ℝ) :
    localHeightPairing K y₁ y₂ = localHeightPairing K y₂ y₁ := by
  unfold localHeightPairing; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]; ring

/-- Global Néron–Tate height pairing `⟨y₁, y₂⟩_NT = ⟨y₁, y₂⟩_∞ + ∑_{p ∈ S} ⟨y₁, y₂⟩_p`. -/
@[expose] def globalNeronHeight {ι : Type*} [Fintype ι] (archK : ι → ι → ℝ)
    (finPlaces : Finset ℕ) (finK : ℕ → ι → ι → ℝ) (y₁ y₂ : ι → ℝ) : ℝ :=
  localHeightPairing archK y₁ y₂ + ∑ p ∈ finPlaces, localHeightPairing (finK p) y₁ y₂

/-- Left additivity of `globalNeronHeight`. -/
theorem globalNeronHeight_add_left {ι : Type*} [Fintype ι] (archK : ι → ι → ℝ)
    (finPlaces : Finset ℕ) (finK : ℕ → ι → ι → ℝ) (y₁ y₂ y₃ : ι → ℝ) :
    globalNeronHeight archK finPlaces finK (fun i => y₁ i + y₂ i) y₃ =
      globalNeronHeight archK finPlaces finK y₁ y₃ +
        globalNeronHeight archK finPlaces finK y₂ y₃ := by
  simp only [globalNeronHeight, localHeightPairing_add_left, Finset.sum_add_distrib]; ring

/-- Right additivity of `globalNeronHeight`. -/
theorem globalNeronHeight_add_right {ι : Type*} [Fintype ι] (archK : ι → ι → ℝ)
    (finPlaces : Finset ℕ) (finK : ℕ → ι → ι → ℝ) (y₁ y₂ y₃ : ι → ℝ) :
    globalNeronHeight archK finPlaces finK y₁ (fun j => y₂ j + y₃ j) =
      globalNeronHeight archK finPlaces finK y₁ y₂ +
        globalNeronHeight archK finPlaces finK y₁ y₃ := by
  simp only [globalNeronHeight, localHeightPairing_add_right, Finset.sum_add_distrib]; ring

/-- Symmetry of `globalNeronHeight` when every local kernel is symmetric. -/
theorem globalNeronHeight_symm {ι : Type*} [Fintype ι] {archK : ι → ι → ℝ}
    {finPlaces : Finset ℕ} {finK : ℕ → ι → ι → ℝ}
    (harch : ∀ i j, archK i j = archK j i)
    (hfin : ∀ p ∈ finPlaces, ∀ i j, finK p i j = finK p j i) (y₁ y₂ : ι → ℝ) :
    globalNeronHeight archK finPlaces finK y₁ y₂ =
      globalNeronHeight archK finPlaces finK y₂ y₁ := by
  unfold globalNeronHeight; rw [localHeightPairing_symm harch]
  exact congrArg _ (Finset.sum_congr rfl fun p hp => localHeightPairing_symm (hfin p hp) y₁ y₂)

/-- Correspondence matrix action `(T y)(i) = ∑ k, T i k * y k`. -/
@[expose] def matrixAct {ι : Type*} [Fintype ι] (T : ι → ι → ℝ) (y : ι → ℝ) (i : ι) : ℝ :=
  ∑ k : ι, T i k * y k

/-- Matrix-level self-adjointness of `localHeightPairing` when `Tᵀ K = K T`. -/
theorem localHeightPairing_matrixAct_selfAdjoint {ι : Type*} [Fintype ι]
    {K T : ι → ι → ℝ} (hcomm : ∀ i j, ∑ k : ι, T k i * K k j = ∑ k : ι, K i k * T k j)
    (y₁ y₂ : ι → ℝ) :
    localHeightPairing K (matrixAct T y₁) y₂ = localHeightPairing K y₁ (matrixAct T y₂) := by
  have hlhs : localHeightPairing K (matrixAct T y₁) y₂ =
      ∑ i : ι, ∑ j : ι, y₁ i * y₂ j * ∑ k : ι, T k i * K k j := by
    unfold localHeightPairing matrixAct; simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hrhs : localHeightPairing K y₁ (matrixAct T y₂) =
      ∑ i : ι, ∑ j : ι, y₁ i * y₂ j * ∑ k : ι, K i k * T k j := by
    unfold localHeightPairing matrixAct; simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hlhs, hrhs]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hcomm i j]

/-- Global matrix-level Hecke equivariance `⟨T y₁, y₂⟩_NT = ⟨y₁, T y₂⟩_NT`. -/
theorem globalNeronHeight_matrixAct_selfAdjoint {ι : Type*} [Fintype ι]
    {archK T : ι → ι → ℝ} {finPlaces : Finset ℕ} {finK : ℕ → ι → ι → ℝ}
    (harch : ∀ i j, ∑ k : ι, T k i * archK k j = ∑ k : ι, archK i k * T k j)
    (hfin : ∀ p ∈ finPlaces, ∀ i j, ∑ k : ι, T k i * finK p k j = ∑ k : ι, finK p i k * T k j)
    (y₁ y₂ : ι → ℝ) :
    globalNeronHeight archK finPlaces finK (matrixAct T y₁) y₂ =
      globalNeronHeight archK finPlaces finK y₁ (matrixAct T y₂) := by
  unfold globalNeronHeight; rw [localHeightPairing_matrixAct_selfAdjoint harch]
  exact congrArg _ (Finset.sum_congr rfl fun p hp =>
    localHeightPairing_matrixAct_selfAdjoint (hfin p hp) y₁ y₂)

/-- Class-group Hecke convolution operator `(T_r y)(g) = ∑ h, r(g h⁻¹) y(h)`. -/
@[expose] def heckeAct {G : Type*} [CommGroup G] [Fintype G] (r y : G → ℝ) (g : G) : ℝ :=
  ∑ h : G, r (g * h⁻¹) * y h

/-- Complex class-group Hecke convolution operator on `G → ℂ`. -/
@[expose] def heckeActℂ {G : Type*} [CommGroup G] [Fintype G] (r : G → ℝ) (y : G → ℂ) (g : G) :
    ℂ := ∑ h : G, (r (g * h⁻¹) : ℂ) * y h

private theorem commGroup_inv_sub_cancel {G : Type*} [CommGroup G] (a b c : G) :
    a * (a * b * c⁻¹)⁻¹ = c * b⁻¹ := by
  rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_left_comm a c, mul_left_comm a b⁻¹,
    mul_inv_cancel, mul_one]

private theorem commGroup_mul_cancel {G : Type*} [CommGroup G] (a b c : G) :
    a * b * c⁻¹ * b⁻¹ = a * c⁻¹ := by
  rw [mul_right_comm (a * b), mul_assoc a b, mul_inv_cancel, mul_one]

/-- Commutativity of class-group Hecke convolutions `T_{r₁} ∘ T_{r₂} = T_{r₂} ∘ T_{r₁}`. -/
theorem heckeAct_comm {G : Type*} [CommGroup G] [Fintype G] (r₁ r₂ y : G → ℝ) :
    heckeAct r₁ (heckeAct r₂ y) = heckeAct r₂ (heckeAct r₁ y) := by
  ext g; simp only [heckeAct, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft (g * u))) _ _ fun h => ?_
  change r₁ (g * h⁻¹) * (r₂ (h * u⁻¹) * y u) =
    r₂ (g * (g * u * h⁻¹)⁻¹) * (r₁ (g * u * h⁻¹ * u⁻¹) * y u)
  rw [commGroup_inv_sub_cancel g u h, commGroup_mul_cancel g u h]; ring

/-- Class-group translation-invariant local height pairing. -/
@[expose] def classGroupHeightPairing {G : Type*} [CommGroup G] [Fintype G]
    (κ : G → ℝ) (y₁ y₂ : G → ℝ) : ℝ := localHeightPairing (fun a b => κ (a * b⁻¹)) y₁ y₂

/-- Global class-group Néron–Tate height pairing summed over archimedean and finite places. -/
@[expose] def globalClassGroupHeight {G : Type*} [CommGroup G] [Fintype G]
    (archκ : G → ℝ) (finPlaces : Finset ℕ) (finκ : ℕ → G → ℝ) (y₁ y₂ : G → ℝ) : ℝ :=
  globalNeronHeight (fun a b => archκ (a * b⁻¹)) finPlaces
    (fun p a b => finκ p (a * b⁻¹)) y₁ y₂

/-- Symmetry of `globalClassGroupHeight` when every local kernel is inversion-invariant. -/
theorem globalClassGroupHeight_symm {G : Type*} [CommGroup G] [Fintype G]
    {archκ : G → ℝ} {finPlaces : Finset ℕ} {finκ : ℕ → G → ℝ}
    (harch : ∀ g, archκ g⁻¹ = archκ g)
    (hfin : ∀ p ∈ finPlaces, ∀ g, finκ p g⁻¹ = finκ p g) (y₁ y₂ : G → ℝ) :
    globalClassGroupHeight archκ finPlaces finκ y₁ y₂ =
      globalClassGroupHeight archκ finPlaces finκ y₂ y₁ := by
  refine globalNeronHeight_symm (fun a b => ?_) (fun p hp a b => ?_) y₁ y₂
  · rw [← harch (a * b⁻¹), mul_inv_rev, inv_inv, mul_comm]
  · rw [← hfin p hp (a * b⁻¹), mul_inv_rev, inv_inv, mul_comm]

/-- Local Hecke self-adjointness `⟨T_r y₁, y₂⟩_κ = ⟨y₁, T_r y₂⟩_κ` on a class group `G`. -/
theorem classGroupHeightPairing_hecke_selfAdjoint {G : Type*} [CommGroup G] [Fintype G]
    {κ r : G → ℝ} (hr : ∀ g, r g⁻¹ = r g) (y₁ y₂ : G → ℝ) :
    classGroupHeightPairing κ (heckeAct r y₁) y₂ =
      classGroupHeightPairing κ y₁ (heckeAct r y₂) := by
  refine localHeightPairing_matrixAct_selfAdjoint (K := fun a b => κ (a * b⁻¹))
    (T := fun a b => r (a * b⁻¹)) (fun a b => ?_) y₁ y₂
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft (a * b))) _ _ fun k => ?_
  change r (k * a⁻¹) * κ (k * b⁻¹) = κ (a * (a * b * k⁻¹)⁻¹) * r (a * b * k⁻¹ * b⁻¹)
  rw [commGroup_inv_sub_cancel a b k, commGroup_mul_cancel a b k,
    ← hr (k * a⁻¹), mul_inv_rev, inv_inv, mul_comm a, mul_comm]

/-- Global Hecke equivariance `⟨T_m y₁, y₂⟩_NT = ⟨y₁, T_m y₂⟩_NT` on a class group `G`. -/
theorem globalClassGroupHeight_hecke_selfAdjoint {G : Type*} [CommGroup G] [Fintype G]
    {archκ r : G → ℝ} {finPlaces : Finset ℕ} {finκ : ℕ → G → ℝ}
    (hr : ∀ g, r g⁻¹ = r g) (y₁ y₂ : G → ℝ) :
    globalClassGroupHeight archκ finPlaces finκ (heckeAct r y₁) y₂ =
      globalClassGroupHeight archκ finPlaces finκ y₁ (heckeAct r y₂) := by
  change classGroupHeightPairing archκ (heckeAct r y₁) y₂ +
      ∑ p ∈ finPlaces, classGroupHeightPairing (finκ p) (heckeAct r y₁) y₂ =
    classGroupHeightPairing archκ y₁ (heckeAct r y₂) +
      ∑ p ∈ finPlaces, classGroupHeightPairing (finκ p) y₁ (heckeAct r y₂)
  rw [classGroupHeightPairing_hecke_selfAdjoint hr]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ =>
    classGroupHeightPairing_hecke_selfAdjoint hr y₁ y₂)

/-- Character diagonalization: `y_χ(g) = χ(g)` is an eigenvector of `heckeActℂ r` with
eigenvalue `∑ h : G, χ(h) * r(h)`. -/
theorem heckeActℂ_char_eigen {G : Type*} [CommGroup G] [Fintype G]
    {r : G → ℝ} (hr : ∀ g, r g⁻¹ = r g) (χ : G →* ℂ) (g : G) :
    heckeActℂ r (fun h => χ h) g = (∑ h : G, χ h * (r h : ℂ)) * χ g := by
  unfold heckeActℂ; rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun h => ?_
  change (r (g * h⁻¹) : ℂ) * χ h = χ (h * g⁻¹) * (r (h * g⁻¹) : ℂ) * χ g
  rw [show g * h⁻¹ = (h * g⁻¹)⁻¹ by rw [mul_inv_rev, inv_inv], hr (h * g⁻¹),
    show χ h = χ (h * g⁻¹) * χ g by rw [← map_mul, mul_assoc, inv_mul_cancel, mul_one]]
  ring

/-! ### 6. Closed `0`-Binder Concrete Realizations and Sharp Counterexamples -/

/-- Small negative fundamental discriminant criterion (`-24 < D < 0`). -/
theorem isFundamentalDiscr_small_neg {D : ℤ} (hD : D < 0)
    (hmod : D % 4 = 0 ∨ D % 4 = 1) (h4 : ∀ x, D = 4 * x → ¬ 4 ∣ x ∧ x % 4 ≠ 1)
    (hge : -24 < D) (h9 : ¬ (9 : ℤ) ∣ D) : Int.IsFundamentalDiscr D := by
  rw [Int.isFundamentalDiscr_def]; refine ⟨hmod, h4, fun p hp hodd hdvd => ?_⟩
  have hle : (p : ℤ) ^ 2 ≤ -D := Int.le_of_dvd (by omega) (dvd_neg.mpr hdvd)
  have hp2 : p ≠ 2 := by rintro rfl; exact Nat.not_odd_iff_even.mpr even_two hodd
  have hp4 : p ≠ 4 := by rintro rfl; exact Nat.not_odd_iff_even.mpr ⟨2, rfl⟩ hodd
  have hp3 : p = 3 := by
    have := hp.two_le; have : p < 5 := by nlinarith
    omega
  subst hp3; exact h9 (by simpa using hdvd)

/-- Odd prime splitting criterion `χ_D(p) = 1` when `D ≡ k^2 (mod p)` with `gcd(k, p) = 1`. -/
theorem kroneckerChar_odd_sq {D k : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : D % p = (k ^ 2) % p) (hgcd : k.gcd p = 1) : kroneckerChar D p = 1 := by
  rw [kroneckerChar_prime D hp, kroneckerPrime]; simp only [hp2, ↓reduceIte]
  rw [jacobiSym.mod_left' hmod, jacobiSym.sq_one' hgcd]

/-- Odd prime evaluation `χ_D(p) = χ₈(p)` when `D ≡ 2 (mod p)`. -/
theorem kroneckerChar_odd_two {D : ℤ} {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hmod : D % p = 2 % p) : kroneckerChar D p = ZMod.χ₈ p := by
  have hp2 : p ≠ 2 := by rintro rfl; exact Nat.not_odd_iff_even.mpr even_two hodd
  rw [kroneckerChar_prime D hp, kroneckerPrime]; simp only [hp2, ↓reduceIte]
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_two hodd]

/-- Prime-level Heegner hypothesis constructor. -/
theorem heegner_prime_level {D : ℤ} {q : ℕ} (hdisc : ImaginaryQuadDiscr D)
    (hq : q.Prime) (hχ : kroneckerChar D q = 1) : HeegnerHypothesis D q :=
  ⟨hdisc, hq.pos, fun p hp hdvd => by rwa [(Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd]⟩

/-- Self-prime local multiplicity `gzLocalMult D p p = log p` for an inert prime `p`
(`χ_D(p) = -1`). -/
theorem gzLocalMult_prime_self {D : ℤ} {p : ℕ} (hp : p.Prime)
    (hin : kroneckerChar D p = -1) : gzLocalMult D p p = Real.log p := by
  have hv : p.factorization p = 1 := by simpa using hp.factorization_self
  rw [gzLocalMult_of_odd hp hin (by rw [hv]; exact odd_one), hv]; norm_num

/-- Closed `0`-binder concrete realization for `D = -3` (`ℚ(√-3)`, `u_K = 3`, level `N = 7`). -/
theorem realization_discr_neg3 :
    ImaginaryQuadDiscr (-3) ∧ HeegnerHypothesis (-3) 7 ∧
      idealClassRepCount (-3) 1 1 1 1 = (kroneckerDivisorSum (-3) 1 : ℝ) ∧
      idealClassRepCount (-3) 1 1 1 2 = (kroneckerDivisorSum (-3) 2 : ℝ) ∧
      idealClassRepCount (-3) 1 1 1 3 = (kroneckerDivisorSum (-3) 3 : ℝ) ∧
      gzLocalMult (-3) 2 2 = Real.log 2 ∧ gzLocalMult (-3) 2 4 = 0 ∧
      gzLocalMult (-3) 3 3 = 0 ∧ gzLocalMult (-3) 7 7 = 0 := by
  have hdisc : ImaginaryQuadDiscr (-3) :=
    ⟨by norm_num, isFundamentalDiscr_small_neg (by norm_num) (by decide)
      (fun _ h => by omega) (by norm_num) (by decide)⟩
  have hχ7 : kroneckerChar (-3) 7 = 1 :=
    kroneckerChar_odd_sq (k := 2) (by norm_num) (by omega) (by decide) (by decide)
  have hχ2 : kroneckerChar (-3) 2 = -1 := by rw [kroneckerChar_prime _ Nat.prime_two]; rfl
  have hχ3 : kroneckerChar (-3) 3 = 0 := by
    rw [kroneckerChar_prime _ Nat.prime_three, kroneckerPrime]
    simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
    rw [jacobiSym.mod_left (-3) 3]; exact jacobiSym.zero_left (by omega)
  have h4m : gzLocalMult (-3) 2 4 = 0 := by
    have hv : (4 : ℕ).factorization 2 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.prime_two.factorization_self, smul_eq_mul, mul_one]
    exact gzLocalMult_eq_zero_of_even (by rw [hv]; exact even_two)
  refine ⟨hdisc, heegner_prime_level hdisc (by norm_num) hχ7,
    by simp [idealClassRepCount, show qformRepCount 1 1 1 1 = 6 by decide]; norm_num,
    by simp [idealClassRepCount, show qformRepCount 1 1 1 2 = 0 by decide,
      kroneckerDivisorSum_prime (-3) Nat.prime_two, hχ2],
    by simp [idealClassRepCount, show qformRepCount 1 1 1 3 = 6 by decide,
      kroneckerDivisorSum_prime (-3) Nat.prime_three, hχ3]; norm_num,
    gzLocalMult_prime_self Nat.prime_two hχ2, h4m,
    gzLocalMult_eq_zero_of_ramified hχ3 3, gzLocalMult_eq_zero_of_split hχ7 7⟩

/-- Closed `0`-binder concrete realization for `D = -4` (`ℚ(i)`, `u_K = 2`, level `N = 5`). -/
theorem realization_discr_neg4 :
    ImaginaryQuadDiscr (-4) ∧ HeegnerHypothesis (-4) 5 ∧
      idealClassRepCount (-4) 1 0 1 1 = (kroneckerDivisorSum (-4) 1 : ℝ) ∧
      idealClassRepCount (-4) 1 0 1 2 = (kroneckerDivisorSum (-4) 2 : ℝ) ∧
      idealClassRepCount (-4) 1 0 1 3 = (kroneckerDivisorSum (-4) 3 : ℝ) ∧
      gzLocalMult (-4) 2 2 = 0 ∧ gzLocalMult (-4) 3 3 = Real.log 3 ∧
      gzLocalMult (-4) 3 27 = 2 * Real.log 3 ∧ gzLocalMult (-4) 5 5 = 0 := by
  have hdisc : ImaginaryQuadDiscr (-4) :=
    ⟨by norm_num, isFundamentalDiscr_small_neg (by norm_num) (by decide)
      (fun _ h => ⟨by omega, by omega⟩) (by norm_num) (by decide)⟩
  have hχ5 : kroneckerChar (-4) 5 = 1 :=
    kroneckerChar_odd_sq (k := 1) (by norm_num) (by omega) (by decide) (by decide)
  have hχ2 : kroneckerChar (-4) 2 = 0 := by rw [kroneckerChar_prime _ Nat.prime_two]; rfl
  have hχ3 : kroneckerChar (-4) 3 = -1 := by
    rw [kroneckerChar_odd_two Nat.prime_three ⟨1, rfl⟩ (by decide)]; rfl
  have h27m : gzLocalMult (-4) 3 27 = 2 * Real.log 3 := by
    have hv : (27 : ℕ).factorization 3 = 3 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.prime_three.factorization_self, smul_eq_mul, mul_one]
    rw [gzLocalMult_of_odd Nat.prime_three hχ3 (by rw [hv]; exact ⟨1, rfl⟩), hv]; norm_num
  exact ⟨hdisc, heegner_prime_level hdisc (by norm_num) hχ5,
    by simp [idealClassRepCount, show qformRepCount 1 0 1 1 = 4 by decide]; norm_num,
    by simp [idealClassRepCount, show qformRepCount 1 0 1 2 = 4 by decide,
      kroneckerDivisorSum_prime (-4) Nat.prime_two, hχ2]; norm_num,
    by simp [idealClassRepCount, show qformRepCount 1 0 1 3 = 0 by decide,
      kroneckerDivisorSum_prime (-4) Nat.prime_three, hχ3],
    gzLocalMult_eq_zero_of_ramified hχ2 2, gzLocalMult_prime_self Nat.prime_three hχ3,
    h27m, gzLocalMult_eq_zero_of_split hχ5 5⟩

/-- Closed `0`-binder concrete realization for `D = -7` (`ℚ(√-7)`, `u_K = 1`, `N = 11, 37`). -/
theorem realization_discr_neg7 :
    ImaginaryQuadDiscr (-7) ∧ HeegnerHypothesis (-7) 11 ∧ HeegnerHypothesis (-7) 37 ∧
      idealClassRepCount (-7) 1 1 2 1 = (kroneckerDivisorSum (-7) 1 : ℝ) ∧
      idealClassRepCount (-7) 1 1 2 2 = (kroneckerDivisorSum (-7) 2 : ℝ) ∧
      idealClassRepCount (-7) 1 1 2 3 = (kroneckerDivisorSum (-7) 3 : ℝ) ∧
      gzFiniteHeightTerm (-7) 3 = Real.log 3 ∧ gzFiniteHeightTerm (-7) 15 = 0 := by
  have hdisc : ImaginaryQuadDiscr (-7) :=
    ⟨by norm_num, isFundamentalDiscr_small_neg (by norm_num) (by decide)
      (fun _ h => by omega) (by norm_num) (by decide)⟩
  have hχ11 : kroneckerChar (-7) 11 = 1 :=
    kroneckerChar_odd_sq (k := 2) (by norm_num) (by omega) (by decide) (by decide)
  have hχ37 : kroneckerChar (-7) 37 = 1 :=
    kroneckerChar_odd_sq (k := 17) (by norm_num) (by omega) (by decide) (by decide)
  have hχ2 : kroneckerChar (-7) 2 = 1 := by rw [kroneckerChar_prime _ Nat.prime_two]; rfl
  have hχ3 : kroneckerChar (-7) 3 = -1 := by
    rw [kroneckerChar_odd_two Nat.prime_three ⟨1, rfl⟩ (by decide)]; rfl
  have hp5 : Nat.Prime 5 := by norm_num
  have hχ5 : kroneckerChar (-7) 5 = -1 := by
    rw [kroneckerChar_prime _ hp5, kroneckerPrime]
    simp only [show (5 : ℕ) ≠ 2 by omega, ↓reduceIte]
    rw [jacobiSym.mod_left' (a₂ := ((3 : ℕ) : ℤ)) (by decide),
      jacobiSym.quadratic_reciprocity_one_mod_four' (a := 3) (b := 5) ⟨1, rfl⟩ (by decide),
      jacobiSym.mod_left' (a₂ := 2) (by decide), jacobiSym.at_two (b := 3) ⟨1, rfl⟩]; rfl
  have hfin3 : gzFiniteHeightTerm (-7) 3 = Real.log 3 := by
    unfold gzFiniteHeightTerm gzLocalIntersection
    rw [Nat.prime_three.primeFactors, Finset.sum_singleton, Nat.prime_three.factorization_self,
      pow_one, Nat.div_self (by norm_num), kroneckerDivisorSum_one,
      gzLocalMult_prime_self Nat.prime_three hχ3]; norm_num
  have hfin15 : gzFiniteHeightTerm (-7) 15 = 0 := by
    have h15 : (15 : ℕ).factorization = (3 : ℕ).factorization + (5 : ℕ).factorization := by
      rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
    have hv3 : (15 : ℕ).factorization 3 = 1 := by
      rw [h15, Finsupp.add_apply, Nat.prime_three.factorization_self,
        hp5.factorization, Finsupp.single_eq_of_ne (by norm_num), add_zero]
    have hv5 : (15 : ℕ).factorization 5 = 1 := by
      rw [h15, Finsupp.add_apply, Nat.prime_three.factorization,
        Finsupp.single_eq_of_ne (by norm_num), hp5.factorization_self, zero_add]
    exact gzFiniteHeightTerm_eq_zero_of_two_inert_odd Nat.prime_three hp5 (by norm_num) hχ3 hχ5
      (by rw [hv3]; exact odd_one) (by rw [hv5]; exact odd_one)
  have hu := quadHalfUnits_of_lt_neg_four (by norm_num : (-7 : ℤ) < -4)
  exact ⟨hdisc, heegner_prime_level hdisc (by norm_num) hχ11,
    heegner_prime_level hdisc (by norm_num) hχ37,
    by simp [idealClassRepCount, hu, show qformRepCount 1 1 2 1 = 2 by decide],
    by simp [idealClassRepCount, hu, show qformRepCount 1 1 2 2 = 4 by decide,
      kroneckerDivisorSum_prime (-7) Nat.prime_two, hχ2]; norm_num,
    by simp [idealClassRepCount, hu, show qformRepCount 1 1 2 3 = 0 by decide,
      kroneckerDivisorSum_prime (-7) Nat.prime_three, hχ3], hfin3, hfin15⟩

/-- Closed `0`-binder concrete realization for `D = -8` (`ℚ(√-2)`, `u_K = 1`, level `N = 11`). -/
theorem realization_discr_neg8 :
    ImaginaryQuadDiscr (-8) ∧ HeegnerHypothesis (-8) 11 ∧
      idealClassRepCount (-8) 1 0 2 1 = (kroneckerDivisorSum (-8) 1 : ℝ) ∧
      idealClassRepCount (-8) 1 0 2 2 = (kroneckerDivisorSum (-8) 2 : ℝ) ∧
      idealClassRepCount (-8) 1 0 2 3 = (kroneckerDivisorSum (-8) 3 : ℝ) ∧
      gzLocalMult (-8) 5 5 = Real.log 5 ∧ gzLocalMult (-8) 11 11 = 0 := by
  have hdisc : ImaginaryQuadDiscr (-8) := ⟨by norm_num, isFundamentalDiscr_small_neg (by norm_num)
    (by decide) (fun _ h => ⟨by omega, by omega⟩) (by norm_num) (by decide)⟩
  have hχ11 : kroneckerChar (-8) 11 = 1 :=
    kroneckerChar_odd_sq (k := 5) (by norm_num) (by omega) (by decide) (by decide)
  have hχ2 : kroneckerChar (-8) 2 = 0 := by rw [kroneckerChar_prime _ Nat.prime_two]; rfl
  have hχ3 : kroneckerChar (-8) 3 = 1 :=
    kroneckerChar_odd_sq (k := 1) Nat.prime_three (by omega) (by decide) (by decide)
  have hp5 : Nat.Prime 5 := by norm_num
  have hχ5 : kroneckerChar (-8) 5 = -1 := by
    rw [kroneckerChar_odd_two hp5 ⟨2, rfl⟩ (by decide)]; rfl
  have hu := quadHalfUnits_of_lt_neg_four (by norm_num : (-8 : ℤ) < -4)
  exact ⟨hdisc, heegner_prime_level hdisc (by norm_num) hχ11,
    by simp [idealClassRepCount, hu, show qformRepCount 1 0 2 1 = 2 by decide],
    by simp [idealClassRepCount, hu, show qformRepCount 1 0 2 2 = 2 by decide,
      kroneckerDivisorSum_prime (-8) Nat.prime_two, hχ2],
    by simp [idealClassRepCount, hu, show qformRepCount 1 0 2 3 = 4 by decide,
      kroneckerDivisorSum_prime (-8) Nat.prime_three, hχ3]; norm_num,
    gzLocalMult_prime_self hp5 hχ5, gzLocalMult_eq_zero_of_split hχ11 11⟩
/-- Closed `0`-binder evaluation of `archGreen` and `legendreQ` at `z₁ = i`, `z₂ = 2i`. -/
theorem realization_archGreen_I_twoI :
    let z₁ : ℍ := ⟨Complex.I, by simp⟩; let z₂ : ℍ := ⟨2 * Complex.I, by simp⟩
    hyperbolicPairInv z₁ z₂ = 5 / 4 ∧ archGreen 1 z₁ z₂ = 2 * Real.log 3 ∧
      legendreQ 2 (5 / 4) = (5 / 4) * Real.log 3 - 1 := by
  dsimp only; set z₁ : ℍ := ⟨Complex.I, by simp⟩; set z₂ : ℍ := ⟨2 * Complex.I, by simp⟩
  have hinv : hyperbolicPairInv z₁ z₂ = 5 / 4 := by
    unfold hyperbolicPairInv
    rw [show ‖(z₁ : ℂ) - (z₂ : ℂ)‖ = 1 by
        rw [show (z₁ : ℂ) - (z₂ : ℂ) = -Complex.I by change Complex.I - 2 * Complex.I = _; ring,
          norm_neg, Complex.norm_I],
      show z₁.im = 1 by change Complex.I.im = 1; simp,
      show z₂.im = 2 by change (2 * Complex.I).im = 2; simp]; norm_num
  have hq1 : legendreQ 1 (5 / 4) = Real.log 3 := by
    rw [legendreQ_one (by norm_num : (1 : ℝ) < 5 / 4),
      show ((5 / 4 : ℝ) + 1) / (5 / 4 - 1) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  exact ⟨hinv, by rw [archGreen, hinv, hq1],
    by rw [legendreQ_two (by norm_num : (1 : ℝ) < 5 / 4), hq1]⟩
/-- Closed `0`-binder local genus-character sign `χ_{D_+}(p)` for `D = -15 = (-3) * 5`. -/
theorem realization_genus_sign_discr_neg15 :
    gzLocalGenusIntersection (-3) 5 7 7 = -Real.log 7 ∧
      gzLocalGenusIntersection (-3) 5 11 11 = Real.log 11 ∧
      gzLocalGenusIntersection (-3) 5 7 14 = 2 * Real.log 7 := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp11 : Nat.Prime 11 := by norm_num
  have h57 : kroneckerChar 5 7 = -1 := by
    rw [kroneckerChar_prime _ hp7, kroneckerPrime]
    simp only [show (7 : ℕ) ≠ 2 by omega, ↓reduceIte]
    rw [jacobiSym.mod_left' (a₂ := (-1) * 2) (by decide), jacobiSym.mul_left,
      jacobiSym.at_neg_one (b := 7) ⟨3, rfl⟩, jacobiSym.at_two (b := 7) ⟨3, rfl⟩,
      ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight]; decide
  have h157 : kroneckerChar (-15) 7 = -1 := by
    rw [kroneckerChar_prime _ hp7, kroneckerPrime]
    simp only [show (7 : ℕ) ≠ 2 by omega, ↓reduceIte]
    rw [jacobiSym.mod_left' (a₂ := -1) (by decide), jacobiSym.at_neg_one (b := 7) ⟨3, rfl⟩,
      ZMod.χ₄_nat_eq_if_mod_four]; decide
  have h511 : kroneckerChar 5 11 = 1 :=
    kroneckerChar_odd_sq (k := 4) hp11 (by omega) (by decide) (by decide)
  have h1511 : kroneckerChar (-15) 11 = -1 := by
    rw [kroneckerChar_prime _ hp11, kroneckerPrime]
    simp only [show (11 : ℕ) ≠ 2 by omega, ↓reduceIte]
    rw [jacobiSym.mod_left' (a₂ := (-1) * (2 * 2)) (by decide), jacobiSym.mul_left,
      jacobiSym.mul_left, jacobiSym.at_neg_one (b := 11) ⟨5, rfl⟩,
      jacobiSym.at_two (b := 11) ⟨5, rfl⟩, ZMod.χ₄_nat_eq_if_mod_four,
      ZMod.χ₈_nat_eq_if_mod_eight]; decide
  have h14 : (14 : ℕ).factorization 7 = 1 := by
    rw [show (14 : ℕ) = 2 * 7 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by norm_num),
      hp7.factorization_self, zero_add]
  have hr2 : genusRepSum (-3) 5 2 = -2 := by
    rw [genusRepSum, Nat.prime_two.divisors, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    simp [kroneckerChar_prime _ Nat.prime_two, kroneckerPrime]
  refine ⟨?_, ?_, ?_⟩ <;> unfold gzLocalGenusIntersection <;>
    rw [show max (-3 : ℤ) 5 = 5 by norm_num, show (-3 : ℤ) * 5 = -15 by norm_num]
  · rw [h57, gzLocalMult_prime_self hp7 h157, hp7.factorization_self, pow_one,
      Nat.div_self hp7.pos, genusRepSum_one]; norm_num
  · rw [h511, gzLocalMult_prime_self hp11 h1511, hp11.factorization_self, pow_one,
      Nat.div_self hp11.pos, genusRepSum_one]; norm_num
  · rw [h57, gzLocalMult_of_odd hp7 h157 (by rw [h14]; exact odd_one), h14, pow_one,
      show (14 : ℕ) / 7 = 2 by norm_num, hr2]; norm_num; ring
/-- Sharp counterexample 1 (`HeegnerHypothesis` violated): `χ_{-7}(3) = -1 ≠ 1` gives
`gzLocalMult (-7) 3 3 = log 3 ≠ 0`. -/
theorem counterexample_heegner_violated :
    ¬ HeegnerHypothesis (-7) 3 ∧ gzLocalMult (-7) 3 3 = Real.log 3 ∧
      gzLocalMult (-7) 3 3 ≠ 0 := by
  have hχ3 : kroneckerChar (-7) 3 = -1 := by
    rw [kroneckerChar_odd_two Nat.prime_three ⟨1, rfl⟩ (by decide)]; rfl
  have hm := gzLocalMult_prime_self Nat.prime_three hχ3
  exact ⟨fun hH => by have := hH.2.2 3 Nat.prime_three dvd_rfl; omega, hm,
    by rw [hm]; exact (Real.log_pos (by norm_num)).ne'⟩
/-- Sharp counterexample 2 (non-coprime level asymmetry breaks Hecke self-adjointness). -/
theorem counterexample_noncoprime_hecke_not_selfAdjoint :
    let K : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then (i.1 + 1 : ℝ) else 0
    let T : Fin 2 → Fin 2 → ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
    let y₁ : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let y₂ : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
    (∀ i j, K i j = K j i) ∧
      localHeightPairing K (matrixAct T y₁) y₂ ≠ localHeightPairing K y₁ (matrixAct T y₂) := by
  dsimp only; refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp, ?_⟩
  simp [localHeightPairing, matrixAct]
/-- Sharp counterexample 3 (diagonal singularity): `G_1(z₁, i)` has no finite limit as `z₁ → i`. -/
theorem counterexample_archGreen_diagonal_no_limit :
    let z₀ : ℍ := ⟨Complex.I, by simp⟩
    ¬ ∃ L : ℝ, Tendsto (fun z₁ : ℍ => archGreen 1 z₁ z₀) (𝓝[≠] z₀) (𝓝 L) := by
  dsimp only; set z₀ : ℍ := ⟨Complex.I, by simp⟩; rintro ⟨L, hL⟩
  have hne_bot : (𝓝[≠] z₀).NeBot := by
    rw [nhdsWithin_neBot]; intro s hs; rcases Metric.mem_nhds_iff.mp hs with ⟨ε, hε, hball⟩
    set w : ℍ := ⟨Complex.I + ((ε / 2 : ℝ) : ℂ), by simp⟩
    have hne : w ≠ z₀ := fun heq => by
      have hre := congr_arg (fun z : ℍ => (z : ℂ).re) heq
      simp only [w, z₀, Complex.add_re, Complex.I_re, Complex.ofReal_re, zero_add] at hre; linarith
    have hdist : dist w z₀ < ε := by
      rw [UpperHalfPlane.dist_eq,
        show dist (w : ℂ) (z₀ : ℂ) = ε / 2 by
          rw [Complex.dist_eq, show (w : ℂ) - (z₀ : ℂ) = ((ε / 2 : ℝ) : ℂ) by
            change Complex.I + _ - Complex.I = _; ring, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)],
        show w.im = 1 by change (Complex.I + ((ε / 2 : ℝ) : ℂ)).im = 1; simp,
        show z₀.im = 1 by change Complex.I.im = 1; simp, mul_one, Real.sqrt_one, mul_one]
      have harsinh : Real.arsinh (ε / 2 / 2) ≤ ε / 4 := by
        rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
        linarith [Real.self_le_sinh_iff.mpr (by linarith : (0 : ℝ) ≤ ε / 4)]
      linarith
    exact ⟨w, hball hdist, hne⟩
  have hev : ∀ᶠ z₁ in 𝓝[≠] z₀, archGreen 1 z₁ z₀ < L + 1 ∧ L + 1 < archGreen 1 z₁ z₀ :=
    (hL.eventually (Iio_mem_nhds (by linarith))).and
      ((tendsto_archGreen_one_atTop z₀).eventually_gt_atTop (L + 1))
  obtain ⟨z₁, h1, h2⟩ := hne_bot.nonempty_of_mem hev; linarith
/-- Sharp counterexample 4 (non-fundamental discriminant): `D = -12 = 4 * (-3)` fails. -/
theorem counterexample_nonfundamental_discr : ¬ ImaginaryQuadDiscr (-12) := fun h => by
  have h1 := h.2.2.1 (-3) (by norm_num); norm_num at h1
end AnalyticAndHeightTheory
end PaperLib.NumberTheory.ShimuraVariety.GrossZagierHeight
