/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Tactic

/-!
# Foundational Carriers for the Selberg Quadratic Sieve and Brun–Titchmarsh Theory

This module defines the shared arithmetic, quadratic-sieve, and weighted-large-sieve carriers used
throughout the Selberg $\Lambda^2$ sieve diagonalization and the constant-free Montgomery–Vaughan
Brun–Titchmarsh chapter:

1. **Selberg sieve densities, squarefree divisor supports, and quadratic forms**:
   `SelbergDensity P`, `reciprocalSieveDensity`, `scaledReciprocalDensity`, `oddTwinSieveDensity`,
   `selbergSupport P z`, `normDensity`, `recipExcess`, `selbergSumG`, `selbergQuadForm`,
   `selbergMobiusCoord`, `selbergOptWeight`, `siftedWeightSum`, `divisorMultiplesSum`, and
   `sieveRemainder` (Friedlander–Iwaniec, *Opera de Cribro*, Ch. 7).
2. **Coprime totient summatory functions and weighted large-sieve denominators**:
   `coprimeSqfreeSupport q z`, `totientSumG q z`, `mvSieveDenom q N Z`, nearest-integer distance
   `distNearestInt`, per-index spacing `IsPerIndexSpacedModOne`, additive characters `sieveAddExp`,
   trigonometric polynomials `sieveTrigPoly`, local residue-sifting `IsLocallySifted`, and
   progression prime-counting functions `primeCountProg`, `primeCountInterval`, and
   `primeCountZMod` (Montgomery–Vaughan 1973, *Mathematika* 20, 119–134).

## Main declarations

* `ProgressionSieve.SelbergDensity`,
  `reciprocalSieveDensity`, `scaledReciprocalDensity`, `oddTwinSieveDensity`.
* `ProgressionSieve.selbergSupport`, `normDensity`,
  `recipExcess`, `selbergSumG`, `selbergQuadForm`, `selbergMobiusCoord`, `selbergOptWeight`,
  `siftedWeightSum`, `divisorMultiplesSum`, `sieveRemainder`.
* `ProgressionSieve.coprimeSqfreeSupport`, `totientSumG`,
  `mvSieveDenom`, `distNearestInt`, `IsPerIndexSpacedModOne`, `sieveAddExp`, `sieveTrigPoly`,
  `IsLocallySifted`, `primeCountProg`, `primeCountInterval`, `primeCountZMod`.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Sieve.ProgressionSieve

/-! ### 1. Selberg Sieve Densities and Canonical Classical Instances -/

/-- Arithmetic density data on squarefree divisors of a sifting modulus `P : ℕ` for the Selberg
quadratic sieve (Friedlander–Iwaniec, *Opera de Cribro*, §7.1). The normalization `g 1` is allowed
to be any positive real number so the quadratic form `∑ λ_{d₁} λ_{d₂} g([d₁, d₂]) / g(1)` applies
without rescaling. -/
structure SelbergDensity (P : ℕ) where
  /-- Underlying density function on `ℕ`. -/
  g : ℕ → ℝ
  /-- Strict positivity at `1`. -/
  g_one_pos : 0 < g 1
  /-- Multiplicativity relative to `g 1` on coprime squarefree divisors of `P`. -/
  mul_coprime : ∀ ⦃m n : ℕ⦄,
    Squarefree m → Squarefree n → m ∣ P → n ∣ P → Nat.Coprime m n →
      g (m * n) * g 1 = g m * g n
  /-- Strict positivity `0 < g p` at every prime divisor `p ∣ P`. -/
  prime_pos : ∀ ⦃p : ℕ⦄, p.Prime → p ∣ P → 0 < g p
  /-- Non-degeneracy `g p < g 1` at every prime divisor `p ∣ P`. -/
  prime_lt_one : ∀ ⦃p : ℕ⦄, p.Prime → p ∣ P → g p < g 1

/-- Canonical linear-sieve reciprocal density `g(d) = d⁻¹` for any sifting modulus `P : ℕ`. -/
@[expose]
def reciprocalSieveDensity (P : ℕ) : SelbergDensity P where
  g d := (d : ℝ)⁻¹
  g_one_pos := by norm_num
  mul_coprime m n _ _ _ _ _ := by
    push_cast
    ring
  prime_pos p hp _ := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    exact inv_pos.mpr hp_pos
  prime_lt_one p hp _ := by
    have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    simpa using inv_lt_one_of_one_lt₀ hp2

/-- Pointwise evaluation of `reciprocalSieveDensity`. -/
@[scoped simp]
theorem reciprocalSieveDensity_apply (P d : ℕ) :
    (reciprocalSieveDensity P).g d = (d : ℝ)⁻¹ :=
  rfl

/-- Scaled reciprocal sieve density `g(d) = c / d` (`c > 0`), providing a canonical family with
`g(1) = c` not normalized to `1`. -/
@[expose]
def scaledReciprocalDensity (c : ℝ) (hc : 0 < c) (P : ℕ) : SelbergDensity P where
  g d := c / (d : ℝ)
  g_one_pos := by simpa using hc
  mul_coprime m n _ _ _ _ _ := by
    push_cast
    ring
  prime_pos p hp _ := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    exact div_pos hc hp_pos
  prime_lt_one p hp _ := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    rw [Nat.cast_one, div_one]
    exact div_lt_self hc hp1

/-- Pointwise evaluation of `scaledReciprocalDensity`. -/
@[scoped simp]
theorem scaledReciprocalDensity_apply (c : ℝ) (hc : 0 < c) (P d : ℕ) :
    (scaledReciprocalDensity c hc P).g d = c / (d : ℝ) :=
  rfl

/-- Classical twin-prime / binary Goldbach sieve density `g(d) = ∏_{p ∣ d} (2 / p)` on any odd
sifting modulus `P` (`¬ 2 ∣ P`), satisfying `0 < 2 / p < 1` on all prime divisors `p ∣ P`. -/
@[expose]
def oddTwinSieveDensity (P : ℕ) (hP : ¬ 2 ∣ P) : SelbergDensity P where
  g d := ∏ p ∈ d.primeFactors, (2 : ℝ) / (p : ℝ)
  g_one_pos := by simp
  mul_coprime m n _ _ _ _ hmn := by
    have h1 : (∏ p ∈ (1 : ℕ).primeFactors, (2 : ℝ) / (p : ℝ)) = 1 := by simp
    rw [h1, mul_one, Nat.Coprime.primeFactors_mul hmn]
    exact Finset.prod_union hmn.disjoint_primeFactors
  prime_pos p hp _ := by
    rw [hp.primeFactors, Finset.prod_singleton]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    exact div_pos (by norm_num : (0 : ℝ) < 2) hp_pos
  prime_lt_one p hp hpP := by
    have h1 : (∏ q ∈ (1 : ℕ).primeFactors, (2 : ℝ) / (q : ℝ)) = 1 := by simp
    rw [hp.primeFactors, Finset.prod_singleton, h1]
    have hp_ne_two : p ≠ 2 := fun h2 ↦ hP (h2 ▸ hpP)
    have hp_gt_two : 2 < p := lt_of_le_of_ne hp.two_le hp_ne_two.symm
    have hp_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt_two
    exact (div_lt_one (by linarith)).mpr hp_real

/-- Prime evaluation `g(p) = 2 / p` for `oddTwinSieveDensity`. -/
theorem oddTwinSieveDensity_prime {P : ℕ} (hP : ¬ 2 ∣ P) {p : ℕ} (hp : p.Prime) :
    (oddTwinSieveDensity P hP).g p = (2 : ℝ) / (p : ℝ) := by
  simp [oddTwinSieveDensity, hp.primeFactors]

/-! ### 2. Squarefree Divisor Support, Quadratic Form, Möbius Coordinates, and Optimal Weights -/

/-- Squarefree divisors of `P` bounded above by `z` (`1 ≤ d ≤ ⌊z⌋₊`, `Squarefree d`, `d ∣ P`). -/
@[expose]
def selbergSupport (P : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊z⌋₊).filter (fun d ↦ Squarefree d ∧ d ∣ P)

/-- Membership characterization for `selbergSupport P z`. -/
theorem mem_selbergSupport_iff {P d : ℕ} {z : ℝ} :
    d ∈ selbergSupport P z ↔ (1 ≤ d ∧ d ≤ ⌊z⌋₊) ∧ Squarefree d ∧ d ∣ P := by
  simp [selbergSupport]

/-- For every `z ≥ 1`, `1` belongs to `selbergSupport P z`. -/
theorem one_mem_selbergSupport (P : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    1 ∈ selbergSupport P z := by
  rw [mem_selbergSupport_iff]
  refine ⟨⟨le_rfl, ?_⟩, squarefree_one, one_dvd P⟩
  exact Nat.le_floor (by exact_mod_cast hz)

/-- Normalized density `g̃(d) = g(d) / g(1)`. -/
@[expose]
def normDensity {P : ℕ} (D : SelbergDensity P) (d : ℕ) : ℝ :=
  D.g d / D.g 1

/-- At `d = 1`, `normDensity D 1 = 1`. -/
@[scoped simp]
theorem normDensity_one {P : ℕ} (D : SelbergDensity P) : normDensity D 1 = 1 :=
  div_self D.g_one_pos.ne'

/-- Multiplicative reciprocal-excess factor `h(r) = ∏_{p ∣ r} ((g(1) - g(p)) / g(p))`, satisfying
`1 / g̃(d) = ∑_{r ∣ d} h(r)` on squarefree divisors `d ∣ P` (Friedlander–Iwaniec, Eq. (7.6)). -/
@[expose]
def recipExcess {P : ℕ} (D : SelbergDensity P) (r : ℕ) : ℝ :=
  ∏ p ∈ r.primeFactors, (D.g 1 - D.g p) / D.g p

/-- At `r = 1`, `recipExcess D 1 = 1`. -/
@[scoped simp]
theorem recipExcess_one {P : ℕ} (D : SelbergDensity P) : recipExcess D 1 = 1 := by
  simp [recipExcess]

/-- Selberg summatory function `G(P, D, z) = ∑_{r ∈ selbergSupport P z} h(r)⁻¹`. -/
@[expose]
def selbergSumG (P : ℕ) (D : SelbergDensity P) (z : ℝ) : ℝ :=
  ∑ r ∈ selbergSupport P z, (recipExcess D r)⁻¹

/-- The Selberg quadratic form
`Q(λ) = ∑_{d₁, d₂ ∈ selbergSupport P z} λ_{d₁} λ_{d₂} g([d₁, d₂]) / g(1)`. -/
@[expose]
def selbergQuadForm (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) : ℝ :=
  ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
    lam d₁ * lam d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1)

/-- Möbius diagonalizing coordinates
`y_r = μ(r) h(r) ∑_{d ∈ selbergSupport P z, r ∣ d} λ_d g̃(d)` (Friedlander–Iwaniec, Eq. (7.7)). -/
@[expose]
def selbergMobiusCoord
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) (r : ℕ) : ℝ :=
  (ArithmeticFunction.moebius r : ℝ) * recipExcess D r *
    ∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), lam d * normDensity D d

/-- Optimal Selberg weights `λ_d^{opt}` minimizing `selbergQuadForm P D z` subject to `λ 1 = 1` and
vanishing outside `selbergSupport P z` (Friedlander–Iwaniec, Eq. (7.10)). -/
@[expose]
def selbergOptWeight (P : ℕ) (D : SelbergDensity P) (z : ℝ) (d : ℕ) : ℝ :=
  if d ∈ selbergSupport P z then
    (ArithmeticFunction.moebius d : ℝ) / (normDensity D d * selbergSumG P D z) *
      ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), (recipExcess D r)⁻¹
  else 0

/-- Weighted sifted sum `S(𝒜, P) = ∑_{n ∈ S, gcd(n, P) = 1} a_n`. -/
@[expose]
def siftedWeightSum (S : Finset ℕ) (a : ℕ → ℝ) (P : ℕ) : ℝ :=
  ∑ n ∈ S.filter (fun n ↦ Nat.Coprime n P), a n

/-- Congruence-multiple sum `A_d = ∑_{n ∈ S, d ∣ n} a_n`. -/
@[expose]
def divisorMultiplesSum (S : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ S.filter (fun n ↦ d ∣ n), a n

/-- Sieve level-distribution remainder `r_d = A_d - X g(d)`. -/
@[expose]
def sieveRemainder (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  divisorMultiplesSum S a d - X * g d

/-! ### 3. Coprime Totient Summatory `G_q(z)` and Weighted Large-Sieve Carriers -/

/-- Squarefree integers `1 ≤ d ≤ ⌊z⌋₊` coprime to `q`. -/
@[expose]
def coprimeSqfreeSupport (q : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊z⌋₊).filter (fun d ↦ Squarefree d ∧ Nat.Coprime d q)

/-- Membership characterization for `coprimeSqfreeSupport q z`. -/
theorem mem_coprimeSqfreeSupport_iff {q d : ℕ} {z : ℝ} :
    d ∈ coprimeSqfreeSupport q z ↔ (1 ≤ d ∧ d ≤ ⌊z⌋₊) ∧ Squarefree d ∧ Nat.Coprime d q := by
  simp [coprimeSqfreeSupport]

/-- Multiplicative totient summatory function `G_q(z) = ∑_{d ≤ z, μ(d) ≠ 0, (d, q) = 1} 1 / φ(d)`
(Montgomery–Vaughan 1973, Lemma 4; Friedlander–Iwaniec, §7.4). -/
@[expose]
def totientSumG (q : ℕ) (z : ℝ) : ℝ :=
  ∑ d ∈ coprimeSqfreeSupport q z, (Nat.totient d : ℝ)⁻¹

/-- Weighted Montgomery–Vaughan arithmetic large-sieve denominator
`D_q(N, Z) = ∑_{d ≤ Z, μ(d) ≠ 0, (d, q) = 1} (φ(d) * (N + (3 / 2) * d * Z))⁻¹`. -/
@[expose]
def mvSieveDenom (q : ℕ) (N Z : ℝ) : ℝ :=
  ∑ d ∈ coprimeSqfreeSupport q Z,
    ((Nat.totient d : ℝ) * (N + (3 / 2 : ℝ) * (d : ℝ) * Z))⁻¹

/-- Distance `‖β‖ = |β - round β|` from `β : ℝ` to the nearest integer. -/
@[expose]
def distNearestInt (β : ℝ) : ℝ :=
  |β - round β|

/-- Evaluation `distNearestInt 0 = 0`. -/
@[scoped simp]
theorem distNearestInt_zero : distNearestInt 0 = 0 := by
  simp [distNearestInt]

/-- Nonnegativity `0 ≤ distNearestInt β`. -/
theorem distNearestInt_nonneg (β : ℝ) : 0 ≤ distNearestInt β :=
  abs_nonneg _

/-- Upper bound `distNearestInt β ≤ 1 / 2` for every real number `β`. -/
theorem distNearestInt_le_half (β : ℝ) : distNearestInt β ≤ 1 / 2 :=
  abs_sub_round β

/-- Per-index modulo-`1` spacing hypothesis for Montgomery–Vaughan's weighted additive large sieve:
each spacing parameter satisfies `0 < δ_r ≤ 1 / 2` and `δ_r ≤ ‖α_r - α_s‖` for all `s ≠ r`. -/
@[expose]
def IsPerIndexSpacedModOne {ι : Type*} (δ : ι → ℝ) (α : ι → ℝ) : Prop :=
  (∀ i, 0 < δ i ∧ δ i ≤ 1 / 2) ∧
    Pairwise (fun i j ↦ max (δ i) (δ j) ≤ distNearestInt (α i - α j))

/-- Concrete two-point producer for `IsPerIndexSpacedModOne`: `(0, 1 / 2)` with `δ = 1 / 2`. -/
theorem exists_isPerIndexSpacedModOne_fin_two :
    IsPerIndexSpacedModOne (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun i : Fin 2 ↦ (i.val : ℝ) / 2) := by
  refine ⟨fun _ ↦ ⟨by norm_num, le_rfl⟩, fun i j hij ↦ ?_⟩
  have hdist : (1 / 2 : ℝ) ≤ distNearestInt (1 / 2) := by
    dsimp [distNearestInt]
    have h1 : (1 : ℝ) ≤ |(1 : ℝ) - 2 * (round (1 / 2 : ℝ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (by omega)
    have h2 : |(1 / 2 : ℝ) - (round (1 / 2 : ℝ) : ℝ)| =
        |(1 : ℝ) - 2 * (round (1 / 2 : ℝ) : ℝ)| / 2 := by
      rw [show (1 / 2 : ℝ) - (round (1 / 2 : ℝ) : ℝ) =
        ((1 : ℝ) - 2 * (round (1 / 2 : ℝ) : ℝ)) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hneg : distNearestInt (-(1 / 2 : ℝ)) = distNearestInt (1 / 2) := by
    have hle : ∀ x : ℝ, distNearestInt (-x) ≤ distNearestInt x := fun x ↦ by
      calc distNearestInt (-x)
          ≤ |-x - (-round x : ℤ)| := round_le (-x) (-round x)
        _ = |-(x - round x)| := by
          push_cast
          ring_nf
        _ = distNearestInt x := abs_neg _
    exact le_antisymm (hle (1 / 2)) (by simpa using hle (-(1 / 2)))
  fin_cases i
  · fin_cases j
    · exact absurd rfl hij
    · norm_num
      rwa [hneg]
  · fin_cases j
    · norm_num
      exact hdist
    · exact absurd rfl hij

/-- Concrete three-point producer for `IsPerIndexSpacedModOne`: `(0, 1 / 4, 1 / 2)` on `Fin 3` with
per-index radius `δ = 1 / 4`. -/
theorem exists_isPerIndexSpacedModOne_fin_three :
    IsPerIndexSpacedModOne
      (fun _ : Fin 3 ↦ (1 / 4 : ℝ))
      (fun i : Fin 3 ↦ (i.val : ℝ) / 4) := by
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun i j hij ↦ ?_⟩
  simp only [max_self]
  have h_quarter : ∀ s : ℝ, (s = 1 / 4 ∨ s = -1 / 4 ∨ s = 1 / 2 ∨ s = -1 / 2) →
      (1 / 4 : ℝ) ≤ distNearestInt s := by
    intro s hs
    dsimp [distNearestInt]
    set m : ℤ := round s
    rcases hs with rfl | rfl | rfl | rfl
    · have hm : (1 : ℝ) ≤ |(1 : ℝ) - 4 * (m : ℝ)| := by exact_mod_cast Int.one_le_abs (by omega)
      have hq : |(1 / 4 : ℝ) - (m : ℝ)| = |(1 : ℝ) - 4 * (m : ℝ)| / 4 := by
        rw [show (1 / 4 : ℝ) - (m : ℝ) = ((1 : ℝ) - 4 * (m : ℝ)) / 4 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    · have hm : (1 : ℝ) ≤ |-(1 : ℝ) - 4 * (m : ℝ)| := by exact_mod_cast Int.one_le_abs (by omega)
      have hq : |-(1 / 4 : ℝ) - (m : ℝ)| = |-(1 : ℝ) - 4 * (m : ℝ)| / 4 := by
        rw [show -(1 / 4 : ℝ) - (m : ℝ) = (-(1 : ℝ) - 4 * (m : ℝ)) / 4 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    · have hm : (1 : ℝ) ≤ |(1 : ℝ) - 2 * (m : ℝ)| := by exact_mod_cast Int.one_le_abs (by omega)
      have hq : |(1 / 2 : ℝ) - (m : ℝ)| = |(1 : ℝ) - 2 * (m : ℝ)| / 2 := by
        rw [show (1 / 2 : ℝ) - (m : ℝ) = ((1 : ℝ) - 2 * (m : ℝ)) / 2 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · have hm : (1 : ℝ) ≤ |-(1 : ℝ) - 2 * (m : ℝ)| := by exact_mod_cast Int.one_le_abs (by omega)
      have hq : |-(1 / 2 : ℝ) - (m : ℝ)| = |-(1 : ℝ) - 2 * (m : ℝ)| / 2 := by
        rw [show -(1 / 2 : ℝ) - (m : ℝ) = (-(1 : ℝ) - 2 * (m : ℝ)) / 2 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  fin_cases i
  · fin_cases j
    · exact absurd rfl hij
    · exact h_quarter _ (Or.inr (Or.inl (by norm_num)))
    · exact h_quarter _ (Or.inr (Or.inr (Or.inr (by norm_num))))
  · fin_cases j
    · exact h_quarter _ (Or.inl (by norm_num))
    · exact absurd rfl hij
    · exact h_quarter _ (Or.inr (Or.inl (by norm_num)))
  · fin_cases j
    · exact h_quarter _ (Or.inr (Or.inr (Or.inl (by norm_num))))
    · exact h_quarter _ (Or.inl (by norm_num))
    · exact absurd rfl hij

/-- Non-tautology witness: coinciding frequencies fail `IsPerIndexSpacedModOne`. -/
theorem exists_not_isPerIndexSpacedModOne_fin_two :
    ¬ IsPerIndexSpacedModOne (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ)) := by
  intro h
  have hpair := h.2 (by decide : (0 : Fin 2) ≠ 1)
  simp [distNearestInt] at hpair
  linarith

/-! ### 4. Additive Exponential Sums, Local Sifting, and Progression Prime Counts -/

/-- Standard `1`-periodic additive character `e(x) = exp(2 π i x)`. -/
@[expose]
def sieveAddExp (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

/-- Evaluation `sieveAddExp 0 = 1`. -/
@[scoped simp]
theorem sieveAddExp_zero : sieveAddExp 0 = 1 := by
  simp [sieveAddExp]

/-- Character law `sieveAddExp (x + y) = sieveAddExp x * sieveAddExp y`. -/
theorem sieveAddExp_add (x y : ℝ) :
    sieveAddExp (x + y) = sieveAddExp x * sieveAddExp y := by
  rw [sieveAddExp, sieveAddExp, sieveAddExp, ← Complex.exp_add]
  push_cast
  ring_nf

/-- Finite trigonometric polynomial `S_c(M, N; α) = ∑_{n ∈ Ioc M (M + N)} c_n e(n α)`. -/
@[expose]
def sieveTrigPoly (c : ℤ → ℂ) (M : ℤ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), c n * sieveAddExp ((n : ℝ) * α)

/-- Local sifting condition for an integer finset `A ⊆ Ioc M (M + N)` avoiding at least one residue
class modulo every prime `p ≤ Z` with `gcd(p, q) = 1`. -/
@[expose]
def IsLocallySifted (A : Finset ℤ) (q : ℕ) (Z : ℝ) : Prop :=
  ∀ ⦃p : ℕ⦄, p.Prime → (p : ℝ) ≤ Z → Nat.Coprime p q →
    ∃ r : ZMod p, ∀ n ∈ A, (n : ZMod p) ≠ r

/-- Concrete producer 1: the empty finset is locally sifted for all `(q, Z)`. -/
theorem isLocallySifted_empty (q : ℕ) (Z : ℝ) : IsLocallySifted ∅ q Z := by
  intro p _ _ _
  exact ⟨0, fun _ hn ↦ False.elim (Finset.notMem_empty _ hn)⟩

/-- Concrete producer 2: every singleton `{m}` is locally sifted for all `(q, Z)`, since every
prime `p ≥ 2` has at least two residue classes in `ZMod p`. -/
theorem isLocallySifted_singleton (m : ℤ) (q : ℕ) (Z : ℝ) :
    IsLocallySifted {m} q Z := by
  intro p hp _ _
  refine ⟨(m : ZMod p) + 1, fun n hn h_eq ↦ ?_⟩
  rw [Finset.mem_singleton] at hn
  subst hn
  have h1 : (1 : ZMod p) = 0 := by
    have hsub := congrArg (fun x : ZMod p ↦ x - (n : ZMod p)) h_eq
    simp at hsub
    exact hsub.symm
  have hval := congrArg ZMod.val h1
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt hp.one_lt] at hval
  exact one_ne_zero hval

/-- Non-tautology witness: `{0, 1}` is not locally sifted at `q = 1, Z = 2`. -/
theorem exists_not_isLocallySifted :
    ¬ IsLocallySifted ({0, 1} : Finset ℤ) 1 2 := by
  intro h
  obtain ⟨r, hr⟩ := h Nat.prime_two (by norm_num) (Nat.coprime_one_right 2)
  fin_cases r
  · exact hr 0 (by simp) rfl
  · exact hr 1 (by simp) rfl

/-- Prime-counting function in an arithmetic progression on `ℕ`:
`π(x; q, a) = #{p ∈ [1, ⌊x⌋₊] : p.Prime ∧ p ≡ a [MOD q]}`. -/
@[expose]
def primeCountProg (q a : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])).card

/-- Interval prime count in an arithmetic progression:
`π(x + y; q, a) - π(x; q, a)` on `ℕ` (`primeCountProg q a (x + y) - primeCountProg q a x`). -/
@[expose]
def primeCountInterval (q a : ℕ) (x y : ℝ) : ℕ :=
  primeCountProg q a (x + y) - primeCountProg q a x

/-- `ZMod q` formulation of prime counting in an arithmetic progression:
`#{p ∈ [1, ⌊x⌋₊] : p.Prime ∧ (p : ZMod q) = a}`. -/
@[expose]
def primeCountZMod (q : ℕ) (a : ZMod q) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = a)).card

/-- Exact equivalence between `primeCountProg q a x` and `primeCountZMod q (a : ZMod q) x` for all
`q, a : ℕ` and `x : ℝ`. -/
theorem primeCountProg_eq_primeCountZMod (q a : ℕ) (x : ℝ) :
    primeCountProg q a x = primeCountZMod q (a : ZMod q) x := by
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _ _
  exact (ZMod.natCast_eq_natCast_iff p a q).symm

/-- Monotonicity of `primeCountProg q a` in `x : ℝ` when `x₁ ≤ x₂`. -/
theorem primeCountProg_mono (q a : ℕ) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    primeCountProg q a x₁ ≤ primeCountProg q a x₂ := by
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  exact Finset.Icc_subset_Icc_right (Nat.floor_le_floor h)

attribute [local simp] mem_selbergSupport_iff mem_coprimeSqfreeSupport_iff

end PaperLib.NumberTheory.Sieve.ProgressionSieve
