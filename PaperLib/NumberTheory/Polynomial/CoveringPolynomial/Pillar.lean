/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.Polynomial.CoveringPolynomial.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Breuillard–Varjú Covering Polynomial Theorem and Corollaries

This module states the Breuillard–Varjú covering polynomial theorem over finite prime fields as
an atomic peer-reviewed megatheorem (`PaperLib.Polynomial.breuillard_varju_covering_polynomial`)
and derives its fixed-degree floor, unit-group restriction, and logarithmic-constant monotonicity
corollaries (`@[megatheorem_corollary]`).

All unconditional definitions, polynomial/algebraic properties, half-size covering, zero-collision
bounds, small-prime witnesses, and sharpness obstructions reside in
`PaperLib.NumberTheory.Polynomial.CoveringPolynomial.Basic` under standard Lean axioms.

## Main results

* `PaperLib.Polynomial.breuillard_varju_covering_polynomial`: Breuillard–Varjú (2022) Theorem 2
  and Proposition 13, asserting the existence of a convergent prime-reciprocal exceptional set $T$
  such that for every $\varepsilon > 0$ and all sufficiently large primes $p \notin T$, at least
  $(1 - \varepsilon) p$ elements $a \in \mathbb{F}_p$ satisfy $P_n(a) = \mathbb{F}_p$ for some
  $n \le 10 \log p$.
* `PaperLib.Polynomial.covering_polynomial_corollaries`: unified corollary sharing the exceptional
  prime set $T$ from `PaperLib.Polynomial.breuillard_varju_covering_polynomial`, bundling the
  fixed-degree floor form, unit-group restriction, and logarithmic-constant monotonicity.
* `PaperLib.Polynomial.breuillard_varju_covering_polynomial_floor`,
  `PaperLib.Polynomial.breuillard_varju_covering_polynomial_units`,
  `PaperLib.Polynomial.breuillard_varju_covering_polynomial_mono`: standalone corollaries for the
  three conclusions.

## References

* E. Breuillard and P. P. Varjú, *Cut-off phenomenon for the $AX+B$ Markov chain over a finite
  field*, *Probab. Theory Relat. Fields* **184** (2022), no. 1, 85–113, Theorem 2 and
  Proposition 13, `doi:10.1007/s00440-022-01122-z`.
-/

public section

namespace PaperLib.Polynomial

/-- **Breuillard–Varjú covering polynomial theorem** (E. Breuillard and P. P. Varjú,
*Cut-off phenomenon for the $AX+B$ Markov chain over a finite field*, *Probab. Theory Relat.
Fields* **184** (2022), no. 1, 85–113, Theorem 2 and Proposition 13,
`doi:10.1007/s00440-022-01122-z`): there exists a (possibly empty) convergent prime-reciprocal
set $T \subseteq \mathbb{N}$ ($\sum_{p \in T} 1/p < \infty$) such that for every
$\varepsilon > 0$, there exists $C \in \mathbb{R}$ such that for every prime $p > C$ with
$p \notin T$, at least $(1 - \varepsilon) p$ elements $a \in \mathbb{F}_p$ satisfy
$P_n(a) = \mathbb{F}_p$ for some $n \in \mathbb{N}$ with $n \le 10 \log p$. -/
megatheorem breuillard_varju_covering_polynomial :
    ∃ T : Set ℕ, IsConvergentPrimeReciprocalSet T ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p : ℕ, p.Prime → C < (p : ℝ) → p ∉ T →
        (1 - ε) * (p : ℝ) ≤
          ({a : ZMod p | ∃ n : ℕ, (n : ℝ) ≤ 10 * Real.log p ∧
            signedTernaryEvalSet a n = Set.univ}.ncard : ℝ)

private lemma floor_cover_subset {p : ℕ} (hp : p.Prime) :
    {a : ZMod p | ∃ n : ℕ, (n : ℝ) ≤ 10 * Real.log p ∧
        signedTernaryEvalSet a n = Set.univ} ⊆
      {a : ZMod p | signedTernaryEvalSet a ⌊10 * Real.log p⌋₊ = Set.univ} := by
  intro a ha
  rcases ha with ⟨n, hn, hcov⟩
  have hlog : 0 ≤ 10 * Real.log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    linarith
  have hn_floor : n ≤ ⌊10 * Real.log p⌋₊ := Nat.le_floor hn
  exact Set.eq_univ_of_univ_subset (hcov ▸ signedTernaryEvalSet_mono a hn_floor)

private lemma ncard_units_eq_ncard_sdiff_zero {p : ℕ} (hp : p.Prime)
    (A : Set (ZMod p)) :
    {u : (ZMod p)ˣ | (u : ZMod p) ∈ A}.ncard = (A \ {0}).ncard := by
  have : Fact p.Prime := ⟨hp⟩
  have himg :
      (fun u : (ZMod p)ˣ ↦ (u : ZMod p)) '' {u : (ZMod p)ˣ | (u : ZMod p) ∈ A} = A \ {0} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, by simp [Units.ne_zero u]⟩
    · rintro ⟨hxA, hx0⟩
      refine ⟨Units.mk0 x hx0, hxA, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Units.val_injective]

/-- **Corollaries of the Breuillard–Varjú covering polynomial theorem** sharing the convergent
prime-reciprocal exceptional set $T$ from
`PaperLib.Polynomial.breuillard_varju_covering_polynomial`:
1. Fixed-degree floor form at $N_p = \lfloor 10 \log p \rfloor_+$.
2. Unit-group restriction to $a \in \mathbb{F}_p^\times$.
3. Monotonicity in the logarithmic constant $K \ge 10$. -/
@[megatheorem_corollary]
theorem covering_polynomial_corollaries :
    ∃ T : Set ℕ, IsConvergentPrimeReciprocalSet T ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p : ℕ, p.Prime → C < (p : ℝ) → p ∉ T →
        (1 - ε) * (p : ℝ) ≤
          ({a : ZMod p | signedTernaryEvalSet a ⌊10 * Real.log p⌋₊ = Set.univ}.ncard : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C' : ℝ, ∀ p : ℕ, p.Prime → C' < (p : ℝ) → p ∉ T →
        (1 - ε) * (p : ℝ) ≤
          ({a : (ZMod p)ˣ |
            signedTernaryEvalSet (a : ZMod p) ⌊10 * Real.log p⌋₊ = Set.univ}.ncard : ℝ)) ∧
      (∀ K : ℝ, 10 ≤ K → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p : ℕ, p.Prime → C < (p : ℝ) → p ∉ T →
        (1 - ε) * (p : ℝ) ≤
          ({a : ZMod p | ∃ n : ℕ, (n : ℝ) ≤ K * Real.log p ∧
            signedTernaryEvalSet a n = Set.univ}.ncard : ℝ)) := by
  obtain ⟨T, hT, hmain⟩ := breuillard_varju_covering_polynomial
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨C, hC⟩ := hmain ε hε
    refine ⟨C, fun p hp hpC hpT ↦ ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have hcard :
        ({a : ZMod p | ∃ n : ℕ, (n : ℝ) ≤ 10 * Real.log p ∧
            signedTernaryEvalSet a n = Set.univ}.ncard : ℝ) ≤
          ({a : ZMod p | signedTernaryEvalSet a ⌊10 * Real.log p⌋₊ = Set.univ}.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard (floor_cover_subset hp)
    exact le_trans (hC p hp hpC hpT) hcard
  · intro ε hε
    obtain ⟨C₁, hC₁⟩ := hmain (ε / 2) (by linarith)
    refine ⟨max C₁ (2 / ε), fun p hp hpC hpT ↦ ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have hpC₁ : C₁ < (p : ℝ) := lt_of_le_of_lt (le_max_left _ _) hpC
    have hp2ε : 2 / ε < (p : ℝ) := lt_of_le_of_lt (le_max_right _ _) hpC
    let A : Set (ZMod p) :=
      {a : ZMod p | signedTernaryEvalSet a ⌊10 * Real.log p⌋₊ = Set.univ}
    have hA_card : (1 - ε / 2) * (p : ℝ) ≤ (A.ncard : ℝ) := by
      have hcard :
          ({a : ZMod p | ∃ n : ℕ, (n : ℝ) ≤ 10 * Real.log p ∧
              signedTernaryEvalSet a n = Set.univ}.ncard : ℝ) ≤ (A.ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard (floor_cover_subset hp)
      exact le_trans (hC₁ p hp hpC₁ hpT) hcard
    have hdiff_nat : A.ncard ≤ (A \ {0}).ncard + 1 := by
      have hsub : A ⊆ (A \ {0}) ∪ {0} := by
        intro x hx
        by_cases hx0 : x = 0
        · right; simp [hx0]
        · left; exact ⟨hx, hx0⟩
      calc
        A.ncard ≤ ((A \ {0}) ∪ ({0} : Set (ZMod p))).ncard := Set.ncard_le_ncard hsub
        _ ≤ (A \ {0}).ncard + ({0} : Set (ZMod p)).ncard := Set.ncard_union_le _ _
        _ = (A \ {0}).ncard + 1 := by simp
    have hdiff_real : (A.ncard : ℝ) - 1 ≤ ((A \ {0}).ncard : ℝ) := by
      have h : (A.ncard : ℝ) ≤ ((A \ {0}).ncard : ℝ) + 1 := by exact_mod_cast hdiff_nat
      linarith
    have h1_lt : 1 < (ε / 2) * (p : ℝ) := by
      have := (div_lt_iff₀ hε).mp hp2ε
      linarith
    have h_units :
        ({a : (ZMod p)ˣ |
            signedTernaryEvalSet (a : ZMod p) ⌊10 * Real.log p⌋₊ = Set.univ}.ncard : ℝ) =
          ((A \ {0}).ncard : ℝ) := by
      exact_mod_cast ncard_units_eq_ncard_sdiff_zero hp A
    rw [h_units]
    linarith
  · intro K hK ε hε
    obtain ⟨C, hC⟩ := hmain ε hε
    refine ⟨C, fun p hp hpC hpT ↦ ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hsub :
        {a : ZMod p | ∃ n : ℕ, (n : ℝ) ≤ 10 * Real.log p ∧
            signedTernaryEvalSet a n = Set.univ} ⊆
          {a : ZMod p | ∃ n : ℕ, (n : ℝ) ≤ K * Real.log p ∧
            signedTernaryEvalSet a n = Set.univ} := by
      rintro a ⟨n, hn, hcov⟩
      refine ⟨n, le_trans hn ?_, hcov⟩
      gcongr
    have hcard :
        ({a : ZMod p | ∃ n : ℕ, (n : ℝ) ≤ 10 * Real.log p ∧
            signedTernaryEvalSet a n = Set.univ}.ncard : ℝ) ≤
          ({a : ZMod p | ∃ n : ℕ, (n : ℝ) ≤ K * Real.log p ∧
            signedTernaryEvalSet a n = Set.univ}.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub
    exact le_trans (hC p hp hpC hpT) hcard

/-- Fixed-degree floor form of `PaperLib.Polynomial.breuillard_varju_covering_polynomial`:
at $N_p = \lfloor 10 \log p \rfloor_+$, at least $(1 - \varepsilon) p$ elements $a \in \mathbb{F}_p$
satisfy $P_{N_p}(a) = \mathbb{F}_p$. -/
@[megatheorem_corollary]
theorem breuillard_varju_covering_polynomial_floor :
    ∃ T : Set ℕ, IsConvergentPrimeReciprocalSet T ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p : ℕ, p.Prime → C < (p : ℝ) → p ∉ T →
        (1 - ε) * (p : ℝ) ≤
          ({a : ZMod p | signedTernaryEvalSet a ⌊10 * Real.log p⌋₊ = Set.univ}.ncard : ℝ) := by
  obtain ⟨T, hT, hfloor, _, _⟩ := covering_polynomial_corollaries
  exact ⟨T, hT, hfloor⟩

/-- Unit-group restriction of `PaperLib.Polynomial.breuillard_varju_covering_polynomial`:
at $N_p = \lfloor 10 \log p \rfloor_+$, at least $(1 - \varepsilon) p$ units
$a \in \mathbb{F}_p^\times$ satisfy $P_{N_p}(a) = \mathbb{F}_p$. -/
@[megatheorem_corollary]
theorem breuillard_varju_covering_polynomial_units :
    ∃ T : Set ℕ, IsConvergentPrimeReciprocalSet T ∧
      ∀ ε : ℝ, 0 < ε → ∃ C' : ℝ, ∀ p : ℕ, p.Prime → C' < (p : ℝ) → p ∉ T →
        (1 - ε) * (p : ℝ) ≤
          ({a : (ZMod p)ˣ |
            signedTernaryEvalSet (a : ZMod p) ⌊10 * Real.log p⌋₊ = Set.univ}.ncard : ℝ) := by
  obtain ⟨T, hT, _, hunits, _⟩ := covering_polynomial_corollaries
  exact ⟨T, hT, hunits⟩

/-- Logarithmic-constant monotonicity of `PaperLib.Polynomial.breuillard_varju_covering_polynomial`:
the covering density bound holds with $10$ replaced by any $K \ge 10$. -/
@[megatheorem_corollary]
theorem breuillard_varju_covering_polynomial_mono {K : ℝ} (hK : 10 ≤ K) :
    ∃ T : Set ℕ, IsConvergentPrimeReciprocalSet T ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p : ℕ, p.Prime → C < (p : ℝ) → p ∉ T →
        (1 - ε) * (p : ℝ) ≤
          ({a : ZMod p | ∃ n : ℕ, (n : ℝ) ≤ K * Real.log p ∧
            signedTernaryEvalSet a n = Set.univ}.ncard : ℝ) := by
  obtain ⟨T, hT, _, _, hmono⟩ := covering_polynomial_corollaries
  exact ⟨T, hT, hmono K hK⟩

end PaperLib.Polynomial
