module

public import PaperLib.NumberTheory.Jacobsthal.UpperBound

import PaperLib.NumberTheory.Jacobsthal.CoveringDuality
import PaperLib.NumberTheory.Jacobsthal.CriticalRankBound
import PaperLib.NumberTheory.Jacobsthal.ModerateRankBounds
import PaperLib.NumberTheory.Jacobsthal.SubcriticalRanks

/-!
# Hajdu–Saradha Primorial Extremality for the Jacobsthal Function

This module proves the Hajdu–Saradha theorem $H(r) = j(p_0 \cdots p_{r-1})$ for $r \le 23$
(Hajdu and Saradha 2012, *Math. Comp.* 81, 2461–2471, Theorem 1.1) unconditionally from standard
Lean axioms (`Nat.hajduSaradha_jacobsthalMax_eq`), together with:

1. **Base cases and witness counterexamples**: primorial extremality
   $H(r) = j(p_0 \cdots p_{r-1})$ for $r \le 3$, the non-extremal witness $j(15) < H(2)$ at
   $\omega(15) = 2$, and the sharpness counterexamples at $n = 210$ showing that neither
   $j(n) \le 6$ nor $j(n) \le H(3)$ extends to $\omega(n) = 4$ or $\omega(n) \le 4$.
2. **Hajdu–Saradha primorial extremality up to rank $23$**: `Nat.hajduSaradha_jacobsthalMax_eq`
   proving `jacobsthalMax r = jacobsthal (primorialProd r)` for every $r \le 23$ by combining
   Chinese Remainder Theorem residue-covering lower bounds (`CoveringDuality`) with
   reflection-pruned linear-programming dual covering refutations across $3 \le k \le 23$
   (`ModerateRankBounds`, `SubcriticalRanks`, `CriticalRankBound`).
3. **Unconditional primorial-bound and monotonicity corollaries**: upper bounds
   $j(n) \le j(p_0 \cdots p_{r-1})$ under $\omega(n) = r$, $\omega(n) \le r$, and
   $n \le p_0 \cdots p_{r-1}$ for $r \le 23$, together with monotonicity of `Nat.jacobsthalMax` on
   $[0, 23]$.

## Main declarations

- `Nat.jacobsthalMax_eq_jacobsthal_primorialProd_of_le_three`,
  `Nat.jacobsthal_fifteen_lt_jacobsthalMax_two`,
  `Nat.not_forall_jacobsthal_le_six_of_cardDistinctFactors_eq_four`,
  `Nat.not_forall_cardDistinctFactors_le_four_jacobsthal_le_six`
- `Nat.hajduSaradha_jacobsthalMax_eq`
- `Nat.jacobsthal_le_primorialProd_of_cardDistinctFactors_eq`,
  `Nat.jacobsthal_le_primorialProd_of_cardDistinctFactors_le`,
  `Nat.jacobsthal_le_primorialProd_of_le`,
  `Nat.jacobsthalMax_mono_of_le_twentyThree`
-/

@[expose] public section

open scoped ArithmeticFunction.omega

namespace Nat

/-! ### 1. Base-Case Evaluations and Witness Counterexamples -/

/-- Base cases of primorial extremality under standard Lean axioms: for every $r \le 3$,
`jacobsthalMax r = jacobsthal (primorialProd r)`. -/
theorem jacobsthalMax_eq_jacobsthal_primorialProd_of_le_three {r : ℕ} (hr : r ≤ 3) :
    jacobsthalMax r = jacobsthal (primorialProd r) := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · rw [jacobsthalMax_zero, primorialProd_zero, jacobsthal_one]
  · rw [jacobsthalMax_one, primorialProd_one, jacobsthal_two]
  · rw [jacobsthalMax_two, primorialProd_two, jacobsthal_six]
  · rw [jacobsthalMax_three, primorialProd_three, jacobsthal_thirty]

/-- Witness showing that not every positive integer $n$ with $\omega(n) = r$ attains
`jacobsthalMax r`: for $n = 15 = 3 \cdot 5$ ($\omega(15) = 2$), one has
`jacobsthal 15 < jacobsthalMax 2`. -/
theorem jacobsthal_fifteen_lt_jacobsthalMax_two : jacobsthal 15 < jacobsthalMax 2 := by
  have hle : jacobsthal 15 ≤ 3 := by
    rw [jacobsthal_le_iff_forall_nat (by decide)]
    intro a
    have hdec : ∀ r < 15, ∃ i < 3, Nat.Coprime (r + i) 15 := by decide
    obtain ⟨i, hi, hcop⟩ := hdec (a % 15) (Nat.mod_lt a (by decide))
    have hmod : a + i ≡ a % 15 + i [MOD 15] := (Nat.mod_modEq a 15).symm.add_right i
    exact ⟨i, hi, by simpa only [Nat.Coprime, hmod.gcd_eq] using hcop⟩
  rw [jacobsthalMax_two]
  omega

/-- Sharpness counterexample at $\omega(n) = 4$: not every positive integer $n$ with $\omega(n) = 4$
satisfies `jacobsthal n ≤ 6`, as witnessed by $n = 210$ (`jacobsthal 210 = 10`). -/
theorem not_forall_jacobsthal_le_six_of_cardDistinctFactors_eq_four :
    ¬ ∀ n : ℕ, 1 ≤ n → ω n = 4 → jacobsthal n ≤ 6 := by
  intro h
  have hω : ω 210 = 4 := by
    rw [← primorialProd_four, cardDistinctFactors_primorialProd]
  have hle := h 210 (by decide) hω
  rw [jacobsthal_two_hundred_ten] at hle
  omega

/-- Rank-sharpness counterexample for $r \le 3$: the bound
`jacobsthal n ≤ jacobsthal (primorialProd 3)` does not extend to all positive integers with
$\omega(n) \le 4$, as witnessed by $n = 210$ (`jacobsthal 210 = 10 > 6`). -/
theorem not_forall_cardDistinctFactors_le_four_jacobsthal_le_six :
    ¬ ∀ n : ℕ, 1 ≤ n → ω n ≤ 4 → jacobsthal n ≤ jacobsthal (primorialProd 3) := by
  intro h
  have hω : ω 210 ≤ 4 := by
    rw [← primorialProd_four, cardDistinctFactors_primorialProd]
  have hle := h 210 (by decide) hω
  rw [primorialProd_three, jacobsthal_thirty, jacobsthal_two_hundred_ten] at hle
  omega

/-! ### 2. Hajdu–Saradha Primorial Extremality Theorem -/

private lemma jacobsthal_odd_le_half_succ {k m : ℕ} (hk3 : 3 ≤ k) (hk22 : k ≤ 22)
    (hm : 1 ≤ m) (hodd : ¬ 2 ∣ m) (hω : ω m = k) :
    jacobsthal m ≤ primorialJacobsthalVal (k + 1) / 2 := by
  by_cases hk20 : k ≤ 20
  · exact jacobsthal_odd_le_moderate hk3 hk20 hm hodd hω
  · rcases (by omega : k = 21 ∨ k = 22) with rfl | rfl
    · exact jacobsthal_odd_le_100_of_omega_eq_21 hm hodd hω
    · exact jacobsthal_odd_le_108_of_omega_eq_22 hm hodd hω

private lemma two_mul_half_primorialJacobsthalVal {r : ℕ} (hr4 : 4 ≤ r) (hr23 : r ≤ 23) :
    2 * (primorialJacobsthalVal r / 2) = primorialJacobsthalVal r := by
  rcases (by omega : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨
      r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨
      r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma half_succ_le_primorialJacobsthalVal {r : ℕ} (hr4 : 4 ≤ r) (hr22 : r ≤ 22) :
    primorialJacobsthalVal (r + 1) / 2 ≤ primorialJacobsthalVal r := by
  rcases (by omega : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨
      r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨
      r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma jacobsthal_le_primorialJacobsthalVal_of_omega_eq {n r : ℕ}
    (hr4 : 4 ≤ r) (hr23 : r ≤ 23) (hn : 1 ≤ n) (hω : ω n = r) :
    jacobsthal n ≤ primorialJacobsthalVal r := by
  set m := UniqueFactorizationMonoid.radical n
  have hm1 : 1 ≤ m := Nat.radical_pos n
  have hmsq : Squarefree m := UniqueFactorizationMonoid.squarefree_radical
  have hmω : ω m = r := by
    simpa only [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, m,
      Nat.primeFactors_radical] using hω
  rw [← jacobsthal_radical hn]
  change jacobsthal m ≤ primorialJacobsthalVal r
  by_cases h2 : 2 ∣ m
  · obtain ⟨k, hk_eq⟩ := h2
    have hk1 : 1 ≤ k := by omega
    have hodd_k : ¬ 2 ∣ k := fun h2k ↦
      (Nat.squarefree_iff_prime_squarefree.mp hmsq) 2 Nat.prime_two
        (hk_eq ▸ Nat.mul_dvd_mul_left 2 h2k)
    have hkω : ω k = r - 1 := by
      have hmul := ArithmeticFunction.cardDistinctFactors_mul
        (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_k)
      rw [← hk_eq, hmω, ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_two] at hmul
      omega
    have hk_le := jacobsthal_odd_le_half_succ (by omega) (by omega) hk1 hodd_k hkω
    rw [show r - 1 + 1 = r by omega] at hk_le
    calc
      jacobsthal m = jacobsthal (2 * k) := by rw [hk_eq]
      _ ≤ 2 * jacobsthal k := jacobsthal_two_mul_le hk1 hodd_k
      _ ≤ 2 * (primorialJacobsthalVal r / 2) := Nat.mul_le_mul_left 2 hk_le
      _ = primorialJacobsthalVal r := two_mul_half_primorialJacobsthalVal hr4 hr23
  · by_cases hr22 : r ≤ 22
    · exact (jacobsthal_odd_le_half_succ (by omega) hr22 hm1 h2 hmω).trans
        (half_succ_le_primorialJacobsthalVal hr4 hr22)
    · have hr_eq : r = 23 := by omega
      subst hr_eq
      exact (jacobsthal_odd_le_160_of_omega_eq_23 hm1 h2 hmω).trans (by decide)

/-- **Hajdu–Saradha Primorial Extremality Theorem** (L. Hajdu and N. Saradha, *Disproof of a
Conjecture of Jacobsthal*, Math. Comp. 81 (2012), no. 280, 2461–2471, Theorem 1.1): for every
$r \le 23$, the extremal Jacobsthal value $H(r) = \max_{\omega(n) = r} j(n)$ is attained at the
$r$-th primorial $p_0 \cdots p_{r-1}$. -/
theorem hajduSaradha_jacobsthalMax_eq (r : ℕ) (hr : r ≤ 23) :
    jacobsthalMax r = jacobsthal (primorialProd r) := by
  by_cases hr3 : r ≤ 3
  · exact jacobsthalMax_eq_jacobsthal_primorialProd_of_le_three hr3
  · refine le_antisymm ?_ (jacobsthal_primorialProd_le_jacobsthalMax r)
    obtain ⟨n, hn, hω, hmax⟩ := exists_eq_jacobsthalMax r
    rw [← hmax]
    exact (jacobsthal_le_primorialJacobsthalVal_of_omega_eq (by omega) hr hn hω).trans
      (primorialJacobsthalVal_le_jacobsthal_primorialProd hr)

/-! ### 3. Unconditional Primorial-Bound and Monotonicity Corollaries -/

/-- For $r \le 23$, every positive integer $n$ with $\omega(n) = r$ satisfies
`jacobsthal n ≤ jacobsthal (primorialProd r)`. -/
theorem jacobsthal_le_primorialProd_of_cardDistinctFactors_eq {n r : ℕ}
    (hn : 1 ≤ n) (hω : ω n = r) (hr : r ≤ 23) :
    jacobsthal n ≤ jacobsthal (primorialProd r) := by
  calc
    jacobsthal n ≤ jacobsthalMax (ω n) := jacobsthal_le_jacobsthalMax hn
    _ = jacobsthalMax r := by rw [hω]
    _ = jacobsthal (primorialProd r) := hajduSaradha_jacobsthalMax_eq r hr

/-- For $r \le 23$, every positive integer $n$ with $\omega(n) \le r$ satisfies
`jacobsthal n ≤ jacobsthal (primorialProd r)`. -/
theorem jacobsthal_le_primorialProd_of_cardDistinctFactors_le {n r : ℕ}
    (hn : 1 ≤ n) (hω : ω n ≤ r) (hr : r ≤ 23) :
    jacobsthal n ≤ jacobsthal (primorialProd r) := by
  calc
    jacobsthal n ≤ jacobsthal (primorialProd (ω n)) :=
      jacobsthal_le_primorialProd_of_cardDistinctFactors_eq hn rfl (hω.trans hr)
    _ ≤ jacobsthal (primorialProd r) :=
      strictMono_jacobsthal_primorialProd.monotone hω

/-- For $r \le 23$, every positive integer $n \le p_0 \cdots p_{r-1}$ satisfies
`jacobsthal n ≤ jacobsthal (primorialProd r)`. -/
theorem jacobsthal_le_primorialProd_of_le {n r : ℕ}
    (hn : 1 ≤ n) (hle : n ≤ primorialProd r) (hr : r ≤ 23) :
    jacobsthal n ≤ jacobsthal (primorialProd r) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact jacobsthal_le_primorialProd_of_cardDistinctFactors_le hn
      (cardDistinctFactors_lt_of_lt_primorialProd hn hlt).le hr

/-- Monotonicity of `Nat.jacobsthalMax` on `[0, 23]`: if `r₁ ≤ r₂ ≤ 23`, then
`jacobsthalMax r₁ ≤ jacobsthalMax r₂`. -/
theorem jacobsthalMax_mono_of_le_twentyThree {r₁ r₂ : ℕ}
    (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ 23) :
    jacobsthalMax r₁ ≤ jacobsthalMax r₂ := by
  rw [hajduSaradha_jacobsthalMax_eq r₁ (h12.trans hr₂),
    hajduSaradha_jacobsthalMax_eq r₂ hr₂]
  exact strictMono_jacobsthal_primorialProd.monotone h12

end Nat
