module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Consecutive Prime Blocks and Congruent Prime Strings

This module develops the foundational interface for blocks of consecutive primes satisfying a
predicate `P : ℕ → Prop` and strings of consecutive primes lying in a fixed congruence class modulo
`q : ℕ`, together with unconditional proofs under standard Lean axioms for base cases and
hypothesis-sharpness counterexamples.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `megatheorem` or `@[megatheorem_corollary]` axioms.

## Main declarations

- `PaperLib.Nat.IsConsecutivePrimeBlock`, `PaperLib.Nat.isConsecutivePrimeBlock_def`,
  `PaperLib.Nat.isConsecutivePrimeBlock_iff`, `PaperLib.Nat.IsConsecutivePrimeBlock.mono`,
  `PaperLib.Nat.IsConsecutivePrimeBlock.of_le`, `PaperLib.Nat.IsConsecutivePrimeBlock.zero`,
  `PaperLib.Nat.IsConsecutivePrimeBlock.succ`,
  `PaperLib.Nat.isConsecutivePrimeBlock_iff_exists_strictMono`:
  consecutive prime blocks indexed by starting prime index `ℓ` and length `k`, with
  monotonicity, empty/step constructors, and characterization via strictly increasing `Fin k → ℕ`
  prime tuples with no intermediate primes.
- `PaperLib.Nat.IsCongruentPrimeString`, `PaperLib.Nat.isCongruentPrimeString_def`,
  `PaperLib.Nat.isCongruentPrimeString_iff`, `PaperLib.Nat.IsCongruentPrimeString.congr`,
  `PaperLib.Nat.IsCongruentPrimeString.mod_one`, `PaperLib.Nat.IsCongruentPrimeString.eq_mod`,
  `PaperLib.Nat.IsCongruentPrimeString.zero`, `PaperLib.Nat.IsCongruentPrimeString.succ`,
  `PaperLib.Nat.IsCongruentPrimeString.of_le`, `PaperLib.Nat.IsCongruentPrimeString.of_dvd`:
  congruent prime strings `p_{ℓ+j} ≡ a [ZMOD q]` for `0 ≤ j < k`.
- Concrete witnesses:
  `PaperLib.Nat.isCongruentPrimeString_two_one_one_three` (for `3, 5, 7`),
  `PaperLib.Nat.not_isCongruentPrimeString_two_one_zero_two` (at `p₀ = 2`), and
  `PaperLib.Nat.not_exists_isCongruentPrimeString_six_two` (for `q = 6, a = 2, k = 2`).
- Unconditional base cases and sharpness counterexamples (under standard Lean axioms):
  `PaperLib.Nat.shiu_congruent_primes_of_eq_one`, `PaperLib.Nat.shiu_congruent_primes_of_eq_two`,
  `PaperLib.Nat.maynard_bounded_gap_congruent_primes_one`, `PaperLib.Nat.not_shiu_without_coprime`,
  and `PaperLib.Nat.not_shiu_at_zero_modulus`.
-/

public section

namespace PaperLib.Nat

/-! ### 1. Consecutive Prime Blocks -/

section ConsecutivePrimeBlock

/-- A block of `k` consecutive primes starting at index `ℓ` (namely
`p_ℓ, p_{ℓ+1}, ..., p_{ℓ+k-1}`) satisfies predicate `P : ℕ → Prop` if
`P (Nat.nth Nat.Prime (ℓ + j))` holds for every `j < k`. -/
@[expose] def IsConsecutivePrimeBlock (ℓ k : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ j : ℕ, j < k → P (Nat.nth Nat.Prime (ℓ + j))

/-- Definitional equality for `PaperLib.Nat.IsConsecutivePrimeBlock`. -/
lemma isConsecutivePrimeBlock_def (ℓ k : ℕ) (P : ℕ → Prop) :
    IsConsecutivePrimeBlock ℓ k P = (∀ j : ℕ, j < k → P (Nat.nth Nat.Prime (ℓ + j))) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsConsecutivePrimeBlock`. -/
@[grind =]
theorem isConsecutivePrimeBlock_iff {ℓ k : ℕ} {P : ℕ → Prop} :
    IsConsecutivePrimeBlock ℓ k P ↔ ∀ j : ℕ, j < k → P (Nat.nth Nat.Prime (ℓ + j)) :=
  Iff.rfl

/-- Monotonicity of `PaperLib.Nat.IsConsecutivePrimeBlock` in the predicate `P`. -/
theorem IsConsecutivePrimeBlock.mono {ℓ k : ℕ} {P Q : ℕ → Prop}
    (h : IsConsecutivePrimeBlock ℓ k P) (hPQ : ∀ p : ℕ, P p → Q p) :
    IsConsecutivePrimeBlock ℓ k Q :=
  fun j hj ↦ hPQ _ (h j hj)

/-- Prefix restriction of `PaperLib.Nat.IsConsecutivePrimeBlock` to any shorter length
`k₁ ≤ k₂`. -/
theorem IsConsecutivePrimeBlock.of_le {ℓ k₁ k₂ : ℕ} {P : ℕ → Prop}
    (h : IsConsecutivePrimeBlock ℓ k₂ P) (hk : k₁ ≤ k₂) :
    IsConsecutivePrimeBlock ℓ k₁ P :=
  fun j hj ↦ h j (hj.trans_le hk)

/-- An empty block (`k = 0`) of consecutive primes satisfies any predicate `P`. -/
theorem IsConsecutivePrimeBlock.zero (ℓ : ℕ) (P : ℕ → Prop) :
    IsConsecutivePrimeBlock ℓ 0 P :=
  fun _ hj ↦ (Nat.not_lt_zero _ hj).elim

/-- Extending a consecutive prime block of length `k` by one prime at index `ℓ + k`. -/
theorem IsConsecutivePrimeBlock.succ {ℓ k : ℕ} {P : ℕ → Prop}
    (h : IsConsecutivePrimeBlock ℓ k P) (hk : P (Nat.nth Nat.Prime (ℓ + k))) :
    IsConsecutivePrimeBlock ℓ (k + 1) P := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact h j hlt
  · exact hk

/-- Characterization of the existence of a length-`k` consecutive prime block satisfying `P` in
terms of a strictly monotone `Fin k → ℕ` tuple of primes with no intermediate primes between
adjacent entries. -/
theorem isConsecutivePrimeBlock_iff_exists_strictMono {k : ℕ} {P : ℕ → Prop} :
    (∃ ℓ : ℕ, IsConsecutivePrimeBlock ℓ k P) ↔
      ∃ s : Fin k → ℕ, StrictMono s ∧ (∀ j : Fin k, (s j).Prime) ∧
        (∀ j₁ j₂ : Fin k, j₁.1 + 1 = j₂.1 → ∀ p : ℕ, s j₁ < p → p < s j₂ → ¬ p.Prime) ∧
        (∀ j : Fin k, P (s j)) := by
  constructor
  · rintro ⟨ℓ, hℓ⟩
    refine ⟨fun j ↦ Nat.nth Nat.Prime (ℓ + j.1), ?_, ?_, ?_, fun j ↦ hℓ j.1 j.2⟩
    · intro j₁ j₂ hj
      exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
    · intro j
      exact Nat.prime_nth_prime (ℓ + j.1)
    · intro j₁ j₂ h12 p hlo hhi hp
      have hle : Nat.nth Nat.Prime ((ℓ + j₁.1) + 1) ≤ p :=
        (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hlo
      have hidx : (ℓ + j₁.1) + 1 = ℓ + j₂.1 := by omega
      rw [hidx] at hle
      exact hhi.not_ge hle
  · rintro ⟨s, hs_mono, hs_prime, hs_gap, hs_P⟩
    cases k with
    | zero => exact ⟨0, IsConsecutivePrimeBlock.zero 0 P⟩
    | succ m =>
      set ℓ := Nat.count Nat.Prime (s 0)
      have hs_eq : ∀ j : ℕ, ∀ hj : j < m + 1, s ⟨j, hj⟩ = Nat.nth Nat.Prime (ℓ + j) := by
        intro j
        induction j with
        | zero =>
          intro hj
          simpa [ℓ] using (Nat.nth_count (hs_prime 0)).symm
        | succ j ih =>
          intro hj1
          let j₀ : Fin (m + 1) := ⟨j, by omega⟩
          let j₁ : Fin (m + 1) := ⟨j + 1, hj1⟩
          have hj0_eq : s j₀ = Nat.nth Nat.Prime (ℓ + j) := ih (by omega)
          have hlt01 : s j₀ < s j₁ := hs_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
          rw [hj0_eq] at hlt01
          have hle_nth : Nat.nth Nat.Prime (ℓ + (j + 1)) ≤ s j₁ := by
            rw [show ℓ + (j + 1) = (ℓ + j) + 1 by omega]
            exact (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime (hs_prime j₁)).mpr hlt01
          have hle_s : s j₁ ≤ Nat.nth Nat.Prime (ℓ + (j + 1)) := by
            by_contra hlt_nth
            push Not at hlt_nth
            have hq_prime : (Nat.nth Nat.Prime (ℓ + (j + 1))).Prime :=
              Nat.prime_nth_prime (ℓ + (j + 1))
            have hlo : s j₀ < Nat.nth Nat.Prime (ℓ + (j + 1)) := by
              rw [hj0_eq]
              exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
            exact hs_gap j₀ j₁ rfl _ hlo hlt_nth hq_prime
          exact le_antisymm hle_s hle_nth
      refine ⟨ℓ, fun j hj ↦ ?_⟩
      rw [← hs_eq j hj]
      exact hs_P ⟨j, hj⟩

end ConsecutivePrimeBlock

/-! ### 2. Congruent Prime Strings -/

section CongruentPrimeString

/-- A block of `k` consecutive primes `p_ℓ, ..., p_{ℓ+k-1}` is a *congruent prime string*
modulo `q : ℕ` with residue `a : ℤ` if `(p_{ℓ+j} : ℤ) ≡ a [ZMOD (q : ℤ)]` for every `j < k`. -/
@[expose] def IsCongruentPrimeString (q : ℕ) (a : ℤ) (ℓ k : ℕ) : Prop :=
  IsConsecutivePrimeBlock ℓ k fun p ↦ (p : ℤ) ≡ a [ZMOD (q : ℤ)]

/-- Definitional equality for `PaperLib.Nat.IsCongruentPrimeString`. -/
lemma isCongruentPrimeString_def (q : ℕ) (a : ℤ) (ℓ k : ℕ) :
    IsCongruentPrimeString q a ℓ k =
      IsConsecutivePrimeBlock ℓ k fun p ↦ (p : ℤ) ≡ a [ZMOD (q : ℤ)] :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsCongruentPrimeString`. -/
@[grind =]
theorem isCongruentPrimeString_iff {q : ℕ} {a : ℤ} {ℓ k : ℕ} :
    IsCongruentPrimeString q a ℓ k ↔
      ∀ j : ℕ, j < k → (Nat.nth Nat.Prime (ℓ + j) : ℤ) ≡ a [ZMOD (q : ℤ)] :=
  Iff.rfl

/-- Changing the target residue `a` along a congruence `a ≡ b [ZMOD (q : ℤ)]` preserves
`PaperLib.Nat.IsCongruentPrimeString`. -/
theorem IsCongruentPrimeString.congr {q : ℕ} {a b : ℤ} {ℓ k : ℕ}
    (h : IsCongruentPrimeString q a ℓ k) (hab : a ≡ b [ZMOD (q : ℤ)]) :
    IsCongruentPrimeString q b ℓ k :=
  h.mono fun _ hp ↦ hp.trans hab

/-- Every consecutive prime block is a congruent prime string modulo `1`. -/
theorem IsCongruentPrimeString.mod_one (a : ℤ) (ℓ k : ℕ) :
    IsCongruentPrimeString 1 a ℓ k :=
  fun _ _ ↦ Int.modEq_one

/-- Extracting the congruence `(Nat.nth Nat.Prime (ℓ + j) : ℤ) ≡ a [ZMOD (q : ℤ)]` at index
`j < k`. -/
theorem IsCongruentPrimeString.eq_mod {q : ℕ} {a : ℤ} {ℓ k : ℕ}
    (h : IsCongruentPrimeString q a ℓ k) {j : ℕ} (hj : j < k) :
    (Nat.nth Nat.Prime (ℓ + j) : ℤ) ≡ a [ZMOD (q : ℤ)] :=
  h j hj

/-- An empty congruent prime string (`k = 0`) holds at every starting index `ℓ`. -/
theorem IsCongruentPrimeString.zero (q : ℕ) (a : ℤ) (ℓ : ℕ) :
    IsCongruentPrimeString q a ℓ 0 :=
  IsConsecutivePrimeBlock.zero ℓ _

/-- Extending a congruent prime string of length `k` by one prime at index `ℓ + k`. -/
theorem IsCongruentPrimeString.succ {q : ℕ} {a : ℤ} {ℓ k : ℕ}
    (h : IsCongruentPrimeString q a ℓ k) (hk : (Nat.nth Nat.Prime (ℓ + k) : ℤ) ≡ a [ZMOD (q : ℤ)]) :
    IsCongruentPrimeString q a ℓ (k + 1) :=
  IsConsecutivePrimeBlock.succ h hk

/-- Prefix restriction of a congruent prime string to any shorter length `k₁ ≤ k₂`. -/
theorem IsCongruentPrimeString.of_le {q : ℕ} {a : ℤ} {ℓ k₁ k₂ : ℕ}
    (h : IsCongruentPrimeString q a ℓ k₂) (hk : k₁ ≤ k₂) :
    IsCongruentPrimeString q a ℓ k₁ :=
  IsConsecutivePrimeBlock.of_le h hk

/-- Decreasing the modulus of a congruent prime string along `d ∣ q`. -/
theorem IsCongruentPrimeString.of_dvd {q d : ℕ} {a : ℤ} {ℓ k : ℕ}
    (h : IsCongruentPrimeString q a ℓ k) (hd : d ∣ q) :
    IsCongruentPrimeString d a ℓ k :=
  h.mono fun _ hp ↦ hp.of_dvd (Int.natCast_dvd_natCast.mpr hd)

end CongruentPrimeString

/-! ### 3. Concrete Witnesses -/

section ConcreteWitnesses

/-- Concrete positive witness: the three consecutive primes `3, 5, 7` (indices `1, 2, 3`) form a
congruent prime string modulo `2` with residue `1`. -/
theorem isCongruentPrimeString_two_one_one_three : IsCongruentPrimeString 2 1 1 3 := by
  rw [isCongruentPrimeString_iff]
  intro j hj
  interval_cases j
  · simp [Int.ModEq]
  · simp [Int.ModEq]
  · simp [Int.ModEq]

/-- Concrete negative witness: starting at `p₀ = 2` (`ℓ = 0`), the pair `2, 3` fails to be a
congruent prime string modulo `2` with residue `1`. -/
theorem not_isCongruentPrimeString_two_one_zero_two :
    ¬ IsCongruentPrimeString 2 1 0 2 := by
  intro h
  have h0 : (Nat.nth Nat.Prime (0 + 0) : ℤ) ≡ 1 [ZMOD (2 : ℕ)] :=
    h.eq_mod (by decide : 0 < 2)
  simp [Int.ModEq] at h0

/-- Concrete nonexistence witness: no two consecutive primes are both congruent to `2` modulo
`6`. -/
theorem not_exists_isCongruentPrimeString_six_two :
    ¬ ∃ ℓ : ℕ, IsCongruentPrimeString 6 2 ℓ 2 := by
  rintro ⟨ℓ, hℓ⟩
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · have h1 : (Nat.nth Nat.Prime (0 + 1) : ℤ) ≡ 2 [ZMOD (6 : ℕ)] :=
      hℓ.eq_mod (by decide : 1 < 2)
    simp [Int.ModEq] at h1
  · have h0 : (Nat.nth Nat.Prime (ℓ + 0) : ℤ) ≡ 2 [ZMOD (6 : ℕ)] :=
      hℓ.eq_mod (by decide : 0 < 2)
    rw [Nat.add_zero] at h0
    have hp : (Nat.nth Nat.Prime ℓ).Prime := Nat.prime_nth_prime ℓ
    have hgt : 2 < Nat.nth Nat.Prime ℓ := by
      rw [← Nat.nth_prime_zero_eq_two]
      exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hℓ_pos
    have hmod2 : ((Nat.nth Nat.Prime ℓ : ℕ) : ℤ) ≡ 2 [ZMOD (2 : ℤ)] :=
      h0.of_dvd (by decide : (2 : ℤ) ∣ 6)
    have hdvd2 : (2 : ℤ) ∣ (Nat.nth Nat.Prime ℓ : ℤ) := by
      rw [← Int.modEq_zero_iff_dvd]
      exact hmod2.trans (by decide : (2 : ℤ) ≡ 0 [ZMOD 2])
    have hdvd : 2 ∣ Nat.nth Nat.Prime ℓ := Int.natCast_dvd.mp hdvd2
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h21 | h2p
    · omega
    · omega

end ConcreteWitnesses

/-! ### 4. Unconditional Base Cases and Sharpness Counterexamples (standard Lean axioms) -/

section BaseCasesAndSharpness

/-- Unconditional base case at modulus `q = 1` (under standard Lean axioms): for every residue
`a : ℤ`, length `k : ℕ`, and index threshold `N : ℕ`, there exists `ℓ ≥ N` forming a congruent
prime string modulo `1`. -/
theorem shiu_congruent_primes_of_eq_one (a : ℤ) (k N : ℕ) :
    ∃ ℓ : ℕ, N ≤ ℓ ∧ IsCongruentPrimeString 1 a ℓ k :=
  ⟨N, le_rfl, IsCongruentPrimeString.mod_one a N k⟩

/-- Unconditional base case at modulus `q = 2` (under standard Lean axioms): for every `a : ℤ`
coprime to `2`, length `k : ℕ`, and index threshold `N : ℕ`, there exists `ℓ ≥ N` forming a
congruent prime string modulo `2` (every block past `p₀ = 2` consists of odd primes). -/
theorem shiu_congruent_primes_of_eq_two {a : ℤ} (hcop : IsCoprime a (2 : ℤ)) (k N : ℕ) :
    ∃ ℓ : ℕ, N ≤ ℓ ∧ IsCongruentPrimeString 2 a ℓ k := by
  refine ⟨max N 1, le_max_left N 1, ?_⟩
  have ha_odd : Odd a := Int.isCoprime_two_right.mp hcop
  have ha_mod : (1 : ℤ) ≡ a [ZMOD (2 : ℤ)] := by
    rw [Int.ModEq]
    have ha_emod : a % 2 = 1 := Int.odd_iff.mp ha_odd
    omega
  rw [isCongruentPrimeString_iff]
  intro j _
  have hidx : 0 < max N 1 + j := by omega
  have hp : (Nat.nth Nat.Prime (max N 1 + j)).Prime := Nat.prime_nth_prime (max N 1 + j)
  have hgt : 2 < Nat.nth Nat.Prime (max N 1 + j) := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hidx
  have hp_odd : Odd (Nat.nth Nat.Prime (max N 1 + j)) := hp.odd_of_ne_two hgt.ne'
  have hp_mod : (Nat.nth Nat.Prime (max N 1 + j) : ℤ) ≡ 1 [ZMOD (2 : ℤ)] := by
    rw [Int.ModEq]
    have hp_emod : Nat.nth Nat.Prime (max N 1 + j) % 2 = 1 := Nat.odd_iff.mp hp_odd
    omega
  exact hp_mod.trans ha_mod

/-- Unconditional base case at length `k = 1` (under standard Lean axioms), proved via Dirichlet's
theorem on primes in arithmetic progressions (`Nat.forall_exists_prime_gt_and_zmodEq`): for every
`q > 0` and `a` coprime to `q`, there exists `B : ℕ` (namely `B = 0`) such that arbitrarily far
along the primes there is a congruent prime string of length `1` with span at most `B`. -/
theorem maynard_bounded_gap_congruent_primes_one {q : ℕ} (hq : 0 < q)
    {a : ℤ} (hcop : IsCoprime a (q : ℤ)) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ ℓ : ℕ, N ≤ ℓ ∧
      Nat.nth Nat.Prime (ℓ + 0) - Nat.nth Nat.Prime ℓ ≤ B ∧
      IsCongruentPrimeString q a ℓ 1 := by
  refine ⟨0, fun N ↦ ?_⟩
  obtain ⟨p, hgt, hp_prime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (Nat.nth Nat.Prime N) hq.ne' hcop
  let ℓ := Nat.count Nat.Prime p
  have hp_eq : Nat.nth Nat.Prime ℓ = p := Nat.nth_count hp_prime
  have hN_lt : N < ℓ := by
    rw [← Nat.nth_lt_nth Nat.infinite_setOfPred_prime, hp_eq]
    exact hgt
  refine ⟨ℓ, hN_lt.le, by simp, ?_⟩
  rw [isCongruentPrimeString_iff]
  intro j hj
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj
  subst hj0
  simpa [hp_eq] using hmod

/-- Hypothesis-sharpness counterexample (under standard Lean axioms): Shiu's theorem fails if the
coprimality hypothesis `IsCoprime a (q : ℤ)` is omitted, witnessed by `q = 6`, `a = 2`, `k = 2`. -/
theorem not_shiu_without_coprime :
    ¬ ∀ (q : ℕ), 0 < q → ∀ (a : ℤ) (k N : ℕ),
      ∃ ℓ : ℕ, N ≤ ℓ ∧ IsCongruentPrimeString q a ℓ k := by
  intro h
  obtain ⟨ℓ, -, hℓ⟩ := h 6 (by decide) 2 2 0
  exact not_exists_isCongruentPrimeString_six_two ⟨ℓ, hℓ⟩

/-- Hypothesis-sharpness counterexample (under standard Lean axioms): Shiu's theorem fails if the
positivity hypothesis `0 < q` is omitted (`q = 0`), witnessed by `a = 1`, `k = 2`. -/
theorem not_shiu_at_zero_modulus :
    ¬ ∀ (a : ℤ), IsCoprime a (0 : ℤ) → ∀ (k N : ℕ),
      ∃ ℓ : ℕ, N ≤ ℓ ∧ IsCongruentPrimeString 0 a ℓ k := by
  intro h
  obtain ⟨ℓ, -, hℓ⟩ := h 1 isCoprime_one_left 2 0
  have h0 : (Nat.nth Nat.Prime (ℓ + 0) : ℤ) ≡ 1 [ZMOD ((0 : ℕ) : ℤ)] :=
    hℓ.eq_mod (by decide : 0 < 2)
  rw [Nat.add_zero, Nat.cast_zero, Int.modEq_zero_iff] at h0
  have hp_eq : Nat.nth Nat.Prime ℓ = 1 := Int.ofNat.inj h0
  exact (Nat.prime_nth_prime ℓ).ne_one hp_eq

end BaseCasesAndSharpness

end PaperLib.Nat
