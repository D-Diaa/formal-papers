module

public import Mathlib.Topology.MetricSpace.Basic
public import PaperLib.Combinatorics.Additive.MeshulamCapSet.BehrendCyclicShell
public import PaperLib.Combinatorics.Additive.MeshulamCapSet.LargeFourierCoset
public import PaperLib.Combinatorics.Additive.MeshulamCapSet.OddModulusCap
public import PaperLib.Combinatorics.Additive.MeshulamCapSet.ThreeProgDensity
public import PaperLib.Combinatorics.Additive.RegularBohrSet.BohrFourierShift

/-!
# Meshulam's Cap-Set Theorem for Odd Moduli and Cyclic Convex-Shell Comparison

This module synthesizes progression Fourier extraction (`ThreeProgDensity`), odd-modulus hyperplane
coset pullbacks (`LargeFourierCoset`), quadratic recurrence bounds (`OddModulusCap`), discrete
Euclidean sphere encodings (`BehrendCyclicShell`), and Bourgain regular Bohr sets (`RegularBohrSet`)
into the unified cap-set bound on `(Fin n → ZMod m)` for all odd moduli `m ≥ 3` (prime or
composite), matched-order comparison with `ZMod (m ^ n)`, and general odd-order Bohr increments.

## Mathematical overview

1. **Unified odd-modulus one-step density increment**: Combining odd-order character doubling with
   Bézout / CRT hyperplane kernel embeddings gives a one-step coset increment from
   `(Fin (n + 1) → ZMod m)` to `(Fin n → ZMod m)` for every odd `m ≥ 3`.
2. **Meshulam's cap-set bound (`m ≥ 3` odd)**: Every `ThreeAPFree` subset `A ⊆ Fin n → ZMod m`
   satisfies `setDensity A ≤ 8 / (n + 8)` and `(A.card : ℝ) ≤ 8 * m ^ n / (n + 8)`, yielding
   `capDensity m n ≤ 8 / (n + 8)`, `ε`-thresholds `⌈8 / ε⌉`, and vanishing as `n → ∞`.
3. **Matched-order comparison (`(ZMod m) ^ n` vs `ZMod (m ^ n)`)**: Both groups have cardinality
   `m ^ n`, yet `(Fin n → ZMod m)` satisfies `capDensity m n ≤ 8 / (n + 8)` while `ZMod (m ^ n)`
   admits Behrend shells of density `≥ (1 / 2) * exp (-4 * √(n * log m))`.
4. **Concrete witnesses, `m = 6` sharpness, and `RegularBohrSet` bridge**: Explicit cap bounds and
   the `ZMod 6` `2`-torsion counterexample `{0, 3}` are paired with Bourgain's regular Bohr-set
   density increment for `ThreeAPFree` subsets of general odd-order finite abelian groups.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

* `fourierInd_eq_progFourierCoeff`, `setDensity_eq_threeProgDensity`: Fourier/density dictionary.
* `odd_modulus_one_step_density_increment`, `odd_modulus_one_step_density_increment_refined`:
  one-step hyperplane coset density increment on `(Fin (n + 1) → ZMod m)` for all odd `m ≥ 3`.
* `meshulamUpperBound`, `meshulam_odd_modulus_density_bound`, `meshulam_odd_modulus_card_bound`,
  `meshulam_capDensity_bound`, `meshulam_capNumber_bound`: Meshulam's bound for all odd `m ≥ 3`.
* `meshulam_capDensity_lt_of_ceil_le`, `tendsto_capDensity_atTop_zero`: quantitative threshold and
  asymptotic vanishing of `capDensity m n`.
* `cyclicShellDensity`, `matched_order_product_vs_cyclic_contrast`: matched-order group contrast.
* `evenModSixPair`, `orderTwoCharMod6`, `composite_even_mod6_sharpness_summary`: `ZMod 6` sharpness.
* `fourierInd_eq_bohr_fourierCoeff`, `exists_regularBohrSet_increment_of_threeAPFree`,
  `capFourZMod3_regularBohrSet_increment`: unification with `RegularBohrSet`.

## References

* F. A. Behrend, Proc. Natl. Acad. Sci. USA **32** (1946), 331–332.
* K. F. Roth, J. London Math. Soc. **28** (1953), 104–109.
* R. Meshulam, J. Combin. Theory Ser. A **71** (1995), 168–170.
* J. Bourgain, Geom. Funct. Anal. **9** (1999), 968–984.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006, Ch. 4 and Ch. 10.
-/

@[expose] public section

namespace MeshulamCapSet

open scoped BigOperators

/-! ### Section 1. Unified Odd-Modulus Fourier-to-Hyperplane Density-Increment Step -/

section UnifiedOddModulusStep

/-- Exact agreement between `LargeFourierCoset.setDensity` and `ThreeProgDensity.setDensity` on any
finite ambient type `G`. -/
theorem setDensity_eq_threeProgDensity {G : Type*} [Fintype G] (A : Finset G) :
    LargeFourierCoset.setDensity A = ThreeProgDensity.setDensity A :=
  rfl

/-- Exact agreement between the indicator Fourier transform `LargeFourierCoset.fourierInd A ψ` and
`ThreeProgDensity.progFourierCoeff (ThreeProgDensity.setInd A) ψ` on any finite abelian group. -/
theorem fourierInd_eq_progFourierCoeff {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (ψ : AddChar G ℂ) :
    LargeFourierCoset.fourierInd A ψ =
      ThreeProgDensity.progFourierCoeff (ThreeProgDensity.setInd A) ψ := by
  classical
  rw [LargeFourierCoset.fourierInd_eq_sum_ite]
  change (Fintype.card G : ℂ)⁻¹ *
      ∑ z : G, (if z ∈ A then (1 : ℂ) else 0) * starRingEnd ℂ (ψ z) =
    (Fintype.card G : ℂ)⁻¹ *
      ∑ z : G, ThreeProgDensity.setInd A z * starRingEnd ℂ (ψ z)
  congr 1
  refine Finset.sum_congr rfl ?_
  intro z _
  split_ifs with hmem
  · rw [ThreeProgDensity.setInd_of_mem hmem]
  · rw [ThreeProgDensity.setInd_of_notMem hmem]

/-- Equality of complex norms between `LargeFourierCoset.fourierInd A ψ` and
`ThreeProgDensity.progFourierCoeff (ThreeProgDensity.setInd A) ψ`. -/
theorem norm_fourierInd_eq_norm_progFourierCoeff {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (ψ : AddChar G ℂ) :
    ‖LargeFourierCoset.fourierInd A ψ‖ =
      ‖ThreeProgDensity.progFourierCoeff (ThreeProgDensity.setInd A) ψ‖ := by
  rw [fourierInd_eq_progFourierCoeff]

/-- Exact ambient cardinality `Fintype.card (Fin n → ZMod m) = m ^ n` for every nonzero modulus
`m`. -/
private theorem card_fin_pi_zmod (m n : ℕ) [NeZero m] :
    Fintype.card (Fin n → ZMod m) = m ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Real-cast ambient cardinality `(Fintype.card (Fin n → ZMod m) : ℝ) = (m : ℝ) ^ n`. -/
private theorem cast_card_fin_pi_zmod (m n : ℕ) [NeZero m] :
    (Fintype.card (Fin n → ZMod m) : ℝ) = (m : ℝ) ^ n := by
  rw [card_fin_pi_zmod, Nat.cast_pow]

/-- When `m` is odd, the cyclic ring `ZMod m` has odd cardinality. -/
theorem odd_card_zmod {m : ℕ} [NeZero m] (hOdd : Odd m) :
    Odd (Fintype.card (ZMod m)) := by
  rw [ZMod.card]
  exact hOdd

/-- For every odd modulus `m` and dimension `n`, the finite affine module `Fin n → ZMod m` has odd
cardinality `m ^ n`. -/
theorem odd_card_fin_pi_zmod {m : ℕ} [NeZero m] (hOdd : Odd m) (n : ℕ) :
    Odd (Fintype.card (Fin n → ZMod m)) := by
  rw [card_fin_pi_zmod]
  exact Odd.pow hOdd

/-- Whenever `2 ≤ m`, the ambient module `Fin (n + 1) → ZMod m` in positive dimension `n + 1` is
strictly nontrivial (`1 < Fintype.card (Fin (n + 1) → ZMod m)`). -/
theorem one_lt_card_fin_succ_zmod {m : ℕ} [NeZero m] (hm : 2 ≤ m) (n : ℕ) :
    1 < Fintype.card (Fin (n + 1) → ZMod m) := by
  rw [card_fin_pi_zmod]
  have hm1 : 1 < m := by omega
  calc
    1 < m ^ 1 := by simpa only [pow_one] using hm1
    _ ≤ m ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos n)

/-- Every odd integer `m ≥ 2` satisfies `3 ≤ m`. -/
theorem three_le_of_odd_of_two_le {m : ℕ} (hOdd : Odd m) (hm : 2 ≤ m) :
    3 ≤ m := by
  obtain ⟨k, rfl⟩ := hOdd
  omega

/-- Every `ThreeAPFree` subset `A` of `Fin (n + 1) → ZMod m` (`2 ≤ m`) has density strictly below
`1`, so `0 < 1 - LargeFourierCoset.setDensity A`. -/
theorem setDensity_lt_one_of_threeAPFree_fin_succ {m n : ℕ} [NeZero m] (hm : 2 ≤ m)
    {A : Finset (Fin (n + 1) → ZMod m)}
    (hFree : ThreeAPFree (A : Set (Fin (n + 1) → ZMod m))) :
    LargeFourierCoset.setDensity A < 1 ∧ 0 < 1 - LargeFourierCoset.setDensity A := by
  have hlt : LargeFourierCoset.setDensity A < 1 := by
    rw [setDensity_eq_threeProgDensity]
    exact ThreeProgDensity.setDensity_lt_one_of_threeAPFree
      (one_lt_card_fin_succ_zmod hm n) hFree
  exact ⟨hlt, sub_pos.mpr hlt⟩

/-- Unified odd-modulus nonzero Fourier extraction on `Fin (n + 1) → ZMod m`: for any odd `m ≥ 3`
(prime or composite) and any nonempty `ThreeAPFree` subset `A`, there exists a nonzero character
`ψ ≠ 0` with `setDensity A ^ 2 - ((m : ℝ) ^ (n + 1))⁻¹ ≤ ‖fourierInd A ψ‖`. -/
theorem exists_nonzero_char_large_fourier_odd_modulus {m n : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m)
    {A : Finset (Fin (n + 1) → ZMod m)}
    (hA : A.Nonempty) (hFree : ThreeAPFree (A : Set (Fin (n + 1) → ZMod m))) :
    ∃ ψ : AddChar (Fin (n + 1) → ZMod m) ℂ,
      ψ ≠ 0 ∧
        LargeFourierCoset.setDensity A ^ 2 - ((m : ℝ) ^ (n + 1))⁻¹ ≤
          ‖LargeFourierCoset.fourierInd A ψ‖ := by
  have hOddG : Odd (Fintype.card (Fin (n + 1) → ZMod m)) :=
    odd_card_fin_pi_zmod hOdd (n + 1)
  have hCardG : 1 < Fintype.card (Fin (n + 1) → ZMod m) :=
    one_lt_card_fin_succ_zmod (by omega) n
  obtain ⟨ψ, hψ_ne, hψ_bound⟩ :=
    ThreeProgDensity.exists_nonzero_addChar_large_fourier hOddG hCardG hA hFree
  refine ⟨ψ, hψ_ne, ?_⟩
  rw [setDensity_eq_threeProgDensity, norm_fourierInd_eq_norm_progFourierCoeff]
  rwa [cast_card_fin_pi_zmod] at hψ_bound

/-- Parseval-refined odd-modulus Fourier extraction on `Fin (n + 1) → ZMod m`, preserving the
`(1 - setDensity A)` variance factor in the denominator. -/
theorem exists_nonzero_char_large_fourier_odd_modulus_refined {m n : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m)
    {A : Finset (Fin (n + 1) → ZMod m)}
    (hA : A.Nonempty) (hFree : ThreeAPFree (A : Set (Fin (n + 1) → ZMod m))) :
    ∃ ψ : AddChar (Fin (n + 1) → ZMod m) ℂ,
      ψ ≠ 0 ∧
        (LargeFourierCoset.setDensity A ^ 2 - ((m : ℝ) ^ (n + 1))⁻¹) /
            (1 - LargeFourierCoset.setDensity A) ≤
          ‖LargeFourierCoset.fourierInd A ψ‖ := by
  have hOddG : Odd (Fintype.card (Fin (n + 1) → ZMod m)) :=
    odd_card_fin_pi_zmod hOdd (n + 1)
  have hCardG : 1 < Fintype.card (Fin (n + 1) → ZMod m) :=
    one_lt_card_fin_succ_zmod (by omega) n
  have hOneSub : 0 < 1 - LargeFourierCoset.setDensity A :=
    (setDensity_lt_one_of_threeAPFree_fin_succ (by omega) hFree).2
  obtain ⟨ψ, hψ_ne, hψ_ref⟩ :=
    ThreeProgDensity.exists_nonzero_addChar_large_fourier_refined hOddG hCardG hA hFree
  refine ⟨ψ, hψ_ne, ?_⟩
  rw [div_le_iff₀ hOneSub, mul_comm]
  rw [setDensity_eq_threeProgDensity, norm_fourierInd_eq_norm_progFourierCoeff]
  rwa [cast_card_fin_pi_zmod] at hψ_ref

/-- **Unified Odd-Modulus One-Step Density Increment**: For EVERY odd modulus `m ≥ 3` (prime OR
composite), every `n : ℕ`, and every nonempty `ThreeAPFree` subset
`A : Finset (Fin (n + 1) → ZMod m)` of density `α = LargeFourierCoset.setDensity A`, there exists a
nonzero character `ψ ≠ 0` with `α ^ 2 - ((m : ℝ) ^ (n + 1))⁻¹ ≤ ‖fourierInd A ψ‖` and a
`ThreeAPFree` hyperplane coset slice `A' : Finset (Fin n → ZMod m)` satisfying
`α + (α ^ 2 - ((m : ℝ) ^ (n + 1))⁻¹) / 2 ≤ LargeFourierCoset.setDensity A'`. -/
theorem odd_modulus_one_step_density_increment {m n : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m)
    {A : Finset (Fin (n + 1) → ZMod m)}
    (hA : A.Nonempty) (hFree : ThreeAPFree (A : Set (Fin (n + 1) → ZMod m))) :
    (∃ ψ : AddChar (Fin (n + 1) → ZMod m) ℂ,
      ψ ≠ 0 ∧
        LargeFourierCoset.setDensity A ^ 2 - ((m : ℝ) ^ (n + 1))⁻¹ ≤
          ‖LargeFourierCoset.fourierInd A ψ‖) ∧
      ∃ A' : Finset (Fin n → ZMod m),
        ThreeAPFree (A' : Set (Fin n → ZMod m)) ∧
          LargeFourierCoset.setDensity A +
              (LargeFourierCoset.setDensity A ^ 2 - ((m : ℝ) ^ (n + 1))⁻¹) / 2 ≤
            LargeFourierCoset.setDensity A' := by
  obtain ⟨ψ, hψ_ne, hψ_norm⟩ :=
    exists_nonzero_char_large_fourier_odd_modulus hOdd hm hA hFree
  obtain ⟨A', hA'_free, hinc⟩ :=
    LargeFourierCoset.exists_hyperplane_coset_density_increment_of_norm_ge
      (by omega : 2 ≤ m) A hFree hψ_ne hψ_norm
  refine ⟨⟨ψ, hψ_ne, hψ_norm⟩, A', hA'_free, ?_⟩
  rwa [← LargeFourierCoset.setDensity_fin_zmod A,
    ← LargeFourierCoset.setDensity_fin_zmod A'] at hinc

/-- **Refined `(1 - α)` Odd-Modulus One-Step Density Increment**: For every odd modulus `m ≥ 3`
(prime or composite), dimension `n : ℕ`, and nonempty `ThreeAPFree` subset
`A : Finset (Fin (n + 1) → ZMod m)`, we have `setDensity A < 1` and there exists a `ThreeAPFree`
slice `A' : Finset (Fin n → ZMod m)` satisfying
`α + (α ^ 2 - ((m : ℝ) ^ (n + 1))⁻¹) / (2 * (1 - α)) ≤ setDensity A'`. -/
theorem odd_modulus_one_step_density_increment_refined {m n : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m)
    {A : Finset (Fin (n + 1) → ZMod m)}
    (hA : A.Nonempty) (hFree : ThreeAPFree (A : Set (Fin (n + 1) → ZMod m))) :
    LargeFourierCoset.setDensity A < 1 ∧
      ∃ A' : Finset (Fin n → ZMod m),
        ThreeAPFree (A' : Set (Fin n → ZMod m)) ∧
          LargeFourierCoset.setDensity A +
              (LargeFourierCoset.setDensity A ^ 2 - ((m : ℝ) ^ (n + 1))⁻¹) /
                (2 * (1 - LargeFourierCoset.setDensity A)) ≤
            LargeFourierCoset.setDensity A' := by
  have hlt1 : LargeFourierCoset.setDensity A < 1 :=
    (setDensity_lt_one_of_threeAPFree_fin_succ (by omega) hFree).1
  obtain ⟨ψ, hψ_ne, hψ_ref⟩ :=
    exists_nonzero_char_large_fourier_odd_modulus_refined hOdd hm hA hFree
  obtain ⟨A', hA'_free, hinc⟩ :=
    LargeFourierCoset.exists_hyperplane_coset_density_increment_of_norm_ge
      (by omega : 2 ≤ m) A hFree hψ_ne hψ_ref
  refine ⟨hlt1, A', hA'_free, ?_⟩
  rw [← LargeFourierCoset.setDensity_fin_zmod A,
    ← LargeFourierCoset.setDensity_fin_zmod A'] at hinc
  have hdiv :
      (LargeFourierCoset.setDensity A ^ 2 - ((m : ℝ) ^ (n + 1))⁻¹) /
          (1 - LargeFourierCoset.setDensity A) / 2 =
        (LargeFourierCoset.setDensity A ^ 2 - ((m : ℝ) ^ (n + 1))⁻¹) /
          (2 * (1 - LargeFourierCoset.setDensity A)) := by
    rw [div_div, mul_comm]
  rwa [hdiv] at hinc

/-- Extremal recurrence inequalities for `OddModulusCap.capDensity` across adjacent dimensions for
every odd modulus `m ≥ 3`: writing `δ₁ = capDensity m (n + 1)` and `δ₀ = capDensity m n`, both the
standard quadratic increment and the `(1 - δ₁)`-refined increment bound `δ₀` from below. -/
theorem capDensity_odd_modulus_step_and_refined {m n : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m) :
    let δ₁ := OddModulusCap.capDensity m (n + 1)
    let δ₀ := OddModulusCap.capDensity m n
    δ₁ < 1 ∧
      δ₁ + (δ₁ ^ 2 - ((m : ℝ) ^ (n + 1))⁻¹) / 2 ≤ δ₀ ∧
      δ₁ + (δ₁ ^ 2 - ((m : ℝ) ^ (n + 1))⁻¹) / (2 * (1 - δ₁)) ≤ δ₀ := by
  dsimp only
  obtain ⟨A, hFree, hcard⟩ := OddModulusCap.exists_threeAPFree_card_eq_capNumber m (n + 1)
  have hA_ne : A.Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact OddModulusCap.capNumber_pos m (n + 1)
  have hAdens : LargeFourierCoset.setDensity A = OddModulusCap.capDensity m (n + 1) := by
    rw [LargeFourierCoset.setDensity_fin_zmod, OddModulusCap.capDensity_def, hcard]
  obtain ⟨_, A₁, hA₁_free, hinc₁⟩ :=
    odd_modulus_one_step_density_increment hOdd hm hA_ne hFree
  obtain ⟨hlt1, A₂, hA₂_free, hinc₂⟩ :=
    odd_modulus_one_step_density_increment_refined hOdd hm hA_ne hFree
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ n := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact pow_pos hm0 n
  have hle₁ : LargeFourierCoset.setDensity A₁ ≤ OddModulusCap.capDensity m n := by
    rw [LargeFourierCoset.setDensity_fin_zmod, OddModulusCap.capDensity_def]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    exact_mod_cast OddModulusCap.card_le_capNumber hA₁_free
  have hle₂ : LargeFourierCoset.setDensity A₂ ≤ OddModulusCap.capDensity m n := by
    rw [LargeFourierCoset.setDensity_fin_zmod, OddModulusCap.capDensity_def]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    exact_mod_cast OddModulusCap.card_le_capNumber hA₂_free
  rw [hAdens] at hlt1 hinc₁ hinc₂
  exact ⟨hlt1, le_trans hinc₁ hle₁, le_trans hinc₂ hle₂⟩

end UnifiedOddModulusStep

/-! ### Section 2. Meshulam's Theorem for All Odd Moduli `m ≥ 3` (Prime and Composite) -/

section MeshulamOddModulusBound

/-- Meshulam's quantitative cardinality upper bound `8 * m ^ n / (n + 8)` for `ThreeAPFree` subsets
of `Fin n → ZMod m`. -/
noncomputable def meshulamUpperBound (m n : ℕ) : ℝ :=
  8 * ((m : ℝ) ^ n) / ((n : ℝ) + 8)

/-- Unfolding formula for `meshulamUpperBound m n`. -/
theorem meshulamUpperBound_def (m n : ℕ) :
    meshulamUpperBound m n = 8 * ((m : ℝ) ^ n) / ((n : ℝ) + 8) :=
  rfl

/-- Factorization of `meshulamUpperBound m n` into ambient volume `m ^ n` times
`OddModulusCap.meshulamDensityBound n`. -/
theorem meshulamUpperBound_eq_pow_mul_densityBound (m n : ℕ) :
    meshulamUpperBound m n = ((m : ℝ) ^ n) * OddModulusCap.meshulamDensityBound n := by
  rw [meshulamUpperBound_def, OddModulusCap.meshulamDensityBound_def]
  ring

/-- At dimension `0`, `meshulamUpperBound m 0 = 1` for every modulus `m`. -/
@[scoped simp]
theorem meshulamUpperBound_zero (m : ℕ) :
    meshulamUpperBound m 0 = 1 := by
  rw [meshulamUpperBound_eq_pow_mul_densityBound, pow_zero,
    OddModulusCap.meshulamDensityBound_zero, one_mul]

/-- `meshulamUpperBound m n` is nonnegative for all `m` and `n`. -/
theorem meshulamUpperBound_nonneg (m n : ℕ) :
    0 ≤ meshulamUpperBound m n := by
  rw [meshulamUpperBound_def]
  positivity

/-- Whenever `1 ≤ m`, `meshulamUpperBound m n` is strictly positive in every dimension `n`. -/
theorem meshulamUpperBound_pos {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    0 < meshulamUpperBound m n := by
  rw [meshulamUpperBound_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ n := pow_pos hm_pos n
  positivity

/-- `meshulamUpperBound m n` never exceeds the ambient volume `(m : ℝ) ^ n`. -/
theorem meshulamUpperBound_le_pow (m n : ℕ) :
    meshulamUpperBound m n ≤ (m : ℝ) ^ n := by
  rw [meshulamUpperBound_eq_pow_mul_densityBound]
  have hle : OddModulusCap.meshulamDensityBound n ≤ 1 :=
    OddModulusCap.meshulamDensityBound_le_one n
  have hpow : 0 ≤ (m : ℝ) ^ n := by positivity
  nlinarith

/-- For every positive dimension `1 ≤ n`, `meshulamUpperBound m n ≤ 8 * (m : ℝ) ^ n / (n : ℝ)`. -/
theorem meshulamUpperBound_le_eight_mul_pow_div (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    meshulamUpperBound m n ≤ 8 * ((m : ℝ) ^ n) / (n : ℝ) := by
  rw [meshulamUpperBound_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn8_pos : (0 : ℝ) < (n : ℝ) + 8 := by positivity
  have hnum_nn : 0 ≤ 8 * ((m : ℝ) ^ n) := by positivity
  rw [div_le_div_iff₀ hn8_pos hn_pos]
  nlinarith

/-- **Meshulam's Odd-Modulus Density Theorem**: For EVERY integer `m ≥ 3` with `Odd m` (both prime
and composite!), every dimension `n : ℕ`, and every `ThreeAPFree` subset
`A : Finset (Fin n → ZMod m)`, we have `LargeFourierCoset.setDensity A ≤ 8 / ((n : ℝ) + 8)`. -/
theorem meshulam_odd_modulus_density_bound {m : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m) (n : ℕ)
    (A : Finset (Fin n → ZMod m))
    (hFree : ThreeAPFree (A : Set (Fin n → ZMod m))) :
    LargeFourierCoset.setDensity A ≤ 8 / ((n : ℝ) + 8) := by
  let P : ℕ → ℝ → Prop := fun d α ↦
    ∃ B : Finset (Fin d → ZMod m),
      ThreeAPFree (B : Set (Fin d → ZMod m)) ∧ α = LargeFourierCoset.setDensity B
  have hbase : ∀ d α, P d α → α ≤ 1 := by
    rintro d _ ⟨B, _, rfl⟩
    exact (LargeFourierCoset.setDensity_mem_Icc B).2
  have hstep :
      ∀ k α, P (k + 1) α → 2 / ((m : ℝ) ^ (k + 1)) < α ^ 2 →
        ∃ α', P k α' ∧ α + (α ^ 2 - ((m : ℝ) ^ (k + 1))⁻¹) / 2 ≤ α' := by
    rintro k _ ⟨B, hB_free, rfl⟩ hthresh
    have hB_ne : B.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hd0 : LargeFourierCoset.setDensity B = 0 := by
        rw [hEmpty, setDensity_eq_threeProgDensity, ThreeProgDensity.setDensity_empty]
      rw [hd0] at hthresh
      have hpos : (0 : ℝ) < 2 / ((m : ℝ) ^ (k + 1)) := by
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        exact div_pos two_pos (pow_pos hm0 (k + 1))
      nlinarith
    obtain ⟨_, B', hB'_free, hinc⟩ :=
      odd_modulus_one_step_density_increment hOdd hm hB_ne hB_free
    exact ⟨LargeFourierCoset.setDensity B', ⟨B', hB'_free, rfl⟩, hinc⟩
  have hbound :=
    OddModulusCap.density_bound_of_quadratic_step hm hbase hstep
      n (LargeFourierCoset.setDensity A) ⟨A, hFree, rfl⟩
  rwa [OddModulusCap.meshulamDensityBound_def] at hbound

/-- Formulation of `meshulam_odd_modulus_density_bound` directly in terms of
`OddModulusCap.meshulamDensityBound n`. -/
theorem meshulam_odd_modulus_density_le_meshulamDensityBound {m : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m) (n : ℕ)
    (A : Finset (Fin n → ZMod m))
    (hFree : ThreeAPFree (A : Set (Fin n → ZMod m))) :
    LargeFourierCoset.setDensity A ≤ OddModulusCap.meshulamDensityBound n := by
  rw [OddModulusCap.meshulamDensityBound_def]
  exact meshulam_odd_modulus_density_bound hOdd hm n A hFree

/-- **Meshulam's Odd-Modulus Cardinality Theorem**: For EVERY odd integer `m ≥ 3` (prime or
composite), every `n : ℕ`, and every `ThreeAPFree` subset `A : Finset (Fin n → ZMod m)`,
`(A.card : ℝ) ≤ meshulamUpperBound m n` (`= 8 * (m : ℝ) ^ n / ((n : ℝ) + 8)`). -/
theorem meshulam_odd_modulus_card_bound {m : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m) (n : ℕ)
    (A : Finset (Fin n → ZMod m))
    (hFree : ThreeAPFree (A : Set (Fin n → ZMod m))) :
    (A.card : ℝ) ≤ meshulamUpperBound m n := by
  have hdens := meshulam_odd_modulus_density_le_meshulamDensityBound hOdd hm n A hFree
  rw [LargeFourierCoset.setDensity_fin_zmod] at hdens
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ n := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact pow_pos hm0 n
  have hmul := (div_le_iff₀ hm_pos).mp hdens
  rw [meshulamUpperBound_eq_pow_mul_densityBound]
  linarith

/-- Explicit `8 * m ^ n / n` corollary of Meshulam's odd-modulus cardinality theorem in positive
dimension `1 ≤ n`. -/
theorem meshulam_odd_modulus_card_bound_div_dim {m n : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m) (hn : 1 ≤ n)
    (A : Finset (Fin n → ZMod m))
    (hFree : ThreeAPFree (A : Set (Fin n → ZMod m))) :
    (A.card : ℝ) ≤ 8 * ((m : ℝ) ^ n) / (n : ℝ) :=
  le_trans (meshulam_odd_modulus_card_bound hOdd hm n A hFree)
    (meshulamUpperBound_le_eight_mul_pow_div m hn)

/-- **Meshulam's Extremal Cap-Density Bound**: For every odd modulus `m ≥ 3` and every `n : ℕ`,
`OddModulusCap.capDensity m n ≤ 8 / ((n : ℝ) + 8)`. -/
theorem meshulam_capDensity_bound {m : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m) (n : ℕ) :
    OddModulusCap.capDensity m n ≤ 8 / ((n : ℝ) + 8) := by
  obtain ⟨A, hFree, hcard⟩ := OddModulusCap.exists_threeAPFree_card_eq_capNumber m n
  have hAdens : OddModulusCap.capDensity m n = LargeFourierCoset.setDensity A := by
    rw [OddModulusCap.capDensity_def, LargeFourierCoset.setDensity_fin_zmod, hcard]
  rw [hAdens]
  exact meshulam_odd_modulus_density_bound hOdd hm n A hFree

/-- **Meshulam's Extremal Cap-Number Bound**: For every odd modulus `m ≥ 3` and every `n : ℕ`,
`(OddModulusCap.capNumber m n : ℝ) ≤ 8 * ((m : ℝ) ^ n) / ((n : ℝ) + 8)`. -/
theorem meshulam_capNumber_bound {m : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m) (n : ℕ) :
    (OddModulusCap.capNumber m n : ℝ) ≤ 8 * ((m : ℝ) ^ n) / ((n : ℝ) + 8) := by
  obtain ⟨A, hFree, hcard⟩ := OddModulusCap.exists_threeAPFree_card_eq_capNumber m n
  rw [← hcard, ← meshulamUpperBound_def]
  exact meshulam_odd_modulus_card_bound hOdd hm n A hFree

/-- Positive-dimension `8 * m ^ n / n` upper bound on `OddModulusCap.capNumber m n` for all odd
moduli `m ≥ 3` and `1 ≤ n`. -/
theorem meshulam_capNumber_bound_div_dim {m n : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (OddModulusCap.capNumber m n : ℝ) ≤ 8 * ((m : ℝ) ^ n) / (n : ℝ) := by
  have h1 := meshulam_capNumber_bound hOdd hm n
  rw [← meshulamUpperBound_def] at h1
  exact le_trans h1 (meshulamUpperBound_le_eight_mul_pow_div m hn)

/-- **Bilateral Cap-Number Sandwich**: For every odd modulus `m ≥ 3` and every dimension `n : ℕ`,
`2 ^ n ≤ capNumber m n` (binary hypercube lower bound) and
`(capNumber m n : ℝ) ≤ 8 * (m : ℝ) ^ n / (n + 8)` (Meshulam upper bound). -/
theorem meshulam_capNumber_bilateral_bounds {m : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m) (n : ℕ) :
    2 ^ n ≤ OddModulusCap.capNumber m n ∧
      (OddModulusCap.capNumber m n : ℝ) ≤ 8 * ((m : ℝ) ^ n) / ((n : ℝ) + 8) :=
  ⟨OddModulusCap.two_pow_le_capNumber n hm, meshulam_capNumber_bound hOdd hm n⟩

/-- **Bilateral Cap-Density Sandwich**: For every odd modulus `m ≥ 3` and dimension `n : ℕ`,
`(2 / (m : ℝ)) ^ n ≤ capDensity m n ≤ 8 / ((n : ℝ) + 8)`. -/
theorem meshulam_capDensity_bilateral_bounds {m : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m) (n : ℕ) :
    (2 / (m : ℝ)) ^ n ≤ OddModulusCap.capDensity m n ∧
      OddModulusCap.capDensity m n ≤ 8 / ((n : ℝ) + 8) := by
  refine ⟨?_, meshulam_capDensity_bound hOdd hm n⟩
  rw [div_pow, OddModulusCap.capDensity_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ n := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact pow_pos hm0 n
  refine div_le_div_of_nonneg_right ?_ hm_pos.le
  exact_mod_cast OddModulusCap.two_pow_le_capNumber n hm

/-- Explicit quantitative `ε`-threshold for `OddModulusCap.meshulamDensityBound`: whenever `0 < ε`
and `n ≥ Nat.ceil (8 / ε)`, we have `meshulamDensityBound n < ε`. -/
theorem meshulamDensityBound_lt_of_ceil_le {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : Nat.ceil (8 / ε) ≤ n) :
    OddModulusCap.meshulamDensityBound n < ε := by
  rw [OddModulusCap.meshulamDensityBound_def]
  have hceil : 8 / ε ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil (8 / ε)
  have hcast : (Nat.ceil (8 / ε) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : 8 / ε < (n : ℝ) + 8 := by linarith
  have hmul : 8 < ((n : ℝ) + 8) * ε := (div_lt_iff₀ hε).mp hlt
  have hden : 0 < (n : ℝ) + 8 := by positivity
  exact (div_lt_iff₀ hden).mpr (by linarith)

/-- **Explicit Quantitative `ε`-Threshold for Odd-Modulus Cap Density**: For every odd modulus
`m ≥ 3` and every `ε > 0`, every dimension `n ≥ Nat.ceil (8 / ε)` satisfies
`OddModulusCap.capDensity m n < ε`. -/
theorem meshulam_capDensity_lt_of_ceil_le {m : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : Nat.ceil (8 / ε) ≤ n) :
    OddModulusCap.capDensity m n < ε := by
  have hle := meshulam_capDensity_bound hOdd hm n
  rw [← OddModulusCap.meshulamDensityBound_def] at hle
  exact lt_of_le_of_lt hle (meshulamDensityBound_lt_of_ceil_le hε hn)

/-- `OddModulusCap.meshulamDensityBound n = 8 / (n + 8)` converges to `0` along `Filter.atTop`. -/
theorem tendsto_meshulamDensityBound_atTop_zero :
    Filter.Tendsto OddModulusCap.meshulamDensityBound Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (8 / ε), fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (OddModulusCap.meshulamDensityBound_pos n)]
  exact meshulamDensityBound_lt_of_ceil_le hε hn

/-- **Asymptotic Vanishing of Cap Density for All Odd Moduli `m ≥ 3`**: For every odd integer
`m ≥ 3` (prime or composite), `OddModulusCap.capDensity m n → 0` as `n → ∞`. -/
theorem tendsto_capDensity_atTop_zero {m : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m) :
    Filter.Tendsto (fun n : ℕ ↦ OddModulusCap.capDensity m n) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (8 / ε), fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (OddModulusCap.capDensity_pos m n)]
  exact meshulam_capDensity_lt_of_ceil_le hOdd hm hε hn

/-- **Prime-Field Meshulam Theorem (Meshulam 1995)**: For every odd prime `p` (`[Fact p.Prime]`
with `p ≠ 2`), every dimension `n : ℕ`, and every `ThreeAPFree` subset
`A : Finset (Fin n → ZMod p)`, `(A.card : ℝ) ≤ 8 * (p : ℝ) ^ n / ((n : ℝ) + 8)`. -/
theorem meshulam_prime_field_card_bound {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ)
    (A : Finset (Fin n → ZMod p))
    (hFree : ThreeAPFree (A : Set (Fin n → ZMod p))) :
    (A.card : ℝ) ≤ 8 * ((p : ℝ) ^ n) / ((n : ℝ) + 8) := by
  have hp : p.Prime := Fact.out
  have hOdd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := three_le_of_odd_of_two_le hOdd hp.two_le
  rw [← meshulamUpperBound_def]
  exact meshulam_odd_modulus_card_bound hOdd hp3 n A hFree

/-- Extremal cap-number and cap-density formulation of Meshulam's theorem for odd primes `p ≥ 3`. -/
theorem meshulam_prime_field_capNumber_and_density {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (n : ℕ) :
    (OddModulusCap.capNumber p n : ℝ) ≤ 8 * ((p : ℝ) ^ n) / ((n : ℝ) + 8) ∧
      OddModulusCap.capDensity p n ≤ 8 / ((n : ℝ) + 8) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hOdd : Odd p := hp.odd_of_ne_two hp2
  exact ⟨meshulam_capNumber_bound hOdd hp3 n, meshulam_capDensity_bound hOdd hp3 n⟩

/-- **Ternary Cap-Set Bound (`m = 3`)**: Every `ThreeAPFree` cap set
`A : Finset (Fin n → ZMod 3)` satisfies `(A.card : ℝ) ≤ 8 * (3 : ℝ) ^ n / ((n : ℝ) + 8)`. -/
theorem meshulam_ternary_card_bound (n : ℕ)
    (A : Finset (Fin n → ZMod 3))
    (hFree : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    (A.card : ℝ) ≤ 8 * ((3 : ℝ) ^ n) / ((n : ℝ) + 8) := by
  have hOdd3 : Odd 3 := ⟨1, by ring⟩
  have h := meshulam_odd_modulus_card_bound hOdd3 (by omega) n A hFree
  rw [meshulamUpperBound_def] at h
  norm_num at h
  exact h

/-- Extremal ternary cap-number bound, density bound, and asymptotic vanishing on `(ZMod 3) ^ n`. -/
theorem meshulam_ternary_capNumber_and_tendsto :
    (∀ n : ℕ, (OddModulusCap.capNumber 3 n : ℝ) ≤ 8 * ((3 : ℝ) ^ n) / ((n : ℝ) + 8)) ∧
      (∀ n : ℕ, OddModulusCap.capDensity 3 n ≤ 8 / ((n : ℝ) + 8)) ∧
      Filter.Tendsto (fun n : ℕ ↦ OddModulusCap.capDensity 3 n) Filter.atTop (nhds 0) := by
  have hOdd3 : Odd 3 := ⟨1, by ring⟩
  exact ⟨fun n ↦ meshulam_capNumber_bound hOdd3 (by omega) n,
    fun n ↦ meshulam_capDensity_bound hOdd3 (by omega) n,
    tendsto_capDensity_atTop_zero hOdd3 (by omega)⟩

/-- **Parameterized Odd-Ring Cap Bound (`m = 2 * k + 1`, `1 ≤ k`)**: Unconditional `O(m^n / n)` cap
bound over arbitrary odd residue rings `ZMod (2 * k + 1)` without assuming primality, field
inverses, or absence of zero divisors. -/
theorem meshulam_odd_ring_succ_two_mul_bound {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (A : Finset (Fin n → ZMod (2 * k + 1)))
    (hFree : ThreeAPFree (A : Set (Fin n → ZMod (2 * k + 1)))) :
    (A.card : ℝ) ≤ 8 * (((2 * k + 1 : ℕ) : ℝ) ^ n) / ((n : ℝ) + 8) ∧
      OddModulusCap.capDensity (2 * k + 1) n ≤ 8 / ((n : ℝ) + 8) := by
  have hOdd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hm : 3 ≤ 2 * k + 1 := by omega
  refine ⟨?_, meshulam_capDensity_bound hOdd hm n⟩
  rw [← meshulamUpperBound_def]
  exact meshulam_odd_modulus_card_bound hOdd hm n A hFree

/-- **Composite Prime-Square Ring Cap Bound (`m = 9 = 3 ^ 2`)**: Although `9` is composite and
`ZMod 9` has nonzero nilpotent element `3` (`3 * 3 = 0`), every `ThreeAPFree` subset of
`Fin n → ZMod 9` obeys `(A.card : ℝ) ≤ 8 * 9 ^ n / (n + 8)` and `capDensity 9 n → 0`. -/
theorem meshulam_composite_mod9_bound :
    ¬ Nat.Prime 9 ∧
      ((3 : ZMod 9) ≠ 0 ∧ (3 : ZMod 9) * 3 = 0) ∧
      (∀ (n : ℕ) (A : Finset (Fin n → ZMod 9)),
        ThreeAPFree (A : Set (Fin n → ZMod 9)) →
          (A.card : ℝ) ≤ 8 * ((9 : ℝ) ^ n) / ((n : ℝ) + 8)) ∧
      Filter.Tendsto (fun n : ℕ ↦ OddModulusCap.capDensity 9 n) Filter.atTop (nhds 0) := by
  have hOdd9 : Odd 9 := ⟨4, by ring⟩
  refine ⟨by decide, ⟨by decide, by decide⟩, ?_, tendsto_capDensity_atTop_zero hOdd9 (by omega)⟩
  intro n A hFree
  have h := meshulam_odd_modulus_card_bound hOdd9 (by omega) n A hFree
  rw [meshulamUpperBound_def] at h
  norm_num at h
  exact h

/-- **Composite Squarefree Odd Ring Cap Bound (`m = 15 = 3 * 5`)**: Although `15` is composite and
`ZMod 15` is a non-domain product ring (`3 * 5 = 0`), every `ThreeAPFree` subset of
`Fin n → ZMod 15` obeys `(A.card : ℝ) ≤ 8 * 15 ^ n / (n + 8)` and `capDensity 15 n → 0`. -/
theorem meshulam_composite_mod15_bound :
    ¬ Nat.Prime 15 ∧
      ((3 : ZMod 15) ≠ 0 ∧ (5 : ZMod 15) ≠ 0 ∧ (3 : ZMod 15) * 5 = 0) ∧
      (∀ (n : ℕ) (A : Finset (Fin n → ZMod 15)),
        ThreeAPFree (A : Set (Fin n → ZMod 15)) →
          (A.card : ℝ) ≤ 8 * ((15 : ℝ) ^ n) / ((n : ℝ) + 8)) ∧
      Filter.Tendsto (fun n : ℕ ↦ OddModulusCap.capDensity 15 n) Filter.atTop (nhds 0) := by
  have hOdd15 : Odd 15 := ⟨7, by ring⟩
  refine ⟨by decide, ⟨by decide, by decide, by decide⟩, ?_,
    tendsto_capDensity_atTop_zero hOdd15 (by omega)⟩
  intro n A hFree
  have h := meshulam_odd_modulus_card_bound hOdd15 (by omega) n A hFree
  rw [meshulamUpperBound_def] at h
  norm_num at h
  exact h

end MeshulamOddModulusBound

/-! ### Section 3. Matched-Order Group Comparison: Product `(ZMod m)^n` vs Cyclic `ZMod (m^n)` -/

section MatchedOrderComparison

/-- Extremal progression-free density `cyclicRothNumber M / M` on the finite cyclic group
`ZMod M`. -/
noncomputable def cyclicShellDensity (M : ℕ) [NeZero M] : ℝ :=
  (BehrendCyclicShell.cyclicRothNumber M : ℝ) / (M : ℝ)

/-- Unfolding formula for `cyclicShellDensity M`. -/
theorem cyclicShellDensity_def (M : ℕ) [NeZero M] :
    cyclicShellDensity M = (BehrendCyclicShell.cyclicRothNumber M : ℝ) / (M : ℝ) :=
  rfl

/-- On the trivial cyclic group `ZMod 1`, `cyclicShellDensity 1 = 1`. -/
@[scoped simp]
theorem cyclicShellDensity_one :
    cyclicShellDensity 1 = 1 := by
  rw [cyclicShellDensity_def, BehrendCyclicShell.cyclicRothNumber_one]
  norm_num

/-- `cyclicShellDensity M` is strictly positive for every `M ≥ 1` (`[NeZero M]`). -/
theorem cyclicShellDensity_pos (M : ℕ) [NeZero M] :
    0 < cyclicShellDensity M := by
  rw [cyclicShellDensity_def]
  have hnum : (0 : ℝ) < (BehrendCyclicShell.cyclicRothNumber M : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one
      (BehrendCyclicShell.one_le_cyclicRothNumber M))
  have hden : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  exact div_pos hnum hden

/-- `cyclicShellDensity M` never exceeds `1`. -/
theorem cyclicShellDensity_le_one (M : ℕ) [NeZero M] :
    cyclicShellDensity M ≤ 1 := by
  rw [cyclicShellDensity_def]
  have hden : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  rw [div_le_one hden]
  exact_mod_cast BehrendCyclicShell.cyclicRothNumber_le M

/-- Behrend's quasi-full density lower bound on general cyclic groups `ZMod M` (`2 ≤ M`):
`(1 / 2) * exp (-4 * √(log M)) ≤ cyclicShellDensity M`. -/
theorem behrend_cyclicShellDensity_lower_bound {M : ℕ} [NeZero M] (hM : 2 ≤ M) :
    (1 / 2 : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))) ≤
      cyclicShellDensity M := by
  rw [cyclicShellDensity_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  rw [le_div_iff₀ hM_pos]
  have hbase := BehrendCyclicShell.behrend_cyclic_lower_bound hM
  linarith

/-- **Matched Group Order**: For every nonzero modulus `m` and dimension `n`, the product group
`Fin n → ZMod m` and the cyclic group `ZMod (m ^ n)` have identical cardinality `m ^ n`. -/
theorem matched_group_order_product_eq_cyclic (m n : ℕ) [NeZero m] :
    Fintype.card (Fin n → ZMod m) = Fintype.card (ZMod (m ^ n)) ∧
      Fintype.card (ZMod (m ^ n)) = m ^ n := by
  rw [card_fin_pi_zmod, ZMod.card]
  exact ⟨rfl, rfl⟩

/-- **Structural Non-Isomorphism of Matched-Order Groups (`m ≥ 2`, `n ≥ 2`)**: Despite having equal
cardinality `m ^ n`, `Fin n → ZMod m` has exponent dividing `m` (`∀ x, m • x = 0`) whereas
`1 ∈ ZMod (m ^ n)` satisfies `m • 1 ≠ 0`, so no additive equivalence exists between them. -/
theorem not_nonempty_addEquiv_product_cyclic {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ¬ Nonempty ((Fin n → ZMod m) ≃+ ZMod (m ^ n)) := by
  have hpow_pos : NeZero (m ^ n) := ⟨pow_ne_zero n (by omega)⟩
  rintro ⟨e⟩
  let x₁ : Fin n → ZMod m := e.symm (1 : ZMod (m ^ n))
  have hx_torsion : m • x₁ = 0 := by
    ext i
    change m • x₁ i = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have he_zero : e (m • x₁) = 0 := by
    rw [hx_torsion, map_zero]
  have he_one : e (m • x₁) = (m : ZMod (m ^ n)) := by
    rw [map_nsmul, AddEquiv.apply_symm_apply, nsmul_one]
  have hm_zero : (m : ZMod (m ^ n)) = 0 := he_one.symm.trans he_zero
  have hm_lt : m < m ^ n := by
    calc
      m = m ^ 1 := (pow_one m).symm
      _ < m ^ 2 := Nat.pow_lt_pow_right (by omega : 1 < m) (by omega : 1 < 2)
      _ ≤ m ^ n := Nat.pow_le_pow_right (by omega : 0 < m) hn
  have hval := congrArg ZMod.val hm_zero
  rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_zero] at hval
  omega

/-- **Behrend Quasi-Full Cyclic Shell Density Bound on `ZMod (m ^ n)`**: For all `3 ≤ m` and
`1 ≤ n`, `(1 / 2) * exp (-4 * √(n * log m)) ≤ cyclicShellDensity (m ^ n)`. -/
theorem behrend_cyclicShellDensity_prime_power_lower_bound {m n : ℕ} [NeZero m]
    (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * Real.exp (-4 * Real.sqrt ((n : ℝ) * Real.log (m : ℝ))) ≤
      cyclicShellDensity (m ^ n) := by
  rw [cyclicShellDensity_def, Nat.cast_pow]
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ n := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact pow_pos hm0 n
  rw [le_div_iff₀ hm_pos]
  have hbase := BehrendCyclicShell.behrend_cyclic_prime_power_lower_bound hm hn
  linarith

/-- Geometric sum inequality `2 * ∑_{i < n} m ^ i < m ^ n` for every base `m ≥ 3` and `n : ℕ`. -/
private lemma two_mul_geom_sum_lt_pow {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    2 * (∑ i : Fin n, m ^ (i : ℕ)) < m ^ n := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hstep : 2 * m ^ k + m ^ k ≤ m * m ^ k := by
      have h3m : 3 * m ^ k ≤ m * m ^ k := Nat.mul_le_mul_right (m ^ k) hm
      omega
    have hpow : m * m ^ k = m ^ (k + 1) := (pow_succ' m k).symm
    omega

/-- Base-`m` Cantor / binary-digit lower bound in `ZMod (m ^ n)`: for every `m ≥ 3` and `n : ℕ`,
encoding `gridBox n 2` in base `m` produces a carry-free `ThreeAPFree` subset of
`{0, ..., ⌊m ^ n / 2⌋}`, proving `2 ^ n ≤ cyclicRothNumber (m ^ n)` and
`(2 / m) ^ n ≤ cyclicShellDensity (m ^ n)`. -/
theorem two_pow_le_cyclicRothNumber_and_density {m : ℕ} [NeZero m] (hm : 3 ≤ m) (n : ℕ) :
    2 ^ n ≤ BehrendCyclicShell.cyclicRothNumber (m ^ n) ∧
      (2 / (m : ℝ)) ^ n ≤ cyclicShellDensity (m ^ n) := by
  let S : Finset ℕ :=
    (BehrendCyclicShell.gridBox n 2).image (BehrendCyclicShell.baseEncode m)
  let N : ℕ := (m ^ n + 1) / 2
  have hsub : S ⊆ Finset.range N := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rw [Finset.mem_range]
    have hx_le : ∀ i : Fin n, x i ≤ 1 := by
      intro i
      have hlt : x i < 2 := (BehrendCyclicShell.mem_gridBox.mp hx) i
      omega
    have henc_le : BehrendCyclicShell.baseEncode m x ≤ ∑ i : Fin n, m ^ (i : ℕ) := by
      have h1 := BehrendCyclicShell.baseEncode_mono m hx_le
      simpa only [BehrendCyclicShell.baseEncode_def, one_mul] using h1
    have hgeom := two_mul_geom_sum_lt_pow hm n
    dsimp only [N]
    omega
  have hinj_box :
      Set.InjOn (BehrendCyclicShell.baseEncode m)
        (BehrendCyclicShell.gridBox n 2 : Set (Fin n → ℕ)) := by
    refine (BehrendCyclicShell.baseEncode_injOn_digits m).mono ?_
    intro x hx i
    have hlt : x i < 2 := (BehrendCyclicShell.mem_gridBox.mp hx) i
    omega
  have hcardS : S.card = 2 ^ n := by
    rw [Finset.card_image_of_injOn hinj_box, BehrendCyclicShell.card_gridBox]
  have hfreeS : ThreeAPFree (S : Set ℕ) := by
    intro u hu v hv w hw huvw
    rw [Finset.mem_coe, Finset.mem_image] at hu hv hw
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    obtain ⟨c, hc, rfl⟩ := hw
    have hac_eq : a + c = b + b := by
      refine BehrendCyclicShell.baseEncode_injOn_two_mul_sub_one (d := 2) (by omega) ?_ ?_ ?_
      · intro i
        have hai : a i < 2 := (BehrendCyclicShell.mem_gridBox.mp ha) i
        have hci : c i < 2 := (BehrendCyclicShell.mem_gridBox.mp hc) i
        change a i + c i < 2 * 2 - 1
        omega
      · intro i
        have hbi : b i < 2 := (BehrendCyclicShell.mem_gridBox.mp hb) i
        change b i + b i < 2 * 2 - 1
        omega
      · rw [BehrendCyclicShell.baseEncode_add, BehrendCyclicShell.baseEncode_add]
        exact huvw
    have hab : a = b := by
      funext i
      have hai : a i < 2 := (BehrendCyclicShell.mem_gridBox.mp ha) i
      have hbi : b i < 2 := (BehrendCyclicShell.mem_gridBox.mp hb) i
      have hci : c i < 2 := (BehrendCyclicShell.mem_gridBox.mp hc) i
      have hi : a i + c i = b i + b i := congr_fun hac_eq i
      omega
    rw [hab]
  have h2N : 2 * N ≤ m ^ n + 1 := Nat.mul_div_le (m ^ n + 1) 2
  obtain ⟨hcardZ, hfreeZ⟩ :=
    BehrendCyclicShell.card_and_threeAPFree_image_natCast_zmod h2N hsub hfreeS
  have hcard_bound : 2 ^ n ≤ BehrendCyclicShell.cyclicRothNumber (m ^ n) := by
    rw [← hcardS, ← hcardZ]
    exact BehrendCyclicShell.card_le_cyclicRothNumber hfreeZ
  refine ⟨hcard_bound, ?_⟩
  rw [div_pow, cyclicShellDensity_def, Nat.cast_pow]
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ n := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact pow_pos hm0 n
  refine div_le_div_of_nonneg_right ?_ hm_pos.le
  exact_mod_cast hcard_bound

/-- **Sub-Exponential Cyclic Shell vs Exponential Product Constructions**: For every `m ≥ 3` and
every real base `0 < c < m`, there exists `n₀ : ℕ` such that for all `n ≥ n₀`,
`c ^ n < cyclicRothNumber (m ^ n)` and `(c / m) ^ n < cyclicShellDensity (m ^ n)`. -/
theorem exists_pow_lt_cyclicRothNumber_and_density {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {c : ℝ} (hc_pos : 0 < c) (hcm : c < (m : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c ^ n < (BehrendCyclicShell.cyclicRothNumber (m ^ n) : ℝ) ∧
        (c / (m : ℝ)) ^ n < cyclicShellDensity (m ^ n) := by
  obtain ⟨n₀, hn₀⟩ := BehrendCyclicShell.exists_pow_lt_cyclicRothNumber hm hc_pos hcm
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hcard : c ^ n < (BehrendCyclicShell.cyclicRothNumber (m ^ n) : ℝ) := hn₀ n hn
  refine ⟨hcard, ?_⟩
  rw [div_pow, cyclicShellDensity_def, Nat.cast_pow]
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ n := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact pow_pos hm0 n
  exact (div_lt_div_iff_of_pos_right hm_pos).mpr hcard

/-- Specialization to `c = 2` (the `{0, 1} ^ n` binary cube): for every `m ≥ 3`, there exists
`n₀ : ℕ` such that for all `n ≥ n₀`, `2 ^ n < cyclicRothNumber (m ^ n)` and
`(2 / m) ^ n < cyclicShellDensity (m ^ n)`. -/
theorem exists_two_pow_lt_cyclic_and_density {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      2 ^ n < BehrendCyclicShell.cyclicRothNumber (m ^ n) ∧
        (2 / (m : ℝ)) ^ n < cyclicShellDensity (m ^ n) := by
  have h2m : (2 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 < m)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_cyclicRothNumber_and_density hm zero_lt_two h2m
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hcardR, hdens⟩ := hn₀ n hn
  have hcardN : 2 ^ n < BehrendCyclicShell.cyclicRothNumber (m ^ n) := by
    exact_mod_cast hcardR
  exact ⟨hcardN, hdens⟩

/-- Absorbing arbitrary positive prefactors `C > 0` in density form: no exponential upper bound
`C * (c / m) ^ n` with `0 < c < m` can hold for `cyclicShellDensity (m ^ n)` for large `n`. -/
theorem exists_const_mul_div_pow_lt_cyclicShellDensity {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {C c : ℝ} (hC : 0 < C) (hc_pos : 0 < c) (hcm : c < (m : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      C * (c / (m : ℝ)) ^ n < cyclicShellDensity (m ^ n) := by
  obtain ⟨n₀, hn₀⟩ :=
    BehrendCyclicShell.exists_const_mul_pow_lt_cyclicRothNumber hm hC hc_pos hcm
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hcard : C * c ^ n < (BehrendCyclicShell.cyclicRothNumber (m ^ n) : ℝ) := hn₀ n hn
  rw [div_pow, mul_div_assoc', cyclicShellDensity_def, Nat.cast_pow]
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ n := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact pow_pos hm0 n
  exact (div_lt_div_iff_of_pos_right hm_pos).mpr hcard

/-- **Headline Matched-Order Product vs Cyclic Group Contrast**: For every odd modulus `m ≥ 3` and
positive dimension `1 ≤ n`, the groups `Fin n → ZMod m` and `ZMod (m ^ n)` share exact order
`N = m ^ n`, yet `Fin n → ZMod m` satisfies Meshulam's hyperplane-pullback bound
`capDensity m n ≤ 8 / (n + 8)` whereas `ZMod (m ^ n)` admits Behrend convex-shell subsets of
quasi-full density `cyclicShellDensity (m ^ n) ≥ (1 / 2) * exp (-4 * √(n * log m))`. -/
theorem matched_order_product_vs_cyclic_contrast {m n : ℕ} [NeZero m]
    (hOdd : Odd m) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    Fintype.card (Fin n → ZMod m) = Fintype.card (ZMod (m ^ n)) ∧
      Fintype.card (ZMod (m ^ n)) = m ^ n ∧
      OddModulusCap.capDensity m n ≤ 8 / ((n : ℝ) + 8) ∧
      (1 / 2 : ℝ) * Real.exp (-4 * Real.sqrt ((n : ℝ) * Real.log (m : ℝ))) ≤
        cyclicShellDensity (m ^ n) := by
  obtain ⟨hord1, hord2⟩ := matched_group_order_product_eq_cyclic m n
  exact ⟨hord1, hord2, meshulam_capDensity_bound hOdd hm n,
    behrend_cyclicShellDensity_prime_power_lower_bound hm hn⟩

end MatchedOrderComparison

/-! ### Section 4. Concrete Unconditional Witnesses and Even-Modulus Sharpness (`m = 6`) -/

section ConcreteWitnessesAndSharpness

/-- Unconditional evaluation `meshulamUpperBound 3 1 = 8 / 3` on `Fin 1 → ZMod 3`. -/
theorem meshulamUpperBound_three_one :
    meshulamUpperBound 3 1 = 8 / 3 := by
  rw [meshulamUpperBound_def]
  norm_num

/-- Unconditional evaluation `meshulamUpperBound 3 2 = 36 / 5` on `Fin 2 → ZMod 3`. -/
theorem meshulamUpperBound_three_two :
    meshulamUpperBound 3 2 = 36 / 5 := by
  rw [meshulamUpperBound_def]
  norm_num

/-- Unconditional evaluation `meshulamUpperBound 3 3 = 216 / 11` on `Fin 3 → ZMod 3`. -/
theorem meshulamUpperBound_three_three :
    meshulamUpperBound 3 3 = 216 / 11 := by
  rw [meshulamUpperBound_def]
  norm_num

/-- Unconditional evaluation `meshulamUpperBound 9 2 = 324 / 5` (`= 8 * 81 / 10`) on the composite
module `Fin 2 → ZMod 9`. -/
theorem meshulamUpperBound_nine_two :
    meshulamUpperBound 9 2 = 324 / 5 ∧ meshulamUpperBound 9 2 = 8 * 81 / 10 := by
  rw [meshulamUpperBound_def]
  norm_num

/-- Exact ternary cap densities in dimensions `1` and `2`: `capDensity 3 1 = 2 / 3` and
`capDensity 3 2 = 4 / 9`. -/
theorem capDensity_three_one_and_two :
    OddModulusCap.capDensity 3 1 = 2 / 3 ∧ OddModulusCap.capDensity 3 2 = 4 / 9 := by
  rw [OddModulusCap.capDensity_def, OddModulusCap.capDensity_def,
    OddModulusCap.capNumber_three_one, OddModulusCap.capNumber_three_two]
  norm_num

/-- **Dimension-3 Ternary Cap Sandwich (`9 ≤ capNumber 3 3 ≤ 19`)**: Combining the 9-point affine
paraboloid cap (`OddModulusCap.paraboloidCap`) with Meshulam's analytical bound
`meshulamUpperBound 3 3 = 216 / 11 < 20` yields `9 ≤ capNumber 3 3 ≤ 19` purely from Fourier
iteration (and `capNumber 3 3 ≤ 12` via plane slicing). -/
theorem capNumber_three_three_meshulam_sandwich :
    9 ≤ OddModulusCap.capNumber 3 3 ∧
      OddModulusCap.capNumber 3 3 ≤ 19 ∧
      (1 / 3 : ℝ) ≤ OddModulusCap.capDensity 3 3 ∧
      OddModulusCap.capDensity 3 3 ≤ 8 / 11 := by
  have hlow : 9 ≤ OddModulusCap.capNumber 3 3 :=
    OddModulusCap.nine_le_capNumber_three_three
  have hOdd3 : Odd 3 := ⟨1, by ring⟩
  have hmesh : (OddModulusCap.capNumber 3 3 : ℝ) ≤ 8 * ((3 : ℝ) ^ 3) / ((3 : ℝ) + 8) :=
    meshulam_capNumber_bound hOdd3 (by omega) 3
  have hlt20 : (OddModulusCap.capNumber 3 3 : ℝ) < (20 : ℝ) := by
    linarith
  have hlt20N : OddModulusCap.capNumber 3 3 < 20 := by
    exact_mod_cast hlt20
  have hd_low : (1 / 3 : ℝ) ≤ OddModulusCap.capDensity 3 3 := by
    rw [OddModulusCap.capDensity_def]
    have h9R : (9 : ℝ) ≤ (OddModulusCap.capNumber 3 3 : ℝ) := by exact_mod_cast hlow
    linarith
  have hd_up : OddModulusCap.capDensity 3 3 ≤ 8 / 11 := by
    have hd := meshulam_capDensity_bound hOdd3 (by omega) 3
    norm_num at hd
    exact hd
  exact ⟨hlow, by omega, hd_low, hd_up⟩

/-- In dimension `11`, Meshulam's Fourier bound `capDensity 3 11 ≤ 8 / 19` strictly beats the
two-dimensional `AG(2, 3)` slice bound `capDensity 3 2 = 4 / 9` (`72 < 76`). -/
theorem capDensity_three_eleven_lt_capDensity_three_two :
    OddModulusCap.capDensity 3 11 ≤ 8 / 19 ∧
      OddModulusCap.capDensity 3 11 < OddModulusCap.capDensity 3 2 := by
  have hOdd3 : Odd 3 := ⟨1, by ring⟩
  have hd11 : OddModulusCap.capDensity 3 11 ≤ 8 / 19 := by
    have hd := meshulam_capDensity_bound hOdd3 (by omega) 11
    norm_num at hd
    exact hd
  refine ⟨hd11, ?_⟩
  rw [capDensity_three_one_and_two.2]
  linarith

/-- Lower bound `4 ≤ capNumber 9 1` on `Fin 1 → ZMod 9`, witnessed by `{0, 1, 3, 4} ⊆ range 5`
(`2 * 5 ≤ 9 + 1`). -/
theorem four_le_capNumber_nine_one :
    4 ≤ OddModulusCap.capNumber 9 1 := by
  let S : Finset ℕ := {0, 1, 3, 4}
  have hcardS : S.card = 4 := by decide
  have hfreeS : ThreeAPFree (S : Set ℕ) := by
    intro a ha b hb c hc habc
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    omega
  have hsubS : ∀ x ∈ S, x < 5 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  have hroth5 : 4 ≤ rothNumberNat ((9 + 1) / 2) := by
    change 4 ≤ rothNumberNat 5
    exact ThreeAPFree.le_rothNumberNat S hfreeS hsubS hcardS
  exact le_trans hroth5 (OddModulusCap.rothNumberNat_half_le_capNumber_one 9)

/-- **Composite Module Witness on `(ZMod 9) ^ 2`**: Product supermultiplicativity gives
`16 ≤ capNumber 9 2` while Meshulam's odd-modulus bound gives
`(capNumber 9 2 : ℝ) ≤ 8 * 81 / 10 = 64.8`, hence `capNumber 9 2 ≤ 64 < 81`. -/
theorem capNumber_nine_two_sandwich :
    16 ≤ OddModulusCap.capNumber 9 2 ∧
      (OddModulusCap.capNumber 9 2 : ℝ) ≤ 8 * 81 / 10 ∧
      OddModulusCap.capNumber 9 2 ≤ 64 := by
  have h4 := four_le_capNumber_nine_one
  have h16 : 16 ≤ OddModulusCap.capNumber 9 2 := by
    have hmul : 4 * 4 ≤ OddModulusCap.capNumber 9 1 * OddModulusCap.capNumber 9 1 :=
      Nat.mul_le_mul h4 h4
    exact le_trans hmul (OddModulusCap.capNumber_mul_le_capNumber_add 9 1 1)
  have hOdd9 : Odd 9 := ⟨4, by ring⟩
  have hmesh : (OddModulusCap.capNumber 9 2 : ℝ) ≤ 8 * ((9 : ℝ) ^ 2) / ((2 : ℝ) + 8) :=
    meshulam_capNumber_bound hOdd9 (by omega) 2
  have hmesh' : (OddModulusCap.capNumber 9 2 : ℝ) ≤ 8 * 81 / 10 := by
    linarith
  have hlt65 : (OddModulusCap.capNumber 9 2 : ℝ) < (65 : ℝ) := by
    linarith
  have hlt65N : OddModulusCap.capNumber 9 2 < 65 := by
    exact_mod_cast hlt65
  exact ⟨h16, hmesh', by omega⟩

/-- Unconditional evaluation `cyclicShellDensity 3 = 2 / 3` on `ZMod 3`. -/
theorem cyclicShellDensity_three :
    cyclicShellDensity 3 = 2 / 3 := by
  rw [cyclicShellDensity_def, BehrendCyclicShell.cyclicRothNumber_three]
  norm_num

/-- Unconditional evaluation `cyclicShellDensity 5 = 2 / 5` on `ZMod 5`. -/
theorem cyclicShellDensity_five :
    cyclicShellDensity 5 = 2 / 5 := by
  rw [cyclicShellDensity_def, BehrendCyclicShell.cyclicRothNumber_five]
  norm_num

/-- Concrete cyclic bounds on `ZMod 9`: `4 ≤ cyclicRothNumber 9 ≤ 6` and
`4 / 9 ≤ cyclicShellDensity 9 ≤ 2 / 3`. -/
theorem cyclic_nine_witness_bounds :
    4 ≤ BehrendCyclicShell.cyclicRothNumber 9 ∧
      BehrendCyclicShell.cyclicRothNumber 9 ≤ 6 ∧
      (4 / 9 : ℝ) ≤ cyclicShellDensity 9 ∧
      cyclicShellDensity 9 ≤ 2 / 3 := by
  obtain ⟨hcard4, hdens4⟩ := two_pow_le_cyclicRothNumber_and_density (m := 3) (by omega) 2
  norm_num at hcard4 hdens4
  obtain ⟨S, hSrange, hScard, hSfree⟩ := rothNumberNat_spec 9
  let B₀ : Finset ℕ := {0, 1, 2}
  let B₁ : Finset ℕ := {3, 4, 5}
  let B₂ : Finset ℕ := {6, 7, 8}
  have hB₀ : (S ∩ B₀).card ≤ 2 := by
    by_contra hgt
    have hcardB₀ : B₀.card = 3 := by decide
    have heq : S ∩ B₀ = B₀ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hsub : B₀ ⊆ S := heq ▸ Finset.inter_subset_left
    have h0 : 0 ∈ (S : Set ℕ) := hsub (by decide)
    have h1 : 1 ∈ (S : Set ℕ) := hsub (by decide)
    have h2 : 2 ∈ (S : Set ℕ) := hsub (by decide)
    exact absurd (hSfree h0 h1 h2 (by omega)) (by omega)
  have hB₁ : (S ∩ B₁).card ≤ 2 := by
    by_contra hgt
    have hcardB₁ : B₁.card = 3 := by decide
    have heq : S ∩ B₁ = B₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hsub : B₁ ⊆ S := heq ▸ Finset.inter_subset_left
    have h3 : 3 ∈ (S : Set ℕ) := hsub (by decide)
    have h4 : 4 ∈ (S : Set ℕ) := hsub (by decide)
    have h5 : 5 ∈ (S : Set ℕ) := hsub (by decide)
    exact absurd (hSfree h3 h4 h5 (by omega)) (by omega)
  have hB₂ : (S ∩ B₂).card ≤ 2 := by
    by_contra hgt
    have hcardB₂ : B₂.card = 3 := by decide
    have heq : S ∩ B₂ = B₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hsub : B₂ ⊆ S := heq ▸ Finset.inter_subset_left
    have h6 : 6 ∈ (S : Set ℕ) := hsub (by decide)
    have h7 : 7 ∈ (S : Set ℕ) := hsub (by decide)
    have h8 : 8 ∈ (S : Set ℕ) := hsub (by decide)
    exact absurd (hSfree h6 h7 h8 (by omega)) (by omega)
  have hcover : S ⊆ (S ∩ B₀) ∪ ((S ∩ B₁) ∪ (S ∩ B₂)) := by
    intro x hx
    have hxlt : x < 9 := Finset.mem_range.mp (hSrange hx)
    rcases (by omega :
        (x = 0 ∨ x = 1 ∨ x = 2) ∨ (x = 3 ∨ x = 4 ∨ x = 5) ∨ (x = 6 ∨ x = 7 ∨ x = 8)) with
      h0 | h1 | h2
    · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, ?_⟩)
      dsimp only [B₀]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact h0
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, ?_⟩))
      dsimp only [B₁]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact h1
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, ?_⟩))
      dsimp only [B₂]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact h2
  have hle_union : S.card ≤ (S ∩ B₀).card + ((S ∩ B₁).card + (S ∩ B₂).card) := by
    calc
      S.card ≤ ((S ∩ B₀) ∪ ((S ∩ B₁) ∪ (S ∩ B₂))).card := Finset.card_le_card hcover
      _ ≤ (S ∩ B₀).card + ((S ∩ B₁) ∪ (S ∩ B₂)).card := Finset.card_union_le _ _
      _ ≤ (S ∩ B₀).card + ((S ∩ B₁).card + (S ∩ B₂).card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
  have hroth9 : rothNumberNat 9 ≤ 6 := by omega
  have hcard6 : BehrendCyclicShell.cyclicRothNumber 9 ≤ 6 :=
    le_trans (BehrendCyclicShell.cyclicRothNumber_le_rothNumberNat 9) hroth9
  have hdens6 : cyclicShellDensity 9 ≤ 2 / 3 := by
    rw [cyclicShellDensity_def]
    have h6R : (BehrendCyclicShell.cyclicRothNumber 9 : ℝ) ≤ 6 := by exact_mod_cast hcard6
    linarith
  exact ⟨hcard4, hcard6, hdens4, hdens6⟩

/-- Concrete cyclic bounds on `ZMod 27`: `8 ≤ cyclicRothNumber 27` and
`8 / 27 ≤ cyclicShellDensity 27` (matching the binary cube `{0, 1} ^ 3` already at `n = 3` via
`{0, 1, 3, 4, 9, 10, 12, 13}`). -/
theorem cyclic_twenty_seven_witness_bounds :
    8 ≤ BehrendCyclicShell.cyclicRothNumber 27 ∧
      (8 / 27 : ℝ) ≤ cyclicShellDensity 27 := by
  obtain ⟨hcard, hdens⟩ := two_pow_le_cyclicRothNumber_and_density (m := 3) (by omega) 3
  norm_num at hcard hdens
  exact ⟨hcard, hdens⟩

/-- Composite even modulus `m = 6` satisfies `3 ≤ 6`, `¬ Nat.Prime 6`, and `¬ Odd 6`. -/
theorem composite_even_six_props :
    3 ≤ (6 : ℕ) ∧ ¬ Nat.Prime 6 ∧ ¬ Odd 6 :=
  ⟨by decide, by decide, by decide⟩

/-- On `ZMod 6`, `3 ≠ 0` is a nontrivial `2`-torsion element (`3 + 3 = 0 + 0`), so the doubling
endomorphism `x ↦ x + x` is NOT injective. -/
theorem not_injective_double_zmod6 :
    (3 : ZMod 6) ≠ 0 ∧
      (3 : ZMod 6) + 3 = 0 + 0 ∧
      ¬ Function.Injective (fun x : ZMod 6 ↦ x + x) := by
  refine ⟨by decide, by decide, ?_⟩
  intro hinj
  have heq : (3 : ZMod 6) + 3 = (0 : ZMod 6) + 0 := by decide
  exact absurd (hinj heq) (by decide)

/-- The `2`-torsion subgroup pair `{0, 3}` inside the composite even ring `ZMod 6`. -/
def evenModSixPair : Finset (ZMod 6) :=
  {0, 3}

/-- Unfolding formula for `evenModSixPair`. -/
theorem evenModSixPair_def :
    evenModSixPair = ({0, 3} : Finset (ZMod 6)) :=
  rfl

/-- `evenModSixPair = {0, 3}` has exact cardinality `2`. -/
@[scoped simp]
theorem card_evenModSixPair :
    evenModSixPair.card = 2 := by
  rw [evenModSixPair_def]
  decide

/-- Because `evenModSixPair = {0, 3}` has only `2` elements, it contains NO three pairwise distinct
elements in `ZMod 6`. -/
theorem no_three_distinct_evenModSixPair :
    ∀ a ∈ evenModSixPair, ∀ b ∈ evenModSixPair, ∀ c ∈ evenModSixPair,
      ¬ (a ≠ b ∧ b ≠ c ∧ a ≠ c) := by
  rw [evenModSixPair_def]
  decide

/-- `evenModSixPair = {0, 3}` satisfies the outer-endpoint implication `a + c = b + b → a = c`
for all `a, b, c ∈ {0, 3}`. -/
theorem outer_eq_evenModSixPair :
    ∀ a ∈ evenModSixPair, ∀ b ∈ evenModSixPair, ∀ c ∈ evenModSixPair,
      a + c = b + b → a = c := by
  rw [evenModSixPair_def]
  decide

/-- Despite containing no three distinct elements and satisfying `a + c = b + b → a = c`,
`evenModSixPair = {0, 3} ⊆ ZMod 6` FAILS `ThreeAPFree` because `0 + 0 = 3 + 3` with `0 ≠ 3`. -/
theorem not_threeAPFree_evenModSixPair :
    ¬ ThreeAPFree (evenModSixPair : Set (ZMod 6)) := by
  intro hFree
  have h0 : (0 : ZMod 6) ∈ (evenModSixPair : Set (ZMod 6)) := by
    rw [evenModSixPair_def]
    simp
  have h3 : (3 : ZMod 6) ∈ (evenModSixPair : Set (ZMod 6)) := by
    rw [evenModSixPair_def]
    simp
  have hap : (0 : ZMod 6) + 0 = 3 + 3 := by decide
  exact absurd (hFree h0 h3 h0 hap) (by decide)

/-- On `ZMod 6`, `threeProgCount evenModSixPair evenModSixPair evenModSixPair = 4` (strictly larger
than `evenModSixPair.card = 2` due to the degenerate `2`-torsion triples `(0, 3, 0)` and
`(3, 0, 3)`). -/
theorem threeProgCount_evenModSixPair :
    ThreeProgDensity.threeProgCount evenModSixPair evenModSixPair evenModSixPair = 4 := by
  rw [evenModSixPair_def, ThreeProgDensity.threeProgCount_def,
    ThreeProgDensity.threeProgTriples_eq_filter]
  decide

/-- The order-`2` complex additive character `ψ(x) = (-1)^(x 0)` on `Fin 1 → ZMod 6`, realized as
`LargeFourierCoset.charOfFreq ![3]`. -/
noncomputable def orderTwoCharMod6 : AddChar (Fin 1 → ZMod 6) ℂ :=
  LargeFourierCoset.charOfFreq ![3]

/-- Unfolding formula for `orderTwoCharMod6`. -/
theorem orderTwoCharMod6_def :
    orderTwoCharMod6 = LargeFourierCoset.charOfFreq (![3] : Fin 1 → ZMod 6) :=
  rfl

/-- `orderTwoCharMod6` is a nontrivial (`≠ 0`) character on `Fin 1 → ZMod 6`. -/
theorem orderTwoCharMod6_ne_zero :
    orderTwoCharMod6 ≠ 0 := by
  rw [orderTwoCharMod6_def, ne_eq, LargeFourierCoset.charOfFreq_eq_zero_iff]
  intro hzero
  have h0 : (![3] : Fin 1 → ZMod 6) 0 = 0 := congr_fun hzero 0
  exact absurd h0 (by decide)

/-- On `Fin 1 → ZMod 6`, the nontrivial character `orderTwoCharMod6` has `orderTwoCharMod6 +
orderTwoCharMod6 = 0`, breaking the odd-modulus Fourier extraction invariant `ψ ≠ 0 → ψ + ψ ≠ 0`. -/
theorem orderTwoCharMod6_add_self_eq_zero :
    orderTwoCharMod6 + orderTwoCharMod6 = 0 := by
  ext x
  rw [AddChar.add_apply, AddChar.zero_apply, ← AddChar.map_add_eq_mul, orderTwoCharMod6_def]
  rw [LargeFourierCoset.addChar_apply_eq_zmodAddEquiv_dotProduct,
    LargeFourierCoset.charFreq_charOfFreq]
  have hdot : (![3] : Fin 1 → ZMod 6) ⬝ᵥ (x + x) = 0 := by
    change ∑ i : Fin 1, (![3] : Fin 1 → ZMod 6) i * (x i + x i) = 0
    rw [Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    have h6 : (3 : ZMod 6) * (x 0 + x 0) = ((3 : ZMod 6) + 3) * x 0 := by ring
    have h33 : (3 : ZMod 6) + 3 = 0 := by decide
    rw [h6, h33, zero_mul]
  rw [hdot]
  exact AddChar.map_zero_eq_one _

/-- Explicit alternating-sign formula: for every `x : Fin 1 → ZMod 6`,
`orderTwoCharMod6 x = (-1 : ℂ) ^ (x 0).val`. -/
theorem orderTwoCharMod6_apply_eq_neg_one_pow (x : Fin 1 → ZMod 6) :
    orderTwoCharMod6 x = (-1 : ℂ) ^ (x 0).val := by
  let e₁ : Fin 1 → ZMod 6 := ![1]
  have hx_decomp : ∀ y : Fin 1 → ZMod 6, y = (y 0).val • e₁ := by
    intro y
    ext i
    rw [Subsingleton.elim i 0]
    change y 0 = (y 0).val • (1 : ZMod 6)
    rw [nsmul_one, ZMod.natCast_zmod_val]
  let z : ℂ := orderTwoCharMod6 e₁
  have hz_sq : z * z = 1 := by
    change orderTwoCharMod6 e₁ * orderTwoCharMod6 e₁ = 1
    rw [← AddChar.add_apply, orderTwoCharMod6_add_self_eq_zero, AddChar.zero_apply]
  have hz_cases : z = 1 ∨ z = -1 := by
    have hfac : (z - 1) * (z + 1) = 0 := by linear_combination hz_sq
    rcases mul_eq_zero.mp hfac with h1 | hneg1
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hneg1)
  have hz_ne_one : z ≠ 1 := by
    intro hz1
    apply orderTwoCharMod6_ne_zero
    ext y
    rw [hx_decomp y, AddChar.map_nsmul_eq_pow]
    change z ^ (y 0).val = 1
    rw [hz1, one_pow]
  have hz_eq : z = -1 := hz_cases.resolve_left hz_ne_one
  conv_lhs => rw [hx_decomp x]
  rw [AddChar.map_nsmul_eq_pow]
  change z ^ (x 0).val = (-1 : ℂ) ^ (x 0).val
  rw [hz_eq]

/-- Character doubling `ψ ↦ ψ + ψ` on `AddChar (Fin 1 → ZMod 6) ℂ` is NOT injective. -/
theorem not_injective_addChar_double_mod6 :
    ¬ Function.Injective (fun ψ : AddChar (Fin 1 → ZMod 6) ℂ ↦ ψ + ψ) := by
  intro hinj
  have heq : orderTwoCharMod6 + orderTwoCharMod6 = (0 : AddChar (Fin 1 → ZMod 6) ℂ) + 0 := by
    rw [orderTwoCharMod6_add_self_eq_zero, add_zero]
  exact orderTwoCharMod6_ne_zero (hinj heq)

/-- **Composite Even-Modulus Sharpness Summary (`m = 6`)**: Even though `3 ≤ 6` and `6` is
composite, `¬ Odd 6` introduces `2`-torsion in both `ZMod 6` (`3 + 3 = 0`) and its dual group
(`orderTwoCharMod6 ≠ 0` with `orderTwoCharMod6 + orderTwoCharMod6 = 0`), causing `{0, 3}` to fail
`ThreeAPFree` despite having cardinality `2`, and demonstrating why `Odd m` (`gcd(2, m) = 1`) is
indispensable in Meshulam's odd-modulus cap-set theorem. -/
theorem composite_even_mod6_sharpness_summary :
    (3 ≤ (6 : ℕ) ∧ ¬ Odd 6) ∧
      ¬ Function.Injective (fun x : ZMod 6 ↦ x + x) ∧
      (evenModSixPair.card = 2 ∧ ¬ ThreeAPFree (evenModSixPair : Set (ZMod 6))) ∧
      (orderTwoCharMod6 ≠ 0 ∧ orderTwoCharMod6 + orderTwoCharMod6 = 0) ∧
      ¬ Function.Injective (fun ψ : AddChar (Fin 1 → ZMod 6) ℂ ↦ ψ + ψ) :=
  ⟨⟨by decide, by decide⟩,
    not_injective_double_zmod6.2.2,
    ⟨card_evenModSixPair, not_threeAPFree_evenModSixPair⟩,
    ⟨orderTwoCharMod6_ne_zero, orderTwoCharMod6_add_self_eq_zero⟩,
    not_injective_addChar_double_mod6⟩

end ConcreteWitnessesAndSharpness

/-! ### Section 5. Bridge to Regular Bohr Sets on General Odd-Order Abelian Groups -/

section RegularBohrBridge

/-- Exact agreement between `LargeFourierCoset.setDensity` and
`RegularBohrSet.AbelianCharFourier.setDensity` on any finite ambient type `G`. -/
theorem setDensity_eq_bohr_setDensity {G : Type*} [Fintype G] (A : Finset G) :
    LargeFourierCoset.setDensity A = RegularBohrSet.AbelianCharFourier.setDensity A :=
  rfl

/-- Exact agreement between Meshulam's subset Fourier transform `LargeFourierCoset.fourierInd A ψ`
and `RegularBohrSet.AbelianCharFourier.fourierCoeff` of `setIndicatorC A` on any finite abelian
group `G`. -/
theorem fourierInd_eq_bohr_fourierCoeff
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (ψ : AddChar G ℂ) :
    LargeFourierCoset.fourierInd A ψ =
      RegularBohrSet.AbelianCharFourier.fourierCoeff
        (RegularBohrSet.AbelianCharFourier.setIndicatorC A) ψ :=
  (RegularBohrSet.AbelianCharFourier.fourierCoeff_setIndicatorC_apply A ψ).symm

/-- On `Fin n → ZMod m`, the zero-radius rank-`1` Bohr set `bohrSet {charOfFreq ξ} 0` is the exact
additive kernel `{x | charOfFreq ξ x = 1}` underlying Meshulam's hyperplane coset decomposition. -/
theorem mem_bohrSet_singleton_charOfFreq_zero_iff {m n : ℕ} [NeZero m]
    (ξ x : Fin n → ZMod m) :
    x ∈ RegularBohrSet.bohrSet
        ({LargeFourierCoset.charOfFreq ξ} : Finset (AddChar (Fin n → ZMod m) ℂ)) 0 ↔
      LargeFourierCoset.charOfFreq ξ x = 1 := by
  rw [RegularBohrSet.mem_bohrSet_zero_iff]
  simp

/-- **Roth--Bourgain Regular Bohr-Translate Density Increment for `ThreeAPFree` Sets**: On any
finite abelian group `G` of odd cardinality `1 < Fintype.card G` (including cyclic groups `ZMod N`
lacking nontrivial proper subgroups), any `ThreeAPFree` subset `A : Finset G` satisfying
`(Fintype.card G : ℝ)⁻¹ ≤ setDensity A ^ 2` admits a nonzero character `ψ ≠ 0` and, for every
`0 < r₀` with `2 * Real.pi * r₀ ≤ 1 / 2`, a regular Bohr scale `r ∈ [r₀ / 2, r₀]` for `insert ψ Γ`
of volume at least `(r₀ / 4) ^ (Γ.card + 1) * |G|` together with a Bohr translate carrying density
at least `setDensity A + (setDensity A ^ 2 - (Fintype.card G : ℝ)⁻¹) ^ 2 / 8`. -/
theorem exists_regularBohrSet_increment_of_threeAPFree
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq (AddChar G ℂ)]
    (hOdd : Odd (Fintype.card G)) (hCard : 1 < Fintype.card G)
    (Γ : Finset (AddChar G ℂ)) {A : Finset G}
    (hFree : ThreeAPFree (A : Set G))
    (hBias : (Fintype.card G : ℝ)⁻¹ ≤ RegularBohrSet.AbelianCharFourier.setDensity A ^ 2)
    (r₀ : ℝ) (hr₀_pos : 0 < r₀) (hr₀_pi : 2 * Real.pi * r₀ ≤ 1 / 2) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧
      ∃ r ∈ Set.Icc (r₀ / 2) r₀,
        RegularBohrSet.IsRegularBohrSet (insert ψ Γ) r ∧
        (r₀ / 4) ^ (Γ.card + 1) * (Fintype.card G : ℝ) ≤
          ((RegularBohrSet.bohrSet (insert ψ Γ) r).card : ℝ) ∧
        ∃ x₀ : G,
          RegularBohrSet.AbelianCharFourier.setDensity A +
              (RegularBohrSet.AbelianCharFourier.setDensity A ^ 2 -
                (Fintype.card G : ℝ)⁻¹) ^ 2 / 8 ≤
            ((A ∩ RegularBohrSet.LocalFourierKernel.shiftedFinset
                (RegularBohrSet.bohrSet (insert ψ Γ) r) x₀).card : ℝ) /
              ((RegularBohrSet.bohrSet (insert ψ Γ) r).card : ℝ) := by
  have hPosG : (0 : ℝ) < (Fintype.card G : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_of_lt hCard)
  have hInvPos : 0 < (Fintype.card G : ℝ)⁻¹ := inv_pos.mpr hPosG
  have hA : A.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    subst hEmpty
    have hZero : RegularBohrSet.AbelianCharFourier.setDensity (∅ : Finset G) = 0 := by
      rw [← setDensity_eq_bohr_setDensity, setDensity_eq_threeProgDensity,
        ThreeProgDensity.setDensity_empty]
    rw [hZero] at hBias
    linarith
  obtain ⟨ψ, hψ_ne, hψ_four⟩ :=
    ThreeProgDensity.exists_nonzero_addChar_large_fourier hOdd hCard hA hFree
  have hFourBohr :
      RegularBohrSet.AbelianCharFourier.setDensity A ^ 2 - (Fintype.card G : ℝ)⁻¹ ≤
        ‖RegularBohrSet.AbelianCharFourier.fourierCoeff
          (RegularBohrSet.AbelianCharFourier.setIndicatorC A) ψ‖ := by
    rw [← fourierInd_eq_bohr_fourierCoeff, norm_fourierInd_eq_norm_progFourierCoeff,
      ← setDensity_eq_bohr_setDensity, setDensity_eq_threeProgDensity]
    exact hψ_four
  have hη_nn :
      0 ≤ RegularBohrSet.AbelianCharFourier.setDensity A ^ 2 - (Fintype.card G : ℝ)⁻¹ :=
    sub_nonneg.mpr hBias
  obtain ⟨r, hr_mem, hr_reg, hr_vol, hx₀⟩ :=
    RegularBohrSet.exists_regularBohrSet_density_increment
      Γ A hψ_ne hη_nn hFourBohr hr₀_pos hr₀_pi
  exact ⟨ψ, hψ_ne, r, hr_mem, hr_reg, hr_vol, hx₀⟩

/-- Concrete regular Bohr-translate density increment witness on `Fin 2 → ZMod 3` for the `4`-point
cap `ThreeProgDensity.capFourZMod3`: at initial scale `r₀ = 1 / (4 * Real.pi)`, there exist a
nonzero character `ψ ≠ 0`, a Bourgain-regular scale `r ∈ [1 / (8 * Real.pi), 1 / (4 * Real.pi)]`
with `9 / (16 * Real.pi) ≤ |(bohrSet {ψ} r)|`, and a Bohr translate carrying density at least
`4 / 9 + (7 / 81) ^ 2 / 8`. -/
theorem capFourZMod3_regularBohrSet_increment :
    ∃ ψ : AddChar (Fin 2 → ZMod 3) ℂ, ψ ≠ 0 ∧
      ∃ r ∈ Set.Icc (1 / (8 * Real.pi)) (1 / (4 * Real.pi)),
        RegularBohrSet.IsRegularBohrSet ({ψ} : Finset (AddChar (Fin 2 → ZMod 3) ℂ)) r ∧
        9 / (16 * Real.pi) ≤
          ((RegularBohrSet.bohrSet ({ψ} : Finset (AddChar (Fin 2 → ZMod 3) ℂ)) r).card : ℝ) ∧
        ∃ x₀ : Fin 2 → ZMod 3,
          4 / 9 + (7 / 81 : ℝ) ^ 2 / 8 ≤
            ((ThreeProgDensity.capFourZMod3 ∩
                RegularBohrSet.LocalFourierKernel.shiftedFinset
                  (RegularBohrSet.bohrSet
                    ({ψ} : Finset (AddChar (Fin 2 → ZMod 3) ℂ)) r) x₀).card : ℝ) /
              ((RegularBohrSet.bohrSet
                  ({ψ} : Finset (AddChar (Fin 2 → ZMod 3) ℂ)) r).card : ℝ) := by
  classical
  have hOdd : Odd (Fintype.card (Fin 2 → ZMod 3)) :=
    odd_card_fin_pi_zmod (by decide : Odd 3) 2
  have hCard : 1 < Fintype.card (Fin 2 → ZMod 3) :=
    one_lt_card_fin_succ_zmod (by decide : 2 ≤ 3) 1
  have hCardCast : (Fintype.card (Fin 2 → ZMod 3) : ℝ) = 9 := by
    rw [cast_card_fin_pi_zmod]
    norm_num
  have hDens :
      RegularBohrSet.AbelianCharFourier.setDensity ThreeProgDensity.capFourZMod3 = 4 / 9 := by
    rw [← setDensity_eq_bohr_setDensity, LargeFourierCoset.setDensity_fin_zmod,
      ThreeProgDensity.capFourZMod3_card]
    norm_num
  have hBias :
      (Fintype.card (Fin 2 → ZMod 3) : ℝ)⁻¹ ≤
        RegularBohrSet.AbelianCharFourier.setDensity ThreeProgDensity.capFourZMod3 ^ 2 := by
    rw [hCardCast, hDens]
    norm_num
  have hr₀_pos : 0 < 1 / (4 * Real.pi) := by positivity
  have hr₀_pi : 2 * Real.pi * (1 / (4 * Real.pi)) ≤ 1 / 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 2 * Real.pi * (1 / (4 * Real.pi)) = 1 / 2 := by
      field_simp
      norm_num
    linarith
  obtain ⟨ψ, hψ_ne, r, hr_mem, hr_reg, hr_vol, x₀, hx₀⟩ :=
    exists_regularBohrSet_increment_of_threeAPFree
      hOdd hCard (∅ : Finset (AddChar (Fin 2 → ZMod 3) ℂ))
      ThreeProgDensity.threeAPFree_capFourZMod3 hBias (1 / (4 * Real.pi)) hr₀_pos hr₀_pi
  have hins : insert ψ (∅ : Finset (AddChar (Fin 2 → ZMod 3) ℂ)) = {ψ} := by
    ext χ
    simp
  rw [hins] at hr_reg hr_vol hx₀
  rw [Finset.card_empty, zero_add, pow_one] at hr_vol
  have hr_half : (1 / (4 * Real.pi)) / 2 = 1 / (8 * Real.pi) := by ring
  rw [hr_half] at hr_mem
  have hvol_lhs : (1 / (4 * Real.pi)) / 4 * (Fintype.card (Fin 2 → ZMod 3) : ℝ) =
      9 / (16 * Real.pi) := by
    rw [hCardCast]
    ring
  rw [hvol_lhs] at hr_vol
  have hinc_lhs :
      RegularBohrSet.AbelianCharFourier.setDensity ThreeProgDensity.capFourZMod3 +
          (RegularBohrSet.AbelianCharFourier.setDensity ThreeProgDensity.capFourZMod3 ^ 2 -
            (Fintype.card (Fin 2 → ZMod 3) : ℝ)⁻¹) ^ 2 / 8 =
        4 / 9 + (7 / 81 : ℝ) ^ 2 / 8 := by
    rw [hDens, hCardCast]
    norm_num
  rw [hinc_lhs] at hx₀
  exact ⟨ψ, hψ_ne, r, hr_mem, hr_reg, hr_vol, x₀, hx₀⟩

end RegularBohrBridge

end MeshulamCapSet
