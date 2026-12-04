/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Sieve.ProgressionSieve.Defs
public import PaperLib.NumberTheory.Sieve.ProgressionSieve.WeightedCotangent

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Per-Modulus Farey Spacing, Montgomery Local Variance, and the Weighted Arithmetic Sieve

This module bridges per-index additive large-sieve estimates to the Montgomery–Vaughan weighted
arithmetic large sieve and reduces interval prime counting in arithmetic progressions to the
weighted totient denominator `mvSieveDenom`:

1. **Per-modulus Farey spacing (`fareyPairs`, `fareyPoint_isPerIndexSpacedModOne`)**:
   reduced Farey modulus-numerator pairs `(d, b)` over `d ∈ coprimeSqfreeSupport q Z`, concrete
   membership and non-membership witnesses, pairwise Diophantine separation
   `max ((d₁ Z)⁻¹) ((d₂ Z)⁻¹) ≤ ‖b₁ / d₁ - b₂ / d₂‖`, and `IsPerIndexSpacedModOne` on
   `fareyPairs q Z` for `2 ≤ Z` (Montgomery & Vaughan 1973, §4).
2. **Montgomery's local squarefree DFT variance bound (`montgomery_local_dft_lower_bound`)**:
   Discrete Fourier Transform Parseval identity on `ZMod p` via `ZMod.stdAddChar`, Chinese
   Remainder Theorem unit factorization across coprime moduli, and squarefree induction proving
   `φ(d)⁻¹ * (#A)^2 ≤ localSieveVariance A M N d` for locally sifted sets `A` (Montgomery 1968).
3. **Weighted arithmetic large sieve and progression prime reduction**:
   `fareyPairs_weighted_additive_large_sieve`, `weighted_arithmetic_sieve_quad_le`,
   `weighted_arithmetic_large_sieve_card_le`, unconditional small-prime bound
   `small_primes_prog_card_le`, progression sifting reduction `progression_primes_sifted_reduction`
   and `primeCountInterval_le_half_Z_add_sifted`, and the unconditional sifted progression estimate
   `primeCountInterval_le_half_Z_add_inv_mvSieveDenom` (Montgomery & Vaughan 1973, Corollary 1).
4. **Sharpness of local sifting (`unsifted_interval_card_gt_inv_mvSieveDenom`)**:
   full integer intervals `Ioc 0 N` (`N ≥ 5`, including `N = 20, Z = 2`) violate
   `#A ≤ (mvSieveDenom 1 N 2)⁻¹`, proving that `IsLocallySifted` cannot be omitted.

## Main declarations

* `ProgressionSieve.fareyPairs`, `ProgressionSieve.mem_fareyPairs_iff`,
  `ProgressionSieve.one_zero_mem_fareyPairs`, `ProgressionSieve.prime_one_mem_fareyPairs`,
  `ProgressionSieve.two_one_mem_fareyPairs_one`, `ProgressionSieve.diag_notMem_fareyPairs`,
  `ProgressionSieve.sum_fareyPairs`.
* `ProgressionSieve.fareyPointFreq`, `ProgressionSieve.fareyPointFreq_apply`,
  `ProgressionSieve.fareyPerModulusSpacing`, `ProgressionSieve.fareyPerModulusSpacing_apply`,
  `ProgressionSieve.fareyPerModulusSpacing_pos`, `ProgressionSieve.fareyPerModulusSpacing_le_half`,
  `ProgressionSieve.fareyPoint_distNearestInt_ge`,
  `ProgressionSieve.fareyPoint_isPerIndexSpacedModOne`.
* `ProgressionSieve.localSieveVariance`, `ProgressionSieve.localSieveVariance_apply`,
  `ProgressionSieve.localSieveVariance_nonneg`, `ProgressionSieve.localSieveVariance_one`,
  `ProgressionSieve.montgomery_local_dft_lower_bound`,
  `ProgressionSieve.localSieveVariance_ge_inv_totient_mul_sq`.
* `ProgressionSieve.fareyPairs_weighted_additive_large_sieve`,
  `ProgressionSieve.weighted_arithmetic_sieve_quad_le`,
  `ProgressionSieve.weighted_arithmetic_large_sieve_card_le`,
  `ProgressionSieve.small_primes_prog_card_le`, `ProgressionSieve.small_primes_prog_card_le_real`,
  `ProgressionSieve.progression_primes_sifted_reduction`,
  `ProgressionSieve.primeCountInterval_le_half_Z_add_sifted`,
  `ProgressionSieve.primeCountInterval_le_half_Z_add_inv_mvSieveDenom`.
* `ProgressionSieve.unsifted_interval_card_gt_inv_mvSieveDenom`,
  `ProgressionSieve.unsifted_twenty_gt_inv_mvSieveDenom`.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Sieve.ProgressionSieve

attribute [local simp] mem_selbergSupport_iff mem_coprimeSqfreeSupport_iff

/-! ### Internal Definitional Bridges to Shared `Defs` Carriers -/

private lemma was_distNearestInt_eq (β : ℝ) :
    distNearestInt β = |β - round β| :=
  rfl

private lemma was_isPerIndexSpacedModOne_iff {ι : Type*} (δ α : ι → ℝ) :
    IsPerIndexSpacedModOne δ α ↔
      (∀ i, 0 < δ i ∧ δ i ≤ 1 / 2) ∧
        Pairwise (fun i j ↦ max (δ i) (δ j) ≤ distNearestInt (α i - α j)) :=
  Iff.rfl

private lemma was_sieveAddExp_eq (x : ℝ) :
    sieveAddExp x = Complex.exp (2 * Real.pi * Complex.I * x) :=
  rfl

private lemma was_sieveTrigPoly_eq (c : ℤ → ℂ) (M : ℤ) (N : ℕ) (α : ℝ) :
    sieveTrigPoly c M N α =
      ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), c n * sieveAddExp ((n : ℝ) * α) :=
  rfl

private lemma was_isLocallySifted_iff (A : Finset ℤ) (q : ℕ) (Z : ℝ) :
    IsLocallySifted A q Z ↔
      ∀ ⦃p : ℕ⦄, p.Prime → (p : ℝ) ≤ Z → Nat.Coprime p q →
        ∃ r : ZMod p, ∀ n ∈ A, (n : ZMod p) ≠ r :=
  Iff.rfl

private lemma was_mvSieveDenom_eq (q : ℕ) (N Z : ℝ) :
    mvSieveDenom q N Z =
      ∑ d ∈ coprimeSqfreeSupport q Z,
        ((Nat.totient d : ℝ) * (N + (3 / 2 : ℝ) * (d : ℝ) * Z))⁻¹ :=
  rfl

private lemma was_primeCountProg_eq (q a : ℕ) (x : ℝ) :
    primeCountProg q a x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])).card :=
  rfl

private lemma was_primeCountInterval_eq (q a : ℕ) (x y : ℝ) :
    primeCountInterval q a x y = primeCountProg q a (x + y) - primeCountProg q a x :=
  rfl

/-! ### 1. Reduced Coprime Farey Pairs and Per-Modulus Spacing -/

/-- Finite set of reduced Farey modulus-numerator pairs `(d, b)` with
`d ∈ coprimeSqfreeSupport q Z`, `0 ≤ b < d`, and `gcd(b, d) = 1`
(Montgomery & Vaughan 1973, §4). -/
@[expose]
def fareyPairs (q : ℕ) (Z : ℝ) : Finset (ℕ × ℕ) :=
  (coprimeSqfreeSupport q Z).biUnion (fun d ↦
    ((Finset.range d).filter (fun b ↦ Nat.Coprime b d)).image (fun b ↦ (d, b)))

/-- Exact membership characterization for `fareyPairs q Z`. -/
theorem mem_fareyPairs_iff {q : ℕ} {Z : ℝ} {x : ℕ × ℕ} :
    x ∈ fareyPairs q Z ↔
      x.1 ∈ coprimeSqfreeSupport q Z ∧ x.2 < x.1 ∧ Nat.Coprime x.2 x.1 := by
  rcases x with ⟨d, b⟩
  simp only [fareyPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨d', hd', b', ⟨hb'_lt, hb'_cop⟩, hd_eq, hb_eq⟩
    subst hd_eq
    subst hb_eq
    exact ⟨hd', hb'_lt, hb'_cop⟩
  · rintro ⟨hd, hb_lt, hb_cop⟩
    exact ⟨d, hd, b, ⟨hb_lt, hb_cop⟩, rfl, rfl⟩

attribute [local simp] mem_fareyPairs_iff

/-- Concrete producer 1: for every `q : ℕ` and `1 ≤ Z`, the trivial modulus pair `(1, 0)` belongs
to `fareyPairs q Z`. -/
theorem one_zero_mem_fareyPairs (q : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) :
    (1, 0) ∈ fareyPairs q Z := by
  rw [mem_fareyPairs_iff, mem_coprimeSqfreeSupport_iff]
  dsimp only
  refine ⟨⟨⟨le_rfl, ?_⟩, squarefree_one, Nat.coprime_one_left q⟩, Nat.zero_lt_one, ?_⟩
  · exact Nat.le_floor (by exact_mod_cast hZ)
  · exact (Nat.coprime_zero_left 1).mpr rfl

/-- Concrete producer 2: for any prime `p ≤ Z` coprime to `q`, the pair `(p, 1)` belongs to
`fareyPairs q Z`. -/
theorem prime_one_mem_fareyPairs {q p : ℕ} {Z : ℝ}
    (hp : p.Prime) (hpZ : (p : ℝ) ≤ Z) (hcop : Nat.Coprime p q) :
    (p, 1) ∈ fareyPairs q Z := by
  rw [mem_fareyPairs_iff, mem_coprimeSqfreeSupport_iff]
  refine ⟨⟨⟨hp.one_le, Nat.le_floor hpZ⟩, hp.squarefree, hcop⟩, hp.one_lt, ?_⟩
  exact Nat.coprime_one_left p

/-- Concrete numerical witness: `(2, 1) ∈ fareyPairs 1 2`. -/
theorem two_one_mem_fareyPairs_one :
    (2, 1) ∈ fareyPairs 1 2 :=
  prime_one_mem_fareyPairs Nat.prime_two (by norm_num) (Nat.coprime_one_right 2)

/-- Non-membership witness: no diagonal pair `(d, d)` belongs to `fareyPairs q Z`. -/
theorem diag_notMem_fareyPairs (q d : ℕ) (Z : ℝ) :
    (d, d) ∉ fareyPairs q Z := by
  rw [mem_fareyPairs_iff]
  rintro ⟨_, hlt, _⟩
  exact lt_irrefl d hlt

/-- Fiberwise summation identity expanding a sum over `fareyPairs q Z` by squarefree modulus `d`
and reduced residue `b < d`. -/
theorem sum_fareyPairs {M : Type*} [AddCommMonoid M] (q : ℕ) (Z : ℝ) (f : ℕ × ℕ → M) :
    ∑ x ∈ fareyPairs q Z, f x =
      ∑ d ∈ coprimeSqfreeSupport q Z,
        ∑ b ∈ (Finset.range d).filter (fun b ↦ Nat.Coprime b d), f (d, b) := by
  rw [fareyPairs, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    refine Finset.sum_image ?_
    intro b₁ _ b₂ _ heq
    exact (Prod.mk.inj heq).2
  · intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨b₁, _, rfl⟩ := hx₁
    obtain ⟨b₂, _, heq⟩ := hx₂
    exact hne (Prod.mk.inj heq).1.symm

/-- Reduced rational Farey frequency `α(d, b) = b / d` attached to `(d, b) ∈ ℕ × ℕ`. -/
@[expose]
def fareyPointFreq (x : ℕ × ℕ) : ℝ :=
  (x.2 : ℝ) / (x.1 : ℝ)

/-- Pointwise evaluation of `fareyPointFreq`. -/
@[scoped simp]
theorem fareyPointFreq_apply (x : ℕ × ℕ) :
    fareyPointFreq x = (x.2 : ℝ) / (x.1 : ℝ) :=
  rfl

/-- Montgomery–Vaughan per-modulus Farey spacing radius `δ_Z(d, b) = (d * Z)⁻¹`. -/
@[expose]
def fareyPerModulusSpacing (Z : ℝ) (x : ℕ × ℕ) : ℝ :=
  ((x.1 : ℝ) * Z)⁻¹

/-- Pointwise evaluation of `fareyPerModulusSpacing`. -/
@[scoped simp]
theorem fareyPerModulusSpacing_apply (Z : ℝ) (x : ℕ × ℕ) :
    fareyPerModulusSpacing Z x = ((x.1 : ℝ) * Z)⁻¹ :=
  rfl

/-- Strict positivity `0 < fareyPerModulusSpacing Z x` for `0 < Z` and `x ∈ fareyPairs q Z`. -/
theorem fareyPerModulusSpacing_pos {q : ℕ} {Z : ℝ} (hZ : 0 < Z)
    {x : ℕ × ℕ} (hx : x ∈ fareyPairs q Z) :
    0 < fareyPerModulusSpacing Z x := by
  rw [fareyPerModulusSpacing_apply]
  rw [mem_fareyPairs_iff, mem_coprimeSqfreeSupport_iff] at hx
  have hd_pos : (0 : ℝ) < (x.1 : ℝ) := Nat.cast_pos.mpr hx.1.1.1
  exact inv_pos.mpr (mul_pos hd_pos hZ)

/-- Upper bound `fareyPerModulusSpacing Z x ≤ 1 / 2` whenever `2 ≤ Z` and `x ∈ fareyPairs q Z`. -/
theorem fareyPerModulusSpacing_le_half {q : ℕ} {Z : ℝ} (hZ : 2 ≤ Z)
    {x : ℕ × ℕ} (hx : x ∈ fareyPairs q Z) :
    fareyPerModulusSpacing Z x ≤ 1 / 2 := by
  rw [fareyPerModulusSpacing_apply]
  rw [mem_fareyPairs_iff, mem_coprimeSqfreeSupport_iff] at hx
  have hd1 : (1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hx.1.1.1
  have hprod : (2 : ℝ) ≤ (x.1 : ℝ) * Z := by nlinarith
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hprod
  linarith

private lemma was_reduced_pair_num_ne_zero
    {d₁ b₁ d₂ b₂ : ℕ} (hne : (d₁, b₁) ≠ (d₂, b₂))
    (hd₁ : 1 ≤ d₁) (hb₁ : b₁ < d₁) (hcop₁ : Nat.Coprime b₁ d₁)
    (hb₂ : b₂ < d₂) (hcop₂ : Nat.Coprime b₂ d₂) (m : ℤ) :
    (b₁ : ℤ) * (d₂ : ℤ) - (b₂ : ℤ) * (d₁ : ℤ) - m * (d₁ : ℤ) * (d₂ : ℤ) ≠ 0 := by
  intro hzero
  have hdvd₁_int : (d₁ : ℤ) ∣ (b₁ : ℤ) * (d₂ : ℤ) := by
    refine ⟨(b₂ : ℤ) + m * (d₂ : ℤ), ?_⟩
    linarith
  have hdvd₂_int : (d₂ : ℤ) ∣ (b₂ : ℤ) * (d₁ : ℤ) := by
    refine ⟨(b₁ : ℤ) - m * (d₁ : ℤ), ?_⟩
    linarith
  have hd₁_dvd_d₂ : d₁ ∣ d₂ := by
    have h_int : (d₁ : ℤ) ∣ (d₂ : ℤ) :=
      hcop₁.symm.isCoprime.dvd_of_dvd_mul_left hdvd₁_int
    exact Int.ofNat_dvd.mp h_int
  have hd₂_dvd_d₁ : d₂ ∣ d₁ := by
    have h_int : (d₂ : ℤ) ∣ (d₁ : ℤ) :=
      hcop₂.symm.isCoprime.dvd_of_dvd_mul_left hdvd₂_int
    exact Int.ofNat_dvd.mp h_int
  have hd_eq : d₁ = d₂ := Nat.dvd_antisymm hd₁_dvd_d₂ hd₂_dvd_d₁
  subst hd_eq
  have hd₁_ne : (d₁ : ℤ) ≠ 0 := by omega
  have hfac : ((b₁ : ℤ) - (b₂ : ℤ) - m * (d₁ : ℤ)) * (d₁ : ℤ) = 0 := by
    linarith
  have hsub : (b₁ : ℤ) - (b₂ : ℤ) - m * (d₁ : ℤ) = 0 :=
    (mul_eq_zero.mp hfac).resolve_right hd₁_ne
  have hm_lt_one : ¬ (1 ≤ m) := by
    intro hm1
    have hle := mul_le_mul_of_nonneg_right hm1 (by omega : (0 : ℤ) ≤ (d₁ : ℤ))
    omega
  have hm_gt_neg_one : ¬ (m ≤ -1) := by
    intro hm1
    have hle := mul_le_mul_of_nonneg_right hm1 (by omega : (0 : ℤ) ≤ (d₁ : ℤ))
    omega
  have hm0 : m = 0 := by omega
  subst hm0
  have hb_eq : b₁ = b₂ := by omega
  exact hne (Prod.ext rfl hb_eq)

/-- Pairwise Diophantine Farey separation modulo `1`: for `2 ≤ Z` and any two distinct reduced
pairs `(d₁, b₁) ≠ (d₂, b₂)` with `1 ≤ d₁, d₂ ≤ ⌊Z⌋₊`, `0 ≤ b_i < d_i`, and `gcd(b_i, d_i) = 1`,
`max ((d₁ * Z)⁻¹) ((d₂ * Z)⁻¹) ≤ distNearestInt (b₁ / d₁ - b₂ / d₂)`. -/
theorem fareyPoint_distNearestInt_ge
    {Z : ℝ} (hZ : 2 ≤ Z) {d₁ b₁ d₂ b₂ : ℕ} (hne : (d₁, b₁) ≠ (d₂, b₂))
    (hd₁_pos : 1 ≤ d₁) (hd₁_le : d₁ ≤ ⌊Z⌋₊) (hb₁ : b₁ < d₁) (hcop₁ : Nat.Coprime b₁ d₁)
    (hd₂_pos : 1 ≤ d₂) (hd₂_le : d₂ ≤ ⌊Z⌋₊) (hb₂ : b₂ < d₂) (hcop₂ : Nat.Coprime b₂ d₂) :
    max (((d₁ : ℝ) * Z)⁻¹) (((d₂ : ℝ) * Z)⁻¹) ≤
      distNearestInt ((b₁ : ℝ) / (d₁ : ℝ) - (b₂ : ℝ) / (d₂ : ℝ)) := by
  rw [was_distNearestInt_eq]
  have hZ_nn : 0 ≤ Z := by linarith
  have hd₁_le_Z : (d₁ : ℝ) ≤ Z := (Nat.cast_le.mpr hd₁_le).trans (Nat.floor_le hZ_nn)
  have hd₂_le_Z : (d₂ : ℝ) ≤ Z := (Nat.cast_le.mpr hd₂_le).trans (Nat.floor_le hZ_nn)
  set m : ℤ := round ((b₁ : ℝ) / (d₁ : ℝ) - (b₂ : ℝ) / (d₂ : ℝ))
  set num : ℤ := (b₁ : ℤ) * (d₂ : ℤ) - (b₂ : ℤ) * (d₁ : ℤ) - m * (d₁ : ℤ) * (d₂ : ℤ)
  have hd₁R_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr hd₁_pos
  have hd₂R_pos : (0 : ℝ) < (d₂ : ℝ) := Nat.cast_pos.mpr hd₂_pos
  have hprod_pos : (0 : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := mul_pos hd₁R_pos hd₂R_pos
  have hnum_ne : num ≠ 0 :=
    was_reduced_pair_num_ne_zero hne hd₁_pos hb₁ hcop₁ hb₂ hcop₂ m
  have hnum_abs : (1 : ℝ) ≤ |(num : ℝ)| := by
    exact_mod_cast Int.one_le_abs hnum_ne
  have hdiff_eq :
      (b₁ : ℝ) / (d₁ : ℝ) - (b₂ : ℝ) / (d₂ : ℝ) - (m : ℝ) =
        (num : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
    dsimp only [num]
    have hd₁_ne : (d₁ : ℝ) ≠ 0 := hd₁R_pos.ne'
    have hd₂_ne : (d₂ : ℝ) ≠ 0 := hd₂R_pos.ne'
    field_simp [hd₁_ne, hd₂_ne]
    push_cast
    ring
  have hdist_ge :
      ((d₁ : ℝ) * (d₂ : ℝ))⁻¹ ≤
        |(b₁ : ℝ) / (d₁ : ℝ) - (b₂ : ℝ) / (d₂ : ℝ) - (m : ℝ)| := by
    rw [hdiff_eq, abs_div, abs_of_pos hprod_pos, ← one_div]
    exact div_le_div_of_nonneg_right hnum_abs hprod_pos.le
  refine max_le ?_ ?_
  · have hle₁ : (d₁ : ℝ) * (d₂ : ℝ) ≤ (d₁ : ℝ) * Z :=
      mul_le_mul_of_nonneg_left hd₂_le_Z hd₁R_pos.le
    exact (inv_anti₀ hprod_pos hle₁).trans hdist_ge
  · have hle₂ : (d₁ : ℝ) * (d₂ : ℝ) ≤ (d₂ : ℝ) * Z := by
      nlinarith
    exact (inv_anti₀ hprod_pos hle₂).trans hdist_ge

/-- For every modulus `q : ℕ` and truncation parameter `2 ≤ Z`, the reduced Farey frequencies
`fareyPointFreq` on `fareyPairs q Z` satisfy `IsPerIndexSpacedModOne` with per-modulus radii
`fareyPerModulusSpacing Z` (`δ(d, b) = (d * Z)⁻¹`). -/
theorem fareyPoint_isPerIndexSpacedModOne (q : ℕ) {Z : ℝ} (hZ : 2 ≤ Z) :
    IsPerIndexSpacedModOne
      (fun x : fareyPairs q Z ↦ fareyPerModulusSpacing Z x.1)
      (fun x : fareyPairs q Z ↦ fareyPointFreq x.1) := by
  rw [was_isPerIndexSpacedModOne_iff]
  have hZ_pos : 0 < Z := by linarith
  refine ⟨fun x ↦ ⟨fareyPerModulusSpacing_pos hZ_pos x.2, fareyPerModulusSpacing_le_half hZ x.2⟩,
    fun x y hxy ↦ ?_⟩
  have hne : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
  have hx_mem := x.2
  have hy_mem := y.2
  rw [mem_fareyPairs_iff, mem_coprimeSqfreeSupport_iff] at hx_mem hy_mem
  dsimp only
  rw [fareyPerModulusSpacing_apply, fareyPerModulusSpacing_apply,
    fareyPointFreq_apply, fareyPointFreq_apply]
  exact fareyPoint_distNearestInt_ge hZ hne
    hx_mem.1.1.1 hx_mem.1.1.2 hx_mem.2.1 hx_mem.2.2
    hy_mem.1.1.1 hy_mem.1.1.2 hy_mem.2.1 hy_mem.2.2

/-! ### 2. Montgomery's Local Squarefree DFT Variance Bound -/

/-- Local reduced-residue exponential-sum variance at modulus `d` for the indicator of `A` on
`Ioc M (M + N)`:
`V(A, M, N; d) = ∑_{0 ≤ b < d, gcd(b, d) = 1} ‖S_{1_A}(M, N; b / d)‖^2`. -/
@[expose]
def localSieveVariance (A : Finset ℤ) (M : ℤ) (N d : ℕ) : ℝ :=
  ∑ b ∈ (Finset.range d).filter (fun b ↦ Nat.Coprime b d),
    ‖sieveTrigPoly (fun n ↦ if n ∈ A then 1 else 0) M N ((b : ℝ) / (d : ℝ))‖ ^ 2

/-- Pointwise unfolding lemma for `localSieveVariance`. -/
@[scoped simp]
theorem localSieveVariance_apply (A : Finset ℤ) (M : ℤ) (N d : ℕ) :
    localSieveVariance A M N d =
      ∑ b ∈ (Finset.range d).filter (fun b ↦ Nat.Coprime b d),
        ‖sieveTrigPoly (fun n ↦ if n ∈ A then 1 else 0) M N ((b : ℝ) / (d : ℝ))‖ ^ 2 :=
  rfl

/-- Nonnegativity `0 ≤ localSieveVariance A M N d`. -/
theorem localSieveVariance_nonneg (A : Finset ℤ) (M : ℤ) (N d : ℕ) :
    0 ≤ localSieveVariance A M N d := by
  rw [localSieveVariance_apply]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma was_sieveAddExp_intCast (m : ℤ) :
    sieveAddExp (m : ℝ) = 1 := by
  rw [was_sieveAddExp_eq]
  have hm : (2 * Real.pi * Complex.I * (m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hm]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma was_sieveAddExp_div_eq_stdAddChar {d : ℕ} [NeZero d] (m : ℤ) :
    sieveAddExp ((m : ℝ) / (d : ℝ)) = ZMod.stdAddChar (m : ZMod d) := by
  rw [ZMod.stdAddChar_coe, was_sieveAddExp_eq]
  push_cast
  ring_nf

private lemma was_sieveTrigPoly_indicator_eq
    {A : Finset ℤ} {M : ℤ} {N : ℕ} (hA : A ⊆ Finset.Ioc M (M + (N : ℤ))) (α : ℝ) :
    sieveTrigPoly (fun n ↦ if n ∈ A then 1 else 0) M N α =
      ∑ n ∈ A, sieveAddExp ((n : ℝ) * α) := by
  rw [was_sieveTrigPoly_eq]
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA]

/-- At modulus `d = 1`, `localSieveVariance A M N 1 = (A.card : ℝ) ^ 2` whenever
`A ⊆ Finset.Ioc M (M + N)`. -/
@[scoped simp]
theorem localSieveVariance_one {A : Finset ℤ} {M : ℤ} {N : ℕ}
    (hA : A ⊆ Finset.Ioc M (M + (N : ℤ))) :
    localSieveVariance A M N 1 = (A.card : ℝ) ^ 2 := by
  rw [localSieveVariance_apply]
  have hflt : (Finset.range 1).filter (fun b ↦ Nat.Coprime b 1) = {0} := by
    decide
  rw [hflt, Finset.sum_singleton, Nat.cast_zero, Nat.cast_one, zero_div]
  rw [was_sieveTrigPoly_indicator_eq hA 0]
  simp_rw [mul_zero, sieveAddExp_zero]
  rw [Finset.sum_const, nsmul_one, Complex.norm_natCast]

private lemma was_orthogonal_norm_sq_sum {ι α : Type*} [Fintype α] [DecidableEq ι]
    (S : Finset ι) (w : ι → ℂ) (K : α → ι → ℂ) {C : ℝ}
    (hK : ∀ a ∈ S, ∀ b ∈ S, ∑ x : α, K x a * star (K x b) = if a = b then (C : ℂ) else 0) :
    ∑ x : α, ‖∑ a ∈ S, K x a * w a‖ ^ 2 = C * ∑ a ∈ S, ‖w a‖ ^ 2 := by
  have hC : (∑ x : α, ((‖∑ a ∈ S, K x a * w a‖ ^ 2 : ℝ) : ℂ)) =
      (C : ℂ) * ∑ a ∈ S, ((‖w a‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ x : α, ((‖∑ a ∈ S, K x a * w a‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ S, ∑ b ∈ S, (w a * star (w b)) * (K x a * star (K x b)) := fun x ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [star_mul]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_comm]
    trans ∑ b ∈ S, (w a * star (w b)) * (if a = b then (C : ℂ) else 0)
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [← Finset.mul_sum, hK a ha b hb]
    · rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow, mul_comm]
      · intro b _ hba
        simp only [Ne.symm hba, ↓reduceIte, mul_zero]
      · intro hnot
        exact absurd ha hnot
  exact_mod_cast hC

private lemma was_sum_coprime_range_eq_sum_units {d : ℕ} [NeZero d]
    {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ b ∈ (Finset.range d).filter (fun b ↦ Nat.Coprime b d), f b =
      ∑ u : (ZMod d)ˣ, f (u : ZMod d).val := by
  refine Finset.sum_bij
    (fun b hb ↦ IsUnit.unit ((ZMod.isUnit_iff_coprime b d).mpr (Finset.mem_filter.mp hb).2))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro b₁ hb₁ b₂ hb₂ heq
    have hv : (b₁ : ZMod d) = (b₂ : ZMod d) := by
      simpa only [IsUnit.unit_spec] using congrArg (Units.val : (ZMod d)ˣ → ZMod d) heq
    have hlt₁ : b₁ < d := Finset.mem_range.mp (Finset.mem_filter.mp hb₁).1
    have hlt₂ : b₂ < d := Finset.mem_range.mp (Finset.mem_filter.mp hb₂).1
    rw [← ZMod.val_natCast_of_lt hlt₁, ← ZMod.val_natCast_of_lt hlt₂, hv]
  · intro u _
    have hcop : Nat.Coprime (u : ZMod d).val d := by
      refine (ZMod.isUnit_iff_coprime _ d).mp ?_
      rw [ZMod.natCast_zmod_val]
      exact u.isUnit
    refine ⟨(u : ZMod d).val,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), hcop⟩, ?_⟩
    ext
    simp only [IsUnit.unit_spec, ZMod.natCast_zmod_val]
  · intro b hb
    have hlt : b < d := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt hlt]

private lemma was_sum_coprime_range_mul_prime {r p : ℕ} (hr_pos : 1 ≤ r) (hp : p.Prime)
    (hcop_rp : Nat.Coprime r p) (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ a ∈ (Finset.range (r * p)).filter (fun a ↦ Nat.Coprime a (r * p)),
        ‖sieveTrigPoly c M N ((a : ℝ) / ((r * p : ℕ) : ℝ))‖ ^ 2 =
      ∑ b ∈ (Finset.range r).filter (fun b ↦ Nat.Coprime b r),
        ∑ e ∈ (Finset.range p).filter (fun e ↦ Nat.Coprime e p),
          ‖sieveTrigPoly c M N ((b : ℝ) / (r : ℝ) + (e : ℝ) / (p : ℝ))‖ ^ 2 := by
  have hr_nz : NeZero r := ⟨by omega⟩
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  have hrp_nz : NeZero (r * p) := ⟨(Nat.mul_pos hr_pos hp.pos).ne'⟩
  rw [was_sum_coprime_range_eq_sum_units, was_sum_coprime_range_eq_sum_units]
  simp_rw [was_sum_coprime_range_eq_sum_units (d := p)]
  let up : (ZMod r)ˣ := IsUnit.unit ((ZMod.isUnit_iff_coprime p r).mpr hcop_rp.symm)
  let ur : (ZMod p)ˣ := IsUnit.unit ((ZMod.isUnit_iff_coprime r p).mpr hcop_rp)
  let eqv : (ZMod r)ˣ × (ZMod p)ˣ ≃ (ZMod (r * p))ˣ :=
    ((Equiv.mulRight up).prodCongr (Equiv.mulRight ur)).trans
      (((Units.mapEquiv (ZMod.chineseRemainder hcop_rp).toMulEquiv).trans
        MulEquiv.prodUnits).toEquiv.symm)
  rw [← Fintype.sum_prod_type', ← eqv.sum_comp]
  refine Fintype.sum_congr _ _ fun ⟨u₁, u₂⟩ ↦ ?_
  congr 2
  rw [was_sieveTrigPoly_eq, was_sieveTrigPoly_eq]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have harg₁ :
      (n : ℝ) * (((u₁ : ZMod r).val : ℝ) / (r : ℝ) + ((u₂ : ZMod p).val : ℝ) / (p : ℝ)) =
        ((n * (((u₁ : ZMod r).val * p + (u₂ : ZMod p).val * r : ℕ) : ℤ) : ℤ) : ℝ) /
          ((r * p : ℕ) : ℝ) := by
    push_cast
    field_simp [hr_ne, hp_ne]
  have harg₂ :
      (n : ℝ) * (((eqv (u₁, u₂) : ZMod (r * p)).val : ℝ) / ((r * p : ℕ) : ℝ)) =
        ((n * ((eqv (u₁, u₂) : ZMod (r * p)).val : ℤ) : ℤ) : ℝ) / ((r * p : ℕ) : ℝ) := by
    push_cast
    ring
  rw [harg₁, harg₂, was_sieveAddExp_div_eq_stdAddChar, was_sieveAddExp_div_eq_stdAddChar]
  congr 1
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  congr 1
  apply (ZMod.chineseRemainder hcop_rp).injective
  have hcrt : ZMod.chineseRemainder hcop_rp (eqv (u₁, u₂) : ZMod (r * p)) =
      ((u₁ : ZMod r) * (up : ZMod r), (u₂ : ZMod p) * (ur : ZMod p)) :=
    (ZMod.chineseRemainder hcop_rp).apply_symm_apply
      (((u₁ * up : (ZMod r)ˣ) : ZMod r), ((u₂ * ur : (ZMod p)ˣ) : ZMod p))
  have hlhs_crt : ZMod.chineseRemainder hcop_rp
      (((u₁ : ZMod r).val * p + (u₂ : ZMod p).val * r : ℕ) : ZMod (r * p)) =
      ((u₁ : ZMod r) * (p : ZMod r), (u₂ : ZMod p) * (r : ZMod p)) := by
    push_cast
    simp only [map_add, map_mul, map_natCast]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_add, Prod.fst_mul]
    · simp [Prod.snd_add, Prod.snd_mul]
  rw [hcrt, hlhs_crt]
  refine Prod.ext ?_ ?_
  · simp only [up, IsUnit.unit_spec]
  · simp only [ur, IsUnit.unit_spec]

private lemma was_montgomery_prime_dft_step
    {A : Finset ℤ} {M : ℤ} {N p : ℕ}
    (hA_sub : A ⊆ Finset.Ioc M (M + (N : ℤ)))
    (hp : p.Prime) (hr_omit : ∃ r₀ : ZMod p, ∀ n ∈ A, (n : ZMod p) ≠ r₀) (β : ℝ) :
    ((p : ℝ) - 1)⁻¹ *
        ‖sieveTrigPoly (fun n ↦ if n ∈ A then 1 else 0) M N β‖ ^ 2 ≤
      ∑ b ∈ (Finset.range p).filter (fun b ↦ Nat.Coprime b p),
        ‖sieveTrigPoly (fun n ↦ if n ∈ A then 1 else 0) M N (β + (b : ℝ) / (p : ℝ))‖ ^ 2 := by
  classical
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r₀, hr₀⟩ := hr_omit
  set cA : ℤ → ℂ := fun n ↦ if n ∈ A then 1 else 0
  set Y : ZMod p → ℂ := fun h ↦
    ∑ n ∈ A.filter (fun n : ℤ ↦ (n : ZMod p) = h), sieveAddExp ((n : ℝ) * β)
  have hY_r₀ : Y r₀ = 0 := by
    dsimp only [Y]
    have hemp : A.filter (fun n : ℤ ↦ (n : ZMod p) = r₀) = ∅ :=
      Finset.filter_eq_empty_iff.mpr hr₀
    rw [hemp, Finset.sum_empty]
  have hY_dft : ∀ b : ℕ,
      sieveTrigPoly cA M N (β + (b : ℝ) / (p : ℝ)) =
        ∑ h : ZMod p, ZMod.stdAddChar (h * (b : ZMod p)) * Y h := fun b ↦ by
    rw [was_sieveTrigPoly_indicator_eq hA_sub]
    have hpart : A = Finset.univ.biUnion (fun h : ZMod p ↦
        A.filter (fun n : ℤ ↦ (n : ZMod p) = h)) := by
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        exists_eq_right']
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun h _ ↦ ?_
      dsimp only [Y]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hexp_split :
          (n : ℝ) * (β + (b : ℝ) / (p : ℝ)) =
            ((n * (b : ℤ) : ℤ) : ℝ) / (p : ℝ) + (n : ℝ) * β := by
        push_cast
        ring
      rw [hexp_split, sieveAddExp_add, was_sieveAddExp_div_eq_stdAddChar]
      push_cast
      rw [(Finset.mem_filter.mp hn).2]
    · intro h₁ _ h₂ _ hne
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ ?_
      exact hne ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
  set U : Finset (ZMod p) := Finset.univ.erase r₀
  have hY_zero : sieveTrigPoly cA M N β = ∑ h ∈ U, Y h := by
    have h0 := hY_dft 0
    simp only [Nat.cast_zero, zero_div, add_zero, mul_zero, AddChar.map_zero_eq_one,
      one_mul] at h0
    rw [h0, ← Finset.add_sum_erase Finset.univ Y (Finset.mem_univ r₀), hY_r₀, zero_add]
  have hU_card : (U.card : ℝ) = (p : ℝ) - 1 := by
    have hc : U.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, ZMod.card]
    rw [hc, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hcs : ‖sieveTrigPoly cA M N β‖ ^ 2 ≤ ((p : ℝ) - 1) * ∑ h : ZMod p, ‖Y h‖ ^ 2 := by
    calc ‖sieveTrigPoly cA M N β‖ ^ 2
        ≤ (∑ h ∈ U, (1 : ℝ) * ‖Y h‖) ^ 2 := by
          rw [hY_zero]
          simp only [one_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le U Y) 2
      _ ≤ (∑ _h ∈ U, (1 : ℝ) ^ 2) * ∑ h ∈ U, ‖Y h‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq U (fun _ ↦ 1) (fun h ↦ ‖Y h‖)
      _ = ((p : ℝ) - 1) * ∑ h ∈ U, ‖Y h‖ ^ 2 := by
          simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hU_card]
      _ ≤ ((p : ℝ) - 1) * ∑ h : ZMod p, ‖Y h‖ ^ 2 := by
          have hp1_nn : 0 ≤ (p : ℝ) - 1 := by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
            linarith
          refine mul_le_mul_of_nonneg_left ?_ hp1_nn
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r₀ Finset.univ)
            fun _ _ _ ↦ sq_nonneg _
  have hflt_range :
      (Finset.range p).filter (fun b ↦ Nat.Coprime b p) = (Finset.range p).erase 0 := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨hb_lt, hb_cop⟩
      refine ⟨?_, hb_lt⟩
      intro hb0
      subst hb0
      exact hp.ne_one (Nat.coprime_zero_left p |>.mp hb_cop)
    · rintro ⟨hb_ne, hb_lt⟩
      refine ⟨hb_lt, ?_⟩
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hb_lt)).symm
  have hparseval :
      ‖sieveTrigPoly cA M N β‖ ^ 2 +
        ∑ b ∈ (Finset.range p).filter (fun b ↦ Nat.Coprime b p),
          ‖sieveTrigPoly cA M N (β + (b : ℝ) / (p : ℝ))‖ ^ 2 =
        (p : ℝ) * ∑ h : ZMod p, ‖Y h‖ ^ 2 := by
    rw [hflt_range]
    have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    have hsplit := Finset.add_sum_erase (Finset.range p)
      (fun b : ℕ ↦ ‖sieveTrigPoly cA M N (β + (b : ℝ) / (p : ℝ))‖ ^ 2) h0_mem
    simp only [Nat.cast_zero, zero_div, add_zero] at hsplit
    rw [hsplit]
    have hbij :
        (∑ b ∈ Finset.range p, ‖sieveTrigPoly cA M N (β + (b : ℝ) / (p : ℝ))‖ ^ 2) =
          ∑ x : ZMod p, ‖∑ h : ZMod p, ZMod.stdAddChar (h * x) * Y h‖ ^ 2 := by
      simp_rw [hY_dft]
      refine Finset.sum_bij (fun b _ ↦ (b : ZMod p)) (fun _ _ ↦ Finset.mem_univ _) ?_
        (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩)
        (fun _ _ ↦ rfl)
      intro b₁ hb₁ b₂ hb₂ heq
      rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp hb₁),
        ← ZMod.val_natCast_of_lt (Finset.mem_range.mp hb₂), heq]
    rw [hbij]
    refine was_orthogonal_norm_sq_sum Finset.univ Y (fun x h ↦ ZMod.stdAddChar (h * x))
      fun h₁ _ h₂ _ ↦ ?_
    have hterm : ∀ x : ZMod p,
        ZMod.stdAddChar (h₁ * x) * star (ZMod.stdAddChar (h₂ * x)) =
          ZMod.stdAddChar (x * (h₁ - h₂)) := fun x ↦ by
      have hchar_pos : 0 < ringChar (ZMod p) := by
        rw [ZMod.ringChar_zmod_n]
        exact hp.pos
      rw [Complex.star_def, AddChar.starComp_apply hchar_pos, AddChar.inv_apply,
        ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hterm]
    rw [AddChar.sum_mulShift (h₁ - h₂) (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    by_cases hh : h₁ = h₂
    · subst hh
      simp only [sub_self, ↓reduceIte, Complex.ofReal_natCast]
    · simp only [hh, sub_ne_zero.mpr hh, ↓reduceIte, Nat.cast_zero]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  have hmul_ineq :
      ‖sieveTrigPoly cA M N β‖ ^ 2 ≤
        ((p : ℝ) - 1) *
          ∑ b ∈ (Finset.range p).filter (fun b ↦ Nat.Coprime b p),
            ‖sieveTrigPoly cA M N (β + (b : ℝ) / (p : ℝ))‖ ^ 2 := by
    nlinarith [hcs, hparseval]
  have hinv := mul_le_mul_of_nonneg_left hmul_ineq (inv_nonneg.mpr hp1_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hp1_pos.ne', one_mul] at hinv

/-- Montgomery's local squarefree DFT lower bound (Montgomery 1968): for any integer set
`A ⊆ Ioc M (M + N)` satisfying `IsLocallySifted A q Z` and any coprime squarefree modulus
`d ∈ coprimeSqfreeSupport q Z`,
`(φ(d))⁻¹ * (#A)^2 ≤ ∑_{0 ≤ b < d, gcd(b, d) = 1} ‖S_{1_A}(M, N; b / d)‖^2`. -/
theorem montgomery_local_dft_lower_bound
    {A : Finset ℤ} {M : ℤ} {N q d : ℕ} {Z : ℝ}
    (hA_sub : A ⊆ Finset.Ioc M (M + (N : ℤ)))
    (hA_sift : IsLocallySifted A q Z)
    (hd : d ∈ coprimeSqfreeSupport q Z) :
    ((Nat.totient d : ℝ)⁻¹) * ((A.card : ℝ) ^ 2) ≤
      ∑ b ∈ (Finset.range d).filter (fun b ↦ Nat.Coprime b d),
        ‖sieveTrigPoly (fun n ↦ if n ∈ A then 1 else 0) M N ((b : ℝ) / (d : ℝ))‖ ^ 2 := by
  rw [was_isLocallySifted_iff] at hA_sift
  rw [mem_coprimeSqfreeSupport_iff] at hd
  obtain ⟨⟨hd_pos, hd_le⟩, hd_sq, hd_cop⟩ := hd
  suffices hgen : ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ Z ∧ Nat.Coprime p q) →
        (∏ p ∈ s, ((p : ℝ) - 1)⁻¹) * ((A.card : ℝ) ^ 2) ≤
          ∑ b ∈ (Finset.range (∏ p ∈ s, p)).filter (fun b ↦ Nat.Coprime b (∏ p ∈ s, p)),
            ‖sieveTrigPoly (fun n ↦ if n ∈ A then 1 else 0) M N
              ((b : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ))‖ ^ 2 by
    have hZ_nonneg : 0 ≤ Z := by
      by_contra! hlt
      have hfl0 : ⌊Z⌋₊ = 0 := Nat.floor_of_nonpos hlt.le
      omega
    have hprod_d : ∏ p ∈ d.primeFactors, p = d :=
      Nat.prod_primeFactors_of_squarefree hd_sq
    have htot_inv : (Nat.totient d : ℝ)⁻¹ = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1)⁻¹ := by
      have htot := Nat.totient_eq_div_primeFactors_mul d
      rw [hprod_d, Nat.div_self hd_pos, one_mul] at htot
      rw [htot, Nat.cast_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    rw [htot_inv]
    have hs_hyp : ∀ p ∈ d.primeFactors, p.Prime ∧ (p : ℝ) ≤ Z ∧ Nat.Coprime p q := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hp_le_fl : p ≤ ⌊Z⌋₊ := (Nat.le_of_dvd hd_pos hp_dvd).trans hd_le
      have hp_le_Z : (p : ℝ) ≤ Z :=
        (Nat.cast_le.mpr hp_le_fl).trans (Nat.floor_le hZ_nonneg)
      exact ⟨hp_pr, hp_le_Z, hd_cop.coprime_dvd_left hp_dvd⟩
    simpa only [hprod_d] using hgen d.primeFactors hs_hyp
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty, one_mul]
    have h1 : (∏ p ∈ (∅ : Finset ℕ), p) = 1 := Finset.prod_empty
    rw [h1, ← localSieveVariance_apply, localSieveVariance_one hA_sub]
  | @insert p s hp_notMem ih =>
    intro hs
    obtain ⟨hp_pr, hp_Z, hp_cop⟩ := hs p (Finset.mem_insert_self p s)
    have hs_sub : ∀ x ∈ s, x.Prime ∧ (x : ℝ) ≤ Z ∧ Nat.Coprime x q :=
      fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    set r : ℕ := ∏ x ∈ s, x
    have hr_pos : 1 ≤ r := Finset.prod_pos fun x hx ↦ (hs_sub x hx).1.pos
    have hcop_rp : Nat.Coprime r p := by
      refine Nat.Coprime.prod_left fun x hx ↦ ?_
      refine (hs_sub x hx).1.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hxp : x = p := (Nat.prime_dvd_prime_iff_eq (hs_sub x hx).1 hp_pr).mp hdvd
      exact hp_notMem (hxp ▸ hx)
    have hprod_ins : (∏ x ∈ insert p s, x) = r * p := by
      rw [Finset.prod_insert hp_notMem, mul_comm]
    rw [Finset.prod_insert hp_notMem, hprod_ins,
      was_sum_coprime_range_mul_prime hr_pos hp_pr hcop_rp]
    have hp1_inv_nn : 0 ≤ ((p : ℝ) - 1)⁻¹ := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      exact inv_nonneg.mpr (by linarith)
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih hs_sub) hp1_inv_nn).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    exact was_montgomery_prime_dft_step hA_sub hp_pr (hA_sift hp_pr hp_Z hp_cop)
      ((b : ℝ) / (r : ℝ))

/-- `localSieveVariance` formulation of Montgomery's local squarefree DFT lower bound. -/
theorem localSieveVariance_ge_inv_totient_mul_sq
    {A : Finset ℤ} {M : ℤ} {N q d : ℕ} {Z : ℝ}
    (hA_sub : A ⊆ Finset.Ioc M (M + (N : ℤ)))
    (hA_sift : IsLocallySifted A q Z)
    (hd : d ∈ coprimeSqfreeSupport q Z) :
    ((Nat.totient d : ℝ)⁻¹) * ((A.card : ℝ) ^ 2) ≤ localSieveVariance A M N d := by
  rw [localSieveVariance_apply]
  exact montgomery_local_dft_lower_bound hA_sub hA_sift hd

/-! ### 3. Unconditional Weighted Arithmetic Large Sieve and Progression Prime Reduction -/

private lemma was_mvSieveDenom_pos (q : ℕ) {N Z : ℝ} (hN : 0 ≤ N) (hZ : 1 ≤ Z) :
    0 < mvSieveDenom q N Z := by
  rw [was_mvSieveDenom_eq]
  have h1_mem : 1 ∈ coprimeSqfreeSupport q Z := by
    rw [mem_coprimeSqfreeSupport_iff]
    exact ⟨⟨le_rfl, Nat.le_floor (by exact_mod_cast hZ)⟩, squarefree_one, Nat.coprime_one_left q⟩
  have hterm1 :
      0 < ((Nat.totient 1 : ℝ) * (N + (3 / 2 : ℝ) * ((1 : ℕ) : ℝ) * Z))⁻¹ := by
    rw [Nat.totient_one, Nat.cast_one, one_mul]
    exact inv_pos.mpr (by linarith)
  refine lt_of_lt_of_le hterm1 ?_
  refine Finset.single_le_sum
    (f := fun d : ℕ ↦ ((Nat.totient d : ℝ) * (N + (3 / 2 : ℝ) * (d : ℝ) * Z))⁻¹)
    (fun d hd ↦ ?_) h1_mem
  rw [mem_coprimeSqfreeSupport_iff] at hd
  have htot_nn : 0 ≤ (Nat.totient d : ℝ) := Nat.cast_nonneg _
  have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hden_nn : 0 ≤ (Nat.totient d : ℝ) * (N + (3 / 2 : ℝ) * (d : ℝ) * Z) :=
    mul_nonneg htot_nn (by nlinarith)
  exact inv_nonneg.mpr hden_nn

/-- Per-modulus Farey additive large sieve on `fareyPairs q Z` (Montgomery & Vaughan 1973,
Theorem 1 and §4): for every `q : ℕ`, `2 ≤ Z`, `M : ℤ`, `N : ℕ`, and `c : ℤ → ℂ`, combining
`fareyPoint_isPerIndexSpacedModOne` with `weighted_additive_large_sieve_mv` bounds the
`(N + (3 / 2) * (fareyPerModulusSpacing Z x)⁻¹)⁻¹`-weighted sum over `fareyPairs q Z` by
`∑_{n ∈ Ioc M (M + N)} ‖c n‖ ^ 2`. -/
theorem fareyPairs_weighted_additive_large_sieve
    (q : ℕ) {Z : ℝ} (hZ : 2 ≤ Z) (M : ℤ) (N : ℕ) (c : ℤ → ℂ) :
    ∑ x ∈ fareyPairs q Z,
        ((N : ℝ) + (3 / 2 : ℝ) * (fareyPerModulusSpacing Z x)⁻¹)⁻¹ *
          ‖sieveTrigPoly c M N (fareyPointFreq x)‖ ^ 2 ≤
      ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖c n‖ ^ 2 := by
  have hspaced := fareyPoint_isPerIndexSpacedModOne q hZ
  have hmv := weighted_additive_large_sieve_mv hspaced Finset.univ M N c
  have hcoe := Finset.sum_coe_sort (fareyPairs q Z) (fun x ↦
    ((N : ℝ) + (3 / 2 : ℝ) * (fareyPerModulusSpacing Z x)⁻¹)⁻¹ *
      ‖sieveTrigPoly c M N (fareyPointFreq x)‖ ^ 2)
  rw [← hcoe]
  exact hmv

/-- Quadratic form of the Montgomery–Vaughan weighted arithmetic large sieve (Montgomery & Vaughan
1973, Corollary 1): for any `A ⊆ Ioc M (M + N)` satisfying `IsLocallySifted A q Z` (`2 ≤ Z`),
`mvSieveDenom q N Z * (#A)^2 ≤ #A`. -/
theorem weighted_arithmetic_sieve_quad_le
    {q : ℕ} {M : ℤ} {N : ℕ} {Z : ℝ} (hZ : 2 ≤ Z)
    {A : Finset ℤ} (hA_sub : A ⊆ Finset.Ioc M (M + (N : ℤ)))
    (hA_sift : IsLocallySifted A q Z) :
    mvSieveDenom q (N : ℝ) Z * ((A.card : ℝ) ^ 2) ≤ (A.card : ℝ) := by
  set cA : ℤ → ℂ := fun n ↦ if n ∈ A then 1 else 0
  have hnorm_sum : ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖cA n‖ ^ 2 = (A.card : ℝ) := by
    have hterm : ∀ n : ℤ, ‖cA n‖ ^ 2 = if n ∈ A then (1 : ℝ) else 0 := fun n ↦ by
      dsimp only [cA]
      split_ifs
      · simp only [norm_one, one_pow]
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA_sub,
      Finset.sum_const, nsmul_one]
  calc mvSieveDenom q (N : ℝ) Z * ((A.card : ℝ) ^ 2)
      = ∑ d ∈ coprimeSqfreeSupport q Z,
          (((N : ℝ) + (3 / 2 : ℝ) * (d : ℝ) * Z)⁻¹ *
            (((Nat.totient d : ℝ)⁻¹) * ((A.card : ℝ) ^ 2))) := by
        rw [was_mvSieveDenom_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [mul_inv, mul_comm ((Nat.totient d : ℝ)⁻¹), mul_assoc]
    _ ≤ ∑ d ∈ coprimeSqfreeSupport q Z,
          (((N : ℝ) + (3 / 2 : ℝ) * (d : ℝ) * Z)⁻¹ *
            ∑ b ∈ (Finset.range d).filter (fun b ↦ Nat.Coprime b d),
              ‖sieveTrigPoly cA M N ((b : ℝ) / (d : ℝ))‖ ^ 2) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hw_nn : 0 ≤ ((N : ℝ) + (3 / 2 : ℝ) * (d : ℝ) * Z)⁻¹ := by
          have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          exact inv_nonneg.mpr (by nlinarith)
        exact mul_le_mul_of_nonneg_left
          (montgomery_local_dft_lower_bound hA_sub hA_sift hd) hw_nn
    _ = ∑ x ∈ fareyPairs q Z,
          ((N : ℝ) + (3 / 2 : ℝ) * (fareyPerModulusSpacing Z x)⁻¹)⁻¹ *
            ‖sieveTrigPoly cA M N (fareyPointFreq x)‖ ^ 2 := by
        rw [sum_fareyPairs]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [fareyPerModulusSpacing_apply, inv_inv, fareyPointFreq_apply]
        ring_nf
    _ ≤ ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖cA n‖ ^ 2 :=
        fareyPairs_weighted_additive_large_sieve q hZ M N cA
    _ = (A.card : ℝ) := hnorm_sum

/-- Cardinality upper bound of the Montgomery–Vaughan weighted arithmetic large sieve
(Montgomery & Vaughan 1973, Corollary 1): for any `A ⊆ Ioc M (M + N)` satisfying
`IsLocallySifted A q Z` (`2 ≤ Z`), `#A ≤ (mvSieveDenom q N Z)⁻¹`. -/
theorem weighted_arithmetic_large_sieve_card_le
    {q : ℕ} {M : ℤ} {N : ℕ} {Z : ℝ} (hZ : 2 ≤ Z)
    {A : Finset ℤ} (hA_sub : A ⊆ Finset.Ioc M (M + (N : ℤ)))
    (hA_sift : IsLocallySifted A q Z) :
    (A.card : ℝ) ≤ (mvSieveDenom q (N : ℝ) Z)⁻¹ := by
  have hquad := weighted_arithmetic_sieve_quad_le hZ hA_sub hA_sift
  have hdenom_pos : 0 < mvSieveDenom q (N : ℝ) Z :=
    was_mvSieveDenom_pos q (Nat.cast_nonneg N) (by linarith)
  rcases Nat.eq_zero_or_pos A.card with hcard0 | hcard_pos
  · rw [hcard0, Nat.cast_zero]
    exact inv_nonneg.mpr hdenom_pos.le
  · have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hcard_pos
    have hmul_one : mvSieveDenom q (N : ℝ) Z * (A.card : ℝ) ≤ 1 := by
      nlinarith
    have hinv := mul_le_mul_of_nonneg_left hmul_one (inv_nonneg.mpr hdenom_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hdenom_pos.ne', one_mul, mul_one] at hinv

/-- Unconditional small-prime bound in any arithmetic progression: for every `q, a : ℕ` and
`0 ≤ Z`, `#((Icc 1 ⌊Z⌋₊).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q])) ≤ ⌊Z / 2⌋₊ + 1`. -/
theorem small_primes_prog_card_le (q a : ℕ) {Z : ℝ} (hZ : 0 ≤ Z) :
    ((Finset.Icc 1 ⌊Z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])).card ≤
      ⌊Z / 2⌋₊ + 1 := by
  set K : ℕ := ⌊Z⌋₊
  have hsub_all :
      (Finset.Icc 1 K).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q]) ⊆
        insert 2 ((Finset.Icc 3 K).filter (fun p : ℕ ↦ ¬ 2 ∣ p)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨_, hp_le⟩, hp_pr, _⟩ := hp
    rcases eq_or_lt_of_le hp_pr.two_le with rfl | hp_gt2
    · exact Finset.mem_insert_self 2 _
    · refine Finset.mem_insert_of_mem ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_gt2, hp_le⟩, ?_⟩
      intro hdvd2
      have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp hdvd2
      omega
  have hodd_card :
      ((Finset.Icc 3 K).filter (fun p : ℕ ↦ ¬ 2 ∣ p)).card ≤ K / 2 := by
    have hrng : (Finset.range (K / 2)).card = K / 2 := Finset.card_range (K / 2)
    rw [← hrng]
    refine Finset.card_le_card_of_injOn (fun p : ℕ ↦ (p - 3) / 2) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range,
        Nat.dvd_iff_mod_eq_zero] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
        Nat.dvd_iff_mod_eq_zero] at hp₁ hp₂
      dsimp only at heq
      omega
  have hhalf_le : K / 2 ≤ ⌊Z / 2⌋₊ := by
    refine Nat.le_floor ?_
    have hK_le : (K : ℝ) ≤ Z := Nat.floor_le hZ
    have h2 : 2 * ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Nat.mul_div_le K 2
    linarith
  calc ((Finset.Icc 1 K).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])).card
      ≤ (insert 2 ((Finset.Icc 3 K).filter (fun p : ℕ ↦ ¬ 2 ∣ p))).card :=
        Finset.card_le_card hsub_all
    _ ≤ ((Finset.Icc 3 K).filter (fun p : ℕ ↦ ¬ 2 ∣ p)).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ K / 2 + 1 := Nat.add_le_add_right hodd_card 1
    _ ≤ ⌊Z / 2⌋₊ + 1 := Nat.add_le_add_right hhalf_le 1

/-- Real-valued small-prime bound: for `0 ≤ Z`, at most `Z / 2 + 1` primes `p ≤ Z` lie in the
residue class `p ≡ a [MOD q]`. -/
theorem small_primes_prog_card_le_real (q a : ℕ) {Z : ℝ} (hZ : 0 ≤ Z) :
    (((Finset.Icc 1 ⌊Z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])).card : ℝ) ≤
      Z / 2 + 1 := by
  have hnat :
      (((Finset.Icc 1 ⌊Z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])).card : ℝ) ≤
        ((⌊Z / 2⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast small_primes_prog_card_le q a hZ
  have hfl : (⌊Z / 2⌋₊ : ℝ) ≤ Z / 2 := Nat.floor_le (by linarith)
  push_cast at hnat
  linarith

/-- Progression prime-sifting reduction on `(x, x + y]`: for `1 ≤ q`, `0 ≤ x`, `0 ≤ y`, and any
truncation level `Z`, primes `p ∈ (x, x + y]` with `p ≡ a [MOD q]` and `p > ⌊Z⌋₊` inject via
`p ↦ ⌊p / q⌋` into a locally sifted subset `A ⊆ Ioc M (M + N)` of length
`N = ⌊y / q⌋₊ + 1` at `M = ⌊(x - (a % q)) / q⌋`. -/
theorem progression_primes_sifted_reduction
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {x y Z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ A : Finset ℤ,
      A ⊆ Finset.Ioc ⌊(x - ((a % q : ℕ) : ℝ)) / (q : ℝ)⌋
            (⌊(x - ((a % q : ℕ) : ℝ)) / (q : ℝ)⌋ + ((⌊y / (q : ℝ)⌋₊ + 1 : ℕ) : ℤ)) ∧
        IsLocallySifted A q Z ∧
        primeCountInterval q a x y ≤
          ((Finset.Icc 1 ⌊Z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])).card +
            A.card := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  set a₀ : ℕ := a % q
  set M : ℤ := ⌊(x - (a₀ : ℝ)) / (q : ℝ)⌋
  set N : ℕ := ⌊y / (q : ℝ)⌋₊ + 1
  set P_hi : Finset ℕ := (Finset.Icc 1 ⌊x + y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])
  set P_lo : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])
  set P_diff : Finset ℕ := P_hi \ P_lo
  set P_large : Finset ℕ := P_diff.filter (fun p : ℕ ↦ ¬ p ≤ ⌊Z⌋₊)
  set A : Finset ℤ :=
    (Finset.Ioc M (M + (N : ℤ))).filter
      (fun m : ℤ ↦ ∃ p ∈ P_large, (p : ℤ) = (q : ℤ) * m + (a₀ : ℤ))
  refine ⟨A, Finset.filter_subset _ _, ?_, ?_⟩
  · rw [was_isLocallySifted_iff]
    intro ℓ hℓ hℓZ hcop_ℓq
    have hℓ_nz : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have hq_unit : IsUnit (q : ZMod ℓ) :=
      (ZMod.isUnit_iff_coprime q ℓ).mpr hcop_ℓq.symm
    refine ⟨-((a₀ : ℕ) : ZMod ℓ) * (q : ZMod ℓ)⁻¹, fun m hm hm_eq ↦ ?_⟩
    obtain ⟨_, p, hp_large, hp_eq⟩ := Finset.mem_filter.mp hm
    obtain ⟨hp_diff, hp_gtZ⟩ := Finset.mem_filter.mp hp_large
    have hp_pr : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp_diff).1).2.1
    have hp_zmod : (p : ZMod ℓ) = 0 := by
      have hcast : ((p : ℤ) : ZMod ℓ) = (q : ZMod ℓ) * (m : ZMod ℓ) + (a₀ : ZMod ℓ) := by
        rw [hp_eq]
        push_cast
        rfl
      rw [Int.cast_natCast] at hcast
      rw [hcast, hm_eq]
      have hring :
          (q : ZMod ℓ) * (-(a₀ : ZMod ℓ) * (q : ZMod ℓ)⁻¹) + (a₀ : ZMod ℓ) =
            -((a₀ : ZMod ℓ) * ((q : ZMod ℓ)⁻¹ * (q : ZMod ℓ))) + (a₀ : ZMod ℓ) := by
        ring
      rw [hring, ZMod.inv_mul_of_unit _ hq_unit, mul_one, neg_add_cancel]
    have hℓ_dvd_p : ℓ ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).mp hp_zmod
    have hℓ_eq_p : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp_pr).mp hℓ_dvd_p
    exact hp_gtZ (hℓ_eq_p ▸ Nat.le_floor hℓZ)
  · have hsub_lo_hi : P_lo ⊆ P_hi :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
    have hint_eq : primeCountInterval q a x y = P_diff.card := by
      rw [was_primeCountInterval_eq, was_primeCountProg_eq, was_primeCountProg_eq]
      dsimp only [P_diff, P_hi, P_lo]
      rw [← Finset.card_sdiff_of_subset hsub_lo_hi]
    rw [hint_eq]
    have hsplit :
        P_diff.card =
          (P_diff.filter (fun p : ℕ ↦ p ≤ ⌊Z⌋₊)).card + P_large.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    rw [hsplit]
    have hsmall_sub :
        P_diff.filter (fun p : ℕ ↦ p ≤ ⌊Z⌋₊) ≤
          (Finset.Icc 1 ⌊Z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q]) := by
      intro p hp
      obtain ⟨hp_diff, hp_leZ⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_Icc, hp_pr, hp_mod⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp_diff).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp_Icc).1, hp_leZ⟩,
        hp_pr, hp_mod⟩
    have hdecomp : ∀ p ∈ P_large, p = q * (p / q) + a₀ := fun p hp ↦ by
      obtain ⟨hp_diff, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, _, hp_mod⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp_diff).1
      have hmod_eq : p % q = a₀ := hp_mod
      have hdiv := Nat.div_add_mod p q
      rw [hmod_eq] at hdiv
      exact hdiv.symm
    have hlarge_le : P_large.card ≤ A.card := by
      refine Finset.card_le_card_of_injOn (fun p : ℕ ↦ ((p / q : ℕ) : ℤ)) ?_ ?_
      · intro p hp
        have hp_eq := hdecomp p hp
        obtain ⟨hp_hi, hp_nlo⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1
        obtain ⟨hp_Icc, hp_pr, hp_mod⟩ := Finset.mem_filter.mp hp_hi
        rw [Finset.mem_Icc] at hp_Icc
        have hp_gt_x : x < (p : ℝ) := by
          by_contra! hle
          exact hp_nlo (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hp_Icc.1, Nat.le_floor hle⟩, hp_pr, hp_mod⟩)
        have hp_le_xy : (p : ℝ) ≤ x + y :=
          (Nat.cast_le.mpr hp_Icc.2).trans (Nat.floor_le (by linarith))
        set m : ℕ := p / q
        have hpR : (p : ℝ) = (q : ℝ) * (m : ℝ) + (a₀ : ℝ) := by
          exact_mod_cast hp_eq
        have hm_gt : M < (m : ℤ) := by
          refine Int.floor_lt.mpr ?_
          have hlt : (x - (a₀ : ℝ)) / (q : ℝ) < (m : ℝ) :=
            (div_lt_iff₀ hqR_pos).mpr (by linarith)
          exact_mod_cast hlt
        have hm_le : (m : ℤ) ≤ M + (N : ℤ) := by
          have hmR_le : (m : ℝ) ≤ (x - (a₀ : ℝ)) / (q : ℝ) + y / (q : ℝ) := by
            rw [← add_div, show x - (a₀ : ℝ) + y = x + y - (a₀ : ℝ) by ring,
              le_div_iff₀ hqR_pos]
            linarith
          have hM_lt : (x - (a₀ : ℝ)) / (q : ℝ) < (M : ℝ) + 1 :=
            Int.lt_floor_add_one _
          have hN_lt : y / (q : ℝ) < (⌊y / (q : ℝ)⌋₊ : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hm_lt_R : ((m : ℤ) : ℝ) < ((M + (N : ℤ) + 1 : ℤ) : ℝ) := by
            dsimp only [N]
            push_cast
            linarith
          have hm_lt_Z : (m : ℤ) < M + (N : ℤ) + 1 := Int.cast_lt.mp hm_lt_R
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm_gt, hm_le⟩, p, hp, ?_⟩
        dsimp only [m]
        exact_mod_cast hp_eq
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := hdecomp p₁ hp₁
        have h2 := hdecomp p₂ hp₂
        have hdiv_eq : p₁ / q = p₂ / q := Int.ofNat.inj heq
        rw [h1, h2, hdiv_eq]
    exact Nat.add_le_add (Finset.card_le_card hsmall_sub) hlarge_le

/-- Real-valued progression prime decomposition: for `1 ≤ q`, `0 ≤ x`, `0 ≤ y`, and `2 ≤ Z`,
`primeCountInterval q a x y ≤ Z / 2 + 1 + #A` for some locally sifted subset `A` of an interval
of length `⌊y / q⌋₊ + 1`. -/
theorem primeCountInterval_le_half_Z_add_sifted
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {x y Z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hZ : 2 ≤ Z) :
    ∃ A : Finset ℤ,
      A ⊆ Finset.Ioc ⌊(x - ((a % q : ℕ) : ℝ)) / (q : ℝ)⌋
            (⌊(x - ((a % q : ℕ) : ℝ)) / (q : ℝ)⌋ + ((⌊y / (q : ℝ)⌋₊ + 1 : ℕ) : ℤ)) ∧
        IsLocallySifted A q Z ∧
        (primeCountInterval q a x y : ℝ) ≤ Z / 2 + 1 + (A.card : ℝ) := by
  obtain ⟨A, hA_sub, hA_sift, hcard⟩ :=
    progression_primes_sifted_reduction (Z := Z) hq a hx hy
  refine ⟨A, hA_sub, hA_sift, ?_⟩
  have hcard_R :
      (primeCountInterval q a x y : ℝ) ≤
        (((Finset.Icc 1 ⌊Z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])).card : ℝ) +
          (A.card : ℝ) := by
    exact_mod_cast hcard
  have hsmall := small_primes_prog_card_le_real q a (by linarith : 0 ≤ Z)
  linarith

/-- Unconditional sifted progression upper bound (Montgomery & Vaughan 1973, §4): for `1 ≤ q`,
`0 ≤ x`, `0 ≤ y`, and `2 ≤ Z`, combining `primeCountInterval_le_half_Z_add_sifted` with
`weighted_arithmetic_large_sieve_card_le` yields
`(primeCountInterval q a x y : ℝ) ≤ Z / 2 + 1 + (mvSieveDenom q (⌊y / q⌋₊ + 1) Z)⁻¹`. -/
theorem primeCountInterval_le_half_Z_add_inv_mvSieveDenom
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {x y Z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hZ : 2 ≤ Z) :
    (primeCountInterval q a x y : ℝ) ≤
      Z / 2 + 1 + (mvSieveDenom q ((⌊y / (q : ℝ)⌋₊ + 1 : ℕ) : ℝ) Z)⁻¹ := by
  obtain ⟨A, hA_sub, hA_sift, hcount⟩ :=
    primeCountInterval_le_half_Z_add_sifted hq a hx hy hZ
  have hA_le := weighted_arithmetic_large_sieve_card_le hZ hA_sub hA_sift
  linarith

/-! ### 4. Sharpness: Necessity of the Local Sifting Hypothesis -/

private lemma was_coprimeSqfreeSupport_one_two :
    coprimeSqfreeSupport 1 2 = {1, 2} := by
  ext d
  rw [mem_coprimeSqfreeSupport_iff]
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hfl]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd1, hd2⟩, _, _⟩
    omega
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, by omega⟩, squarefree_one, Nat.coprime_one_left 1⟩
    · exact ⟨⟨by omega, le_rfl⟩, Nat.prime_two.squarefree, Nat.coprime_one_right 2⟩

private lemma was_mvSieveDenom_one_two (N : ℝ) :
    mvSieveDenom 1 N 2 = (N + 3)⁻¹ + (N + 6)⁻¹ := by
  rw [was_mvSieveDenom_eq, was_coprimeSqfreeSupport_one_two]
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have htot1 : Nat.totient 1 = 1 := Nat.totient_one
  have htot2 : Nat.totient 2 = 1 := Nat.totient_prime Nat.prime_two
  rw [htot1, htot2]
  push_cast
  ring_nf

/-- Sharpness of `IsLocallySifted` across all interval lengths `N ≥ 5` at `q = 1, Z = 2`: the
unsifted full interval `Ioc 0 N` satisfies `¬ IsLocallySifted (Ioc 0 N) 1 2` and strictly exceeds
`(mvSieveDenom 1 N 2)⁻¹`. -/
theorem unsifted_interval_card_gt_inv_mvSieveDenom {N : ℕ} (hN : 5 ≤ N) :
    ¬ IsLocallySifted (Finset.Ioc 0 (N : ℤ)) 1 2 ∧
      (mvSieveDenom 1 (N : ℝ) 2)⁻¹ < ((Finset.Ioc 0 (N : ℤ)).card : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [was_isLocallySifted_iff]
    intro hsift
    obtain ⟨r, hr⟩ := hsift Nat.prime_two (by norm_num) (Nat.coprime_one_right 2)
    have h1_mem : (1 : ℤ) ∈ Finset.Ioc 0 (N : ℤ) := by
      rw [Finset.mem_Ioc]
      omega
    have h2_mem : (2 : ℤ) ∈ Finset.Ioc 0 (N : ℤ) := by
      rw [Finset.mem_Ioc]
      omega
    have hr_lt : r.val < 2 := ZMod.val_lt r
    rcases (by omega : r.val = 0 ∨ r.val = 1) with hr0 | hr1
    · refine hr 2 h2_mem ?_
      rw [← ZMod.natCast_zmod_val r, hr0]
      decide
    · refine hr 1 h1_mem ?_
      rw [← ZMod.natCast_zmod_val r, hr1]
      decide
  · have hcard : (Finset.Ioc 0 (N : ℤ)).card = N := by
      simp only [Int.card_Ioc, sub_zero, Int.toNat_natCast]
    rw [hcard, was_mvSieveDenom_one_two]
    have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h3_pos : 0 < (N : ℝ) + 3 := by linarith
    have h6_pos : 0 < (N : ℝ) + 6 := by linarith
    have hsum_eq :
        ((N : ℝ) + 3)⁻¹ + ((N : ℝ) + 6)⁻¹ =
          (2 * (N : ℝ) + 9) / (((N : ℝ) + 3) * ((N : ℝ) + 6)) := by
      field_simp [h3_pos.ne', h6_pos.ne']
      ring
    rw [hsum_eq, inv_div]
    exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)

/-- Explicit numerical sharpness witness at `N = 20, Z = 2`: `mvSieveDenom 1 20 2 = 49 / 598` and
`(mvSieveDenom 1 20 2)⁻¹ = 598 / 49 < 20 = #(Ioc 0 20)`. -/
theorem unsifted_twenty_gt_inv_mvSieveDenom :
    mvSieveDenom 1 20 2 = 49 / 598 ∧
      (mvSieveDenom 1 20 2)⁻¹ < ((Finset.Ioc (0 : ℤ) 20).card : ℝ) := by
  refine ⟨?_, (unsifted_interval_card_gt_inv_mvSieveDenom (by decide : 5 ≤ 20)).2⟩
  rw [was_mvSieveDenom_one_two]
  norm_num

end PaperLib.NumberTheory.Sieve.ProgressionSieve
