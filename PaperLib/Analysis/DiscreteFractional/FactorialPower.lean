module

public import PaperLib.Algebra.Polynomial.FiniteDifference
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Falling and Rising Factorial Powers, Discrete Rays, and Ray Sums

This module develops foundational infrastructure for discrete fractional calculus on unit-stepped
real rays:

1. **Real falling and rising factorial powers (`Real.fallingPow`, `Real.risingPow`)**: defined as
   ratios of real Gamma values, with evaluation at zero and one away from poles, reflection
   identities between rising and falling powers, identifications with generalized multiset
   coefficients `Ring.multichoose`, a general Chu--Vandermonde identity for `Ring.multichoose`
   over binomial commutative rings, and Gamma-ratio Chu--Vandermonde convolutions.
2. **Discrete rays and finite ray sums (`DiscreteFractional.discreteRay`,
   `DiscreteFractional.raySum`)**: unit-stepped forward rays `x₀ + ℕ`, finite ray sums over
   `[a, b] ∩ (a + ℕ)`, shift and boundary-peeling identities, telescoping laws for `backwardDiff 1`
   and `fwdDiff 1`, fundamental theorem identities for ray sums, shift bridges between iterated
   forward and backward differences, and the backward discrete Leibniz rule for parameter-dependent
   ray sums.

## Main declarations

* `Real.fallingPow`, `Real.risingPow`, `Real.fallingPow_def`, `Real.risingPow_def`,
  `Real.fallingPow_zero`, `Real.risingPow_zero`, `Real.fallingPow_one`, `Real.risingPow_one`,
  `Real.risingPow_eq_fallingPow`, `Real.fallingPow_eq_risingPow`: real factorial power functions
  and basic identities.
* `Real.risingPow_natCast_sub_one_div_Gamma`, `Real.fallingPow_add_natCast_div_Gamma`: bridges
  from normalized Gamma-ratio factorial powers to `Ring.multichoose`.
* `Ring.multichoose_add`, `Ring.multichoose_add_eq_sum_range`: Chu--Vandermonde identity for
  `Ring.multichoose` over commutative binomial rings.
* `Real.sum_risingPow_div_Gamma_mul`, `Real.sum_fallingPow_div_Gamma_mul`: Gamma-ratio
  Chu--Vandermonde convolution identities.
* `DiscreteFractional.discreteRay`, `DiscreteFractional.discreteRay_def`,
  `DiscreteFractional.mem_discreteRay_iff`, `DiscreteFractional.self_mem_discreteRay`,
  `DiscreteFractional.add_natCast_mem_discreteRay`, `DiscreteFractional.add_one_mem_discreteRay`,
  `DiscreteFractional.sub_one_mem_discreteRay_of_mem_succ`,
  `DiscreteFractional.discreteRay_add_one_subset`,
  `DiscreteFractional.discreteRay_add_natCast_subset`,
  `DiscreteFractional.add_mem_discreteRay_add_iff`,
  `DiscreteFractional.sub_mem_discreteRay_iff`,
  `DiscreteFractional.eq_add_natCast_of_mem_discreteRay`,
  `DiscreteFractional.le_of_mem_discreteRay`: unit-stepped discrete time-scale rays.
* `DiscreteFractional.raySum`, `DiscreteFractional.raySum_def`, `DiscreteFractional.raySum_of_le`,
  `DiscreteFractional.raySum_of_lt`, `DiscreteFractional.raySum_self`,
  `DiscreteFractional.raySum_congr`, `DiscreteFractional.raySum_zero`,
  `DiscreteFractional.raySum_add`, `DiscreteFractional.raySum_sub`,
  `DiscreteFractional.raySum_neg`, `DiscreteFractional.raySum_smul`,
  `DiscreteFractional.raySum_const_mul`, `DiscreteFractional.raySum_mul_const`,
  `DiscreteFractional.raySum_add_natCast`, `DiscreteFractional.raySum_shift`,
  `DiscreteFractional.raySum_add_one_sub`, `DiscreteFractional.raySum_sub_pred`: finite ray sums
  and linearity/boundary API.
* `DiscreteFractional.raySum_backwardDiff_eq_sub`, `DiscreteFractional.raySum_fwdDiff_eq_sub`,
  `DiscreteFractional.backwardDiff_raySum_eq_self`, `DiscreteFractional.fwdDiff_raySum_eq_self`,
  `DiscreteFractional.fwdDiff_iter_sub_eq_backwardDiff_iter`,
  `DiscreteFractional.fwdDiff_iter_eq_backwardDiff_iter_add`,
  `DiscreteFractional.backwardDiff_raySum_leibniz`: telescoping, fundamental difference-sum
  identities, iterated difference bridges, and the backward discrete Leibniz rule.
* `Real.risingPow_one_half_eq`, `Real.risingPow_zero_eq_zero`, `Real.fallingPow_neg_one_zero`,
  `DiscreteFractional.raySum_backwardDiff_sq_witness`,
  `DiscreteFractional.raySum_backwardDiff_off_ray_ne`,
  `DiscreteFractional.backwardDiff_raySum_zero_ne`: positive evaluation witnesses, pole behavior,
  and off-ray failure witnesses.
-/

@[expose] public section

namespace Real

/-- Real falling factorial power `x^{(α)} = Γ(x + 1) / Γ(x + 1 - α)` (following Mathlib's
convention `Real.Gamma (-n) = 0` at nonpositive integers). -/
noncomputable def fallingPow (x α : ℝ) : ℝ :=
  Real.Gamma (x + 1) / Real.Gamma (x + 1 - α)

/-- Real rising factorial power `x^{\overline{α}} = Γ(x + α) / Γ(x)` (following Mathlib's
convention `Real.Gamma (-n) = 0` at nonpositive integers). -/
noncomputable def risingPow (x α : ℝ) : ℝ :=
  Real.Gamma (x + α) / Real.Gamma x

/-- Unfolding identity for `Real.fallingPow`. -/
theorem fallingPow_def (x α : ℝ) :
    fallingPow x α = Real.Gamma (x + 1) / Real.Gamma (x + 1 - α) :=
  rfl

/-- Unfolding identity for `Real.risingPow`. -/
theorem risingPow_def (x α : ℝ) :
    risingPow x α = Real.Gamma (x + α) / Real.Gamma x :=
  rfl

/-- Zero-order falling factorial power equals `1` away from poles of `Γ(x + 1)`. -/
@[simp, grind =]
theorem fallingPow_zero (x : ℝ) (hx : Real.Gamma (x + 1) ≠ 0) : fallingPow x 0 = 1 := by
  rw [fallingPow_def, sub_zero, div_self hx]

/-- Zero-order rising factorial power equals `1` away from poles of `Γ(x)`. -/
@[simp, grind =]
theorem risingPow_zero (x : ℝ) (hx : Real.Gamma x ≠ 0) : risingPow x 0 = 1 := by
  rw [risingPow_def, add_zero, div_self hx]

/-- First-order falling factorial power equals `x` away from poles of `Γ(x)`. -/
theorem fallingPow_one (x : ℝ) (hx : Real.Gamma x ≠ 0) : fallingPow x 1 = x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ Real.Gamma_zero)
  rw [fallingPow_def, add_sub_cancel_right, Real.Gamma_add_one hx0, mul_div_cancel_right₀ _ hx]

/-- First-order rising factorial power equals `x` away from poles of `Γ(x)`. -/
theorem risingPow_one (x : ℝ) (hx : Real.Gamma x ≠ 0) : risingPow x 1 = x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ Real.Gamma_zero)
  rw [risingPow_def, Real.Gamma_add_one hx0, mul_div_cancel_right₀ _ hx]

/-- Conversion from rising to falling factorial powers: `x^{\overline{α}} = (x + α - 1)^{(α)}`. -/
theorem risingPow_eq_fallingPow (x α : ℝ) : risingPow x α = fallingPow (x + α - 1) α := by
  rw [risingPow_def, fallingPow_def]
  ring_nf

/-- Conversion from falling to rising factorial powers: `x^{(α)} = (x - α + 1)^{\overline{α}}`. -/
theorem fallingPow_eq_risingPow (x α : ℝ) : fallingPow x α = risingPow (x - α + 1) α := by
  rw [fallingPow_def, risingPow_def]
  ring_nf

/-- Normalized rising factorial power at integer base `n + 1` agrees with `Ring.multichoose γ n`
whenever `Γ(γ) ≠ 0`. -/
theorem risingPow_natCast_sub_one_div_Gamma {γ : ℝ} (hγ : Real.Gamma γ ≠ 0) (n : ℕ) :
    risingPow ((n : ℝ) + 1) (γ - 1) / Real.Gamma γ = Ring.multichoose γ n := by
  have hne : ∀ k : ℕ, γ ≠ -(k : ℝ) := by
    intro k hk
    exact hγ ((Real.Gamma_eq_zero_iff γ).mpr ⟨k, hk⟩)
  have hPoch : Real.Gamma (γ + (n : ℝ)) / Real.Gamma γ = (ascPochhammer ℝ n).eval γ :=
    Real.Gamma_add_nat_div_Gamma_eq γ hne
  have hmult := Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hmult
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [risingPow_def, show ((n : ℝ) + 1) + (γ - 1) = γ + (n : ℝ) by ring,
    Real.Gamma_nat_eq_factorial, div_div, mul_comm (n.factorial : ℝ), ← div_div, hPoch, ← hmult,
    mul_div_cancel_left₀ _ hfac]

/-- Normalized falling factorial power at `μ + n` agrees with `Ring.multichoose (μ + 1) n`
whenever `Γ(μ + 1) ≠ 0`. -/
theorem fallingPow_add_natCast_div_Gamma {μ : ℝ} (hμ : Real.Gamma (μ + 1) ≠ 0) (n : ℕ) :
    fallingPow (μ + n) μ / Real.Gamma (μ + 1) = Ring.multichoose (μ + 1) n := by
  rw [fallingPow_eq_risingPow, show μ + n - μ + 1 = (n : ℝ) + 1 by ring]
  simpa using risingPow_natCast_sub_one_div_Gamma hμ n

end Real

namespace Ring

/-- **Chu--Vandermonde identity for `Ring.multichoose`** in antidiagonal form over any commutative
binomial ring. -/
theorem multichoose_add {R : Type*} [CommRing R] [BinomialRing R] (a b : R) (k : ℕ) :
    Ring.multichoose (a + b) k =
      ∑ ij ∈ Finset.antidiagonal k, Ring.multichoose a ij.1 * Ring.multichoose b ij.2 := by
  have hch : Ring.choose (-(a + b)) k =
      ∑ ij ∈ Finset.antidiagonal k, Ring.choose (-a) ij.1 * Ring.choose (-b) ij.2 := by
    rw [neg_add, Ring.add_choose_eq k (Commute.all (-a) (-b))]
  rw [Ring.choose_neg'] at hch
  have hrhs : (∑ ij ∈ Finset.antidiagonal k, Ring.choose (-a) ij.1 * Ring.choose (-b) ij.2) =
      Int.negOnePow k •
        ∑ ij ∈ Finset.antidiagonal k, Ring.multichoose a ij.1 * Ring.multichoose b ij.2 := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Ring.choose_neg', Ring.choose_neg', smul_mul_smul_comm, ← Int.negOnePow_add,
      ← Nat.cast_add, Finset.mem_antidiagonal.mp hij]
  rw [hrhs] at hch
  simpa only [inv_smul_smul] using congrArg ((Int.negOnePow k)⁻¹ • ·) hch

/-- **Chu--Vandermonde identity for `Ring.multichoose`** in range-sum form over any commutative
binomial ring. -/
theorem multichoose_add_eq_sum_range {R : Type*} [CommRing R] [BinomialRing R] (a b : R) (k : ℕ) :
    Ring.multichoose (a + b) k =
      ∑ i ∈ Finset.range (k + 1), Ring.multichoose a i * Ring.multichoose b (k - i) := by
  rw [multichoose_add]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ Ring.multichoose a i * Ring.multichoose b j) k

end Ring

namespace Real

/-- Gamma-ratio Chu--Vandermonde convolution for rising factorial powers. -/
theorem sum_risingPow_div_Gamma_mul {a b : ℝ} (ha : Real.Gamma a ≠ 0) (hb : Real.Gamma b ≠ 0)
    (hab : Real.Gamma (a + b) ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (risingPow ((n - j : ℕ) + 1 : ℝ) (a - 1) / Real.Gamma a) *
          (risingPow ((j : ℝ) + 1) (b - 1) / Real.Gamma b) =
      risingPow ((n : ℝ) + 1) (a + b - 1) / Real.Gamma (a + b) := by
  have hsum : ∑ j ∈ Finset.range (n + 1),
      (risingPow ((n - j : ℕ) + 1 : ℝ) (a - 1) / Real.Gamma a) *
        (risingPow ((j : ℝ) + 1) (b - 1) / Real.Gamma b) =
      ∑ j ∈ Finset.range (n + 1), Ring.multichoose b j * Ring.multichoose a (n - j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : risingPow ((n - j : ℕ) + 1 : ℝ) (a - 1) / Real.Gamma a =
        Ring.multichoose a (n - j) := by
      simpa [Nat.cast_add, Nat.cast_one] using risingPow_natCast_sub_one_div_Gamma ha (n - j)
    have h2 : risingPow ((j : ℝ) + 1) (b - 1) / Real.Gamma b = Ring.multichoose b j :=
      risingPow_natCast_sub_one_div_Gamma hb j
    rw [h1, h2, mul_comm]
  rw [hsum, ← Ring.multichoose_add_eq_sum_range b a n, add_comm b a,
    risingPow_natCast_sub_one_div_Gamma hab n]

/-- Gamma-ratio Chu--Vandermonde convolution for falling factorial powers. -/
theorem sum_fallingPow_div_Gamma_mul {α μ : ℝ} (hα : Real.Gamma α ≠ 0)
    (hμ : Real.Gamma (μ + 1) ≠ 0) (hαμ : Real.Gamma (μ + 1 + α) ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (fallingPow ((n - j : ℕ) + α - 1) (α - 1) / Real.Gamma α) *
          (fallingPow (μ + j) μ / Real.Gamma (μ + 1)) =
      fallingPow (μ + α + n) (α + μ) / Real.Gamma (μ + 1 + α) := by
  have hsum : ∑ j ∈ Finset.range (n + 1),
      (fallingPow ((n - j : ℕ) + α - 1) (α - 1) / Real.Gamma α) *
        (fallingPow (μ + j) μ / Real.Gamma (μ + 1)) =
      ∑ j ∈ Finset.range (n + 1), Ring.multichoose (μ + 1) j * Ring.multichoose α (n - j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : fallingPow ((n - j : ℕ) + α - 1) (α - 1) / Real.Gamma α =
        Ring.multichoose α (n - j) := by
      rw [fallingPow_eq_risingPow, show ((n - j : ℕ) : ℝ) + α - 1 - (α - 1) + 1 =
        ((n - j : ℕ) : ℝ) + 1 by ring]
      exact risingPow_natCast_sub_one_div_Gamma hα (n - j)
    have h2 : fallingPow (μ + j) μ / Real.Gamma (μ + 1) = Ring.multichoose (μ + 1) j :=
      fallingPow_add_natCast_div_Gamma hμ j
    rw [h1, h2, mul_comm]
  have hαμ' : Real.Gamma (α + μ + 1) ≠ 0 := by
    simpa [add_comm, add_left_comm, add_assoc] using hαμ
  rw [hsum, ← Ring.multichoose_add_eq_sum_range (μ + 1) α n,
    show μ + 1 + α = α + μ + 1 by ring, ← fallingPow_add_natCast_div_Gamma hαμ' n,
    show α + μ + (n : ℝ) = μ + α + (n : ℝ) by ring,
    show α + μ + 1 = μ + 1 + α by ring]

/-- Positive half-integer witness: `(1 / 2)^{\overline{2}} = 3 / 4`. -/
theorem risingPow_one_half_eq : risingPow (1 / 2 : ℝ) 2 = 3 / 4 := by
  have h1 : Real.Gamma (1 / 2 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have h32 : (3 / 2 : ℝ) ≠ 0 := by norm_num
  rw [risingPow_def, show (1 / 2 : ℝ) + 2 = (3 / 2 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one h32, show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one h12]
  field_simp [h1]
  norm_num

/-- Pole behavior at zero: `0^{\overline{α}} = 0` for every real `α` under Mathlib's totalized
Gamma convention `Γ(0) = 0`, showing that `Real.Gamma x ≠ 0` is essential in `risingPow_zero`. -/
theorem risingPow_zero_eq_zero (α : ℝ) : risingPow 0 α = 0 := by
  rw [risingPow_def, Real.Gamma_zero, div_zero]

/-- Pole behavior at `-1` for falling factorial powers: `(-1)^{(0)} = 0 ≠ 1`, showing that
`Real.Gamma (x + 1) ≠ 0` is essential in `fallingPow_zero`. -/
theorem fallingPow_neg_one_zero : fallingPow (-1) 0 = 0 := by
  rw [fallingPow_def, sub_zero, neg_add_cancel, Real.Gamma_zero, div_zero]

end Real

namespace DiscreteFractional

section DiscreteRay

/-- Unit-stepped forward discrete time-scale ray `{x₀, x₀ + 1, x₀ + 2, ...}` based at `x₀`. -/
def discreteRay (x₀ : ℝ) : Set ℝ :=
  Set.range (fun n : ℕ ↦ x₀ + (n : ℝ))

/-- Unfolding identity for `DiscreteFractional.discreteRay`. -/
lemma discreteRay_def (x₀ : ℝ) :
    discreteRay x₀ = Set.range (fun n : ℕ ↦ x₀ + (n : ℝ)) :=
  rfl

/-- Membership characterization for `DiscreteFractional.discreteRay`. -/
@[simp, grind =]
lemma mem_discreteRay_iff (x₀ x : ℝ) :
    x ∈ discreteRay x₀ ↔ ∃ n : ℕ, x₀ + (n : ℝ) = x :=
  Iff.rfl

/-- Every base point `x₀` belongs to `discreteRay x₀`. -/
lemma self_mem_discreteRay (x₀ : ℝ) : x₀ ∈ discreteRay x₀ :=
  ⟨0, by simp⟩

/-- Adding a natural number keeps a point inside `discreteRay x₀`. -/
lemma add_natCast_mem_discreteRay (x₀ : ℝ) (n : ℕ) : x₀ + (n : ℝ) ∈ discreteRay x₀ :=
  ⟨n, rfl⟩

/-- Stepping forward by `1` preserves membership in `discreteRay x₀`. -/
lemma add_one_mem_discreteRay {x₀ x : ℝ} (hx : x ∈ discreteRay x₀) :
    x + 1 ∈ discreteRay x₀ := by
  obtain ⟨n, rfl⟩ := hx
  exact ⟨n + 1, by push_cast; ring⟩

/-- Stepping backward by `1` from `discreteRay (x₀ + 1)` lands in `discreteRay x₀`. -/
lemma sub_one_mem_discreteRay_of_mem_succ {x₀ x : ℝ} (hx : x ∈ discreteRay (x₀ + 1)) :
    x - 1 ∈ discreteRay x₀ := by
  obtain ⟨n, rfl⟩ := hx
  exact ⟨n, by ring⟩

/-- The shifted ray `discreteRay (x₀ + 1)` is a subset of `discreteRay x₀`. -/
lemma discreteRay_add_one_subset (x₀ : ℝ) : discreteRay (x₀ + 1) ⊆ discreteRay x₀ := by
  rintro x ⟨n, rfl⟩
  exact ⟨n + 1, by push_cast; ring⟩

/-- The shifted ray `discreteRay (x₀ + n)` is a subset of `discreteRay x₀`. -/
lemma discreteRay_add_natCast_subset (x₀ : ℝ) (n : ℕ) :
    discreteRay (x₀ + (n : ℝ)) ⊆ discreteRay x₀ := by
  rintro x ⟨m, rfl⟩
  exact ⟨n + m, by push_cast; ring⟩

/-- Translation invariance of membership in `discreteRay`. -/
lemma add_mem_discreteRay_add_iff (x₀ x c : ℝ) :
    x + c ∈ discreteRay (x₀ + c) ↔ x ∈ discreteRay x₀ := by
  simp only [mem_discreteRay_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩

/-- Subtracting `c` lands in `discreteRay x₀` if and only if the point lies in
`discreteRay (x₀ + c)`. -/
lemma sub_mem_discreteRay_iff (x₀ x c : ℝ) :
    x - c ∈ discreteRay x₀ ↔ x ∈ discreteRay (x₀ + c) := by
  simpa [sub_add_cancel] using (add_mem_discreteRay_add_iff x₀ (x - c) c).symm

/-- Unpacking a member of `discreteRay x₀` as `x = x₀ + n`. -/
lemma eq_add_natCast_of_mem_discreteRay {x₀ x : ℝ} (hx : x ∈ discreteRay x₀) :
    ∃ n : ℕ, x = x₀ + (n : ℝ) := by
  obtain ⟨n, rfl⟩ := hx
  exact ⟨n, rfl⟩

/-- Every element of `discreteRay x₀` is at least `x₀`. -/
lemma le_of_mem_discreteRay {x₀ x : ℝ} (hx : x ∈ discreteRay x₀) : x₀ ≤ x := by
  obtain ⟨n, rfl⟩ := hx
  exact le_add_of_nonneg_right (Nat.cast_nonneg n)

end DiscreteRay

section RaySum

/-- Finite unit-stepped ray sum over `{a, a + 1, ..., a + ⌊b - a⌋}` when `a ≤ b`, and `0` when
`b < a`. -/
noncomputable def raySum {M : Type*} [AddCommMonoid M] (a b : ℝ) (f : ℝ → M) : M :=
  if a ≤ b then ∑ k ∈ Finset.range (Nat.floor (b - a) + 1), f (a + k) else 0

/-- Unfolding identity for `DiscreteFractional.raySum`. -/
theorem raySum_def {M : Type*} [AddCommMonoid M] (a b : ℝ) (f : ℝ → M) :
    raySum a b f =
      if a ≤ b then ∑ k ∈ Finset.range (Nat.floor (b - a) + 1), f (a + k) else 0 :=
  rfl

/-- Evaluation of `raySum a b f` when `a ≤ b`. -/
theorem raySum_of_le {M : Type*} [AddCommMonoid M] {a b : ℝ} (hab : a ≤ b) (f : ℝ → M) :
    raySum a b f = ∑ k ∈ Finset.range (Nat.floor (b - a) + 1), f (a + k) := by
  simp [raySum_def, hab]

/-- Empty ray sum vanishes when `b < a`. -/
@[simp]
theorem raySum_of_lt {M : Type*} [AddCommMonoid M] {a b : ℝ} (hab : b < a) (f : ℝ → M) :
    raySum a b f = 0 := by
  simp [raySum_def, not_le.mpr hab]

/-- Singleton ray sum `raySum a a f = f a`. -/
@[simp]
theorem raySum_self {M : Type*} [AddCommMonoid M] (a : ℝ) (f : ℝ → M) : raySum a a f = f a := by
  rw [raySum_of_le le_rfl, sub_self, Nat.floor_zero, Finset.sum_range_one, Nat.cast_zero,
    add_zero]

/-- Congruence for `raySum`: two functions agreeing on `discreteRay a ∩ (-∞, b]` have equal ray
sums from `a` to `b`. -/
theorem raySum_congr {M : Type*} [AddCommMonoid M] {a b : ℝ} {f g : ℝ → M}
    (h : ∀ x ∈ discreteRay a, x ≤ b → f x = g x) : raySum a b f = raySum a b g := by
  by_cases hab : a ≤ b
  · rw [raySum_of_le hab, raySum_of_le hab]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : (k : ℝ) ≤ b - a :=
      (Nat.le_floor_iff (sub_nonneg.mpr hab)).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    exact h (a + (k : ℝ)) (add_natCast_mem_discreteRay a k) (by linarith)
  · have hlt : b < a := lt_of_not_ge hab
    rw [raySum_of_lt hlt, raySum_of_lt hlt]

/-- Ray sum of the zero function vanishes. -/
@[simp]
theorem raySum_zero {M : Type*} [AddCommMonoid M] (a b : ℝ) :
    raySum a b (fun _ ↦ (0 : M)) = 0 := by
  by_cases hab : a ≤ b
  · simp [raySum_of_le hab]
  · simp [raySum_of_lt (lt_of_not_ge hab)]

/-- Additivity of `raySum`. -/
theorem raySum_add {M : Type*} [AddCommMonoid M] (a b : ℝ) (f g : ℝ → M) :
    raySum a b (fun x ↦ f x + g x) = raySum a b f + raySum a b g := by
  by_cases hab : a ≤ b
  · simp [raySum_of_le hab, Finset.sum_add_distrib]
  · simp [raySum_of_lt (lt_of_not_ge hab)]

/-- Subtractivity of `raySum`. -/
theorem raySum_sub {G : Type*} [AddCommGroup G] (a b : ℝ) (f g : ℝ → G) :
    raySum a b (fun x ↦ f x - g x) = raySum a b f - raySum a b g := by
  by_cases hab : a ≤ b
  · simp [raySum_of_le hab, Finset.sum_sub_distrib]
  · simp [raySum_of_lt (lt_of_not_ge hab)]

/-- Negation commutes with `raySum`. -/
theorem raySum_neg {G : Type*} [AddCommGroup G] (a b : ℝ) (f : ℝ → G) :
    raySum a b (fun x ↦ -f x) = -raySum a b f := by
  by_cases hab : a ≤ b
  · simp [raySum_of_le hab, Finset.sum_neg_distrib]
  · simp [raySum_of_lt (lt_of_not_ge hab)]

/-- Scalar multiplication commutes with `raySum`. -/
theorem raySum_smul {R M : Type*} [Monoid R] [AddCommMonoid M] [DistribMulAction R M]
    (a b : ℝ) (c : R) (f : ℝ → M) :
    raySum a b (fun x ↦ c • f x) = c • raySum a b f := by
  by_cases hab : a ≤ b
  · simp [raySum_of_le hab, Finset.smul_sum]
  · simp [raySum_of_lt (lt_of_not_ge hab)]

/-- Left multiplication by a constant commutes with `raySum`. -/
theorem raySum_const_mul {R : Type*} [NonUnitalNonAssocSemiring R] (a b : ℝ) (c : R)
    (f : ℝ → R) :
    raySum a b (fun x ↦ c * f x) = c * raySum a b f := by
  by_cases hab : a ≤ b
  · simp [raySum_of_le hab, Finset.mul_sum]
  · simp [raySum_of_lt (lt_of_not_ge hab)]

/-- Right multiplication by a constant commutes with `raySum`. -/
theorem raySum_mul_const {R : Type*} [NonUnitalNonAssocSemiring R] (a b : ℝ) (f : ℝ → R)
    (c : R) :
    raySum a b (fun x ↦ f x * c) = raySum a b f * c := by
  by_cases hab : a ≤ b
  · simp [raySum_of_le hab, Finset.sum_mul]
  · simp [raySum_of_lt (lt_of_not_ge hab)]

/-- Ray sum from `a` to `a + n` equals the `Finset.range (n + 1)` sum. -/
theorem raySum_add_natCast {M : Type*} [AddCommMonoid M] (a : ℝ) (n : ℕ) (f : ℝ → M) :
    raySum a (a + (n : ℝ)) f = ∑ k ∈ Finset.range (n + 1), f (a + k) := by
  have hab : a ≤ a + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
  rw [raySum_of_le hab, add_sub_cancel_left, Nat.floor_natCast]

/-- Translation invariance of `raySum`. -/
theorem raySum_shift {M : Type*} [AddCommMonoid M] (a b c : ℝ) (f : ℝ → M) :
    raySum (a + c) (b + c) f = raySum a b (fun x ↦ f (x + c)) := by
  by_cases hab : a ≤ b
  · have hab' : a + c ≤ b + c := by linarith
    rw [raySum_of_le hab', raySum_of_le hab, add_sub_add_right_eq_sub]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_right_comm]
  · have hlt : b < a := lt_of_not_ge hab
    rw [raySum_of_lt (by linarith : b + c < a + c), raySum_of_lt hlt]

/-- Forward one-step difference of `raySum` at an integer shift `b = a + k` with `a ≤ b + 1`
extracts `f (b + 1)`. -/
theorem raySum_add_one_sub {G : Type*} [AddCommGroup G] {a b : ℝ} {k : ℤ}
    (hab : a ≤ b + 1) (hb : b = a + (k : ℤ)) (f : ℝ → G) :
    raySum a (b + 1) f - raySum a b f = f (b + 1) := by
  have hk : -1 ≤ k := by
    have hle : (-1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast hle
  rcases eq_or_lt_of_le hk with rfl | hpos
  · have hb_eq : b = a - 1 := by simpa [sub_eq_add_neg] using hb
    have hba : b < a := by linarith
    have hb1 : b + 1 = a := by linarith
    rw [hb1, raySum_self, raySum_of_lt hba, sub_zero]
  · have hk0 : 0 ≤ k := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk0
    subst hn
    have hb_eq : b = a + (n : ℝ) := by simpa using hb
    have hb1_eq : b + 1 = a + ((n + 1 : ℕ) : ℝ) := by
      rw [hb_eq]
      push_cast
      ring
    rw [hb1_eq, hb_eq, raySum_add_natCast, raySum_add_natCast, Finset.sum_range_succ,
      add_sub_cancel_left]

/-- Backward one-step difference of `raySum` at an integer shift `b = a + k` with `a ≤ b`
extracts `f b`. -/
theorem raySum_sub_pred {G : Type*} [AddCommGroup G] {a b : ℝ} {k : ℤ}
    (hab : a ≤ b) (hb : b = a + (k : ℤ)) (f : ℝ → G) :
    raySum a b f - raySum a (b - 1) f = f b := by
  have hb' : b - 1 = a + ((k - 1 : ℤ) : ℝ) := by
    rw [hb]
    push_cast
    ring
  simpa [sub_add_cancel] using raySum_add_one_sub (k := k - 1) (by linarith) hb' f

end RaySum

section TelescopingAndLeibniz

/-- Telescoping of `backwardDiff 1` along a discrete ray:
`raySum (x₀ + 1) x (backwardDiff 1 y) = y x - y x₀` for `x ∈ discreteRay x₀`. -/
theorem raySum_backwardDiff_eq_sub {G : Type*} [AddCommGroup G] {x₀ x : ℝ}
    (hx : x ∈ discreteRay x₀) (y : ℝ → G) :
    raySum (x₀ + 1) x (backwardDiff (1 : ℝ) y) = y x - y x₀ := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  rw [hn]
  cases n with
  | zero =>
    rw [Nat.cast_zero, add_zero, raySum_of_lt (lt_add_one x₀), sub_self]
  | succ n =>
    have hx_eq : x₀ + ((n + 1 : ℕ) : ℝ) = (x₀ + 1) + (n : ℝ) := by
      push_cast
      ring
    rw [hx_eq, raySum_add_natCast]
    have hcongr : ∑ k ∈ Finset.range (n + 1), backwardDiff (1 : ℝ) y ((x₀ + 1) + k) =
        ∑ k ∈ Finset.range (n + 1), (y (x₀ + ((k + 1 : ℕ) : ℝ)) - y (x₀ + (k : ℝ))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [backwardDiff_apply]
      push_cast
      ring_nf
    rw [hcongr, Finset.sum_range_sub (fun k ↦ y (x₀ + (k : ℝ))) (n + 1), Nat.cast_zero, add_zero,
      Nat.cast_add, Nat.cast_one]
    ring_nf

/-- Telescoping of `fwdDiff 1` along a discrete ray:
`raySum x₀ (x - 1) (fwdDiff 1 y) = y x - y x₀` for `x ∈ discreteRay x₀`. -/
theorem raySum_fwdDiff_eq_sub {G : Type*} [AddCommGroup G] {x₀ x : ℝ}
    (hx : x ∈ discreteRay x₀) (y : ℝ → G) :
    raySum x₀ (x - 1) (fwdDiff (1 : ℝ) y) = y x - y x₀ := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  rw [hn]
  cases n with
  | zero =>
    rw [Nat.cast_zero, add_zero, raySum_of_lt (sub_one_lt x₀), sub_self]
  | succ n =>
    have hx_eq : x₀ + ((n + 1 : ℕ) : ℝ) - 1 = x₀ + (n : ℝ) := by
      push_cast
      ring
    rw [hx_eq, raySum_add_natCast]
    have hcongr : ∑ k ∈ Finset.range (n + 1), fwdDiff (1 : ℝ) y (x₀ + k) =
        ∑ k ∈ Finset.range (n + 1), (y (x₀ + ((k + 1 : ℕ) : ℝ)) - y (x₀ + (k : ℝ))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fwdDiff]
      push_cast
      ring_nf
    rw [hcongr, Finset.sum_range_sub (fun k ↦ y (x₀ + (k : ℝ))) (n + 1), Nat.cast_zero, add_zero]

/-- Backward fundamental theorem for ray sums: `backwardDiff 1 (raySum (x₀ + 1) · y) x = y x`
for every `x ∈ discreteRay (x₀ + 1)`. -/
theorem backwardDiff_raySum_eq_self {G : Type*} [AddCommGroup G] {x₀ x : ℝ}
    (hx : x ∈ discreteRay (x₀ + 1)) (y : ℝ → G) :
    backwardDiff (1 : ℝ) (fun z ↦ raySum (x₀ + 1) z y) x = y x := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  have hle : x₀ + 1 ≤ x := le_of_mem_discreteRay hx
  have hzk : x = (x₀ + 1) + ((n : ℤ) : ℝ) := by simpa using hn
  rw [backwardDiff_apply]
  exact raySum_sub_pred hle hzk y

/-- Forward fundamental theorem for ray sums: `fwdDiff 1 (fun z ↦ raySum x₀ (z - 1) y) x = y x`
for every `x ∈ discreteRay x₀`. -/
theorem fwdDiff_raySum_eq_self {G : Type*} [AddCommGroup G] {x₀ x : ℝ}
    (hx : x ∈ discreteRay x₀) (y : ℝ → G) :
    fwdDiff (1 : ℝ) (fun z ↦ raySum x₀ (z - 1) y) x = y x := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  have hle : x₀ ≤ x := le_of_mem_discreteRay hx
  have hzk : x - 1 = x₀ + (((n : ℤ) - 1 : ℤ) : ℝ) := by
    rw [hn]
    push_cast
    ring
  rw [fwdDiff]
  have hstep := raySum_add_one_sub (k := (n : ℤ) - 1) (by linarith) hzk y
  simpa [sub_add_cancel, add_sub_cancel_right] using hstep

/-- Iterated unit-step forward difference at `x - n` equals iterated unit-step backward
difference at `x`. -/
theorem fwdDiff_iter_sub_eq_backwardDiff_iter {G : Type*} [AddCommGroup G]
    (y : ℝ → G) (n : ℕ) (x : ℝ) :
    (fwdDiff (1 : ℝ))^[n] y (x - n) = (backwardDiff (1 : ℝ))^[n] y x := by
  simpa [nsmul_one] using (backwardDiff_iter_eq_fwdDiff_iter_sub (1 : ℝ) y n x).symm

/-- Iterated unit-step forward difference at `x - α` equals iterated unit-step backward
difference of the shifted function `z ↦ F (z + (n - α))` at `x`. -/
theorem fwdDiff_iter_eq_backwardDiff_iter_add {G : Type*} [AddCommGroup G]
    (F : ℝ → G) (n : ℕ) (α x : ℝ) :
    (fwdDiff (1 : ℝ))^[n] F (x - α) =
      (backwardDiff (1 : ℝ))^[n] (fun z ↦ F (z + ((n : ℝ) - α))) x := by
  rw [← fwdDiff_iter_sub_eq_backwardDiff_iter, fwdDiff_iter_comp_add,
    show x - (n : ℝ) + ((n : ℝ) - α) = x - α by ring]

/-- **Discrete backward Leibniz rule** for parameter-dependent ray sums: for
`x ∈ discreteRay (x₀ + 1)`, taking the backward difference in `z` of `raySum (x₀ + 1) z (Y z)`
splits into the boundary evaluation `Y (x - 1) x` plus the ray sum of pointwise backward
differences `backwardDiff 1 (fun z ↦ Y z s) x`. -/
theorem backwardDiff_raySum_leibniz {G : Type*} [AddCommGroup G] (x₀ : ℝ) (Y : ℝ → ℝ → G)
    {x : ℝ} (hx : x ∈ discreteRay (x₀ + 1)) :
    backwardDiff (1 : ℝ) (fun z ↦ raySum (x₀ + 1) z (Y z)) x =
      Y (x - 1) x + raySum (x₀ + 1) x (fun s ↦ backwardDiff (1 : ℝ) (fun z ↦ Y z s) x) := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  have hle : x₀ + 1 ≤ x := le_of_mem_discreteRay hx
  have hzk : x = (x₀ + 1) + ((n : ℤ) : ℝ) := by simpa using hn
  have hpeel := raySum_sub_pred hle hzk (Y (x - 1))
  rw [backwardDiff_apply]
  have hrhs : raySum (x₀ + 1) x (fun s ↦ backwardDiff (1 : ℝ) (fun z ↦ Y z s) x) =
      raySum (x₀ + 1) x (Y x) - raySum (x₀ + 1) x (Y (x - 1)) := by
    simpa [backwardDiff_apply] using raySum_sub (x₀ + 1) x (Y x) (Y (x - 1))
  rw [hrhs]
  have hsub : raySum (x₀ + 1) x (Y (x - 1)) =
      Y (x - 1) x + raySum (x₀ + 1) (x - 1) (Y (x - 1)) := by
    rw [← hpeel]
    abel
  rw [hsub]
  abel

/-- Positive telescoping witness on `discreteRay 0`: summing `backwardDiff 1 (t ↦ t ^ 2)` from `1`
to `3` yields `3 ^ 2 - 0 ^ 2 = 9`. -/
theorem raySum_backwardDiff_sq_witness :
    raySum (0 + 1 : ℝ) 3 (backwardDiff (1 : ℝ) (fun t : ℝ ↦ t ^ 2)) = 9 := by
  have hmem : (3 : ℝ) ∈ discreteRay (0 : ℝ) := ⟨3, by norm_num⟩
  rw [raySum_backwardDiff_eq_sub hmem (fun t : ℝ ↦ t ^ 2)]
  norm_num

/-- Off-ray negative witness for telescoping: `3 / 2 ∉ discreteRay 0`, and
`raySum (0 + 1) (3 / 2) (backwardDiff 1 id) ≠ id (3 / 2) - id 0` even though `0 + 1 ≤ 3 / 2`. -/
theorem raySum_backwardDiff_off_ray_ne :
    (3 / 2 : ℝ) ∉ discreteRay (0 : ℝ) ∧
      raySum (0 + 1 : ℝ) (3 / 2 : ℝ) (backwardDiff (1 : ℝ) id) ≠ id (3 / 2 : ℝ) - id 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have h2 : 2 * (n : ℝ) = 3 := by linarith
    have hnat : 2 * n = 3 := by exact_mod_cast h2
    omega
  · have hle : (0 + 1 : ℝ) ≤ 3 / 2 := by norm_num
    have hfl : Nat.floor ((3 / 2 : ℝ) - (0 + 1 : ℝ)) = 0 := by
      rw [Nat.floor_eq_zero]
      norm_num
    rw [raySum_of_le hle, hfl, Finset.sum_range_one, Nat.cast_zero, add_zero, backwardDiff_apply]
    norm_num

/-- Sharpness witness for `backwardDiff_raySum_eq_self`: at the basepoint `0 ∈ discreteRay 0`
(which does not lie in `discreteRay (0 + 1)`),
`backwardDiff 1 (raySum 1 · (fun _ ↦ 1)) 0 = 0 ≠ 1`. -/
theorem backwardDiff_raySum_zero_ne :
    (0 : ℝ) ∉ discreteRay (0 + 1 : ℝ) ∧
      backwardDiff (1 : ℝ) (fun z ↦ raySum (0 + 1 : ℝ) z (fun _ ↦ (1 : ℝ))) 0 ≠ 1 := by
  constructor
  · rintro ⟨n, hn⟩
    have hn' : (n : ℝ) = -1 := by linarith
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [backwardDiff_apply, raySum_of_lt (by norm_num), raySum_of_lt (by norm_num)]
    norm_num

end TelescopingAndLeibniz

end DiscreteFractional
