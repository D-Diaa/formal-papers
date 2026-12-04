module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Hypergeometric Difference Equations and Batchelder Euler Integral Solutions

This module develops the real-variable second-order linear hypergeometric difference equation with
characteristic roots `ρ₁, ρ₂`, its parameter-shift operator, uniqueness from initial values, and
Batchelder-style Euler integral basis representations in two real root regimes:

1. **Difference equation predicate and step-shift operator**
   (`Hypergeometric.IsHypergeomDiffEq`, `Hypergeometric.hdeShift`, `Hypergeometric.hdeShiftIter`):
   the linear recurrence
   `(x + β₁ + β₂ + 2) * ℓ (x + 2) - ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) * ℓ (x + 1) +`
   `ρ₁ * ρ₂ * x * ℓ x = 0`
   on a set `S ⊆ ℝ`, invariance under `hdeShift ρ₂` (shifting `β₂ ↦ β₂ + 1`) and `n`-fold
   iteration `hdeShiftIter ρ₂ n` (shifting `β₂ ↦ β₂ + n`) whenever `S` is closed under
   `x ↦ x + 1`, linearity, and uniqueness on `{β₃ + k | k : ℕ}` from `ℓ β₃` and `ℓ (β₃ + 1)`.
2. **Opposite-sign roots `ρ₂ < 0 < ρ₁`**
   (`Hypergeometric.hdeSolNeg₁`, `Hypergeometric.hdeSolNeg₂Integral`):
   Euler integrals over `[0, ρ₁]` and `[ρ₂, 0]`, interval integrability and strict positivity for
   `x > 0`, Fundamental Theorem of Calculus verification of the difference equation on `Set.Ioi 0`
   (with alternating factor `(-1) ^ k` on the `[ρ₂, 0]` branch), strict negativity of the `2 × 2`
   Casoratian determinant at `(β₃, β₃ + 1)`, and the full basis representation theorem
   `Hypergeometric.exists_coeff_eq_hdeSolNeg`.
3. **Same-sign roots `0 < ρ₁ < ρ₂`**
   (`Hypergeometric.hdeSolPos₁`, `Hypergeometric.hdeSolPos₂`):
   Euler integrals over `[0, ρ₁]` and `[ρ₁, ρ₂]`, interval integrability and strict positivity,
   Fundamental Theorem of Calculus verification of `IsHypergeomDiffEq` on `Set.Ioi 0`, strict
   positivity of the `2 × 2` Casoratian determinant `hdeSolPos_det_pos`, and the full basis
   representation theorem `Hypergeometric.exists_coeff_eq_hdeSolPos`.
4. **Concrete witnesses**: closed-form evaluation and difference-equation/determinant verification
   at `(ρ₁, ρ₂, β₁, β₂, β₃) = (1, 2, 0, 0, 1)`, opposite-sign witness at `(1, -1, 0, 0, 1)`, and
   a shifted witness via `hdeShift`.

## Main declarations

* `Hypergeometric.IsHypergeomDiffEq`, `Hypergeometric.isHypergeomDiffEq_def`,
  `Hypergeometric.isHypergeomDiffEq_iff`, `Hypergeometric.IsHypergeomDiffEq.mono`,
  `Hypergeometric.IsHypergeomDiffEq.zero`, `Hypergeometric.IsHypergeomDiffEq.add`,
  `Hypergeometric.IsHypergeomDiffEq.neg`, `Hypergeometric.IsHypergeomDiffEq.sub`,
  `Hypergeometric.IsHypergeomDiffEq.const_mul`, `Hypergeometric.IsHypergeomDiffEq.eq_of_eq_init`.
* `Hypergeometric.hdeShift`, `Hypergeometric.hdeShift_def`, `Hypergeometric.hdeShift_apply`,
  `Hypergeometric.hdeShiftIter`, `Hypergeometric.hdeShiftIter_def`,
  `Hypergeometric.hdeShiftIter_zero`, `Hypergeometric.hdeShiftIter_succ`,
  `Hypergeometric.hdeShiftIter_zero_apply`, `Hypergeometric.hdeShiftIter_succ_apply`,
  `Hypergeometric.IsHypergeomDiffEq.hdeShift`, `Hypergeometric.IsHypergeomDiffEq.hdeShiftIter`.
* `Hypergeometric.hdeSolNeg₁`, `Hypergeometric.hdeSolNeg₁_def`,
  `Hypergeometric.hdeSolNeg₂Integral`, `Hypergeometric.hdeSolNeg₂Integral_def`,
  `Hypergeometric.intervalIntegrable_hdeSolNeg₁`,
  `Hypergeometric.intervalIntegrable_hdeSolNeg₂Integral`, `Hypergeometric.hdeSolNeg₁_pos`,
  `Hypergeometric.hdeSolNeg₂Integral_pos`, `Hypergeometric.isHypergeomDiffEq_hdeSolNeg₁`,
  `Hypergeometric.hdeSolNeg₂Integral_diffEq`, `Hypergeometric.hdeSolNeg₂_diffEq_nat`,
  `Hypergeometric.hdeSolNeg_det_neg`, `Hypergeometric.hdeSolNeg_det_ne_zero`,
  `Hypergeometric.exists_coeff_eq_hdeSolNeg`.
* `Hypergeometric.hdeSolPos₁`, `Hypergeometric.hdeSolPos₁_def`,
  `Hypergeometric.hdeSolPos₂`, `Hypergeometric.hdeSolPos₂_def`,
  `Hypergeometric.intervalIntegrable_hdeSolPos₁`,
  `Hypergeometric.intervalIntegrable_hdeSolPos₂`, `Hypergeometric.hdeSolPos₁_pos`,
  `Hypergeometric.hdeSolPos₂_pos`, `Hypergeometric.isHypergeomDiffEq_hdeSolPos₁`,
  `Hypergeometric.isHypergeomDiffEq_hdeSolPos₂`, `Hypergeometric.hdeSolPos₁_add_one_lt`,
  `Hypergeometric.mul_hdeSolPos₂_lt_add_one`, `Hypergeometric.hdeSolPos_det_pos`,
  `Hypergeometric.exists_coeff_eq_hdeSolPos`.
* `Hypergeometric.hdeSolPos₁_one_two_zero_zero_eq`,
  `Hypergeometric.isHypergeomDiffEq_hdeSolPos₁_one_two_zero_zero`,
  `Hypergeometric.hdeSolPos_det_pos_witness`,
  `Hypergeometric.isHypergeomDiffEq_hdeSolNeg₁_one_neg_one_zero_zero`,
  `Hypergeometric.hdeSolNeg_det_neg_witness`,
  `Hypergeometric.isHypergeomDiffEq_hdeShift_witness`.
-/

@[expose] public section

noncomputable section

namespace Hypergeometric

open MeasureTheory Set

/-! ### 1. Hypergeometric Difference Equation Predicate and Step-Shift Operator -/

section DiffEq

/-- A real function `ℓ : ℝ → ℝ` satisfies the second-order hypergeometric linear difference
equation with parameters `(ρ₁, ρ₂, β₁, β₂)` on `S ⊆ ℝ` if `(x + β₁ + β₂ + 2) * ℓ (x + 2) -`
`((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) * ℓ (x + 1) + ρ₁ * ρ₂ * x * ℓ x = 0` for every
`x ∈ S`. -/
def IsHypergeomDiffEq (ρ₁ ρ₂ β₁ β₂ : ℝ) (ℓ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, (x + β₁ + β₂ + 2) * ℓ (x + 2) -
    ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) * ℓ (x + 1) +
    ρ₁ * ρ₂ * x * ℓ x = 0

/-- Definitional expansion of `Hypergeometric.IsHypergeomDiffEq`. -/
theorem isHypergeomDiffEq_def (ρ₁ ρ₂ β₁ β₂ : ℝ) (ℓ : ℝ → ℝ) (S : Set ℝ) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ S ↔
      ∀ x ∈ S, (x + β₁ + β₂ + 2) * ℓ (x + 2) -
        ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) * ℓ (x + 1) +
        ρ₁ * ρ₂ * x * ℓ x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isHypergeomDiffEq_iff (ρ₁ ρ₂ β₁ β₂ : ℝ) (ℓ : ℝ → ℝ) (S : Set ℝ) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ S ↔
      ∀ x ∈ S, (x + β₁ + β₂ + 2) * ℓ (x + 2) -
        ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) * ℓ (x + 1) +
        ρ₁ * ρ₂ * x * ℓ x = 0 :=
  Iff.rfl

/-- Restricting the domain of a solution to `Hypergeometric.IsHypergeomDiffEq`. -/
theorem IsHypergeomDiffEq.mono {ρ₁ ρ₂ β₁ β₂ : ℝ} {ℓ : ℝ → ℝ} {S T : Set ℝ}
    (hTS : T ⊆ S) (hℓ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ S) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ T :=
  fun x hx ↦ hℓ x (hTS hx)

/-- The zero function satisfies `Hypergeometric.IsHypergeomDiffEq` on any set. -/
theorem IsHypergeomDiffEq.zero (ρ₁ ρ₂ β₁ β₂ : ℝ) (S : Set ℝ) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ 0 S := by
  intro x _
  simp

/-- Pointwise sum of two solutions to `Hypergeometric.IsHypergeomDiffEq`. -/
theorem IsHypergeomDiffEq.add {ρ₁ ρ₂ β₁ β₂ : ℝ} {ℓ₁ ℓ₂ : ℝ → ℝ} {S : Set ℝ}
    (h₁ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ₁ S)
    (h₂ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ₂ S) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ (fun x ↦ ℓ₁ x + ℓ₂ x) S := by
  intro x hx
  linear_combination h₁ x hx + h₂ x hx

/-- Scalar multiple of a solution to `Hypergeometric.IsHypergeomDiffEq`. -/
theorem IsHypergeomDiffEq.const_mul {ρ₁ ρ₂ β₁ β₂ : ℝ} {ℓ : ℝ → ℝ} {S : Set ℝ}
    (c : ℝ) (hℓ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ S) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ (fun x ↦ c * ℓ x) S := by
  intro x hx
  linear_combination c * hℓ x hx

/-- Pointwise negation of a solution to `Hypergeometric.IsHypergeomDiffEq`. -/
theorem IsHypergeomDiffEq.neg {ρ₁ ρ₂ β₁ β₂ : ℝ} {ℓ : ℝ → ℝ} {S : Set ℝ}
    (hℓ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ S) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ (fun x ↦ -ℓ x) S := by
  intro x hx
  linear_combination -hℓ x hx

/-- Pointwise difference of two solutions to `Hypergeometric.IsHypergeomDiffEq`. -/
theorem IsHypergeomDiffEq.sub {ρ₁ ρ₂ β₁ β₂ : ℝ} {ℓ₁ ℓ₂ : ℝ → ℝ} {S : Set ℝ}
    (h₁ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ₁ S)
    (h₂ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ₂ S) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ (fun x ↦ ℓ₁ x - ℓ₂ x) S := by
  intro x hx
  linear_combination h₁ x hx - h₂ x hx

/-- The unit step-shift difference operator `(Δ_{ρ₂} ℓ)(x) = ℓ(x + 1) - ρ₂ * ℓ(x)`, which shifts
the parameter `β₂` by `+1` in the hypergeometric difference equation. -/
def hdeShift (ρ₂ : ℝ) (ℓ : ℝ → ℝ) (x : ℝ) : ℝ := ℓ (x + 1) - ρ₂ * ℓ x

/-- Definitional expansion of `Hypergeometric.hdeShift`. -/
theorem hdeShift_def (ρ₂ : ℝ) (ℓ : ℝ → ℝ) :
    hdeShift ρ₂ ℓ = fun x ↦ ℓ (x + 1) - ρ₂ * ℓ x :=
  rfl

@[simp, grind =]
theorem hdeShift_apply (ρ₂ : ℝ) (ℓ : ℝ → ℝ) (x : ℝ) :
    hdeShift ρ₂ ℓ x = ℓ (x + 1) - ρ₂ * ℓ x :=
  rfl

/-- The `n`-fold iterate of `Hypergeometric.hdeShift ρ₂` on real functions. -/
def hdeShiftIter (ρ₂ : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0 => id
  | n + 1 => hdeShift ρ₂ ∘ hdeShiftIter ρ₂ n

/-- Definitional characterization of `Hypergeometric.hdeShiftIter` via `Function.iterate`. -/
theorem hdeShiftIter_def (ρ₂ : ℝ) (n : ℕ) (ℓ : ℝ → ℝ) :
    hdeShiftIter ρ₂ n ℓ = (hdeShift ρ₂)^[n] ℓ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hdeShiftIter, Function.iterate_succ_apply', ih]

/-- Zero-step evaluation of `Hypergeometric.hdeShiftIter`. -/
theorem hdeShiftIter_zero (ρ₂ : ℝ) : hdeShiftIter ρ₂ 0 = id := rfl

/-- Successor-step evaluation of `Hypergeometric.hdeShiftIter`. -/
theorem hdeShiftIter_succ (ρ₂ : ℝ) (n : ℕ) :
    hdeShiftIter ρ₂ (n + 1) = hdeShift ρ₂ ∘ hdeShiftIter ρ₂ n :=
  rfl

@[simp, grind =]
theorem hdeShiftIter_zero_apply (ρ₂ : ℝ) (ℓ : ℝ → ℝ) (x : ℝ) :
    hdeShiftIter ρ₂ 0 ℓ x = ℓ x :=
  rfl

@[simp, grind =]
theorem hdeShiftIter_succ_apply (ρ₂ : ℝ) (n : ℕ) (ℓ : ℝ → ℝ) (x : ℝ) :
    hdeShiftIter ρ₂ (n + 1) ℓ x = hdeShift ρ₂ (hdeShiftIter ρ₂ n ℓ) x :=
  rfl

/-- Applying `Hypergeometric.hdeShift ρ₂` to a solution on a set `S` closed under `x ↦ x + 1`
yields a solution with parameter `β₂` shifted to `β₂ + 1`. -/
theorem IsHypergeomDiffEq.hdeShift {ρ₁ ρ₂ β₁ β₂ : ℝ} {ℓ : ℝ → ℝ} {S : Set ℝ}
    (hℓ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ S) (hS : ∀ x ∈ S, x + 1 ∈ S) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ (β₂ + 1) (_root_.Hypergeometric.hdeShift ρ₂ ℓ) S := by
  intro x hx
  have h0 := hℓ x hx
  have h1 := hℓ (x + 1) (hS x hx)
  rw [show x + 1 + 1 = x + 2 by ring] at h1
  simp only [_root_.Hypergeometric.hdeShift_apply,
    show x + 2 + 1 = x + 1 + 2 by ring, show x + 1 + 1 = x + 2 by ring]
  linear_combination h1 - ρ₂ * h0

/-- Iterating `Hypergeometric.hdeShift ρ₂` `n` times on a solution over a `+1`-invariant set `S`
shifts parameter `β₂` to `β₂ + n`. -/
theorem IsHypergeomDiffEq.hdeShiftIter {ρ₁ ρ₂ β₁ β₂ : ℝ} {ℓ : ℝ → ℝ} {S : Set ℝ}
    (hℓ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ S) (hS : ∀ x ∈ S, x + 1 ∈ S) (n : ℕ) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ (β₂ + n) (_root_.Hypergeometric.hdeShiftIter ρ₂ n ℓ) S := by
  induction n with
  | zero => simpa [_root_.Hypergeometric.hdeShiftIter_zero] using hℓ
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, _root_.Hypergeometric.hdeShiftIter_succ]
    exact ih.hdeShift hS

/-- Uniqueness on `{β₃ + k | k : ℕ}`: two solutions to the same hypergeometric difference equation
that agree at `β₃` and `β₃ + 1` agree at `β₃ + k` for all `k : ℕ`, provided the leading recurrence
coefficient `β₃ + k + β₁ + β₂ + 2` never vanishes. -/
theorem IsHypergeomDiffEq.eq_of_eq_init {ρ₁ ρ₂ β₁ β₂ β₃ : ℝ} {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h₁ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ₁ {β₃ + (k : ℝ) | k : ℕ})
    (h₂ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ₂ {β₃ + (k : ℝ) | k : ℕ})
    (hnon : ∀ k : ℕ, β₃ + k + β₁ + β₂ + 2 ≠ 0)
    (h0 : ℓ₁ β₃ = ℓ₂ β₃) (h1 : ℓ₁ (β₃ + 1) = ℓ₂ (β₃ + 1)) :
    ∀ k : ℕ, ℓ₁ (β₃ + k) = ℓ₂ (β₃ + k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | n + 2 =>
      have ihn := ih n (by omega)
      have ihn1 := ih (n + 1) (by omega)
      have he₁ := h₁ (β₃ + n) ⟨n, rfl⟩
      have he₂ := h₂ (β₃ + n) ⟨n, rfl⟩
      have hcast1 : β₃ + ((n + 1 : ℕ) : ℝ) = β₃ + n + 1 := by push_cast; ring
      have hcast2 : β₃ + ((n + 2 : ℕ) : ℝ) = β₃ + n + 2 := by push_cast; ring
      rw [hcast1] at ihn1
      rw [hcast2]
      have hmul : (β₃ + n + β₁ + β₂ + 2) * ℓ₁ (β₃ + n + 2) =
          (β₃ + n + β₁ + β₂ + 2) * ℓ₂ (β₃ + n + 2) := by
        linear_combination he₁ - he₂ +
          ((ρ₁ + ρ₂) * (β₃ + n + 1) + β₁ * ρ₂ + β₂ * ρ₁) * ihn1 -
          (ρ₁ * ρ₂ * (β₃ + n)) * ihn
      exact mul_left_cancel₀ (hnon n) hmul

end DiffEq

/-! ### 2. Shared Integration, Differentiation, and Linear Algebra Helpers -/

section Helpers

private lemma intervalIntegrable_sub_rpow_mul_sub_rpow_mul
    {a b α β : ℝ} {φ : ℝ → ℝ} (hab : a < b) (hα : -1 < α) (hβ : -1 < β)
    (hφ : ContinuousOn φ (Icc a b)) :
    IntervalIntegrable (fun t ↦ (t - a) ^ α * (b - t) ^ β * φ t) volume a b := by
  have h0 : IntervalIntegrable (fun t ↦ |t - a| ^ α * |t - b| ^ β) volume a b :=
    TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow hα hβ
  have h1 : IntervalIntegrable (fun t ↦ (|t - a| ^ α * |t - b| ^ β) * φ t) volume a b :=
    h0.mul_continuousOn (by simpa only [uIcc_of_le hab.le] using hφ)
  refine h1.congr_uIoo fun t ht ↦ ?_
  rw [uIoo_of_le hab.le] at ht
  have hta : 0 < t - a := sub_pos.mpr ht.1
  dsimp only
  rw [abs_of_pos hta, abs_of_neg (sub_neg.mpr ht.2), neg_sub]

private lemma hasDerivAt_three_affine_rpow
    {s₁ c₁ p₁ s₂ c₂ p₂ s₃ c₃ p₃ t : ℝ}
    (h₁ : 0 < s₁ * t + c₁) (h₂ : 0 < s₂ * t + c₂) (h₃ : 0 < s₃ * t + c₃) :
    HasDerivAt
      (fun u ↦ (s₁ * u + c₁) ^ p₁ * (s₂ * u + c₂) ^ p₂ * (s₃ * u + c₃) ^ p₃)
      (((s₁ * t + c₁) ^ (p₁ - 1) * (s₂ * t + c₂) ^ (p₂ - 1) * (s₃ * t + c₃) ^ (p₃ - 1)) *
        (p₁ * s₁ * (s₂ * t + c₂) * (s₃ * t + c₃) +
         p₂ * s₂ * (s₁ * t + c₁) * (s₃ * t + c₃) +
         p₃ * s₃ * (s₁ * t + c₁) * (s₂ * t + c₂)))
      t := by
  have d₁ : HasDerivAt (fun u ↦ (s₁ * u + c₁) ^ p₁)
      (s₁ * p₁ * (s₁ * t + c₁) ^ (p₁ - 1)) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul s₁).add_const c₁).rpow_const (Or.inl h₁.ne')
  have d₂ : HasDerivAt (fun u ↦ (s₂ * u + c₂) ^ p₂)
      (s₂ * p₂ * (s₂ * t + c₂) ^ (p₂ - 1)) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul s₂).add_const c₂).rpow_const (Or.inl h₂.ne')
  have d₃ : HasDerivAt (fun u ↦ (s₃ * u + c₃) ^ p₃)
      (s₃ * p₃ * (s₃ * t + c₃) ^ (p₃ - 1)) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul s₃).add_const c₃).rpow_const (Or.inl h₃.ne')
  refine ((d₁.mul d₂).mul d₃).congr_deriv ?_
  have e₁ : (s₁ * t + c₁) ^ p₁ = (s₁ * t + c₁) ^ (p₁ - 1) * (s₁ * t + c₁) := by
    conv_lhs => rw [← sub_add_cancel p₁ 1, Real.rpow_add_one h₁.ne']
  have e₂ : (s₂ * t + c₂) ^ p₂ = (s₂ * t + c₂) ^ (p₂ - 1) * (s₂ * t + c₂) := by
    conv_lhs => rw [← sub_add_cancel p₂ 1, Real.rpow_add_one h₂.ne']
  have e₃ : (s₃ * t + c₃) ^ p₃ = (s₃ * t + c₃) ^ (p₃ - 1) * (s₃ * t + c₃) := by
    conv_lhs => rw [← sub_add_cancel p₃ 1, Real.rpow_add_one h₃.ne']
  dsimp only [Pi.mul_apply]
  rw [e₁, e₂, e₃]
  ring

private lemma exists_pair_eq_of_det_ne_zero {a₀ a₁ b₀ b₁ y₀ y₁ : ℝ}
    (hd : a₀ * b₁ - a₁ * b₀ ≠ 0) :
    ∃ δ₁ δ₂ : ℝ, δ₁ * a₀ + δ₂ * b₀ = y₀ ∧ δ₁ * a₁ + δ₂ * b₁ = y₁ := by
  let d := a₀ * b₁ - a₁ * b₀
  have hd' : d ≠ 0 := hd
  refine ⟨(b₁ * y₀ - b₀ * y₁) / d, (a₀ * y₁ - a₁ * y₀) / d, ?_, ?_⟩ <;>
  · field_simp [hd']
    simp only [d]
    ring

end Helpers

/-! ### 3. Case (i): Opposite-Sign Roots `ρ₂ < 0 < ρ₁` -/

section NegCase

/-- First Batchelder Euler integral solution on `[0, ρ₁]` in the opposite-sign root regime
`ρ₂ < 0 < ρ₁`:
`hdeSolNeg₁ ρ₁ ρ₂ β₁ β₂ x = ∫ t in 0..ρ₁, t ^ (x - 1) * (ρ₁ - t) ^ β₁ * (t - ρ₂) ^ β₂`. -/
def hdeSolNeg₁ (ρ₁ ρ₂ β₁ β₂ x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ρ₁, t ^ (x - 1) * (ρ₁ - t) ^ β₁ * (t - ρ₂) ^ β₂

/-- Definitional expansion of `Hypergeometric.hdeSolNeg₁`. -/
theorem hdeSolNeg₁_def (ρ₁ ρ₂ β₁ β₂ x : ℝ) :
    hdeSolNeg₁ ρ₁ ρ₂ β₁ β₂ x =
      ∫ t in (0 : ℝ)..ρ₁, t ^ (x - 1) * (ρ₁ - t) ^ β₁ * (t - ρ₂) ^ β₂ :=
  rfl

/-- Unsigned integral factor of the second Batchelder Euler solution on `[ρ₂, 0]` in the
opposite-sign root regime `ρ₂ < 0 < ρ₁`:
`hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ x = ∫ t in ρ₂..0, (-t) ^ (x - 1) * (ρ₁ - t) ^ β₁ * (t - ρ₂) ^ β₂`.
-/
def hdeSolNeg₂Integral (ρ₁ ρ₂ β₁ β₂ x : ℝ) : ℝ :=
  ∫ t in ρ₂..0, (-t) ^ (x - 1) * (ρ₁ - t) ^ β₁ * (t - ρ₂) ^ β₂

/-- Definitional expansion of `Hypergeometric.hdeSolNeg₂Integral`. -/
theorem hdeSolNeg₂Integral_def (ρ₁ ρ₂ β₁ β₂ x : ℝ) :
    hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ x =
      ∫ t in ρ₂..0, (-t) ^ (x - 1) * (ρ₁ - t) ^ β₁ * (t - ρ₂) ^ β₂ :=
  rfl

/-- Interval integrability of the `hdeSolNeg₁` integrand on `[0, ρ₁]` for `0 < ρ₁`, `ρ₂ < 0`,
`-1 < β₁`, and `0 < x`. -/
theorem intervalIntegrable_hdeSolNeg₁ {ρ₁ ρ₂ β₁ β₂ x : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 0) (hβ₁ : -1 < β₁) (hx : 0 < x) :
    IntervalIntegrable (fun t ↦ t ^ (x - 1) * (ρ₁ - t) ^ β₁ * (t - ρ₂) ^ β₂) volume 0 ρ₁ := by
  have hcont : ContinuousOn (fun t ↦ (t - ρ₂) ^ β₂) (Icc 0 ρ₁) :=
    (continuousOn_id.sub continuousOn_const).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [ht.1])
  have hint :=
    intervalIntegrable_sub_rpow_mul_sub_rpow_mul hρ₁ (by linarith : -1 < x - 1) hβ₁ hcont
  refine hint.congr_uIoo fun t _ ↦ ?_
  simp only [sub_zero]

/-- Interval integrability of the `hdeSolNeg₂Integral` integrand on `[ρ₂, 0]` for `0 < ρ₁`,
`ρ₂ < 0`, `-1 < β₂`, and `0 < x`. -/
theorem intervalIntegrable_hdeSolNeg₂Integral {ρ₁ ρ₂ β₁ β₂ x : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 0) (hβ₂ : -1 < β₂) (hx : 0 < x) :
    IntervalIntegrable (fun t ↦ (-t) ^ (x - 1) * (ρ₁ - t) ^ β₁ * (t - ρ₂) ^ β₂)
      volume ρ₂ 0 := by
  have hcont : ContinuousOn (fun t ↦ (ρ₁ - t) ^ β₁) (Icc ρ₂ 0) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [ht.2])
  have hint :=
    intervalIntegrable_sub_rpow_mul_sub_rpow_mul hρ₂ hβ₂ (by linarith : -1 < x - 1) hcont
  refine hint.congr_uIoo fun t _ ↦ ?_
  dsimp only
  rw [zero_sub]
  ring

/-- Strict positivity of `Hypergeometric.hdeSolNeg₁` for `0 < ρ₁`, `ρ₂ < 0`, `-1 < β₁`, and
`0 < x`. -/
theorem hdeSolNeg₁_pos {ρ₁ ρ₂ β₁ β₂ x : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 0) (hβ₁ : -1 < β₁) (hx : 0 < x) :
    0 < hdeSolNeg₁ ρ₁ ρ₂ β₁ β₂ x := by
  rw [hdeSolNeg₁_def]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_hdeSolNeg₁ hρ₁ hρ₂ hβ₁ hx) (fun t ht ↦ ?_) hρ₁
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _)
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _))
    (Real.rpow_pos_of_pos (by linarith [ht.1]) _)

/-- Strict positivity of `Hypergeometric.hdeSolNeg₂Integral` for `0 < ρ₁`, `ρ₂ < 0`, `-1 < β₂`,
and `0 < x`. -/
theorem hdeSolNeg₂Integral_pos {ρ₁ ρ₂ β₁ β₂ x : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 0) (hβ₂ : -1 < β₂) (hx : 0 < x) :
    0 < hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ x := by
  rw [hdeSolNeg₂Integral_def]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_hdeSolNeg₂Integral hρ₁ hρ₂ hβ₂ hx) (fun t ht ↦ ?_) hρ₂
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (neg_pos.mpr ht.2) _)
    (Real.rpow_pos_of_pos (by linarith [ht.2]) _))
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _)

/-- The first Batchelder integral `Hypergeometric.hdeSolNeg₁` solves `IsHypergeomDiffEq` on
`Set.Ioi 0` whenever `ρ₂ < 0 < ρ₁` and `-1 < β₁`. -/
theorem isHypergeomDiffEq_hdeSolNeg₁ {ρ₁ ρ₂ β₁ β₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 0) (hβ₁ : -1 < β₁) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ (hdeSolNeg₁ ρ₁ ρ₂ β₁ β₂) (Ioi 0) := by
  intro x (hx : 0 < x)
  let f : ℝ → ℝ → ℝ := fun y t ↦ t ^ (y - 1) * (ρ₁ - t) ^ β₁ * (t - ρ₂) ^ β₂
  let g : ℝ → ℝ := fun t ↦
    (1 * t + 0) ^ x * ((-1) * t + ρ₁) ^ (β₁ + 1) * (1 * t + (-ρ₂)) ^ (β₂ + 1)
  let g' : ℝ → ℝ := fun t ↦
    -((x + β₁ + β₂ + 2) * f (x + 2) t -
      ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) * f (x + 1) t +
      ρ₁ * ρ₂ * x * f x t)
  have hcont : ContinuousOn g (Icc 0 ρ₁) := by
    refine (((Real.continuous_rpow_const hx.le).comp (by fun_prop)).continuousOn.mul
      (((Real.continuous_rpow_const (by linarith)).comp
        (by fun_prop)).continuousOn)).mul ?_
    exact ((continuousOn_const.mul continuousOn_id).add continuousOn_const).rpow_const
      fun t ht ↦ Or.inl (by dsimp; linarith [ht.1])
  have hderiv : ∀ t ∈ Ioo 0 ρ₁, HasDerivAt g (g' t) t := by
    intro t ht
    have ht1 : 0 < 1 * t + 0 := by linarith [ht.1]
    have ht2 : 0 < (-1) * t + ρ₁ := by linarith [ht.2]
    have ht3 : 0 < 1 * t + (-ρ₂) := by linarith [ht.1]
    refine (hasDerivAt_three_affine_rpow ht1 ht2 ht3).congr_deriv ?_
    have e1 : 1 * t + 0 = t := by ring
    have e2 : (-1) * t + ρ₁ = ρ₁ - t := by ring
    have e3 : 1 * t + (-ρ₂) = t - ρ₂ := by ring
    dsimp only [g', f]
    rw [e1, e2, e3, add_sub_cancel_right, add_sub_cancel_right,
      show x + 2 - 1 = x + 1 by ring, show x + 1 - 1 = x by ring,
      Real.rpow_add_one ht.1.ne' x]
    have ex : t ^ x = t ^ (x - 1) * t := by
      conv_lhs => rw [← sub_add_cancel x 1, Real.rpow_add_one ht.1.ne' (x - 1)]
    rw [ex]
    ring
  have hi0 := intervalIntegrable_hdeSolNeg₁ (β₂ := β₂) hρ₁ hρ₂ hβ₁ hx
  have hi1 := intervalIntegrable_hdeSolNeg₁ (β₂ := β₂) hρ₁ hρ₂ hβ₁ (by linarith : 0 < x + 1)
  have hi2 := intervalIntegrable_hdeSolNeg₁ (β₂ := β₂) hρ₁ hρ₂ hβ₁ (by linarith : 0 < x + 2)
  have hint : IntervalIntegrable g' volume 0 ρ₁ :=
    (((hi2.const_mul _).sub (hi1.const_mul _)).add (hi0.const_mul _)).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ₁.le hcont hderiv hint
  have hgρ : g ρ₁ = 0 := by
    simp [g, Real.zero_rpow (by linarith : β₁ + 1 ≠ 0)]
  have hg0 : g 0 = 0 := by
    simp [g, Real.zero_rpow hx.ne']
  rw [hgρ, hg0, sub_zero] at hftc
  have hlin : (∫ t in (0 : ℝ)..ρ₁, g' t) =
      -((x + β₁ + β₂ + 2) * hdeSolNeg₁ ρ₁ ρ₂ β₁ β₂ (x + 2) -
        ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) * hdeSolNeg₁ ρ₁ ρ₂ β₁ β₂ (x + 1) +
        ρ₁ * ρ₂ * x * hdeSolNeg₁ ρ₁ ρ₂ β₁ β₂ x) := by
    simp only [g', intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_add ((hi2.const_mul _).sub (hi1.const_mul _)) (hi0.const_mul _),
      intervalIntegral.integral_sub (hi2.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  linarith

/-- Signed three-term recurrence satisfied by `Hypergeometric.hdeSolNeg₂Integral` on `Set.Ioi 0`:
`(x + β₁ + β₂ + 2) * I(x + 2) + ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) * I(x + 1) +`
`ρ₁ * ρ₂ * x * I(x) = 0`. -/
theorem hdeSolNeg₂Integral_diffEq {ρ₁ ρ₂ β₁ β₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 0) (hβ₂ : -1 < β₂) {x : ℝ} (hx : 0 < x) :
    (x + β₁ + β₂ + 2) * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ (x + 2) +
      ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) *
        hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ (x + 1) +
      ρ₁ * ρ₂ * x * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ x = 0 := by
  let f : ℝ → ℝ → ℝ := fun y t ↦ (-t) ^ (y - 1) * (ρ₁ - t) ^ β₁ * (t - ρ₂) ^ β₂
  let g : ℝ → ℝ := fun t ↦
    ((-1) * t + 0) ^ x * ((-1) * t + ρ₁) ^ (β₁ + 1) * (1 * t + (-ρ₂)) ^ (β₂ + 1)
  let g' : ℝ → ℝ := fun t ↦
    (x + β₁ + β₂ + 2) * f (x + 2) t +
      ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) * f (x + 1) t +
      ρ₁ * ρ₂ * x * f x t
  have hcont : ContinuousOn g (Icc ρ₂ 0) := by
    refine (((Real.continuous_rpow_const hx.le).comp (by fun_prop)).continuousOn.mul ?_).mul
      (((Real.continuous_rpow_const (by linarith)).comp (by fun_prop)).continuousOn)
    exact ((continuousOn_const.mul continuousOn_id).add continuousOn_const).rpow_const
      fun t ht ↦ Or.inl (by dsimp; linarith [ht.2])
  have hderiv : ∀ t ∈ Ioo ρ₂ 0, HasDerivAt g (g' t) t := by
    intro t ht
    have ht1 : 0 < (-1) * t + 0 := by linarith [ht.2]
    have ht2 : 0 < (-1) * t + ρ₁ := by linarith [ht.2]
    have ht3 : 0 < 1 * t + (-ρ₂) := by linarith [ht.1]
    refine (hasDerivAt_three_affine_rpow ht1 ht2 ht3).congr_deriv ?_
    have e1 : (-1) * t + 0 = -t := by ring
    have e2 : (-1) * t + ρ₁ = ρ₁ - t := by ring
    have e3 : 1 * t + (-ρ₂) = t - ρ₂ := by ring
    dsimp only [g', f]
    rw [e1, e2, e3, add_sub_cancel_right, add_sub_cancel_right,
      show x + 2 - 1 = x + 1 by ring, show x + 1 - 1 = x by ring,
      Real.rpow_add_one (neg_pos.mpr ht.2).ne' x]
    have ex : (-t) ^ x = (-t) ^ (x - 1) * (-t) := by
      conv_lhs => rw [← sub_add_cancel x 1, Real.rpow_add_one (neg_pos.mpr ht.2).ne' (x - 1)]
    rw [ex]
    ring
  have hi0 := intervalIntegrable_hdeSolNeg₂Integral (β₁ := β₁) hρ₁ hρ₂ hβ₂ hx
  have hi1 := intervalIntegrable_hdeSolNeg₂Integral (β₁ := β₁) hρ₁ hρ₂ hβ₂
    (by linarith : 0 < x + 1)
  have hi2 := intervalIntegrable_hdeSolNeg₂Integral (β₁ := β₁) hρ₁ hρ₂ hβ₂
    (by linarith : 0 < x + 2)
  have hint : IntervalIntegrable g' volume ρ₂ 0 :=
    ((hi2.const_mul _).add (hi1.const_mul _)).add (hi0.const_mul _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ₂.le hcont hderiv hint
  have hg0 : g 0 = 0 := by
    simp [g, Real.zero_rpow hx.ne']
  have hgρ : g ρ₂ = 0 := by
    simp [g, Real.zero_rpow (by linarith : β₂ + 1 ≠ 0)]
  rw [hg0, hgρ, sub_zero] at hftc
  have hlin : (∫ t in ρ₂..0, g' t) =
      (x + β₁ + β₂ + 2) * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ (x + 2) +
        ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) *
          hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ (x + 1) +
        ρ₁ * ρ₂ * x * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ x := by
    simp only [g']
    rw [intervalIntegral.integral_add ((hi2.const_mul _).add (hi1.const_mul _)) (hi0.const_mul _),
      intervalIntegral.integral_add (hi2.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  linarith

/-- The alternating sequence `k ↦ (-1) ^ k * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ (x₀ + k)` satisfies
the hypergeometric difference equation at every `k : ℕ` for any `x₀ > 0`. -/
theorem hdeSolNeg₂_diffEq_nat {ρ₁ ρ₂ β₁ β₂ x₀ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 0) (hβ₂ : -1 < β₂) (hx₀ : 0 < x₀) (k : ℕ) :
    (x₀ + k + β₁ + β₂ + 2) *
        ((-1 : ℝ) ^ (k + 2) * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ (x₀ + (k + 2 : ℕ))) -
      ((ρ₁ + ρ₂) * (x₀ + k + 1) + β₁ * ρ₂ + β₂ * ρ₁) *
        ((-1 : ℝ) ^ (k + 1) * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ (x₀ + (k + 1 : ℕ))) +
      ρ₁ * ρ₂ * (x₀ + k) *
        ((-1 : ℝ) ^ k * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ (x₀ + k)) = 0 := by
  have hx : 0 < x₀ + k := by positivity
  have hde := hdeSolNeg₂Integral_diffEq (β₁ := β₁) hρ₁ hρ₂ hβ₂ hx
  have h1 : x₀ + ((k + 1 : ℕ) : ℝ) = x₀ + k + 1 := by push_cast; ring
  have h2 : x₀ + ((k + 2 : ℕ) : ℝ) = x₀ + k + 2 := by push_cast; ring
  rw [h1, h2, pow_add, pow_add]
  norm_num
  linear_combination (-1 : ℝ) ^ k * hde

/-- Strict negativity of the `2 × 2` Casoratian determinant for
`(hdeSolNeg₁, (-1)^k * hdeSolNeg₂)` at `(β₃, β₃ + 1)` when `ρ₂ < 0 < ρ₁`, `-1 < β₁`, `-1 < β₂`,
and `0 < β₃`. -/
theorem hdeSolNeg_det_neg {ρ₁ ρ₂ β₁ β₂ β₃ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 0) (hβ₁ : -1 < β₁) (hβ₂ : -1 < β₂) (hβ₃ : 0 < β₃) :
    hdeSolNeg₁ ρ₁ ρ₂ β₁ β₂ β₃ * ((-1 : ℝ) ^ 1 * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ (β₃ + 1)) -
      hdeSolNeg₁ ρ₁ ρ₂ β₁ β₂ (β₃ + 1) *
        ((-1 : ℝ) ^ 0 * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ β₃) < 0 := by
  have ha0 := hdeSolNeg₁_pos (β₂ := β₂) hρ₁ hρ₂ hβ₁ hβ₃
  have ha1 := hdeSolNeg₁_pos (β₂ := β₂) hρ₁ hρ₂ hβ₁ (by linarith : 0 < β₃ + 1)
  have hb0 := hdeSolNeg₂Integral_pos (β₁ := β₁) hρ₁ hρ₂ hβ₂ hβ₃
  have hb1 := hdeSolNeg₂Integral_pos (β₁ := β₁) hρ₁ hρ₂ hβ₂ (by linarith : 0 < β₃ + 1)
  norm_num
  nlinarith

/-- Non-vanishing of the `2 × 2` Casoratian determinant for `(hdeSolNeg₁, (-1)^k * hdeSolNeg₂)` at
`(β₃, β₃ + 1)`. -/
theorem hdeSolNeg_det_ne_zero {ρ₁ ρ₂ β₁ β₂ β₃ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 0) (hβ₁ : -1 < β₁) (hβ₂ : -1 < β₂) (hβ₃ : 0 < β₃) :
    hdeSolNeg₁ ρ₁ ρ₂ β₁ β₂ β₃ * ((-1 : ℝ) ^ 1 * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ (β₃ + 1)) -
      hdeSolNeg₁ ρ₁ ρ₂ β₁ β₂ (β₃ + 1) *
        ((-1 : ℝ) ^ 0 * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ β₃) ≠ 0 :=
  (hdeSolNeg_det_neg hρ₁ hρ₂ hβ₁ hβ₂ hβ₃).ne

private lemma isHypergeomDiffEq_cos_hdeSolNeg₂ {ρ₁ ρ₂ β₁ β₂ β₃ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 0) (hβ₂ : -1 < β₂) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂
      (fun x ↦ Real.cos (Real.pi * (x - β₃)) * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ x) (Ioi 0) := by
  intro x (hx : 0 < x)
  have h1 : Real.cos (Real.pi * (x + 1 - β₃)) = -Real.cos (Real.pi * (x - β₃)) := by
    rw [show Real.pi * (x + 1 - β₃) = Real.pi * (x - β₃) + Real.pi by ring, Real.cos_add_pi]
  have h2 : Real.cos (Real.pi * (x + 2 - β₃)) = Real.cos (Real.pi * (x - β₃)) := by
    rw [show Real.pi * (x + 2 - β₃) = Real.pi * (x - β₃) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  dsimp only
  rw [h1, h2]
  linear_combination
    Real.cos (Real.pi * (x - β₃)) * hdeSolNeg₂Integral_diffEq (β₁ := β₁) hρ₁ hρ₂ hβ₂ hx

/-- Basis representation theorem in the opposite-sign root regime `ρ₂ < 0 < ρ₁`: every solution
`ℓ` to `IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂` on `{β₃ + k | k : ℕ}` (with `-1 < β₁`, `-1 < β₂`, `0 < β₃`)
is a linear combination of `hdeSolNeg₁` and `k ↦ (-1) ^ k * hdeSolNeg₂Integral`. -/
theorem exists_coeff_eq_hdeSolNeg {ρ₁ ρ₂ β₁ β₂ β₃ : ℝ} {ℓ : ℝ → ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 0) (hβ₁ : -1 < β₁) (hβ₂ : -1 < β₂) (hβ₃ : 0 < β₃)
    (hℓ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ {β₃ + (k : ℝ) | k : ℕ}) :
    ∃ δ₁ δ₂ : ℝ, ∀ k : ℕ,
      ℓ (β₃ + k) = δ₁ * hdeSolNeg₁ ρ₁ ρ₂ β₁ β₂ (β₃ + k) +
        δ₂ * (-1 : ℝ) ^ k * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ (β₃ + k) := by
  obtain ⟨δ₁, δ₂, hinit₀, hinit₁⟩ :=
    exists_pair_eq_of_det_ne_zero (hdeSolNeg_det_ne_zero hρ₁ hρ₂ hβ₁ hβ₂ hβ₃)
      (y₀ := ℓ β₃) (y₁ := ℓ (β₃ + 1))
  refine ⟨δ₁, δ₂, fun k ↦ ?_⟩
  let ℓ₂ : ℝ → ℝ := fun x ↦
    δ₁ * hdeSolNeg₁ ρ₁ ρ₂ β₁ β₂ x +
      δ₂ * (Real.cos (Real.pi * (x - β₃)) * hdeSolNeg₂Integral ρ₁ ρ₂ β₁ β₂ x)
  have hsub : {β₃ + (k : ℝ) | k : ℕ} ⊆ Ioi (0 : ℝ) := by
    rintro x ⟨n, rfl⟩
    exact add_pos_of_pos_of_nonneg hβ₃ (Nat.cast_nonneg n)
  have hℓ₂ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ₂ {β₃ + (k : ℝ) | k : ℕ} :=
    ((isHypergeomDiffEq_hdeSolNeg₁ hρ₁ hρ₂ hβ₁).const_mul δ₁ |>.add
      ((isHypergeomDiffEq_cos_hdeSolNeg₂ hρ₁ hρ₂ hβ₂).const_mul δ₂)).mono hsub
  have h0 : ℓ β₃ = ℓ₂ β₃ := by
    simpa [ℓ₂] using hinit₀.symm
  have h1 : ℓ (β₃ + 1) = ℓ₂ (β₃ + 1) := by
    simpa [ℓ₂, Real.cos_pi] using hinit₁.symm
  have heq := hℓ.eq_of_eq_init hℓ₂
    (fun n ↦ by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) h0 h1 k
  have hcos : Real.cos (Real.pi * (β₃ + k - β₃)) = (-1 : ℝ) ^ k := by
    rw [add_sub_cancel_left, mul_comm]
    exact Real.cos_nat_mul_pi k
  dsimp only [ℓ₂] at heq
  rw [hcos, ← mul_assoc] at heq
  exact heq

end NegCase

/-! ### 4. Case (ii): Same-Sign Roots `0 < ρ₁ < ρ₂` -/

section PosCase

/-- First Batchelder Euler integral solution on `[0, ρ₁]` in the same-sign root regime
`0 < ρ₁ < ρ₂`:
`hdeSolPos₁ ρ₁ ρ₂ β₁ β₂ x = ∫ t in 0..ρ₁, t ^ (x - 1) * (ρ₁ - t) ^ β₁ * (ρ₂ - t) ^ β₂`. -/
def hdeSolPos₁ (ρ₁ ρ₂ β₁ β₂ x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ρ₁, t ^ (x - 1) * (ρ₁ - t) ^ β₁ * (ρ₂ - t) ^ β₂

/-- Definitional expansion of `Hypergeometric.hdeSolPos₁`. -/
theorem hdeSolPos₁_def (ρ₁ ρ₂ β₁ β₂ x : ℝ) :
    hdeSolPos₁ ρ₁ ρ₂ β₁ β₂ x =
      ∫ t in (0 : ℝ)..ρ₁, t ^ (x - 1) * (ρ₁ - t) ^ β₁ * (ρ₂ - t) ^ β₂ :=
  rfl

/-- Second Batchelder Euler integral solution on `[ρ₁, ρ₂]` in the same-sign root regime
`0 < ρ₁ < ρ₂`:
`hdeSolPos₂ ρ₁ ρ₂ β₁ β₂ x = ∫ t in ρ₁..ρ₂, t ^ (x - 1) * (t - ρ₁) ^ β₁ * (ρ₂ - t) ^ β₂`. -/
def hdeSolPos₂ (ρ₁ ρ₂ β₁ β₂ x : ℝ) : ℝ :=
  ∫ t in ρ₁..ρ₂, t ^ (x - 1) * (t - ρ₁) ^ β₁ * (ρ₂ - t) ^ β₂

/-- Definitional expansion of `Hypergeometric.hdeSolPos₂`. -/
theorem hdeSolPos₂_def (ρ₁ ρ₂ β₁ β₂ x : ℝ) :
    hdeSolPos₂ ρ₁ ρ₂ β₁ β₂ x =
      ∫ t in ρ₁..ρ₂, t ^ (x - 1) * (t - ρ₁) ^ β₁ * (ρ₂ - t) ^ β₂ :=
  rfl

/-- Interval integrability of the `hdeSolPos₁` integrand on `[0, ρ₁]` for `0 < ρ₁ < ρ₂`,
`-1 < β₁`, and `0 < x`. -/
theorem intervalIntegrable_hdeSolPos₁ {ρ₁ ρ₂ β₁ β₂ x : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hβ₁ : -1 < β₁) (hx : 0 < x) :
    IntervalIntegrable (fun t ↦ t ^ (x - 1) * (ρ₁ - t) ^ β₁ * (ρ₂ - t) ^ β₂) volume 0 ρ₁ := by
  have hcont : ContinuousOn (fun t ↦ (ρ₂ - t) ^ β₂) (Icc 0 ρ₁) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [ht.2])
  have hint :=
    intervalIntegrable_sub_rpow_mul_sub_rpow_mul hρ₁ (by linarith : -1 < x - 1) hβ₁ hcont
  refine hint.congr_uIoo fun t _ ↦ ?_
  simp only [sub_zero]

/-- Interval integrability of the `hdeSolPos₂` integrand on `[ρ₁, ρ₂]` for `0 < ρ₁ < ρ₂`,
`-1 < β₁`, `-1 < β₂`, and any `x : ℝ`. -/
theorem intervalIntegrable_hdeSolPos₂ {ρ₁ ρ₂ β₁ β₂ x : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hβ₁ : -1 < β₁) (hβ₂ : -1 < β₂) :
    IntervalIntegrable (fun t ↦ t ^ (x - 1) * (t - ρ₁) ^ β₁ * (ρ₂ - t) ^ β₂) volume ρ₁ ρ₂ := by
  have hcont : ContinuousOn (fun t ↦ t ^ (x - 1)) (Icc ρ₁ ρ₂) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (by dsimp; linarith [ht.1])
  have hint := intervalIntegrable_sub_rpow_mul_sub_rpow_mul hρ hβ₁ hβ₂ hcont
  refine hint.congr_uIoo fun t _ ↦ ?_
  dsimp only
  ring

/-- Strict positivity of `Hypergeometric.hdeSolPos₁` for `0 < ρ₁ < ρ₂`, `-1 < β₁`, and `0 < x`. -/
theorem hdeSolPos₁_pos {ρ₁ ρ₂ β₁ β₂ x : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hβ₁ : -1 < β₁) (hx : 0 < x) :
    0 < hdeSolPos₁ ρ₁ ρ₂ β₁ β₂ x := by
  rw [hdeSolPos₁_def]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_hdeSolPos₁ hρ₁ hρ hβ₁ hx) (fun t ht ↦ ?_) hρ₁
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _)
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _))
    (Real.rpow_pos_of_pos (by linarith [ht.2]) _)

/-- Strict positivity of `Hypergeometric.hdeSolPos₂` for `0 < ρ₁ < ρ₂`, `-1 < β₁`, `-1 < β₂`, and
any `x : ℝ`. -/
theorem hdeSolPos₂_pos {ρ₁ ρ₂ β₁ β₂ x : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hβ₁ : -1 < β₁) (hβ₂ : -1 < β₂) :
    0 < hdeSolPos₂ ρ₁ ρ₂ β₁ β₂ x := by
  rw [hdeSolPos₂_def]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_hdeSolPos₂ hρ₁ hρ hβ₁ hβ₂) (fun t ht ↦ ?_) hρ
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith [ht.1]) _)
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _))
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)

/-- The first Batchelder integral `Hypergeometric.hdeSolPos₁` solves `IsHypergeomDiffEq` on
`Set.Ioi 0` whenever `0 < ρ₁ < ρ₂` and `-1 < β₁`. -/
theorem isHypergeomDiffEq_hdeSolPos₁ {ρ₁ ρ₂ β₁ β₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hβ₁ : -1 < β₁) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ (hdeSolPos₁ ρ₁ ρ₂ β₁ β₂) (Ioi 0) := by
  intro x (hx : 0 < x)
  let f : ℝ → ℝ → ℝ := fun y t ↦ t ^ (y - 1) * (ρ₁ - t) ^ β₁ * (ρ₂ - t) ^ β₂
  let g : ℝ → ℝ := fun t ↦
    (1 * t + 0) ^ x * ((-1) * t + ρ₁) ^ (β₁ + 1) * ((-1) * t + ρ₂) ^ (β₂ + 1)
  let g' : ℝ → ℝ := fun t ↦
    (x + β₁ + β₂ + 2) * f (x + 2) t -
      ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) * f (x + 1) t +
      ρ₁ * ρ₂ * x * f x t
  have hcont : ContinuousOn g (Icc 0 ρ₁) := by
    refine (((Real.continuous_rpow_const hx.le).comp (by fun_prop)).continuousOn.mul
      (((Real.continuous_rpow_const (by linarith)).comp
        (by fun_prop)).continuousOn)).mul ?_
    exact ((continuousOn_const.mul continuousOn_id).add continuousOn_const).rpow_const
      fun t ht ↦ Or.inl (by dsimp; linarith [ht.2])
  have hderiv : ∀ t ∈ Ioo 0 ρ₁, HasDerivAt g (g' t) t := by
    intro t ht
    have ht1 : 0 < 1 * t + 0 := by linarith [ht.1]
    have ht2 : 0 < (-1) * t + ρ₁ := by linarith [ht.2]
    have ht3 : 0 < (-1) * t + ρ₂ := by linarith [ht.2]
    refine (hasDerivAt_three_affine_rpow ht1 ht2 ht3).congr_deriv ?_
    have e1 : 1 * t + 0 = t := by ring
    have e2 : (-1) * t + ρ₁ = ρ₁ - t := by ring
    have e3 : (-1) * t + ρ₂ = ρ₂ - t := by ring
    dsimp only [g', f]
    rw [e1, e2, e3, add_sub_cancel_right, add_sub_cancel_right,
      show x + 2 - 1 = x + 1 by ring, show x + 1 - 1 = x by ring,
      Real.rpow_add_one ht.1.ne' x]
    have ex : t ^ x = t ^ (x - 1) * t := by
      conv_lhs => rw [← sub_add_cancel x 1, Real.rpow_add_one ht.1.ne' (x - 1)]
    rw [ex]
    ring
  have hi0 := intervalIntegrable_hdeSolPos₁ (β₂ := β₂) hρ₁ hρ hβ₁ hx
  have hi1 := intervalIntegrable_hdeSolPos₁ (β₂ := β₂) hρ₁ hρ hβ₁ (by linarith : 0 < x + 1)
  have hi2 := intervalIntegrable_hdeSolPos₁ (β₂ := β₂) hρ₁ hρ hβ₁ (by linarith : 0 < x + 2)
  have hint : IntervalIntegrable g' volume 0 ρ₁ :=
    ((hi2.const_mul _).sub (hi1.const_mul _)).add (hi0.const_mul _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ₁.le hcont hderiv hint
  have hgρ : g ρ₁ = 0 := by
    simp [g, Real.zero_rpow (by linarith : β₁ + 1 ≠ 0)]
  have hg0 : g 0 = 0 := by
    simp [g, Real.zero_rpow hx.ne']
  rw [hgρ, hg0, sub_zero] at hftc
  have hlin : (∫ t in (0 : ℝ)..ρ₁, g' t) =
      (x + β₁ + β₂ + 2) * hdeSolPos₁ ρ₁ ρ₂ β₁ β₂ (x + 2) -
        ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) * hdeSolPos₁ ρ₁ ρ₂ β₁ β₂ (x + 1) +
        ρ₁ * ρ₂ * x * hdeSolPos₁ ρ₁ ρ₂ β₁ β₂ x := by
    simp only [g']
    rw [intervalIntegral.integral_add ((hi2.const_mul _).sub (hi1.const_mul _)) (hi0.const_mul _),
      intervalIntegral.integral_sub (hi2.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  linarith

/-- The second Batchelder integral `Hypergeometric.hdeSolPos₂` solves `IsHypergeomDiffEq` on
`Set.Ioi 0` whenever `0 < ρ₁ < ρ₂`, `-1 < β₁`, and `-1 < β₂`. -/
theorem isHypergeomDiffEq_hdeSolPos₂ {ρ₁ ρ₂ β₁ β₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hβ₁ : -1 < β₁) (hβ₂ : -1 < β₂) :
    IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ (hdeSolPos₂ ρ₁ ρ₂ β₁ β₂) (Ioi 0) := by
  intro x _
  let f : ℝ → ℝ → ℝ := fun y t ↦ t ^ (y - 1) * (t - ρ₁) ^ β₁ * (ρ₂ - t) ^ β₂
  let g : ℝ → ℝ := fun t ↦
    (1 * t + 0) ^ x * (1 * t + (-ρ₁)) ^ (β₁ + 1) * ((-1) * t + ρ₂) ^ (β₂ + 1)
  let g' : ℝ → ℝ := fun t ↦
    -((x + β₁ + β₂ + 2) * f (x + 2) t -
      ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) * f (x + 1) t +
      ρ₁ * ρ₂ * x * f x t)
  have hcont : ContinuousOn g (Icc ρ₁ ρ₂) := by
    refine (((continuousOn_const.mul continuousOn_id).add continuousOn_const |>.rpow_const
      fun t ht ↦ Or.inl (by dsimp; linarith [ht.1])).mul
      (((Real.continuous_rpow_const (by linarith)).comp (by fun_prop)).continuousOn)).mul
      (((Real.continuous_rpow_const (by linarith)).comp (by fun_prop)).continuousOn)
  have hderiv : ∀ t ∈ Ioo ρ₁ ρ₂, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < 1 * t + 0 := by linarith [ht.1]
    have ht2 : 0 < 1 * t + (-ρ₁) := by linarith [ht.1]
    have ht3 : 0 < (-1) * t + ρ₂ := by linarith [ht.2]
    refine (hasDerivAt_three_affine_rpow ht1 ht2 ht3).congr_deriv ?_
    have e1 : 1 * t + 0 = t := by ring
    have e2 : 1 * t + (-ρ₁) = t - ρ₁ := by ring
    have e3 : (-1) * t + ρ₂ = ρ₂ - t := by ring
    dsimp only [g', f]
    rw [e1, e2, e3, add_sub_cancel_right, add_sub_cancel_right,
      show x + 2 - 1 = x + 1 by ring, show x + 1 - 1 = x by ring,
      Real.rpow_add_one ht0.ne' x]
    have ex : t ^ x = t ^ (x - 1) * t := by
      conv_lhs => rw [← sub_add_cancel x 1, Real.rpow_add_one ht0.ne' (x - 1)]
    rw [ex]
    ring
  have hi0 := intervalIntegrable_hdeSolPos₂ (x := x) hρ₁ hρ hβ₁ hβ₂
  have hi1 := intervalIntegrable_hdeSolPos₂ (x := x + 1) hρ₁ hρ hβ₁ hβ₂
  have hi2 := intervalIntegrable_hdeSolPos₂ (x := x + 2) hρ₁ hρ hβ₁ hβ₂
  have hint : IntervalIntegrable g' volume ρ₁ ρ₂ :=
    (((hi2.const_mul _).sub (hi1.const_mul _)).add (hi0.const_mul _)).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ.le hcont hderiv hint
  have hgρ₂ : g ρ₂ = 0 := by
    simp [g, Real.zero_rpow (by linarith : β₂ + 1 ≠ 0)]
  have hgρ₁ : g ρ₁ = 0 := by
    simp [g, Real.zero_rpow (by linarith : β₁ + 1 ≠ 0)]
  rw [hgρ₂, hgρ₁, sub_zero] at hftc
  have hlin : (∫ t in ρ₁..ρ₂, g' t) =
      -((x + β₁ + β₂ + 2) * hdeSolPos₂ ρ₁ ρ₂ β₁ β₂ (x + 2) -
        ((ρ₁ + ρ₂) * (x + 1) + β₁ * ρ₂ + β₂ * ρ₁) * hdeSolPos₂ ρ₁ ρ₂ β₁ β₂ (x + 1) +
        ρ₁ * ρ₂ * x * hdeSolPos₂ ρ₁ ρ₂ β₁ β₂ x) := by
    simp only [g', intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_add ((hi2.const_mul _).sub (hi1.const_mul _)) (hi0.const_mul _),
      intervalIntegral.integral_sub (hi2.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  linarith

/-- On `(0, ρ₁)`, `t < ρ₁`, so `hdeSolPos₁ ... (x + 1) < ρ₁ * hdeSolPos₁ ... x`. -/
theorem hdeSolPos₁_add_one_lt {ρ₁ ρ₂ β₁ β₂ x : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hβ₁ : -1 < β₁) (hx : 0 < x) :
    hdeSolPos₁ ρ₁ ρ₂ β₁ β₂ (x + 1) < ρ₁ * hdeSolPos₁ ρ₁ ρ₂ β₁ β₂ x := by
  rw [← sub_pos, hdeSolPos₁_def, hdeSolPos₁_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      ((intervalIntegrable_hdeSolPos₁ hρ₁ hρ hβ₁ hx).const_mul ρ₁)
      (intervalIntegrable_hdeSolPos₁ hρ₁ hρ hβ₁ (by linarith : 0 < x + 1))]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (((intervalIntegrable_hdeSolPos₁ hρ₁ hρ hβ₁ hx).const_mul ρ₁).sub
      (intervalIntegrable_hdeSolPos₁ hρ₁ hρ hβ₁ (by linarith : 0 < x + 1)))
    (fun t ht ↦ ?_) hρ₁
  have ex : t ^ ((x + 1) - 1) = t ^ (x - 1) * t := by
    rw [add_sub_cancel_right]
    conv_lhs => rw [← sub_add_cancel x 1, Real.rpow_add_one ht.1.ne' (x - 1)]
  rw [ex, show ρ₁ * (t ^ (x - 1) * (ρ₁ - t) ^ β₁ * (ρ₂ - t) ^ β₂) -
      t ^ (x - 1) * t * (ρ₁ - t) ^ β₁ * (ρ₂ - t) ^ β₂ =
      (ρ₁ - t) * (t ^ (x - 1) * (ρ₁ - t) ^ β₁ * (ρ₂ - t) ^ β₂) by ring]
  exact mul_pos (sub_pos.mpr ht.2) (mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _)
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _))
    (Real.rpow_pos_of_pos (by linarith [ht.2]) _))

/-- On `(ρ₁, ρ₂)`, `ρ₁ < t`, so `ρ₁ * hdeSolPos₂ ... x < hdeSolPos₂ ... (x + 1)`. -/
theorem mul_hdeSolPos₂_lt_add_one {ρ₁ ρ₂ β₁ β₂ x : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hβ₁ : -1 < β₁) (hβ₂ : -1 < β₂) :
    ρ₁ * hdeSolPos₂ ρ₁ ρ₂ β₁ β₂ x < hdeSolPos₂ ρ₁ ρ₂ β₁ β₂ (x + 1) := by
  rw [← sub_pos, hdeSolPos₂_def, hdeSolPos₂_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      (intervalIntegrable_hdeSolPos₂ (x := x + 1) hρ₁ hρ hβ₁ hβ₂)
      ((intervalIntegrable_hdeSolPos₂ (x := x) hρ₁ hρ hβ₁ hβ₂).const_mul ρ₁)]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_hdeSolPos₂ (x := x + 1) hρ₁ hρ hβ₁ hβ₂).sub
      ((intervalIntegrable_hdeSolPos₂ (x := x) hρ₁ hρ hβ₁ hβ₂).const_mul ρ₁))
    (fun t ht ↦ ?_) hρ
  have ht0 : 0 < t := by linarith [ht.1]
  have ex : t ^ ((x + 1) - 1) = t ^ (x - 1) * t := by
    rw [add_sub_cancel_right]
    conv_lhs => rw [← sub_add_cancel x 1, Real.rpow_add_one ht0.ne' (x - 1)]
  rw [ex, show t ^ (x - 1) * t * (t - ρ₁) ^ β₁ * (ρ₂ - t) ^ β₂ -
      ρ₁ * (t ^ (x - 1) * (t - ρ₁) ^ β₁ * (ρ₂ - t) ^ β₂) =
      (t - ρ₁) * (t ^ (x - 1) * (t - ρ₁) ^ β₁ * (ρ₂ - t) ^ β₂) by ring]
  exact mul_pos (sub_pos.mpr ht.1) (mul_pos (mul_pos (Real.rpow_pos_of_pos ht0 _)
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _))
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _))

/-- Strict positivity of the `2 × 2` Casoratian determinant for `(hdeSolPos₁, hdeSolPos₂)` at
`(β₃, β₃ + 1)` when `0 < ρ₁ < ρ₂`, `-1 < β₁`, `-1 < β₂`, and `0 < β₃`. -/
theorem hdeSolPos_det_pos {ρ₁ ρ₂ β₁ β₂ β₃ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hβ₁ : -1 < β₁) (hβ₂ : -1 < β₂) (hβ₃ : 0 < β₃) :
    0 < hdeSolPos₁ ρ₁ ρ₂ β₁ β₂ β₃ * hdeSolPos₂ ρ₁ ρ₂ β₁ β₂ (β₃ + 1) -
      hdeSolPos₁ ρ₁ ρ₂ β₁ β₂ (β₃ + 1) * hdeSolPos₂ ρ₁ ρ₂ β₁ β₂ β₃ := by
  have hc0 := hdeSolPos₁_pos (β₂ := β₂) hρ₁ hρ hβ₁ hβ₃
  have hd0 := hdeSolPos₂_pos (x := β₃) hρ₁ hρ hβ₁ hβ₂
  have hc1 := hdeSolPos₁_add_one_lt (β₂ := β₂) hρ₁ hρ hβ₁ hβ₃
  have hd1 := mul_hdeSolPos₂_lt_add_one (x := β₃) hρ₁ hρ hβ₁ hβ₂
  nlinarith

/-- Basis representation theorem in the same-sign root regime `0 < ρ₁ < ρ₂`: every solution `ℓ` to
`IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂` on `{β₃ + k | k : ℕ}` (with `-1 < β₁`, `-1 < β₂`, `0 < β₃`) is a
linear combination of `hdeSolPos₁` and `hdeSolPos₂`. -/
theorem exists_coeff_eq_hdeSolPos {ρ₁ ρ₂ β₁ β₂ β₃ : ℝ} {ℓ : ℝ → ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hβ₁ : -1 < β₁) (hβ₂ : -1 < β₂) (hβ₃ : 0 < β₃)
    (hℓ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ {β₃ + (k : ℝ) | k : ℕ}) :
    ∃ δ₁ δ₂ : ℝ, ∀ k : ℕ,
      ℓ (β₃ + k) = δ₁ * hdeSolPos₁ ρ₁ ρ₂ β₁ β₂ (β₃ + k) +
        δ₂ * hdeSolPos₂ ρ₁ ρ₂ β₁ β₂ (β₃ + k) := by
  obtain ⟨δ₁, δ₂, hinit₀, hinit₁⟩ :=
    exists_pair_eq_of_det_ne_zero (hdeSolPos_det_pos hρ₁ hρ hβ₁ hβ₂ hβ₃).ne'
      (y₀ := ℓ β₃) (y₁ := ℓ (β₃ + 1))
  refine ⟨δ₁, δ₂, fun k ↦ ?_⟩
  let ℓ₂ : ℝ → ℝ := fun x ↦
    δ₁ * hdeSolPos₁ ρ₁ ρ₂ β₁ β₂ x + δ₂ * hdeSolPos₂ ρ₁ ρ₂ β₁ β₂ x
  have hsub : {β₃ + (k : ℝ) | k : ℕ} ⊆ Ioi (0 : ℝ) := by
    rintro x ⟨n, rfl⟩
    exact add_pos_of_pos_of_nonneg hβ₃ (Nat.cast_nonneg n)
  have hℓ₂ : IsHypergeomDiffEq ρ₁ ρ₂ β₁ β₂ ℓ₂ {β₃ + (k : ℝ) | k : ℕ} :=
    ((isHypergeomDiffEq_hdeSolPos₁ hρ₁ hρ hβ₁).const_mul δ₁ |>.add
      ((isHypergeomDiffEq_hdeSolPos₂ hρ₁ hρ hβ₁ hβ₂).const_mul δ₂)).mono hsub
  exact hℓ.eq_of_eq_init hℓ₂
    (fun n ↦ by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) hinit₀.symm hinit₁.symm k

end PosCase

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Closed-form evaluation `hdeSolPos₁ 1 2 0 0 x = x⁻¹` for `0 < x`. -/
theorem hdeSolPos₁_one_two_zero_zero_eq {x : ℝ} (hx : 0 < x) :
    hdeSolPos₁ 1 2 0 0 x = x⁻¹ := by
  rw [hdeSolPos₁_def]
  have hcongr : ∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (0 : ℝ) * (2 - t) ^ (0 : ℝ) =
      ∫ t in (0 : ℝ)..1, t ^ (x - 1) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp
  rw [hcongr, integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
    Real.zero_rpow hx.ne', sub_zero, one_div]

/-- Concrete witness: `hdeSolPos₁ 1 2 0 0` satisfies `IsHypergeomDiffEq 1 2 0 0` on `Set.Ioi 0`. -/
theorem isHypergeomDiffEq_hdeSolPos₁_one_two_zero_zero :
    IsHypergeomDiffEq 1 2 0 0 (hdeSolPos₁ 1 2 0 0) (Ioi 0) :=
  isHypergeomDiffEq_hdeSolPos₁ (by norm_num) (by norm_num) (by norm_num)

/-- Concrete witness: strict positivity of the `2 × 2` Casoratian determinant at
`(ρ₁, ρ₂, β₁, β₂, β₃) = (1, 2, 0, 0, 1)`. -/
theorem hdeSolPos_det_pos_witness :
    0 < hdeSolPos₁ 1 2 0 0 1 * hdeSolPos₂ 1 2 0 0 2 -
      hdeSolPos₁ 1 2 0 0 2 * hdeSolPos₂ 1 2 0 0 1 := by
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
    hdeSolPos_det_pos (ρ₁ := 1) (ρ₂ := 2) (β₁ := 0) (β₂ := 0) (β₃ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete witness: `hdeSolNeg₁ 1 (-1) 0 0` satisfies `IsHypergeomDiffEq 1 (-1) 0 0` on
`Set.Ioi 0`. -/
theorem isHypergeomDiffEq_hdeSolNeg₁_one_neg_one_zero_zero :
    IsHypergeomDiffEq 1 (-1) 0 0 (hdeSolNeg₁ 1 (-1) 0 0) (Ioi 0) :=
  isHypergeomDiffEq_hdeSolNeg₁ (by norm_num) (by norm_num) (by norm_num)

/-- Concrete witness: strict negativity of the `2 × 2` Casoratian determinant at
`(ρ₁, ρ₂, β₁, β₂, β₃) = (1, -1, 0, 0, 1)`. -/
theorem hdeSolNeg_det_neg_witness :
    hdeSolNeg₁ 1 (-1) 0 0 1 * ((-1 : ℝ) ^ 1 * hdeSolNeg₂Integral 1 (-1) 0 0 2) -
      hdeSolNeg₁ 1 (-1) 0 0 2 * ((-1 : ℝ) ^ 0 * hdeSolNeg₂Integral 1 (-1) 0 0 1) < 0 := by
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
    hdeSolNeg_det_neg (ρ₁ := 1) (ρ₂ := -1) (β₁ := 0) (β₂ := 0) (β₃ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete shift witness: `hdeShift 2 (hdeSolPos₁ 1 2 0 0)` satisfies
`IsHypergeomDiffEq 1 2 0 1` on `Set.Ioi 0`. -/
theorem isHypergeomDiffEq_hdeShift_witness :
    IsHypergeomDiffEq 1 2 0 1 (hdeShift 2 (hdeSolPos₁ 1 2 0 0)) (Ioi 0) := by
  simpa only [zero_add] using
    isHypergeomDiffEq_hdeSolPos₁_one_two_zero_zero.hdeShift
      fun _ hx ↦ add_pos (mem_Ioi.mp hx) zero_lt_one

end Witnesses

end Hypergeometric
