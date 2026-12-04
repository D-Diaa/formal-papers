module

public import PaperLib.Probability.LevyProcess.BallTriplet

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination

/-!
# Turnstile Stream Tractability and the Fourier–Hahn–Lévy Conjecture

Develops the one-dimensional integer restriction `ProbabilityTheory.levyCharExponent1D` of
unit-ball Lévy–Khintchine characteristic exponents (Sato, *Lévy Processes and Infinitely Divisible
Distributions*, Cambridge Univ. Press, 1999, §8), its Hermitian symmetry, nonnegativity, and
quadratic submultiplicativity, together with turnstile stream tractability
`ProbabilityTheory.IsStreamTractable`, Hermitian and general Fourier–Hahn–Lévy estimability, the
Fourier–Hahn–Lévy conjecture `ProbabilityTheory.FourierHahnLevyConjecture` of Pettie and Wang, and
non-vacuity and sharpness witnesses under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.levyCharExponent1D`, `ProbabilityTheory.levyCharExponent1D_zero`,
  `ProbabilityTheory.levyCharExponent1D_neg`, `ProbabilityTheory.re_levyCharExponent1D_nonneg`,
  `ProbabilityTheory.re_levyCharExponent1D_mul_le`.
* `ProbabilityTheory.IsStreamTractable`, `ProbabilityTheory.IsHermitianFourierHahnLevyEstimable`,
  `ProbabilityTheory.IsFourierHahnLevyEstimable`,
  `ProbabilityTheory.isFourierHahnLevyEstimable_iff_hermitian`,
  `ProbabilityTheory.FourierHahnLevyConjecture`.
* `ProbabilityTheory.isStreamTractable_zero`, `ProbabilityTheory.isFourierHahnLevyEstimable_zero`,
  `ProbabilityTheory.isStreamTractable_id`, `ProbabilityTheory.isFourierHahnLevyEstimable_id`,
  `ProbabilityTheory.not_isHermitianFourierHahnLevyEstimable_id`,
  `ProbabilityTheory.not_isFourierHahnLevyEstimable_fourthPower`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace ComplexConjugate

namespace ProbabilityTheory

/-! ### One-dimensional integer Lévy characteristic exponents -/

section OneDimExponent

/-- Restriction of the unit-ball Lévy–Khintchine characteristic exponent of a one-dimensional
triplet `τ : BallLevyTriplet 1` to integer frequencies $z \in \mathbb{Z}$. -/
def levyCharExponent1D (τ : BallLevyTriplet 1) (z : ℤ) : ℂ :=
  τ.charExponent (EuclideanSpace.single 0 (z : ℝ))

/-- Defining equation for `ProbabilityTheory.levyCharExponent1D`. -/
theorem levyCharExponent1D_def (τ : BallLevyTriplet 1) (z : ℤ) :
    levyCharExponent1D τ z = τ.charExponent (EuclideanSpace.single 0 (z : ℝ)) := by rfl

/-- Evaluation of `levyCharExponent1D` at zero vanishes. -/
@[simp, grind =]
theorem levyCharExponent1D_zero (τ : BallLevyTriplet 1) : levyCharExponent1D τ 0 = 0 := by
  have h0 : EuclideanSpace.single (0 : Fin 1) ((0 : ℤ) : ℝ) = 0 := by ext i; simp
  rw [levyCharExponent1D_def, h0, BallLevyTriplet.charExponent_zero]

/-- Hermitian symmetry $\psi_\tau(-z) = \overline{\psi_\tau(z)}$ for one-dimensional unit-ball
Lévy triplets at integer frequencies. -/
@[simp, grind =]
theorem levyCharExponent1D_neg (τ : BallLevyTriplet 1) (z : ℤ) :
    levyCharExponent1D τ (-z) = star (levyCharExponent1D τ z) := by
  have hneg : EuclideanSpace.single (0 : Fin 1) ((-z : ℤ) : ℝ) =
      -EuclideanSpace.single (0 : Fin 1) (z : ℝ) := by ext i; fin_cases i; simp
  rw [levyCharExponent1D_def, levyCharExponent1D_def, hneg, BallLevyTriplet.charExponent_neg]

/-- Nonnegativity of $\mathrm{Re}\,\psi_\tau(z)$ for every one-dimensional unit-ball Lévy triplet
and $z \in \mathbb{Z}$. -/
theorem re_levyCharExponent1D_nonneg (τ : BallLevyTriplet 1) (z : ℤ) :
    0 ≤ (levyCharExponent1D τ z).re := by
  rw [levyCharExponent1D_def]; exact τ.re_charExponent_nonneg _

private lemma abs_sin_nat_mul_le (m : ℕ) (θ : ℝ) :
    |Real.sin ((m : ℝ) * θ)| ≤ (m : ℝ) * |Real.sin θ| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ by push_cast; ring, Real.sin_add]
    refine ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ)
      (abs_nonneg (Real.sin ((m : ℝ) * θ)))
    have h2 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one ((m : ℝ) * θ))
      (abs_nonneg (Real.sin θ))
    push_cast; linarith

private lemma one_sub_cos_eq_two_sin_sq (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have hc := Real.cos_two_mul (x / 2); have hs := Real.sin_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hc; linarith

private lemma one_sub_cos_int_mul_le (m : ℤ) (θ : ℝ) :
    1 - Real.cos ((m : ℝ) * θ) ≤ (m : ℝ) ^ 2 * (1 - Real.cos θ) := by
  have hnat : ∀ k : ℕ, 1 - Real.cos ((k : ℝ) * θ) ≤ (k : ℝ) ^ 2 * (1 - Real.cos θ) := fun k ↦ by
    rw [one_sub_cos_eq_two_sin_sq, one_sub_cos_eq_two_sin_sq,
      show (k : ℝ) * θ / 2 = (k : ℝ) * (θ / 2) by ring, ← sq_abs (Real.sin _),
      ← sq_abs (Real.sin (θ / 2))]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) (abs_sin_nat_mul_le k (θ / 2)) 2]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using hnat k
  · rw [show ((-(k : ℤ) : ℤ) : ℝ) * θ = -((k : ℝ) * θ) by push_cast; ring, Real.cos_neg,
      show ((-(k : ℤ) : ℤ) : ℝ) ^ 2 = (k : ℝ) ^ 2 by push_cast; ring]
    exact hnat k

/-- Quadratic submultiplicativity $\mathrm{Re}\,\psi_\tau(m z) \le m^2 \mathrm{Re}\,\psi_\tau(z)$
for every one-dimensional unit-ball Lévy triplet and $m, z \in \mathbb{Z}$. -/
theorem re_levyCharExponent1D_mul_le (τ : BallLevyTriplet 1) (m : ℤ) (z : ℤ) :
    (levyCharExponent1D τ (m * z)).re ≤ (m : ℝ) ^ 2 * (levyCharExponent1D τ z).re := by
  rw [levyCharExponent1D_def, levyCharExponent1D_def, τ.re_charExponent_eq, τ.re_charExponent_eq]
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (z : ℝ)
  rw [show EuclideanSpace.single (0 : Fin 1) ((m * z : ℤ) : ℝ) = (m : ℝ) • u by
    ext i; simp [u, EuclideanSpace.single]]
  have hcov : (1 / 2 : ℝ) * (((m : ℝ) • u).ofLp ⬝ᵥ τ.cov.mulVec ((m : ℝ) • u).ofLp) =
      (m : ℝ) ^ 2 * ((1 / 2 : ℝ) * (u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp)) := by
    change (1 / 2 : ℝ) * (((m : ℝ) • u.ofLp) ⬝ᵥ τ.cov.mulVec ((m : ℝ) • u.ofLp)) = _
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have hjump : ∫ x, (1 - Real.cos ⟪(m : ℝ) • u, x⟫) ∂τ.levyMeasure ≤
      (m : ℝ) ^ 2 * ∫ x, (1 - Real.cos ⟪u, x⟫) ∂τ.levyMeasure := by
    rw [← integral_const_mul]
    exact integral_mono (τ.isLevyMeasure.integrable_one_sub_cos ((m : ℝ) • u))
      ((τ.isLevyMeasure.integrable_one_sub_cos u).const_mul ((m : ℝ) ^ 2)) fun x ↦ by
        rw [real_inner_smul_left]; exact one_sub_cos_int_mul_le m ⟪u, x⟫
  change (1 / 2 : ℝ) * (((m : ℝ) • u).ofLp ⬝ᵥ τ.cov.mulVec ((m : ℝ) • u).ofLp) +
      ∫ x, (1 - Real.cos ⟪(m : ℝ) • u, x⟫) ∂τ.levyMeasure ≤
    (m : ℝ) ^ 2 * ((1 / 2 : ℝ) * (u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp) +
      ∫ x, (1 - Real.cos ⟪u, x⟫) ∂τ.levyMeasure)
  linarith

end OneDimExponent

/-! ### Turnstile stream tractability and the Fourier–Hahn–Lévy conjecture -/

section StreamTractabilityAndConjecture

/-- Turnstile stream tractability of $f : \mathbb{Z} \to \mathbb{C}$ (Pettie and Wang):
$f(0) = 0$, and for every polynomial coordinate bound $M \le C_M (n + 2)^{k_M}$ there exist
$C > 0$ and $k \in \mathbb{N}$ such that for every stream length $n$, bound $M$, and relative
error $\varepsilon > 0$, there exists a probability space $(\Omega, P)$ and a measurable mergeable
$s$-bit sketch with $s \le C (\varepsilon^{-1} + \log(n + 2))^k$ that
$(1 \pm \varepsilon)$-estimates $\sum_v f(x_v)$ with probability at least $2/3$ on $[-M, M]^n$. -/
def IsStreamTractable (f : ℤ → ℂ) : Prop :=
  f 0 = 0 ∧ ∀ (C_M : ℝ) (k_M : ℕ), 0 < C_M → ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ (n M : ℕ) (ε : ℝ), (M : ℝ) ≤ C_M * (n + 2 : ℝ) ^ k_M → 0 < ε →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (s : ℕ) (sketch : (Fin n → ℤ) → Ω → Fin (2 ^ s))
        (merge : Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ s)) (est : Fin (2 ^ s) → ℂ),
        (∀ x, Measurable (sketch x)) ∧
        (∀ ω x y, sketch (x + y) ω = merge (sketch x ω) (sketch y ω)) ∧
        (s : ℝ) ≤ C * (ε⁻¹ + Real.log (n + 2)) ^ k ∧
        ∀ x : Fin n → ℤ, (∀ v, |x v| ≤ (M : ℤ)) →
          P {ω | ‖est (sketch x ω) - ∑ v, f (x v)‖ ≤ ε * ‖∑ v, f (x v)‖} ≥ 2 / 3

/-- Defining equivalence for `ProbabilityTheory.IsStreamTractable`. -/
theorem isStreamTractable_def (f : ℤ → ℂ) :
    IsStreamTractable f ↔ f 0 = 0 ∧ ∀ (C_M : ℝ) (k_M : ℕ), 0 < C_M → ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ (n M : ℕ) (ε : ℝ), (M : ℝ) ≤ C_M * (n + 2 : ℝ) ^ k_M → 0 < ε →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (s : ℕ) (sketch : (Fin n → ℤ) → Ω → Fin (2 ^ s))
          (merge : Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ s)) (est : Fin (2 ^ s) → ℂ),
          (∀ x, Measurable (sketch x)) ∧
          (∀ ω x y, sketch (x + y) ω = merge (sketch x ω) (sketch y ω)) ∧
          (s : ℝ) ≤ C * (ε⁻¹ + Real.log (n + 2)) ^ k ∧
          ∀ x : Fin n → ℤ, (∀ v, |x v| ≤ (M : ℤ)) →
            P {ω | ‖est (sketch x ω) - ∑ v, f (x v)‖ ≤ ε * ‖∑ v, f (x v)‖} ≥ 2 / 3 := by rfl

/-- Equivalence characterization of `ProbabilityTheory.IsStreamTractable`. -/
theorem isStreamTractable_iff (f : ℤ → ℂ) :
    IsStreamTractable f ↔ f 0 = 0 ∧ ∀ (C_M : ℝ) (k_M : ℕ), 0 < C_M → ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ (n M : ℕ) (ε : ℝ), (M : ℝ) ≤ C_M * (n + 2 : ℝ) ^ k_M → 0 < ε →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (s : ℕ) (sketch : (Fin n → ℤ) → Ω → Fin (2 ^ s))
          (merge : Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ s)) (est : Fin (2 ^ s) → ℂ),
          (∀ x, Measurable (sketch x)) ∧
          (∀ ω x y, sketch (x + y) ω = merge (sketch x ω) (sketch y ω)) ∧
          (s : ℝ) ≤ C * (ε⁻¹ + Real.log (n + 2)) ^ k ∧
          ∀ x : Fin n → ℤ, (∀ v, |x v| ≤ (M : ℤ)) →
            P {ω | ‖est (sketch x ω) - ∑ v, f (x v)‖ ≤ ε * ‖∑ v, f (x v)‖} ≥ 2 / 3 := by rfl

/-- Two-exponent (Hermitian) Fourier–Hahn–Lévy estimability for $f : \mathbb{Z} \to \mathbb{C}$:
on every polynomial domain $[-M, M]$ ($M \le C_M (n + 2)^{k_M}$), $f$ agrees with a difference
$\psi_{\tau_+} - \psi_{\tau_-}$ of one-dimensional unit-ball Lévy characteristic exponents with
polylogarithmic cancellation ratio across all streams $x \in [-M, M]^n$. -/
def IsHermitianFourierHahnLevyEstimable (f : ℤ → ℂ) : Prop :=
  ∀ (C_M : ℝ) (k_M : ℕ), 0 < C_M → ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ (n M : ℕ), (M : ℝ) ≤ C_M * (n + 2 : ℝ) ^ k_M → ∃ (τPos τNeg : BallLevyTriplet 1),
      (∀ z : ℤ, |z| ≤ (M : ℤ) → f z = levyCharExponent1D τPos z - levyCharExponent1D τNeg z) ∧
      (∀ x : Fin n → ℤ, (∀ v, |x v| ≤ (M : ℤ)) →
        ‖∑ v, levyCharExponent1D τPos (x v)‖ + ‖∑ v, levyCharExponent1D τNeg (x v)‖ ≤
          C * (Real.log (n + 2)) ^ k * ‖∑ v, f (x v)‖)

/-- Defining equivalence for `ProbabilityTheory.IsHermitianFourierHahnLevyEstimable`. -/
theorem isHermitianFourierHahnLevyEstimable_def (f : ℤ → ℂ) :
    IsHermitianFourierHahnLevyEstimable f ↔
      ∀ (C_M : ℝ) (k_M : ℕ), 0 < C_M → ∃ (C : ℝ) (k : ℕ), 0 < C ∧
        ∀ (n M : ℕ), (M : ℝ) ≤ C_M * (n + 2 : ℝ) ^ k_M → ∃ (τPos τNeg : BallLevyTriplet 1),
          (∀ z : ℤ, |z| ≤ (M : ℤ) → f z = levyCharExponent1D τPos z - levyCharExponent1D τNeg z) ∧
          (∀ x : Fin n → ℤ, (∀ v, |x v| ≤ (M : ℤ)) →
            ‖∑ v, levyCharExponent1D τPos (x v)‖ + ‖∑ v, levyCharExponent1D τNeg (x v)‖ ≤
              C * (Real.log (n + 2)) ^ k * ‖∑ v, f (x v)‖) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.IsHermitianFourierHahnLevyEstimable`. -/
theorem isHermitianFourierHahnLevyEstimable_iff (f : ℤ → ℂ) :
    IsHermitianFourierHahnLevyEstimable f ↔
      ∀ (C_M : ℝ) (k_M : ℕ), 0 < C_M → ∃ (C : ℝ) (k : ℕ), 0 < C ∧
        ∀ (n M : ℕ), (M : ℝ) ≤ C_M * (n + 2 : ℝ) ^ k_M → ∃ (τPos τNeg : BallLevyTriplet 1),
          (∀ z : ℤ, |z| ≤ (M : ℤ) → f z = levyCharExponent1D τPos z - levyCharExponent1D τNeg z) ∧
          (∀ x : Fin n → ℤ, (∀ v, |x v| ≤ (M : ℤ)) →
            ‖∑ v, levyCharExponent1D τPos (x v)‖ + ‖∑ v, levyCharExponent1D τNeg (x v)‖ ≤
              C * (Real.log (n + 2)) ^ k * ‖∑ v, f (x v)‖) := by rfl

/-- Fourier–Hahn–Lévy estimability for $f : \mathbb{Z} \to \mathbb{C}$ (Pettie and Wang): on every
polynomial domain $[-M, M]$ ($M \le C_M (n + 2)^{k_M}$), $f$ decomposes into Hermitian and
skew-Hermitian differences
$(\psi_{\tau_+} - \psi_{\tau_-}) + i (\psi_{\sigma_+} - \psi_{\sigma_-})$ of one-dimensional
unit-ball Lévy characteristic exponents with polylogarithmic cancellation across $[-M, M]^n$. -/
def IsFourierHahnLevyEstimable (f : ℤ → ℂ) : Prop :=
  ∀ (C_M : ℝ) (k_M : ℕ), 0 < C_M → ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ (n M : ℕ), (M : ℝ) ≤ C_M * (n + 2 : ℝ) ^ k_M → ∃ (τPos τNeg σPos σNeg : BallLevyTriplet 1),
      (∀ z : ℤ, |z| ≤ (M : ℤ) → f z = (levyCharExponent1D τPos z - levyCharExponent1D τNeg z) +
          Complex.I * (levyCharExponent1D σPos z - levyCharExponent1D σNeg z)) ∧
      (∀ x : Fin n → ℤ, (∀ v, |x v| ≤ (M : ℤ)) →
        ‖∑ v, levyCharExponent1D τPos (x v)‖ + ‖∑ v, levyCharExponent1D τNeg (x v)‖ +
          ‖∑ v, levyCharExponent1D σPos (x v)‖ + ‖∑ v, levyCharExponent1D σNeg (x v)‖ ≤
          C * (Real.log (n + 2)) ^ k * ‖∑ v, f (x v)‖)

/-- Defining equivalence for `ProbabilityTheory.IsFourierHahnLevyEstimable`. -/
theorem isFourierHahnLevyEstimable_def (f : ℤ → ℂ) :
    IsFourierHahnLevyEstimable f ↔
      ∀ (C_M : ℝ) (k_M : ℕ), 0 < C_M → ∃ (C : ℝ) (k : ℕ), 0 < C ∧
        ∀ (n M : ℕ), (M : ℝ) ≤ C_M * (n + 2 : ℝ) ^ k_M →
          ∃ (τPos τNeg σPos σNeg : BallLevyTriplet 1),
            (∀ z : ℤ, |z| ≤ (M : ℤ) →
              f z = (levyCharExponent1D τPos z - levyCharExponent1D τNeg z) +
                Complex.I * (levyCharExponent1D σPos z - levyCharExponent1D σNeg z)) ∧
            (∀ x : Fin n → ℤ, (∀ v, |x v| ≤ (M : ℤ)) →
              ‖∑ v, levyCharExponent1D τPos (x v)‖ + ‖∑ v, levyCharExponent1D τNeg (x v)‖ +
                ‖∑ v, levyCharExponent1D σPos (x v)‖ + ‖∑ v, levyCharExponent1D σNeg (x v)‖ ≤
                C * (Real.log (n + 2)) ^ k * ‖∑ v, f (x v)‖) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.IsFourierHahnLevyEstimable`. -/
theorem isFourierHahnLevyEstimable_iff (f : ℤ → ℂ) :
    IsFourierHahnLevyEstimable f ↔
      ∀ (C_M : ℝ) (k_M : ℕ), 0 < C_M → ∃ (C : ℝ) (k : ℕ), 0 < C ∧
        ∀ (n M : ℕ), (M : ℝ) ≤ C_M * (n + 2 : ℝ) ^ k_M →
          ∃ (τPos τNeg σPos σNeg : BallLevyTriplet 1),
            (∀ z : ℤ, |z| ≤ (M : ℤ) →
              f z = (levyCharExponent1D τPos z - levyCharExponent1D τNeg z) +
                Complex.I * (levyCharExponent1D σPos z - levyCharExponent1D σNeg z)) ∧
            (∀ x : Fin n → ℤ, (∀ v, |x v| ≤ (M : ℤ)) →
              ‖∑ v, levyCharExponent1D τPos (x v)‖ + ‖∑ v, levyCharExponent1D τNeg (x v)‖ +
                ‖∑ v, levyCharExponent1D σPos (x v)‖ + ‖∑ v, levyCharExponent1D σNeg (x v)‖ ≤
                C * (Real.log (n + 2)) ^ k * ‖∑ v, f (x v)‖) := by rfl

private def driftBallTriplet1D (γ : ℝ) : BallLevyTriplet 1 :=
  ⟨0, Matrix.PosSemidef.zero, EuclideanSpace.single 0 γ, 0, isLevyMeasure_zero⟩

private lemma levyCharExponent1D_driftBallTriplet1D (γ : ℝ) (z : ℤ) :
    levyCharExponent1D (driftBallTriplet1D γ) z = -Complex.I * (γ : ℂ) * (z : ℂ) := by
  rw [levyCharExponent1D_def, BallLevyTriplet.charExponent_eq]
  simp [driftBallTriplet1D, EuclideanSpace.inner_single_left]; ring

/-- For any Hermitian function $f : \mathbb{Z} \to \mathbb{C}$ satisfying
$f(-z) = \overline{f(z)}$, `IsFourierHahnLevyEstimable f` is equivalent to
`IsHermitianFourierHahnLevyEstimable f`. -/
theorem isFourierHahnLevyEstimable_iff_hermitian {f : ℤ → ℂ}
    (hf : ∀ z : ℤ, f (-z) = star (f z)) :
    IsFourierHahnLevyEstimable f ↔ IsHermitianFourierHahnLevyEstimable f := by
  constructor
  · intro h C_M k_M hCM; obtain ⟨C, k, hC, hmain⟩ := h C_M k_M hCM
    refine ⟨C, k, hC, fun n M hM ↦ ?_⟩
    obtain ⟨τPos, τNeg, σPos, σNeg, hdecomp, hcancel⟩ := hmain n M hM
    refine ⟨τPos, τNeg, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 := hdecomp z hz
      have h2 := congrArg star (hdecomp (-z) (by simpa using hz))
      rw [show star (f (-z)) = f z by rw [hf z, star_star], levyCharExponent1D_neg,
        levyCharExponent1D_neg, levyCharExponent1D_neg, levyCharExponent1D_neg] at h2
      simp only [star_add, star_sub, star_mul, Complex.star_def, Complex.conj_I,
        Complex.conj_conj] at h2
      linear_combination (h1 + h2) / 2
    · linarith [hcancel x hx, norm_nonneg (∑ v, levyCharExponent1D σPos (x v)),
        norm_nonneg (∑ v, levyCharExponent1D σNeg (x v))]
  · intro h C_M k_M hCM; obtain ⟨C, k, hC, hmain⟩ := h C_M k_M hCM
    refine ⟨C, k, hC, fun n M hM ↦ ?_⟩
    obtain ⟨τPos, τNeg, hdecomp, hcancel⟩ := hmain n M hM
    let τZero : BallLevyTriplet 1 := driftBallTriplet1D 0
    have hzero : ∀ z : ℤ, levyCharExponent1D τZero z = 0 := fun z ↦ by
      simp [τZero, levyCharExponent1D_driftBallTriplet1D]
    refine ⟨τPos, τNeg, τZero, τZero, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [hdecomp z hz, hzero, sub_self, mul_zero, add_zero]
    · simp only [hzero, Finset.sum_const_zero, norm_zero, add_zero]; exact hcancel x hx

/-- The Fourier–Hahn–Lévy conjecture of Pettie and Wang: every turnstile stream-tractable function
$f : \mathbb{Z} \to \mathbb{C}$ is Fourier–Hahn–Lévy estimable via one-dimensional unit-ball Lévy
characteristic exponents with polylogarithmic cancellation ratio. -/
def FourierHahnLevyConjecture : Prop :=
  ∀ f : ℤ → ℂ, IsStreamTractable f → IsFourierHahnLevyEstimable f

/-- Defining equivalence for `ProbabilityTheory.FourierHahnLevyConjecture`. -/
theorem fourierHahnLevyConjecture_def :
    FourierHahnLevyConjecture ↔
      ∀ f : ℤ → ℂ, IsStreamTractable f → IsFourierHahnLevyEstimable f := by rfl

/-- Equivalence characterization of `ProbabilityTheory.FourierHahnLevyConjecture`. -/
theorem fourierHahnLevyConjecture_iff :
    FourierHahnLevyConjecture ↔
      ∀ f : ℤ → ℂ, IsStreamTractable f → IsFourierHahnLevyEstimable f := by rfl

/-! ### Non-vacuity and sharpness witnesses -/

/-- The zero function is turnstile stream-tractable. -/
theorem isStreamTractable_zero : IsStreamTractable 0 := by
  refine ⟨rfl, fun _ _ _ ↦ ⟨1, 0, zero_lt_one, fun _ _ _ _ _ ↦ ⟨Unit, inferInstance,
    Measure.dirac (), inferInstance, 0, (fun _ _ ↦ 0), (fun _ _ ↦ 0), (fun _ ↦ 0),
    (fun _ ↦ measurable_const), (fun _ _ _ ↦ rfl), (by simp), fun _ _ ↦ ?_⟩⟩⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero, sub_self, norm_zero, mul_zero, le_refl,
    Set.ofPred_true, measure_univ]
  exact (ENNReal.div_le_iff_le_mul (by norm_num) (by norm_num)).mpr (by norm_num)

/-- The zero function is Fourier–Hahn–Lévy estimable. -/
theorem isFourierHahnLevyEstimable_zero : IsFourierHahnLevyEstimable 0 := by
  refine fun _ _ _ ↦ ⟨1, 0, zero_lt_one, fun _ _ _ ↦ ?_⟩
  let τZero : BallLevyTriplet 1 := driftBallTriplet1D 0
  have hzero : ∀ z : ℤ, levyCharExponent1D τZero z = 0 := fun z ↦ by
    simp [τZero, levyCharExponent1D_driftBallTriplet1D]
  exact ⟨τZero, τZero, τZero, τZero, fun z _ ↦ by simp [hzero], fun x _ ↦ by simp [hzero]⟩

private def intModFin (m : ℕ) (hm : 0 < m) (z : ℤ) : Fin m :=
  ⟨(z % (m : ℤ)).toNat, by
    have := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hm.ne')
    have := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hm); omega⟩

private lemma intModFin_add (m : ℕ) (hm : 0 < m) (z₁ z₂ : ℤ) :
    intModFin m hm (z₁ + z₂) = intModFin m hm z₁ + intModFin m hm z₂ := by
  ext; simp only [intModFin, Fin.val_add]
  have hm0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
  zify; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm0),
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm0),
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm0), Int.add_emod]

private lemma clog_two_add_two_le (n : ℕ) :
    (Nat.clog 2 (n + 2) : ℝ) * Real.log 2 ≤ 2 * Real.log (n + 2) := by
  set b : ℕ := Nat.clog 2 (n + 2)
  have hb_pos : 0 < b := Nat.clog_pos one_lt_two (by omega)
  have hb_lt : 2 ^ (b - 1) < n + 2 := by
    by_contra hle; push Not at hle; have := (Nat.clog_le_iff_le_pow one_lt_two).mpr hle; omega
  have h1 : ((b - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n + 2) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast hb_lt.le)
  have h2 : Real.log 2 ≤ Real.log (n + 2) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n + 2))
  rw [show (b : ℝ) = ((b - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (by omega : b = b - 1 + 1),
    add_one_mul]; linarith

/-- The identity function $f(z) = z$ is turnstile stream-tractable via exact modular residue
sketching. -/
theorem isStreamTractable_id : IsStreamTractable (fun z : ℤ ↦ (z : ℂ)) := by
  refine ⟨by simp, fun C_M k_M hCM ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c0 : ℕ := Nat.ceil C_M + 1; set a : ℕ := Nat.clog 2 (2 * c0 + 1)
  set C : ℝ := ((a : ℝ) + 2 * ((k_M : ℝ) + 1)) / Real.log 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, 1, hC, fun n M ε hM hε ↦ ?_⟩
  set B : ℕ := n * M; set b : ℕ := Nat.clog 2 (n + 2); set s : ℕ := a + b * (k_M + 1)
  have hM_nat : M ≤ c0 * (n + 2) ^ k_M := by
    have hCM_le : C_M ≤ (c0 : ℝ) := (Nat.le_ceil C_M).trans (by exact_mod_cast Nat.le_succ _)
    exact_mod_cast hM.trans (mul_le_mul_of_nonneg_right hCM_le (by positivity))
  have hs_pow : 2 * B + 1 ≤ 2 ^ s := by
    have hpow_pos : 1 ≤ (n + 2) ^ (k_M + 1) := Nat.one_le_pow _ _ (by omega)
    calc
      2 * B + 1 = 2 * n * M + 1 := by dsimp [B]; ring
      _ ≤ 2 * (n + 2) * (c0 * (n + 2) ^ k_M) + 1 := by gcongr; omega
      _ = 2 * c0 * (n + 2) ^ (k_M + 1) + 1 := by rw [pow_succ']; ring
      _ ≤ (2 * c0 + 1) * (n + 2) ^ (k_M + 1) := by nlinarith
      _ ≤ 2 ^ a * (2 ^ b) ^ (k_M + 1) := Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _)
          (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _)
      _ = 2 ^ s := by rw [← pow_mul, ← pow_add]
  have hs_pos : 0 < 2 ^ s := by omega
  let sketch : (Fin n → ℤ) → Unit → Fin (2 ^ s) :=
    fun x _ ↦ intModFin (2 ^ s) hs_pos (∑ v : Fin n, x v)
  let est : Fin (2 ^ s) → ℂ :=
    fun j ↦ (((j + intModFin (2 ^ s) hs_pos (B : ℤ)).val : ℤ) - (B : ℤ) : ℂ)
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, s, sketch, (· + ·), est,
    (fun _ ↦ measurable_const), ?_, ?_, fun x hx ↦ ?_⟩
  · intro _ x y; simp only [sketch, Pi.add_apply, Finset.sum_add_distrib]
    exact intModFin_add (2 ^ s) hs_pos _ _
  · have hlogn : Real.log 2 ≤ Real.log (n + 2) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n + 2))
    have hs_mul : (s : ℝ) * Real.log 2 ≤ ((a : ℝ) + 2 * ((k_M : ℝ) + 1)) * Real.log (n + 2) := by
      have ha_le := mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg a)
      have hb_le := mul_le_mul_of_nonneg_left (clog_two_add_two_le n)
        (by positivity : (0 : ℝ) ≤ (k_M : ℝ) + 1)
      rw [show (s : ℝ) * Real.log 2 =
        (a : ℝ) * Real.log 2 + ((k_M : ℝ) + 1) * ((b : ℝ) * Real.log 2) by
          dsimp [s]; push_cast; ring]; linarith
    have hs_le : (s : ℝ) ≤ C * Real.log (n + 2) := by
      dsimp [C]; rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; exact hs_mul
    rw [pow_one]; exact hs_le.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (inv_nonneg.mpr hε.le)) hC.le)
  · set S : ℤ := ∑ v : Fin n, x v
    have hS_abs : |S| ≤ (B : ℤ) := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun v _ ↦ hx v).trans (by simp [B]))
    have hSB_nonneg : 0 ≤ S + (B : ℤ) := by linarith [(abs_le.mp hS_abs).1]
    have hSB_lt : S + (B : ℤ) < ((2 ^ s : ℕ) : ℤ) := by
      have := (abs_le.mp hS_abs).2; have := Int.ofNat_le.mpr hs_pow; omega
    have hval : (sketch x () + intModFin (2 ^ s) hs_pos (B : ℤ)).val = (S + (B : ℤ)).toNat := by
      dsimp [sketch]; rw [← intModFin_add]
      change ((S + (B : ℤ)) % ((2 ^ s : ℕ) : ℤ)).toNat = (S + (B : ℤ)).toNat
      rw [Int.emod_eq_of_lt hSB_nonneg hSB_lt]
    have hest : ∀ ω : Unit, est (sketch x ω) = ∑ v : Fin n, (x v : ℂ) := fun ω ↦ by
      cases ω; dsimp [est]; rw [hval, Int.toNat_of_nonneg hSB_nonneg]
      rw [← (show (S : ℂ) = ∑ v : Fin n, (x v : ℂ) by dsimp [S]; push_cast; rfl)]; push_cast; ring
    rw [show {ω : Unit | ‖est (sketch x ω) - ∑ v, (x v : ℂ)‖ ≤ ε * ‖∑ v, (x v : ℂ)‖} = Set.univ
      by ext ω; simp [hest ω, mul_nonneg hε.le (norm_nonneg _)], measure_univ]
    exact (ENNReal.div_le_iff_le_mul (by norm_num) (by norm_num)).mpr (by norm_num)

/-- The identity function $f(z) = z$ is Fourier–Hahn–Lévy estimable via its skew-Hermitian
deterministic unit-drift decomposition. -/
theorem isFourierHahnLevyEstimable_id : IsFourierHahnLevyEstimable (fun z : ℤ ↦ (z : ℂ)) := by
  refine fun _ _ _ ↦ ⟨1, 0, zero_lt_one, fun n _ _ ↦ ?_⟩
  let τZero : BallLevyTriplet 1 := driftBallTriplet1D 0
  let σPos : BallLevyTriplet 1 := driftBallTriplet1D 1
  have hzero : ∀ z : ℤ, levyCharExponent1D τZero z = 0 := fun z ↦ by
    simp [τZero, levyCharExponent1D_driftBallTriplet1D]
  have hdrift : ∀ z : ℤ, levyCharExponent1D σPos z = -(z : ℂ) * Complex.I := fun z ↦ by
    rw [levyCharExponent1D_driftBallTriplet1D, Complex.ofReal_one]; ring
  refine ⟨τZero, τZero, σPos, τZero, fun z _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [hzero, hdrift, show (0 - 0 : ℂ) + Complex.I * (-(z : ℂ) * Complex.I - 0) =
      -(Complex.I * Complex.I) * (z : ℂ) by ring, Complex.I_mul_I]; ring
  · simp only [hzero, Finset.sum_const_zero, norm_zero, add_zero, zero_add]
    have hsum : (∑ v : Fin n, levyCharExponent1D σPos (x v)) =
        -Complex.I * ∑ v : Fin n, (x v : ℂ) := by
      simp_rw [hdrift, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, norm_mul, norm_neg, Complex.norm_I, one_mul, pow_zero, mul_one, one_mul]

/-- The identity function $f(z) = z$ is not Hermitian (two-exponent) Fourier–Hahn–Lévy estimable,
showing that the skew-Hermitian pair is essential for non-Hermitian functions. -/
theorem not_isHermitianFourierHahnLevyEstimable_id :
    ¬ IsHermitianFourierHahnLevyEstimable (fun z : ℤ ↦ (z : ℂ)) := by
  intro h; obtain ⟨_, _, _, hmain⟩ := h 1 0 zero_lt_one
  obtain ⟨τPos, τNeg, hdecomp, _⟩ := hmain 0 1 (by norm_num)
  have h1 := hdecomp 1 (by decide); have hm1 := hdecomp (-1) (by decide)
  have hconj : levyCharExponent1D τPos (-1) - levyCharExponent1D τNeg (-1) =
      star (levyCharExponent1D τPos 1 - levyCharExponent1D τNeg 1) := by
    rw [levyCharExponent1D_neg, levyCharExponent1D_neg, star_sub]
  rw [← h1] at hconj; simp only [Int.cast_neg, Int.cast_one, star_one] at hm1 hconj
  exact absurd (hm1.trans hconj) (by norm_num)

private lemma log_add_two_pow_le (n k : ℕ) :
    (Real.log (n + 2)) ^ k ≤ (k + 1 : ℝ) ^ k * (n + 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (by omega : 0 < n + 2)
  have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  have hlog_le : Real.log ((n + 2 : ℝ) ^ ((k + 1 : ℝ)⁻¹)) ≤ (n + 2 : ℝ) ^ ((k + 1 : ℝ)⁻¹) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((k + 1 : ℝ)⁻¹))]
  rw [Real.log_rpow hn_pos, inv_mul_eq_div, div_le_iff₀ hk_pos] at hlog_le
  have hpow_le : (Real.log (n + 2)) ^ k ≤ ((k + 1 : ℝ) * (n + 2 : ℝ) ^ ((k + 1 : ℝ)⁻¹)) ^ k :=
    pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2))) (by linarith) k
  rw [mul_pow, ← Real.rpow_natCast ((n + 2 : ℝ) ^ ((k + 1 : ℝ)⁻¹)) k,
    ← Real.rpow_mul hn_pos.le] at hpow_le
  have hrpow_le : (n + 2 : ℝ) ^ ((k + 1 : ℝ)⁻¹ * (k : ℝ)) ≤ (n + 2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 2))
      (by rw [inv_mul_eq_div, div_le_one hk_pos]; linarith)
  rw [Real.rpow_one] at hrpow_le
  exact hpow_le.trans (mul_le_mul_of_nonneg_left hrpow_le (pow_nonneg hk_pos.le k))

/-- The fourth-moment function $f(z) = z^4$ is not Fourier–Hahn–Lévy estimable, because quadratic
submultiplicativity forces $\mathrm{Re}\,\psi_{\tau_+}(1) \ge n^2$ on $[-n, n]$ while a single
unit coordinate stream has $f$-sum $1$, violating polylogarithmic cancellation. -/
theorem not_isFourierHahnLevyEstimable_fourthPower :
    ¬ IsFourierHahnLevyEstimable (fun z : ℤ ↦ (z : ℂ) ^ 4) := by
  intro h; obtain ⟨C, k, hC, hmain⟩ := h 1 1 zero_lt_one
  set n : ℕ := Nat.ceil (C * (k + 1 : ℝ) ^ k) + 3
  have hn3 : 3 ≤ n := Nat.le_add_left 3 _
  obtain ⟨τPos, τNeg, σPos, σNeg, hdecomp, hcancel⟩ := hmain n n
    (by simp only [one_mul, pow_one]; exact_mod_cast (by omega : n ≤ n + 2))
  have hp := congrArg Complex.re (hdecomp (n : ℤ) (le_of_eq (abs_of_nonneg (Nat.cast_nonneg n))))
  have hm := congrArg Complex.re (hdecomp (-(n : ℤ)) (by simp))
  have hre_even : ∀ (τ : BallLevyTriplet 1) (m : ℤ),
      (levyCharExponent1D τ (-m)).re = (levyCharExponent1D τ m).re := fun τ m ↦ by
    rw [levyCharExponent1D_neg]; simp [RCLike.star_def]
  have him_odd : ∀ (τ : BallLevyTriplet 1) (m : ℤ),
      (levyCharExponent1D τ (-m)).im = -(levyCharExponent1D τ m).im := fun τ m ↦ by
    rw [levyCharExponent1D_neg]; simp [RCLike.star_def]
  rw [show (((n : ℤ) : ℂ) ^ 4).re = (n : ℝ) ^ 4 by norm_cast] at hp
  rw [show (((-(n : ℤ) : ℤ) : ℂ) ^ 4).re = (n : ℝ) ^ 4 by norm_cast] at hm
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.sub_im, one_mul, zero_sub, hre_even, him_odd] at hp hm
  have hpos_ge : (n : ℝ) ^ 4 ≤ (levyCharExponent1D τPos (n : ℤ)).re := by
    linarith [re_levyCharExponent1D_nonneg τNeg (n : ℤ)]
  have hquad := re_levyCharExponent1D_mul_le τPos (n : ℤ) 1
  simp only [mul_one, Int.cast_natCast] at hquad
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1_norm_ge : (n : ℝ) ^ 2 ≤ ‖levyCharExponent1D τPos 1‖ :=
    (by nlinarith [sq_pos_of_pos hn_pos] : (n : ℝ) ^ 2 ≤ _).trans (Complex.re_le_norm _)
  let x : Fin n → ℤ := fun v ↦ if v.1 = 0 then 1 else 0
  have hx_bound : ∀ v : Fin n, |x v| ≤ (n : ℤ) := fun v ↦ by
    dsimp [x]; split_ifs
    · simpa using (by omega : (1 : ℤ) ≤ n)
    · simp
  have hcancel_x := hcancel x hx_bound
  let v0 : Fin n := ⟨0, by omega⟩
  have hsum_pos : (∑ v : Fin n, levyCharExponent1D τPos (x v)) = levyCharExponent1D τPos 1 :=
    Finset.sum_eq_single_of_mem v0 (Finset.mem_univ v0) fun v _ hv ↦ by
      dsimp [x]
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd (Fin.ext h0) hv, levyCharExponent1D_zero]
  have hsum_f : (∑ v : Fin n, ((x v : ℤ) : ℂ) ^ 4) = 1 := by
    rw [Finset.sum_eq_single_of_mem v0 (Finset.mem_univ v0)]
    · simp [x, v0]
    · intro v _ hv; dsimp [x]; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd (Fin.ext h0) hv]; simp
  rw [hsum_pos, hsum_f, norm_one, mul_one] at hcancel_x
  have hn_sq_le : (n : ℝ) ^ 2 ≤ C * (Real.log (n + 2)) ^ k := by
    linarith [norm_nonneg (∑ v : Fin n, levyCharExponent1D τNeg (x v)),
      norm_nonneg (∑ v : Fin n, levyCharExponent1D σPos (x v)),
      norm_nonneg (∑ v : Fin n, levyCharExponent1D σNeg (x v))]
  have hC_log_le : C * (Real.log (n + 2)) ^ k ≤ (C * (k + 1 : ℝ) ^ k) * (n + 2 : ℝ) :=
    (mul_le_mul_of_nonneg_left (log_add_two_pow_le n k) hC.le).trans_eq (by ring)
  have hceil_le : C * (k + 1 : ℝ) ^ k ≤ (n : ℝ) - 3 := by
    have := Nat.le_ceil (C * (k + 1 : ℝ) ^ k)
    have : (n : ℝ) = (Nat.ceil (C * (k + 1 : ℝ) ^ k) : ℝ) + 3 := by dsimp [n]; push_cast; ring
    linarith
  nlinarith

end StreamTractabilityAndConjecture

end ProbabilityTheory

end
end
