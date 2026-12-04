module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The Morales–Ramis–Simó Table, Kimura's Hypergeometric Criterion, and Shibayama's Bound

This module develops the algebraic and arithmetic theory linking Kimura's classification of Gauss
hypergeometric equations with virtually abelian $\mathrm{SL}_2(\mathbb{C})$ differential Galois
group to the 18-family Morales–Ramis–Simó table of integrable Yoshida coefficients:

1. **The 18-Family Morales–Ramis–Simó Table**: `Dynamics.InMoralesRamisFieldTable` over any
   characteristic-zero field $K$, its complex (`Dynamics.InMoralesRamisTable`) and real
   (`Dynamics.InRealMoralesRamisTable`) specializations, real-coercion compatibility
   (`Dynamics.inMoralesRamisTable_ofReal_iff`), universal inclusion of $\lambda = k - 1$
   (`Dynamics.inMoralesRamisFieldTable_sub_one`, `Dynamics.inMoralesRamisTable_sub_one`), and
   unrestricted inclusion at $k = \pm 2$ (`Dynamics.inMoralesRamisFieldTable_two`,
   `Dynamics.inMoralesRamisFieldTable_neg_two`).
2. **Yoshida Discriminant & Sign-Symmetric Kimura Conditions**: the normalized discriminant
   $\Delta_{\mathrm{MR}}(k, \lambda) = (k + 2)^2 + 8k(\lambda - 1)$
   (`Dynamics.moralesRamisDiscriminant`), Yoshida's exponent equation
   (`Dynamics.SatisfiesYoshidaExponentEq`), and Kimura's reducible, dihedral, and Schwarz
   finite-group conditions in `Dynamics.SatisfiesKimuraYoshidaTable`, with the signed odd-integer
   sum characterization (`Dynamics.isKimuraReducibleExponent_iff_odd_sum`).
3. **Table Equivalence, Discriminant Squares, and Shibayama's Bound**: the exact equivalence
   `Dynamics.satisfiesKimuraYoshidaTable_iff_inMoralesRamisTable`, rational-square discriminants
   for $k \notin \{0, 2, -2\}$ (`Dynamics.exists_rat_and_sq_discriminant_of_inMoralesRamisTable`),
   Shibayama's inequality (`Dynamics.shibayama_bound_of_inRealMoralesRamisTable`), and explicit
   characteristic-zero, real, and complex classifications at $k = -1$ and $k = 4$
   (`Dynamics.inMoralesRamisFieldTable_neg_one_iff`, `Dynamics.inMoralesRamisFieldTable_four_iff`).

## Main declarations

- `Dynamics.InMoralesRamisFieldTable`, `Dynamics.InMoralesRamisTable`,
  `Dynamics.InRealMoralesRamisTable`: 18-family Morales–Ramis–Simó table over characteristic-zero
  fields, $\mathbb{C}$, and $\mathbb{R}$.
- `Dynamics.moralesRamisDiscriminant`, `Dynamics.SatisfiesYoshidaExponentEq`,
  `Dynamics.IsKimuraReducibleExponent`, `Dynamics.IsKimuraDihedralExponent`,
  `Dynamics.IsKimuraFiniteGroupExponent`, `Dynamics.SatisfiesKimuraYoshidaTable`: Yoshida
  discriminant and sign-symmetric Kimura solvability predicates.
- `Dynamics.isKimuraReducibleExponent_iff_odd_sum`,
  `Dynamics.satisfiesKimuraYoshidaTable_iff_inMoralesRamisTable`: odd-integer sum criterion and
  exact equivalence with the 18-family Morales–Ramis–Simó table.
- `Dynamics.exists_rat_and_sq_discriminant_of_inMoralesRamisTable`,
  `Dynamics.shibayama_bound_of_inRealMoralesRamisTable`,
  `Dynamics.inMoralesRamisFieldTable_neg_one_iff`, `Dynamics.inMoralesRamisFieldTable_four_iff`:
  rational-square discriminants, Shibayama's bound, and $k \in \{-1, 4\}$ classifications.

## Source correspondence

- `\label{sec:kimura_morales_ramis_table}`: module overview.
- `\label{def:morales_ramis_table}`: `Dynamics.InMoralesRamisFieldTable`,
  `Dynamics.inMoralesRamisFieldTable_def`, `Dynamics.inMoralesRamisFieldTable_iff`,
  `Dynamics.InMoralesRamisTable`, `Dynamics.inMoralesRamisTable_def`,
  `Dynamics.inMoralesRamisTable_iff`, `Dynamics.InRealMoralesRamisTable`,
  `Dynamics.inRealMoralesRamisTable_def`, `Dynamics.inRealMoralesRamisTable_iff`.
- `\label{def:kimura_hypergeometric_conditions}`: `Dynamics.moralesRamisDiscriminant`,
  `Dynamics.SatisfiesYoshidaExponentEq`, `Dynamics.IsKimuraReducibleExponent`,
  `Dynamics.IsKimuraDihedralExponent`, `Dynamics.IsKimuraFiniteGroupExponent`,
  `Dynamics.SatisfiesKimuraYoshidaTable`, `Dynamics.satisfiesYoshidaExponentEq_neg_iff`,
  `Dynamics.isKimuraReducibleExponent_neg_iff`, `Dynamics.isKimuraDihedralExponent_neg_iff`,
  `Dynamics.isKimuraFiniteGroupExponent_neg_iff`.
- `\label{lem:kimura_reducible_odd_sum}`: `Dynamics.isKimuraReducibleExponent_iff_odd_sum`.
- `\label{thm:kimura_iff_morales_ramis_table}`:
  `Dynamics.satisfiesKimuraYoshidaTable_iff_inMoralesRamisTable`.
- `\label{prop:discriminant_squares_and_shibayama}`:
  `Dynamics.inMoralesRamisFieldTable_ofReal_iff`, `Dynamics.inMoralesRamisTable_ofReal_iff`,
  `Dynamics.inMoralesRamisFieldTable_sub_one`, `Dynamics.inMoralesRamisTable_sub_one`,
  `Dynamics.inMoralesRamisFieldTable_two`, `Dynamics.inMoralesRamisTable_two`,
  `Dynamics.inMoralesRamisFieldTable_neg_two`, `Dynamics.inMoralesRamisTable_neg_two`,
  `Dynamics.exists_rat_and_sq_discriminant_of_inMoralesRamisTable`,
  `Dynamics.exists_rat_of_inMoralesRamisTable`,
  `Dynamics.exists_rat_sq_discriminant_of_inRealMoralesRamisTable`,
  `Dynamics.moralesRamisDiscriminant_real_nonneg`,
  `Dynamics.shibayama_bound_of_inRealMoralesRamisTable`,
  `Dynamics.inMoralesRamisFieldTable_neg_one_iff`, `Dynamics.inRealMoralesRamisTable_neg_one_iff`,
  `Dynamics.inMoralesRamisTable_neg_one_iff`, `Dynamics.le_one_of_inRealMoralesRamisTable_neg_one`,
  `Dynamics.lt_nine_eighths_of_inRealMoralesRamisTable_neg_one`,
  `Dynamics.inMoralesRamisFieldTable_four_iff`, `Dynamics.inRealMoralesRamisTable_four_iff`,
  `Dynamics.inMoralesRamisTable_four_iff`.
- `\label{lem:kimura_table_witnesses}`: `Dynamics.exists_nontrivial_inMoralesRamisFieldTable`,
  `Dynamics.exists_nontrivial_not_inMoralesRamisFieldTable`,
  `Dynamics.exists_nontrivial_inRealMoralesRamisTable`,
  `Dynamics.exists_nontrivial_not_inRealMoralesRamisTable`,
  `Dynamics.exists_nontrivial_inMoralesRamisTable`,
  `Dynamics.exists_nontrivial_not_inMoralesRamisTable`,
  `Dynamics.exists_nontrivial_satisfiesYoshidaExponentEq`,
  `Dynamics.exists_nontrivial_not_satisfiesYoshidaExponentEq`,
  `Dynamics.exists_nontrivial_isKimuraReducibleExponent`,
  `Dynamics.exists_nontrivial_not_isKimuraReducibleExponent`,
  `Dynamics.exists_nontrivial_isKimuraDihedralExponent`,
  `Dynamics.exists_nontrivial_not_isKimuraDihedralExponent`,
  `Dynamics.exists_nontrivial_isKimuraFiniteGroupExponent`,
  `Dynamics.exists_nontrivial_not_isKimuraFiniteGroupExponent`,
  `Dynamics.exists_nontrivial_satisfiesKimuraYoshidaTable`,
  `Dynamics.exists_nontrivial_not_satisfiesKimuraYoshidaTable`.
-/

@[expose] public section

namespace Dynamics

section MoralesRamisTable

/-- The 18-family Morales–Ramis–Simó arithmetic table of integrable Yoshida coefficients over any
characteristic-zero field $K$: for $k \in \mathbb{Z}$, a scalar $\lambda \in K$ belongs to the
table at degree $k$ if $k \ne 0$ and $(k, \lambda)$ belongs to one of Kimura's 18 hypergeometric
families: reducible Borel ($p + \frac{k}{2}p(p - 1)$), imprimitive dihedral
($\frac{1}{2}(\frac{k - 1}{k} + p(p + 1)k)$ or $k = \pm 2$), or the 14 Schwarz tetrahedral,
octahedral, and icosahedral families at $|k| \in \{3, 4, 5\}$ ($p \in \mathbb{Z}$). -/
def InMoralesRamisFieldTable {K : Type*} [Field K] [CharZero K] (k : ℤ) (lam : K) : Prop :=
  k ≠ 0 ∧
    ((∃ p : ℤ, lam = algebraMap ℚ K ((p : ℚ) + ((k : ℚ) / 2) * (p : ℚ) * ((p : ℚ) - 1))) ∨
      (∃ p : ℤ, lam = algebraMap ℚ K ((1 / 2 : ℚ) * (((k : ℚ) - 1) / (k : ℚ) +
        (p : ℚ) * ((p : ℚ) + 1) * (k : ℚ)))) ∨
      k = 2 ∨ k = -2 ∨
      (k = 3 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K (-(1 / 24 : ℚ) + (1 / 6 : ℚ) * (1 + 3 * (p : ℚ)) ^ 2)) ∨
      (k = 3 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K (-(1 / 24 : ℚ) + (3 / 32 : ℚ) * (1 + 4 * (p : ℚ)) ^ 2)) ∨
      (k = 3 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K (-(1 / 24 : ℚ) + (3 / 50 : ℚ) * (1 + 5 * (p : ℚ)) ^ 2)) ∨
      (k = 3 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K (-(1 / 24 : ℚ) + (3 / 50 : ℚ) * (2 + 5 * (p : ℚ)) ^ 2)) ∨
      (k = -3 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K ((25 / 24 : ℚ) - (1 / 6 : ℚ) * (1 + 3 * (p : ℚ)) ^ 2)) ∨
      (k = -3 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K ((25 / 24 : ℚ) - (3 / 32 : ℚ) * (1 + 4 * (p : ℚ)) ^ 2)) ∨
      (k = -3 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K ((25 / 24 : ℚ) - (3 / 50 : ℚ) * (1 + 5 * (p : ℚ)) ^ 2)) ∨
      (k = -3 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K ((25 / 24 : ℚ) - (3 / 50 : ℚ) * (2 + 5 * (p : ℚ)) ^ 2)) ∨
      (k = 4 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K (-(1 / 8 : ℚ) + (2 / 9 : ℚ) * (1 + 3 * (p : ℚ)) ^ 2)) ∨
      (k = -4 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K ((9 / 8 : ℚ) - (2 / 9 : ℚ) * (1 + 3 * (p : ℚ)) ^ 2)) ∨
      (k = 5 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K (-(9 / 40 : ℚ) + (5 / 18 : ℚ) * (1 + 3 * (p : ℚ)) ^ 2)) ∨
      (k = 5 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K (-(9 / 40 : ℚ) + (1 / 10 : ℚ) * (2 + 5 * (p : ℚ)) ^ 2)) ∨
      (k = -5 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K ((49 / 40 : ℚ) - (5 / 18 : ℚ) * (1 + 3 * (p : ℚ)) ^ 2)) ∨
      (k = -5 ∧ ∃ p : ℤ,
        lam = algebraMap ℚ K ((49 / 40 : ℚ) - (1 / 10 : ℚ) * (2 + 5 * (p : ℚ)) ^ 2)))

/-- Definitional unfolding of `InMoralesRamisFieldTable`. -/
lemma inMoralesRamisFieldTable_def {K : Type*} [Field K] [CharZero K] (k : ℤ) (lam : K) :
    InMoralesRamisFieldTable k lam =
      (k ≠ 0 ∧
        ((∃ p : ℤ, lam = algebraMap ℚ K ((p : ℚ) + ((k : ℚ) / 2) * (p : ℚ) * ((p : ℚ) - 1))) ∨
          (∃ p : ℤ, lam = algebraMap ℚ K ((1 / 2 : ℚ) * (((k : ℚ) - 1) / (k : ℚ) +
            (p : ℚ) * ((p : ℚ) + 1) * (k : ℚ)))) ∨
          k = 2 ∨ k = -2 ∨
          (k = 3 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K (-(1 / 24 : ℚ) + (1 / 6 : ℚ) * (1 + 3 * (p : ℚ)) ^ 2)) ∨
          (k = 3 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K (-(1 / 24 : ℚ) + (3 / 32 : ℚ) * (1 + 4 * (p : ℚ)) ^ 2)) ∨
          (k = 3 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K (-(1 / 24 : ℚ) + (3 / 50 : ℚ) * (1 + 5 * (p : ℚ)) ^ 2)) ∨
          (k = 3 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K (-(1 / 24 : ℚ) + (3 / 50 : ℚ) * (2 + 5 * (p : ℚ)) ^ 2)) ∨
          (k = -3 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K ((25 / 24 : ℚ) - (1 / 6 : ℚ) * (1 + 3 * (p : ℚ)) ^ 2)) ∨
          (k = -3 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K ((25 / 24 : ℚ) - (3 / 32 : ℚ) * (1 + 4 * (p : ℚ)) ^ 2)) ∨
          (k = -3 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K ((25 / 24 : ℚ) - (3 / 50 : ℚ) * (1 + 5 * (p : ℚ)) ^ 2)) ∨
          (k = -3 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K ((25 / 24 : ℚ) - (3 / 50 : ℚ) * (2 + 5 * (p : ℚ)) ^ 2)) ∨
          (k = 4 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K (-(1 / 8 : ℚ) + (2 / 9 : ℚ) * (1 + 3 * (p : ℚ)) ^ 2)) ∨
          (k = -4 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K ((9 / 8 : ℚ) - (2 / 9 : ℚ) * (1 + 3 * (p : ℚ)) ^ 2)) ∨
          (k = 5 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K (-(9 / 40 : ℚ) + (5 / 18 : ℚ) * (1 + 3 * (p : ℚ)) ^ 2)) ∨
          (k = 5 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K (-(9 / 40 : ℚ) + (1 / 10 : ℚ) * (2 + 5 * (p : ℚ)) ^ 2)) ∨
          (k = -5 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K ((49 / 40 : ℚ) - (5 / 18 : ℚ) * (1 + 3 * (p : ℚ)) ^ 2)) ∨
          (k = -5 ∧ ∃ p : ℤ,
            lam = algebraMap ℚ K ((49 / 40 : ℚ) - (1 / 10 : ℚ) * (2 + 5 * (p : ℚ)) ^ 2)))) := rfl

/-- Explicit cast characterization of `InMoralesRamisFieldTable` over $K$. -/
lemma inMoralesRamisFieldTable_iff {K : Type*} [Field K] [CharZero K] {k : ℤ} {lam : K} :
    InMoralesRamisFieldTable k lam ↔
      k ≠ 0 ∧
        ((∃ p : ℤ, lam = (p : K) + ((k : K) / 2) * (p : K) * ((p : K) - 1)) ∨
          (∃ p : ℤ, lam = (1 / 2 : K) * (((k : K) - 1) / (k : K) +
            (p : K) * ((p : K) + 1) * (k : K))) ∨
          k = 2 ∨ k = -2 ∨
          (k = 3 ∧ ∃ p : ℤ, lam = -(1 / 24 : K) + (1 / 6 : K) * (1 + 3 * (p : K)) ^ 2) ∨
          (k = 3 ∧ ∃ p : ℤ, lam = -(1 / 24 : K) + (3 / 32 : K) * (1 + 4 * (p : K)) ^ 2) ∨
          (k = 3 ∧ ∃ p : ℤ, lam = -(1 / 24 : K) + (3 / 50 : K) * (1 + 5 * (p : K)) ^ 2) ∨
          (k = 3 ∧ ∃ p : ℤ, lam = -(1 / 24 : K) + (3 / 50 : K) * (2 + 5 * (p : K)) ^ 2) ∨
          (k = -3 ∧ ∃ p : ℤ, lam = (25 / 24 : K) - (1 / 6 : K) * (1 + 3 * (p : K)) ^ 2) ∨
          (k = -3 ∧ ∃ p : ℤ, lam = (25 / 24 : K) - (3 / 32 : K) * (1 + 4 * (p : K)) ^ 2) ∨
          (k = -3 ∧ ∃ p : ℤ, lam = (25 / 24 : K) - (3 / 50 : K) * (1 + 5 * (p : K)) ^ 2) ∨
          (k = -3 ∧ ∃ p : ℤ, lam = (25 / 24 : K) - (3 / 50 : K) * (2 + 5 * (p : K)) ^ 2) ∨
          (k = 4 ∧ ∃ p : ℤ, lam = -(1 / 8 : K) + (2 / 9 : K) * (1 + 3 * (p : K)) ^ 2) ∨
          (k = -4 ∧ ∃ p : ℤ, lam = (9 / 8 : K) - (2 / 9 : K) * (1 + 3 * (p : K)) ^ 2) ∨
          (k = 5 ∧ ∃ p : ℤ, lam = -(9 / 40 : K) + (5 / 18 : K) * (1 + 3 * (p : K)) ^ 2) ∨
          (k = 5 ∧ ∃ p : ℤ, lam = -(9 / 40 : K) + (1 / 10 : K) * (2 + 5 * (p : K)) ^ 2) ∨
          (k = -5 ∧ ∃ p : ℤ, lam = (49 / 40 : K) - (5 / 18 : K) * (1 + 3 * (p : K)) ^ 2) ∨
          (k = -5 ∧ ∃ p : ℤ, lam = (49 / 40 : K) - (1 / 10 : K) * (2 + 5 * (p : K)) ^ 2)) := by
  simp [InMoralesRamisFieldTable]

/-- The complex 18-family Morales–Ramis–Simó table of integrable Yoshida coefficients
$\lambda \in \mathbb{C}$ for nonzero integer degree $k \in \mathbb{Z} \setminus \{0\}$. -/
def InMoralesRamisTable (k : ℤ) (lam : ℂ) : Prop := InMoralesRamisFieldTable k lam

/-- Definitional unfolding of `InMoralesRamisTable`. -/
lemma inMoralesRamisTable_def (k : ℤ) (lam : ℂ) :
    InMoralesRamisTable k lam = InMoralesRamisFieldTable k lam := rfl

/-- Equivalence unfolding `InMoralesRamisTable` over $\mathbb{C}$. -/
@[simp, grind =]
lemma inMoralesRamisTable_iff {k : ℤ} {lam : ℂ} :
    InMoralesRamisTable k lam ↔ InMoralesRamisFieldTable k lam := Iff.rfl

/-- The real specialization of the 18-family Morales–Ramis–Simó table of integrable Yoshida
coefficients $\lambda \in \mathbb{R}$ for nonzero integer degree $k \in \mathbb{Z} \setminus
\{0\}$. -/
def InRealMoralesRamisTable (k : ℤ) (lam : ℝ) : Prop := InMoralesRamisFieldTable k lam

/-- Definitional unfolding of `InRealMoralesRamisTable`. -/
lemma inRealMoralesRamisTable_def (k : ℤ) (lam : ℝ) :
    InRealMoralesRamisTable k lam = InMoralesRamisFieldTable k lam := rfl

/-- Equivalence unfolding `InRealMoralesRamisTable` over $\mathbb{R}$. -/
@[simp, grind =]
lemma inRealMoralesRamisTable_iff {k : ℤ} {lam : ℝ} :
    InRealMoralesRamisTable k lam ↔ InMoralesRamisFieldTable k lam := Iff.rfl

/-- Compatibility of `InMoralesRamisFieldTable` with $\mathbb{R} \hookrightarrow \mathbb{C}$. -/
@[simp, grind =]
theorem inMoralesRamisFieldTable_ofReal_iff {k : ℤ} {lam : ℝ} :
    InMoralesRamisFieldTable k (lam : ℂ) ↔ InMoralesRamisFieldTable k lam := by
  simp only [inMoralesRamisFieldTable_iff, ← Complex.ofReal_intCast, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.ofReal_inj]

/-- Compatibility between `InMoralesRamisTable` and `InRealMoralesRamisTable` under the coercion
$\mathbb{R} \hookrightarrow \mathbb{C}$: for every $k \in \mathbb{Z}$ and $\lambda \in \mathbb{R}$,
$(k, \lambda)$ belongs to the complex table if and only if it belongs to the real table. -/
@[grind =]
theorem inMoralesRamisTable_ofReal_iff {k : ℤ} {lam : ℝ} :
    InMoralesRamisTable k (lam : ℂ) ↔ InRealMoralesRamisTable k lam := by simp

/-- Over any characteristic-zero field $K$, for every nonzero integer $k \in \mathbb{Z} \setminus
\{0\}$, the radial coefficient $k - 1$ belongs unconditionally to `InMoralesRamisFieldTable k`. -/
theorem inMoralesRamisFieldTable_sub_one {K : Type*} [Field K] [CharZero K] {k : ℤ} (hk : k ≠ 0) :
    InMoralesRamisFieldTable k ((k : K) - 1) :=
  inMoralesRamisFieldTable_iff.mpr ⟨hk, Or.inl ⟨-1, by push_cast; ring⟩⟩

/-- For every nonzero integer homogeneity degree $k \in \mathbb{Z} \setminus \{0\}$, the radial
Yoshida coefficient $k - 1$ belongs unconditionally to `InMoralesRamisTable k`. -/
theorem inMoralesRamisTable_sub_one {k : ℤ} (hk : k ≠ 0) : InMoralesRamisTable k ((k : ℂ) - 1) :=
  inMoralesRamisFieldTable_sub_one hk

/-- Over any characteristic-zero field $K$, every $\lambda \in K$ belongs to
`InMoralesRamisFieldTable 2`. -/
theorem inMoralesRamisFieldTable_two {K : Type*} [Field K] [CharZero K] (lam : K) :
    InMoralesRamisFieldTable 2 lam :=
  inMoralesRamisFieldTable_iff.mpr ⟨by decide, Or.inr (Or.inr (Or.inl rfl))⟩

/-- At homogeneity degree $k = 2$, every $\lambda \in \mathbb{C}$ belongs to
`InMoralesRamisTable 2`. -/
theorem inMoralesRamisTable_two (lam : ℂ) : InMoralesRamisTable 2 lam :=
  inMoralesRamisFieldTable_two lam

/-- Over any characteristic-zero field $K$, every $\lambda \in K$ belongs to
`InMoralesRamisFieldTable (-2)`. -/
theorem inMoralesRamisFieldTable_neg_two {K : Type*} [Field K] [CharZero K] (lam : K) :
    InMoralesRamisFieldTable (-2) lam :=
  inMoralesRamisFieldTable_iff.mpr ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- At homogeneity degree $k = -2$, every $\lambda \in \mathbb{C}$ belongs to
`InMoralesRamisTable (-2)`. -/
theorem inMoralesRamisTable_neg_two (lam : ℂ) : InMoralesRamisTable (-2) lam :=
  inMoralesRamisFieldTable_neg_two lam

end MoralesRamisTable

section KimuraHypergeometricConditions

/-- The normalized Yoshida–Morales–Ramis hypergeometric discriminant
$\Delta_{\mathrm{MR}}(k, \lambda) = (k + 2)^2 + 8k(\lambda - 1)$ over a commutative ring $R$. -/
def moralesRamisDiscriminant {R : Type*} [CommRing R] (k : ℤ) (lam : R) : R :=
  ((k : R) + 2) ^ 2 + 8 * (k : R) * (lam - 1)

/-- Function-level definitional unfolding of `moralesRamisDiscriminant`. -/
lemma moralesRamisDiscriminant_def {R : Type*} [CommRing R] (k : ℤ) :
    moralesRamisDiscriminant (R := R) k =
      fun lam ↦ ((k : R) + 2) ^ 2 + 8 * (k : R) * (lam - 1) := rfl

/-- Pointwise evaluation of `moralesRamisDiscriminant k lam`. -/
@[simp, grind =]
lemma moralesRamisDiscriminant_apply {R : Type*} [CommRing R] (k : ℤ) (lam : R) :
    moralesRamisDiscriminant k lam = ((k : R) + 2) ^ 2 + 8 * (k : R) * (lam - 1) := rfl

/-- The quadratic relation $(2k\nu)^2 = (k + 2)^2 + 8k(\lambda - 1)$ linking a Yoshida coefficient
$\lambda \in \mathbb{C}$ at integer homogeneity degree $k \in \mathbb{Z}$ to an infinity-exponent
difference $\nu \in \mathbb{C}$ of Yoshida's hypergeometric normal variational equation. -/
def SatisfiesYoshidaExponentEq (k : ℤ) (lam nu : ℂ) : Prop :=
  (2 * (k : ℂ) * nu) ^ 2 = moralesRamisDiscriminant k lam

/-- Definitional unfolding of `SatisfiesYoshidaExponentEq`. -/
lemma satisfiesYoshidaExponentEq_def (k : ℤ) (lam nu : ℂ) :
    SatisfiesYoshidaExponentEq k lam nu =
      ((2 * (k : ℂ) * nu) ^ 2 = moralesRamisDiscriminant k lam) := rfl

/-- Equivalence unfolding `SatisfiesYoshidaExponentEq k lam nu`. -/
@[simp, grind =]
lemma satisfiesYoshidaExponentEq_iff {k : ℤ} {lam nu : ℂ} :
    SatisfiesYoshidaExponentEq k lam nu ↔
      (2 * (k : ℂ) * nu) ^ 2 = moralesRamisDiscriminant k lam := Iff.rfl

/-- Sign symmetry of `SatisfiesYoshidaExponentEq` under $\nu \mapsto -\nu$. -/
@[grind =]
theorem satisfiesYoshidaExponentEq_neg_iff {k : ℤ} {lam nu : ℂ} :
    SatisfiesYoshidaExponentEq k lam (-nu) ↔ SatisfiesYoshidaExponentEq k lam nu := by
  simp only [satisfiesYoshidaExponentEq_iff]
  rw [show (2 * (k : ℂ) * (-nu)) ^ 2 = (2 * (k : ℂ) * nu) ^ 2 by ring]

/-- Kimura's sign-symmetric reducible (Borel) solvability condition for the Gauss hypergeometric
equation with exponent differences $(\frac{1}{k}, \frac{1}{2}, \nu)$: there exists $p \in
\mathbb{Z}$ such that either $2k\nu = k(2p - 1) + 2$ or $-2k\nu = k(2p - 1) + 2$. -/
def IsKimuraReducibleExponent (k : ℤ) (nu : ℂ) : Prop :=
  ∃ p : ℤ, 2 * (k : ℂ) * nu = (k : ℂ) * (2 * (p : ℂ) - 1) + 2 ∨
    -2 * (k : ℂ) * nu = (k : ℂ) * (2 * (p : ℂ) - 1) + 2

/-- Definitional unfolding of `IsKimuraReducibleExponent`. -/
lemma isKimuraReducibleExponent_def (k : ℤ) (nu : ℂ) :
    IsKimuraReducibleExponent k nu =
      (∃ p : ℤ, 2 * (k : ℂ) * nu = (k : ℂ) * (2 * (p : ℂ) - 1) + 2 ∨
        -2 * (k : ℂ) * nu = (k : ℂ) * (2 * (p : ℂ) - 1) + 2) := rfl

/-- Equivalence unfolding `IsKimuraReducibleExponent k nu`. -/
@[simp, grind =]
lemma isKimuraReducibleExponent_iff {k : ℤ} {nu : ℂ} :
    IsKimuraReducibleExponent k nu ↔
      ∃ p : ℤ, 2 * (k : ℂ) * nu = (k : ℂ) * (2 * (p : ℂ) - 1) + 2 ∨
        -2 * (k : ℂ) * nu = (k : ℂ) * (2 * (p : ℂ) - 1) + 2 := Iff.rfl

/-- Sign symmetry of `IsKimuraReducibleExponent` under $\nu \mapsto -\nu$. -/
@[grind =]
theorem isKimuraReducibleExponent_neg_iff {k : ℤ} {nu : ℂ} :
    IsKimuraReducibleExponent k (-nu) ↔ IsKimuraReducibleExponent k nu := by
  simp only [isKimuraReducibleExponent_iff]
  refine exists_congr fun p ↦ ?_
  rw [show 2 * (k : ℂ) * (-nu) = -2 * (k : ℂ) * nu by ring,
    show -2 * (k : ℂ) * (-nu) = 2 * (k : ℂ) * nu by ring]
  exact or_comm

/-- Exact characterization of `IsKimuraReducibleExponent` for nonzero integer $k \ne 0$ by Kimura's
signed odd-integer sum criterion: there exist signs $\varepsilon_1, \varepsilon_2, \varepsilon_3
\in \{1, -1\}$ and an integer $q \in \mathbb{Z}$ such that
$\frac{\varepsilon_1}{k} + \frac{\varepsilon_2}{2} + \varepsilon_3 \nu = 2q + 1$. -/
theorem isKimuraReducibleExponent_iff_odd_sum {k : ℤ} (hk : k ≠ 0) {nu : ℂ} :
    IsKimuraReducibleExponent k nu ↔
      ∃ (ε₁ ε₂ ε₃ q : ℤ),
        (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ (ε₃ = 1 ∨ ε₃ = -1) ∧
          (ε₁ : ℂ) / (k : ℂ) + (ε₂ : ℂ) / 2 + (ε₃ : ℂ) * nu = 2 * (q : ℂ) + 1 := by
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨m, rfl | rfl⟩ : ∃ m : ℤ, p = 2 * m ∨ p = 2 * m + 1 := ⟨p / 2, by omega⟩
    · rcases hp with hp | hp
      · refine ⟨-1, -1, 1, m - 1, Or.inr rfl, Or.inr rfl, Or.inl rfl, ?_⟩
        field_simp [hkC]; push_cast at hp ⊢; linear_combination hp
      · refine ⟨-1, -1, -1, m - 1, Or.inr rfl, Or.inr rfl, Or.inr rfl, ?_⟩
        field_simp [hkC]; push_cast at hp ⊢; linear_combination hp
    · rcases hp with hp | hp
      · refine ⟨-1, 1, 1, m, Or.inr rfl, Or.inl rfl, Or.inl rfl, ?_⟩
        field_simp [hkC]; push_cast at hp ⊢; linear_combination hp
      · refine ⟨-1, 1, -1, m, Or.inr rfl, Or.inl rfl, Or.inr rfl, ?_⟩
        field_simp [hkC]; push_cast at hp ⊢; linear_combination hp
  · rintro ⟨ε₁, ε₂, ε₃, q, h1, h2, h3, hsum⟩
    have hmul : 2 * (ε₁ : ℂ) + (k : ℂ) * (ε₂ : ℂ) + 2 * (k : ℂ) * (ε₃ : ℂ) * nu =
        2 * (k : ℂ) * (2 * (q : ℂ) + 1) := by
      have h0 : 2 * (k : ℂ) * ((ε₁ : ℂ) / (k : ℂ) + (ε₂ : ℂ) / 2 + (ε₃ : ℂ) * nu) =
          2 * (k : ℂ) * (2 * (q : ℂ) + 1) := congr_arg (2 * (k : ℂ) * ·) hsum
      field_simp [hkC] at h0
      linear_combination h0
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
    · refine ⟨-2 * q, Or.inr ?_⟩; push_cast at hmul ⊢; linear_combination -hmul
    · refine ⟨-2 * q, Or.inl ?_⟩; push_cast at hmul ⊢; linear_combination -hmul
    · refine ⟨-2 * q - 1, Or.inr ?_⟩; push_cast at hmul ⊢; linear_combination -hmul
    · refine ⟨-2 * q - 1, Or.inl ?_⟩; push_cast at hmul ⊢; linear_combination -hmul
    · refine ⟨2 * q + 1, Or.inl ?_⟩; push_cast at hmul ⊢; linear_combination hmul
    · refine ⟨2 * q + 1, Or.inr ?_⟩; push_cast at hmul ⊢; linear_combination hmul
    · refine ⟨2 * q + 2, Or.inl ?_⟩; push_cast at hmul ⊢; linear_combination hmul
    · refine ⟨2 * q + 2, Or.inr ?_⟩; push_cast at hmul ⊢; linear_combination hmul

/-- Kimura's imprimitive dihedral ($D_\infty$) solvability condition for the Gauss hypergeometric
equation with exponent differences $(\frac{1}{k}, \frac{1}{2}, \nu)$: for nonzero integer $k$,
either $k = \pm 2$ or $\nu = p + \frac{1}{2}$ for some $p \in \mathbb{Z}$. -/
def IsKimuraDihedralExponent (k : ℤ) (nu : ℂ) : Prop :=
  k = 2 ∨ k = -2 ∨ ∃ p : ℤ, nu = (p : ℂ) + (1 / 2 : ℂ)

/-- Definitional unfolding of `IsKimuraDihedralExponent`. -/
lemma isKimuraDihedralExponent_def (k : ℤ) (nu : ℂ) :
    IsKimuraDihedralExponent k nu =
      (k = 2 ∨ k = -2 ∨ ∃ p : ℤ, nu = (p : ℂ) + (1 / 2 : ℂ)) := rfl

/-- Equivalence unfolding `IsKimuraDihedralExponent k nu`. -/
@[simp, grind =]
lemma isKimuraDihedralExponent_iff {k : ℤ} {nu : ℂ} :
    IsKimuraDihedralExponent k nu ↔
      k = 2 ∨ k = -2 ∨ ∃ p : ℤ, nu = (p : ℂ) + (1 / 2 : ℂ) := Iff.rfl

/-- Sign symmetry of `IsKimuraDihedralExponent` under $\nu \mapsto -\nu$. -/
@[grind =]
theorem isKimuraDihedralExponent_neg_iff {k : ℤ} {nu : ℂ} :
    IsKimuraDihedralExponent k (-nu) ↔ IsKimuraDihedralExponent k nu := by
  simp only [isKimuraDihedralExponent_iff]
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨p, hp⟩; refine ⟨-p - 1, ?_⟩; push_cast; linear_combination -hp
  · rintro ⟨p, hp⟩; refine ⟨-p - 1, ?_⟩; push_cast; linear_combination -hp

/-- Sign-symmetric Kimura–Schwarz primitive finite projective monodromy ($A_4, S_4, A_5$)
condition for the Gauss hypergeometric equation with exponent differences
$(\frac{1}{|k|}, \frac{1}{2}, \nu)$ at $|k| \in \{3, 4, 5\}$: $\pm \nu \in r + \mathbb{Z}$ with
$r \in \{\frac{1}{3}, \frac{1}{4}, \frac{1}{5}, \frac{2}{5}\}$ for $|k| = 3$, $r = \frac{1}{3}$
for $|k| = 4$, and $r \in \{\frac{1}{3}, \frac{2}{5}\}$ for $|k| = 5$. -/
def IsKimuraFiniteGroupExponent (k : ℤ) (nu : ℂ) : Prop :=
  ((k = 3 ∨ k = -3) ∧
      ((∃ p : ℤ, nu = (1 / 3 : ℂ) + (p : ℂ) ∨ -nu = (1 / 3 : ℂ) + (p : ℂ)) ∨
        (∃ p : ℤ, nu = (1 / 4 : ℂ) + (p : ℂ) ∨ -nu = (1 / 4 : ℂ) + (p : ℂ)) ∨
        (∃ p : ℤ, nu = (1 / 5 : ℂ) + (p : ℂ) ∨ -nu = (1 / 5 : ℂ) + (p : ℂ)) ∨
        (∃ p : ℤ, nu = (2 / 5 : ℂ) + (p : ℂ) ∨ -nu = (2 / 5 : ℂ) + (p : ℂ)))) ∨
    ((k = 4 ∨ k = -4) ∧
      (∃ p : ℤ, nu = (1 / 3 : ℂ) + (p : ℂ) ∨ -nu = (1 / 3 : ℂ) + (p : ℂ))) ∨
    ((k = 5 ∨ k = -5) ∧
      ((∃ p : ℤ, nu = (1 / 3 : ℂ) + (p : ℂ) ∨ -nu = (1 / 3 : ℂ) + (p : ℂ)) ∨
        (∃ p : ℤ, nu = (2 / 5 : ℂ) + (p : ℂ) ∨ -nu = (2 / 5 : ℂ) + (p : ℂ))))

/-- Definitional unfolding of `IsKimuraFiniteGroupExponent`. -/
lemma isKimuraFiniteGroupExponent_def (k : ℤ) (nu : ℂ) :
    IsKimuraFiniteGroupExponent k nu =
      (((k = 3 ∨ k = -3) ∧
          ((∃ p : ℤ, nu = (1 / 3 : ℂ) + (p : ℂ) ∨ -nu = (1 / 3 : ℂ) + (p : ℂ)) ∨
            (∃ p : ℤ, nu = (1 / 4 : ℂ) + (p : ℂ) ∨ -nu = (1 / 4 : ℂ) + (p : ℂ)) ∨
            (∃ p : ℤ, nu = (1 / 5 : ℂ) + (p : ℂ) ∨ -nu = (1 / 5 : ℂ) + (p : ℂ)) ∨
            (∃ p : ℤ, nu = (2 / 5 : ℂ) + (p : ℂ) ∨ -nu = (2 / 5 : ℂ) + (p : ℂ)))) ∨
        ((k = 4 ∨ k = -4) ∧
          (∃ p : ℤ, nu = (1 / 3 : ℂ) + (p : ℂ) ∨ -nu = (1 / 3 : ℂ) + (p : ℂ))) ∨
        ((k = 5 ∨ k = -5) ∧
          ((∃ p : ℤ, nu = (1 / 3 : ℂ) + (p : ℂ) ∨ -nu = (1 / 3 : ℂ) + (p : ℂ)) ∨
            (∃ p : ℤ, nu = (2 / 5 : ℂ) + (p : ℂ) ∨ -nu = (2 / 5 : ℂ) + (p : ℂ))))) := rfl

/-- Equivalence unfolding `IsKimuraFiniteGroupExponent k nu`. -/
@[simp, grind =]
lemma isKimuraFiniteGroupExponent_iff {k : ℤ} {nu : ℂ} :
    IsKimuraFiniteGroupExponent k nu ↔
      ((k = 3 ∨ k = -3) ∧
          ((∃ p : ℤ, nu = (1 / 3 : ℂ) + (p : ℂ) ∨ -nu = (1 / 3 : ℂ) + (p : ℂ)) ∨
            (∃ p : ℤ, nu = (1 / 4 : ℂ) + (p : ℂ) ∨ -nu = (1 / 4 : ℂ) + (p : ℂ)) ∨
            (∃ p : ℤ, nu = (1 / 5 : ℂ) + (p : ℂ) ∨ -nu = (1 / 5 : ℂ) + (p : ℂ)) ∨
            (∃ p : ℤ, nu = (2 / 5 : ℂ) + (p : ℂ) ∨ -nu = (2 / 5 : ℂ) + (p : ℂ)))) ∨
        ((k = 4 ∨ k = -4) ∧
          (∃ p : ℤ, nu = (1 / 3 : ℂ) + (p : ℂ) ∨ -nu = (1 / 3 : ℂ) + (p : ℂ))) ∨
        ((k = 5 ∨ k = -5) ∧
          ((∃ p : ℤ, nu = (1 / 3 : ℂ) + (p : ℂ) ∨ -nu = (1 / 3 : ℂ) + (p : ℂ)) ∨
            (∃ p : ℤ, nu = (2 / 5 : ℂ) + (p : ℂ) ∨ -nu = (2 / 5 : ℂ) + (p : ℂ)))) := Iff.rfl

private lemma exists_eq_or_neg_eq_neg_iff (r : ℂ) (nu : ℂ) :
    (∃ p : ℤ, -nu = r + (p : ℂ) ∨ -(-nu) = r + (p : ℂ)) ↔
      (∃ p : ℤ, nu = r + (p : ℂ) ∨ -nu = r + (p : ℂ)) :=
  exists_congr fun _ ↦ by rw [neg_neg]; exact or_comm

/-- Sign symmetry of `IsKimuraFiniteGroupExponent` under $\nu \mapsto -\nu$. -/
@[grind =]
theorem isKimuraFiniteGroupExponent_neg_iff {k : ℤ} {nu : ℂ} :
    IsKimuraFiniteGroupExponent k (-nu) ↔ IsKimuraFiniteGroupExponent k nu := by
  simp only [isKimuraFiniteGroupExponent_iff, exists_eq_or_neg_eq_neg_iff]

/-- Kimura's complete hypergeometric solvability condition for Yoshida's normal variational
equation at nonzero integer homogeneity degree $k \in \mathbb{Z} \setminus \{0\}$ and Yoshida
coefficient $\lambda \in \mathbb{C}$: $k \ne 0$ and there exists an infinity-exponent difference
$\nu \in \mathbb{C}$ with $(2k\nu)^2 = \Delta_{\mathrm{MR}}(k, \lambda)$ belonging to Kimura's
reducible, imprimitive dihedral, or Schwarz finite-group ($A_4, S_4, A_5$) families. -/
def SatisfiesKimuraYoshidaTable (k : ℤ) (lam : ℂ) : Prop :=
  k ≠ 0 ∧ ∃ nu : ℂ, SatisfiesYoshidaExponentEq k lam nu ∧
    (IsKimuraReducibleExponent k nu ∨
      IsKimuraDihedralExponent k nu ∨
      IsKimuraFiniteGroupExponent k nu)

/-- Definitional unfolding of `SatisfiesKimuraYoshidaTable`. -/
lemma satisfiesKimuraYoshidaTable_def (k : ℤ) (lam : ℂ) :
    SatisfiesKimuraYoshidaTable k lam =
      (k ≠ 0 ∧ ∃ nu : ℂ, SatisfiesYoshidaExponentEq k lam nu ∧
        (IsKimuraReducibleExponent k nu ∨
          IsKimuraDihedralExponent k nu ∨
          IsKimuraFiniteGroupExponent k nu)) := rfl

/-- Equivalence unfolding `SatisfiesKimuraYoshidaTable k lam`. -/
@[simp, grind =]
lemma satisfiesKimuraYoshidaTable_iff {k : ℤ} {lam : ℂ} :
    SatisfiesKimuraYoshidaTable k lam ↔
      k ≠ 0 ∧ ∃ nu : ℂ, SatisfiesYoshidaExponentEq k lam nu ∧
        (IsKimuraReducibleExponent k nu ∨
          IsKimuraDihedralExponent k nu ∨
          IsKimuraFiniteGroupExponent k nu) := Iff.rfl

end KimuraHypergeometricConditions

section KimuraToMoralesRamisEquivalence

private lemma exists_complex_sq_eq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

private lemma lam_eq_of_satisfiesYoshidaExponentEq_of_sq_eq {k : ℤ} (hk : k ≠ 0) {lam nu w : ℂ}
    (hEq : SatisfiesYoshidaExponentEq k lam nu) (hw : (2 * (k : ℂ) * nu) ^ 2 = w ^ 2) :
    lam = 1 + (w ^ 2 - ((k : ℂ) + 2) ^ 2) / (8 * (k : ℂ)) := by
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hw] at hEq
  rw [hEq]; field_simp [hkC]; ring

private lemma satisfiesYoshidaExponentEq_of_lam_eq {k : ℤ} (hk : k ≠ 0) {lam nu : ℂ}
    (h : lam = 1 + ((2 * (k : ℂ) * nu) ^ 2 - ((k : ℂ) + 2) ^ 2) / (8 * (k : ℂ))) :
    SatisfiesYoshidaExponentEq k lam nu := by
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, h]
  field_simp [hkC]; ring

private lemma sq_two_mul_eq_of_eq_or_neg_eq {k : ℤ} {nu w : ℂ} (h : nu = w ∨ -nu = w) :
    (2 * (k : ℂ) * nu) ^ 2 = (2 * (k : ℂ) * w) ^ 2 := by
  rcases h with rfl | hneg
  · rfl
  · rw [neg_eq_iff_eq_neg.mp hneg]; ring

private lemma schwarz_lam_eq {k : ℤ} (hk : k ≠ 0) {lam nu r : ℂ} {p : ℤ}
    (hEq : SatisfiesYoshidaExponentEq k lam nu) (hnu : nu = r + (p : ℂ) ∨ -nu = r + (p : ℂ)) :
    lam = 1 + ((2 * (k : ℂ) * (r + (p : ℂ))) ^ 2 - ((k : ℂ) + 2) ^ 2) / (8 * (k : ℂ)) :=
  lam_eq_of_satisfiesYoshidaExponentEq_of_sq_eq hk hEq (sq_two_mul_eq_of_eq_or_neg_eq hnu)

private lemma inMoralesRamisTable_of_isKimuraFiniteGroupExponent {k : ℤ} (hk : k ≠ 0)
    {lam nu : ℂ} (hEq : SatisfiesYoshidaExponentEq k lam nu)
    (hFin : IsKimuraFiniteGroupExponent k nu) :
    InMoralesRamisTable k lam := by
  rw [inMoralesRamisTable_iff, inMoralesRamisFieldTable_iff]
  refine ⟨hk, ?_⟩
  rcases hFin with ⟨rfl | rfl, ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩⟩ |
      ⟨rfl | rfl, p, hp⟩ | ⟨rfl | rfl, ⟨p, hp⟩ | ⟨p, hp⟩⟩
  · (iterate 4 right); exact Or.inl ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩
  · (iterate 5 right); exact Or.inl ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩
  · (iterate 6 right); exact Or.inl ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩
  · (iterate 7 right); exact Or.inl ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩
  · (iterate 8 right); exact Or.inl ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩
  · (iterate 9 right); exact Or.inl ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩
  · (iterate 10 right); exact Or.inl ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩
  · (iterate 11 right); exact Or.inl ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩
  · (iterate 12 right); exact Or.inl ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩
  · (iterate 13 right); exact Or.inl ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩
  · (iterate 14 right); exact Or.inl ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩
  · (iterate 15 right); exact Or.inl ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩
  · (iterate 16 right); exact Or.inl ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩
  · (iterate 17 right); exact ⟨rfl, p, by rw [schwarz_lam_eq hk hEq hp]; push_cast; ring⟩

/-- **Kimura-to-Morales–Ramis Table Equivalence**: for every integer $k \in \mathbb{Z}$ and
complex Yoshida coefficient $\lambda \in \mathbb{C}$, Yoshida's hypergeometric normal variational
equation satisfies Kimura's solvability criterion (`SatisfiesKimuraYoshidaTable k lam`) if and
only if $(k, \lambda)$ belongs to the 18-family Morales–Ramis–Simó table
(`InMoralesRamisTable k lam`). -/
theorem satisfiesKimuraYoshidaTable_iff_inMoralesRamisTable {k : ℤ} {lam : ℂ} :
    SatisfiesKimuraYoshidaTable k lam ↔ InMoralesRamisTable k lam := by
  constructor
  · rintro ⟨hk, nu, hEq, hRed | hDih | hFin⟩
    · have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      obtain ⟨p, hp⟩ := hRed
      have hsq : (2 * (k : ℂ) * nu) ^ 2 = ((k : ℂ) * (2 * (p : ℂ) - 1) + 2) ^ 2 := by
        rcases hp with hp | hp
        · rw [hp]
        · calc (2 * (k : ℂ) * nu) ^ 2 = (-2 * (k : ℂ) * nu) ^ 2 := by ring
            _ = ((k : ℂ) * (2 * (p : ℂ) - 1) + 2) ^ 2 := by rw [hp]
      rw [inMoralesRamisTable_iff, inMoralesRamisFieldTable_iff]
      refine ⟨hk, Or.inl ⟨p, ?_⟩⟩
      rw [lam_eq_of_satisfiesYoshidaExponentEq_of_sq_eq hk hEq hsq]; field_simp [hkC]; ring
    · rcases hDih with rfl | rfl | ⟨p, hp⟩
      · exact inMoralesRamisTable_two lam
      · exact inMoralesRamisTable_neg_two lam
      · have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
        rw [inMoralesRamisTable_iff, inMoralesRamisFieldTable_iff]
        refine ⟨hk, Or.inr (Or.inl ⟨p, ?_⟩)⟩
        rw [lam_eq_of_satisfiesYoshidaExponentEq_of_sq_eq hk hEq (by rw [hp])]
        field_simp [hkC]; ring
    · exact inMoralesRamisTable_of_isKimuraFiniteGroupExponent hk hEq hFin
  · rw [inMoralesRamisTable_iff, inMoralesRamisFieldTable_iff]
    rintro ⟨hk, hrow⟩
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    refine ⟨hk, ?_⟩
    rcases hrow with ⟨p, hp⟩ | ⟨p, hp⟩ | rfl | rfl |
      ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ |
      ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ |
      ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ |
      ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩
    · refine ⟨((k : ℂ) * (2 * (p : ℂ) - 1) + 2) / (2 * (k : ℂ)), ?_, Or.inl ⟨p, Or.inl ?_⟩⟩
      · exact satisfiesYoshidaExponentEq_of_lam_eq hk (by rw [hp]; field_simp [hkC]; ring)
      · field_simp [hkC]
    · refine ⟨(p : ℂ) + (1 / 2 : ℂ), ?_, Or.inr (Or.inl (Or.inr (Or.inr ⟨p, rfl⟩)))⟩
      exact satisfiesYoshidaExponentEq_of_lam_eq hk (by rw [hp]; field_simp [hkC]; ring)
    · obtain ⟨w, hw⟩ := exists_complex_sq_eq (moralesRamisDiscriminant (2 : ℤ) lam)
      refine ⟨w / 4, ?_, Or.inr (Or.inl (Or.inl rfl))⟩
      rw [satisfiesYoshidaExponentEq_iff, ← hw]; push_cast; ring
    · obtain ⟨w, hw⟩ := exists_complex_sq_eq (moralesRamisDiscriminant (-2 : ℤ) lam)
      refine ⟨w / (-4 : ℂ), ?_, Or.inr (Or.inl (Or.inr (Or.inl rfl)))⟩
      rw [satisfiesYoshidaExponentEq_iff, ← hw]; push_cast; ring
    · refine ⟨(1 / 3 : ℂ) + p, ?_, Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inl ⟨p, Or.inl rfl⟩⟩))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring
    · refine ⟨(1 / 4 : ℂ) + p, ?_,
        Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl ⟨p, Or.inl rfl⟩)⟩))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring
    · refine ⟨(1 / 5 : ℂ) + p, ?_,
        Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl ⟨p, Or.inl rfl⟩))⟩))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring
    · refine ⟨(2 / 5 : ℂ) + p, ?_,
        Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr ⟨p, Or.inl rfl⟩))⟩))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring
    · refine ⟨(1 / 3 : ℂ) + p, ?_, Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl ⟨p, Or.inl rfl⟩⟩))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring
    · refine ⟨(1 / 4 : ℂ) + p, ?_,
        Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inr (Or.inl ⟨p, Or.inl rfl⟩)⟩))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring
    · refine ⟨(1 / 5 : ℂ) + p, ?_,
        Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inr (Or.inr (Or.inl ⟨p, Or.inl rfl⟩))⟩))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring
    · refine ⟨(2 / 5 : ℂ) + p, ?_,
        Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inr (Or.inr (Or.inr ⟨p, Or.inl rfl⟩))⟩))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring
    · refine ⟨(1 / 3 : ℂ) + p, ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, p, Or.inl rfl⟩)))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring
    · refine ⟨(1 / 3 : ℂ) + p, ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, p, Or.inl rfl⟩)))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring
    · refine ⟨(1 / 3 : ℂ) + p, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl ⟨p, Or.inl rfl⟩⟩)))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring
    · refine ⟨(2 / 5 : ℂ) + p, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr ⟨p, Or.inl rfl⟩⟩)))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring
    · refine ⟨(1 / 3 : ℂ) + p, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inl ⟨p, Or.inl rfl⟩⟩)))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring
    · refine ⟨(2 / 5 : ℂ) + p, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inr ⟨p, Or.inl rfl⟩⟩)))⟩
      rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply, hp]; push_cast; ring

end KimuraToMoralesRamisEquivalence

section DiscriminantSquaresAndShibayama

/-- **Rationality and Rational-Square Discriminant for $k \ne \pm 2$**: every complex scalar
$\lambda \in \mathbb{C}$ in `InMoralesRamisTable k` with $k \notin \{0, 2, -2\}$ is a rational
number coerced to $\mathbb{C}$, and its normalized discriminant
$\Delta_{\mathrm{MR}}(k, \lambda) = (k + 2)^2 + 8k(\lambda - 1)$ is the square of a rational
number. -/
theorem exists_rat_and_sq_discriminant_of_inMoralesRamisTable {k : ℤ} (hk2 : k ≠ 2)
    (hkm2 : k ≠ -2) {lam : ℂ} (h : InMoralesRamisTable k lam) :
    ∃ q r : ℚ, lam = (q : ℂ) ∧ moralesRamisDiscriminant k lam = (r : ℂ) ^ 2 := by
  rw [inMoralesRamisTable_iff, inMoralesRamisFieldTable_iff] at h
  rcases h with ⟨hk, hrow⟩
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rcases hrow with ⟨p, hp⟩ | ⟨p, hp⟩ | rfl | rfl |
    ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ |
    ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ |
    ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ |
    ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩
  · refine ⟨p + (k / 2 : ℚ) * p * (p - 1), k * (2 * p - 1) + 2, by rw [hp]; push_cast; ring, ?_⟩
    rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring
  · refine ⟨(1 / 2 : ℚ) * ((k - 1 : ℚ) / k + p * (p + 1) * k), k * (2 * p + 1),
      by rw [hp]; push_cast; ring, ?_⟩
    rw [moralesRamisDiscriminant_apply, hp]; push_cast; field_simp [hkC]; ring
  · exact absurd rfl hk2
  · exact absurd rfl hkm2
  · refine ⟨-1 / 24 + (1 / 6 : ℚ) * (1 + 3 * p) ^ 2, 2 * (1 + 3 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩
  · refine ⟨-1 / 24 + (3 / 32 : ℚ) * (1 + 4 * p) ^ 2, (3 / 2 : ℚ) * (1 + 4 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩
  · refine ⟨-1 / 24 + (3 / 50 : ℚ) * (1 + 5 * p) ^ 2, (6 / 5 : ℚ) * (1 + 5 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩
  · refine ⟨-1 / 24 + (3 / 50 : ℚ) * (2 + 5 * p) ^ 2, (6 / 5 : ℚ) * (2 + 5 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩
  · refine ⟨25 / 24 - (1 / 6 : ℚ) * (1 + 3 * p) ^ 2, 2 * (1 + 3 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩
  · refine ⟨25 / 24 - (3 / 32 : ℚ) * (1 + 4 * p) ^ 2, (3 / 2 : ℚ) * (1 + 4 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩
  · refine ⟨25 / 24 - (3 / 50 : ℚ) * (1 + 5 * p) ^ 2, (6 / 5 : ℚ) * (1 + 5 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩
  · refine ⟨25 / 24 - (3 / 50 : ℚ) * (2 + 5 * p) ^ 2, (6 / 5 : ℚ) * (2 + 5 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩
  · refine ⟨-1 / 8 + (2 / 9 : ℚ) * (1 + 3 * p) ^ 2, (8 / 3 : ℚ) * (1 + 3 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩
  · refine ⟨9 / 8 - (2 / 9 : ℚ) * (1 + 3 * p) ^ 2, (8 / 3 : ℚ) * (1 + 3 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩
  · refine ⟨-9 / 40 + (5 / 18 : ℚ) * (1 + 3 * p) ^ 2, (10 / 3 : ℚ) * (1 + 3 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩
  · refine ⟨-9 / 40 + (1 / 10 : ℚ) * (2 + 5 * p) ^ 2, 2 * (2 + 5 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩
  · refine ⟨49 / 40 - (5 / 18 : ℚ) * (1 + 3 * p) ^ 2, (10 / 3 : ℚ) * (1 + 3 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩
  · refine ⟨49 / 40 - (1 / 10 : ℚ) * (2 + 5 * p) ^ 2, 2 * (2 + 5 * p),
      by rw [hp]; push_cast; ring, by rw [moralesRamisDiscriminant_apply, hp]; push_cast; ring⟩

/-- Every complex entry $\lambda \in \mathbb{C}$ of `InMoralesRamisTable k` for $k \ne \pm 2$ is
the coercion of a rational number $q \in \mathbb{Q}$. -/
theorem exists_rat_of_inMoralesRamisTable {k : ℤ} (hk2 : k ≠ 2) (hkm2 : k ≠ -2) {lam : ℂ}
    (h : InMoralesRamisTable k lam) : ∃ q : ℚ, lam = (q : ℂ) :=
  let ⟨q, _, hq, _⟩ := exists_rat_and_sq_discriminant_of_inMoralesRamisTable hk2 hkm2 h; ⟨q, hq⟩

/-- Every real entry $\lambda \in \mathbb{R}$ of `InRealMoralesRamisTable k` for $k \ne \pm 2$
has rational-square discriminant $(k + 2)^2 + 8k(\lambda - 1) = r^2$ ($r \in \mathbb{Q}$). -/
theorem exists_rat_sq_discriminant_of_inRealMoralesRamisTable {k : ℤ} (hk2 : k ≠ 2)
    (hkm2 : k ≠ -2) {lam : ℝ} (h : InRealMoralesRamisTable k lam) :
    ∃ r : ℚ, moralesRamisDiscriminant k lam = (r : ℝ) ^ 2 := by
  obtain ⟨_, r, _, hr⟩ := exists_rat_and_sq_discriminant_of_inMoralesRamisTable hk2 hkm2
    (inMoralesRamisTable_ofReal_iff.mpr h)
  exact ⟨r, Complex.ofReal_inj.mp (by simpa [moralesRamisDiscriminant_apply] using hr)⟩

/-- For every integer $k \ne \pm 2$ and every $\lambda \in \mathbb{R}$ in
`InRealMoralesRamisTable k`, the discriminant $(k + 2)^2 + 8k(\lambda - 1)$ is nonnegative. -/
theorem moralesRamisDiscriminant_real_nonneg {k : ℤ} (hk2 : k ≠ 2) (hkm2 : k ≠ -2) {lam : ℝ}
    (h : InRealMoralesRamisTable k lam) : 0 ≤ moralesRamisDiscriminant k lam := by
  obtain ⟨r, hr⟩ := exists_rat_sq_discriminant_of_inRealMoralesRamisTable hk2 hkm2 h
  exact hr ▸ sq_nonneg (r : ℝ)

/-- **Shibayama's Morales–Ramis Region Inclusion**: for every integer $k \in \mathbb{Z} \setminus
\{0, 2, -2\}$ and every real Yoshida coefficient $\lambda \in \mathbb{R}$ belonging to the
Morales–Ramis–Simó table at degree $k$, Shibayama's topological blow-up inequality
$-\frac{1}{8}(k + 2)^2 \le (\lambda - 1)k$ holds unconditionally. -/
theorem shibayama_bound_of_inRealMoralesRamisTable {k : ℤ} (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {lam : ℝ} (h : InRealMoralesRamisTable k lam) :
    -(1 / 8 : ℝ) * ((k : ℝ) + 2) ^ 2 ≤ (lam - 1) * (k : ℝ) := by
  have hdisc := moralesRamisDiscriminant_real_nonneg hk2 hkm2 h
  rw [moralesRamisDiscriminant_apply] at hdisc; linarith

private lemma inMoralesRamisFieldTable_iff_reducible_or_dihedral {K : Type*} [Field K] [CharZero K]
    {k : ℤ} (hk : k ≠ 0 ∧ k ≠ 2 ∧ k ≠ -2 ∧ k ≠ 3 ∧ k ≠ -3 ∧ k ≠ 4 ∧ k ≠ -4 ∧ k ≠ 5 ∧ k ≠ -5)
    {lam : K} :
    InMoralesRamisFieldTable k lam ↔
      (∃ p : ℤ, lam = (p : K) + ((k : K) / 2) * (p : K) * ((p : K) - 1)) ∨
        (∃ p : ℤ, lam = (1 / 2 : K) * (((k : K) - 1) / (k : K) +
          (p : K) * ((p : K) + 1) * (k : K))) := by
  rcases hk with ⟨hk0, hk2, hkm2, hk3, hkm3, hk4, hkm4, hk5, hkm5⟩
  rw [inMoralesRamisFieldTable_iff]
  refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ ⟨hk0, Or.inl h1⟩) (fun h2 ↦ ⟨hk0, Or.inr (Or.inl h2)⟩)⟩
  rintro ⟨_, h1 | h2 | rfl | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩⟩
  · exact Or.inl h1
  · exact Or.inr h2
  all_goals contradiction

/-- **Kepler / Gravitational Degree $k = -1$ Field Classification**: over any characteristic-zero
field $K$, $(-1, \lambda)$ belongs to `InMoralesRamisFieldTable` if and only if
$\lambda = -\frac{1}{2} p(p - 3)$ for some $p \in \mathbb{Z}$. -/
theorem inMoralesRamisFieldTable_neg_one_iff {K : Type*} [Field K] [CharZero K] {lam : K} :
    InMoralesRamisFieldTable (-1) lam ↔
      ∃ p : ℤ, lam = -(1 / 2 : K) * (p : K) * ((p : K) - 3) := by
  rw [inMoralesRamisFieldTable_iff_reducible_or_dihedral (by decide)]
  refine ⟨?_, fun ⟨p, hp⟩ ↦ Or.inl ⟨p, by rw [hp]; push_cast; ring⟩⟩
  rintro (⟨p, hp⟩ | ⟨p, hp⟩)
  · exact ⟨p, by rw [hp]; push_cast; ring⟩
  · exact ⟨p + 2, by rw [hp]; push_cast; ring⟩

/-- **Kepler / Gravitational Degree $k = -1$ Real Classification**: $\lambda \in \mathbb{R}$ belongs
to `InRealMoralesRamisTable (-1)` if and only if $\lambda = -\frac{1}{2} p(p - 3)$ ($p \in
\mathbb{Z}$). -/
theorem inRealMoralesRamisTable_neg_one_iff {lam : ℝ} :
    InRealMoralesRamisTable (-1) lam ↔ ∃ p : ℤ, lam = -(1 / 2 : ℝ) * (p : ℝ) * ((p : ℝ) - 3) :=
  inMoralesRamisFieldTable_neg_one_iff

/-- **Kepler / Gravitational Degree $k = -1$ Complex Classification**: $\lambda \in \mathbb{C}$
belongs to `InMoralesRamisTable (-1)` if and only if $\lambda = -\frac{1}{2} p(p - 3)$ ($p \in
\mathbb{Z}$). -/
theorem inMoralesRamisTable_neg_one_iff {lam : ℂ} :
    InMoralesRamisTable (-1) lam ↔ ∃ p : ℤ, lam = -(1 / 2 : ℂ) * (p : ℂ) * ((p : ℂ) - 3) :=
  inMoralesRamisFieldTable_neg_one_iff

/-- Every integrable Yoshida coefficient $\lambda \in \mathbb{R}$ in `InRealMoralesRamisTable (-1)`
satisfies the sharp upper bound $\lambda \le 1$. -/
theorem le_one_of_inRealMoralesRamisTable_neg_one {lam : ℝ}
    (h : InRealMoralesRamisTable (-1) lam) : lam ≤ 1 := by
  obtain ⟨p, rfl⟩ := inRealMoralesRamisTable_neg_one_iff.mp h
  have hpz : (0 : ℤ) ≤ (p - 1) * (p - 2) := by
    rcases le_or_gt p 1 with hp | hp
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hpr : (0 : ℝ) ≤ ((p : ℝ) - 1) * ((p : ℝ) - 2) := by exact_mod_cast hpz
  linarith

/-- Every integrable Yoshida coefficient $\lambda \in \mathbb{R}$ in `InRealMoralesRamisTable (-1)`
strictly satisfies Shibayama's threshold $\lambda < \frac{9}{8}$. -/
theorem lt_nine_eighths_of_inRealMoralesRamisTable_neg_one {lam : ℝ}
    (h : InRealMoralesRamisTable (-1) lam) : lam < 9 / 8 := by
  linarith [le_one_of_inRealMoralesRamisTable_neg_one h]

/-- **Quartic Degree $k = 4$ Field Classification**: over any characteristic-zero field $K$,
$\lambda \in K$ belongs to `InMoralesRamisFieldTable 4` if and only if $\lambda = p(2p - 1)$,
$\lambda = \frac{3}{8} + 2p(p + 1)$, or $\lambda = -\frac{1}{8} + \frac{2}{9}(1 + 3p)^2$ for some
$p \in \mathbb{Z}$. -/
theorem inMoralesRamisFieldTable_four_iff {K : Type*} [Field K] [CharZero K] {lam : K} :
    InMoralesRamisFieldTable 4 lam ↔
      (∃ p : ℤ, lam = (p : K) * (2 * (p : K) - 1)) ∨
        (∃ p : ℤ, lam = (3 / 8 : K) + 2 * (p : K) * ((p : K) + 1)) ∨
        (∃ p : ℤ, lam = -(1 / 8 : K) + (2 / 9 : K) * (1 + 3 * (p : K)) ^ 2) := by
  rw [inMoralesRamisFieldTable_iff]
  constructor
  · rintro ⟨_, ⟨p, hp⟩ | ⟨p, hp⟩ | h2 | hm2 | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ |
      ⟨hm3, _⟩ | ⟨hm3, _⟩ | ⟨hm3, _⟩ | ⟨hm3, _⟩ | ⟨_, p, hp⟩ | ⟨hm4, _⟩ |
      ⟨h5, _⟩ | ⟨h5, _⟩ | ⟨hm5, _⟩ | ⟨hm5, _⟩⟩
    · exact Or.inl ⟨p, by rw [hp]; push_cast; ring⟩
    · exact Or.inr (Or.inl ⟨p, by rw [hp]; push_cast; ring⟩)
    all_goals try omega
    exact Or.inr (Or.inr ⟨p, hp⟩)
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩)
    · exact ⟨by decide, Or.inl ⟨p, by rw [hp]; push_cast; ring⟩⟩
    · exact ⟨by decide, Or.inr (Or.inl ⟨p, by rw [hp]; push_cast; ring⟩)⟩
    · refine ⟨by decide, ?_⟩; (iterate 12 right); exact Or.inl ⟨rfl, p, hp⟩

/-- **Quartic Degree $k = 4$ Real Classification**: $\lambda \in \mathbb{R}$ belongs to
`InRealMoralesRamisTable 4` if and only if $\lambda = p(2p - 1)$,
$\lambda = \frac{3}{8} + 2p(p + 1)$, or $\lambda = -\frac{1}{8} + \frac{2}{9}(1 + 3p)^2$ ($p \in
\mathbb{Z}$). -/
theorem inRealMoralesRamisTable_four_iff {lam : ℝ} :
    InRealMoralesRamisTable 4 lam ↔
      (∃ p : ℤ, lam = (p : ℝ) * (2 * (p : ℝ) - 1)) ∨
        (∃ p : ℤ, lam = (3 / 8 : ℝ) + 2 * (p : ℝ) * ((p : ℝ) + 1)) ∨
        (∃ p : ℤ, lam = -(1 / 8 : ℝ) + (2 / 9 : ℝ) * (1 + 3 * (p : ℝ)) ^ 2) :=
  inMoralesRamisFieldTable_four_iff

/-- **Quartic Degree $k = 4$ Complex Classification**: $\lambda \in \mathbb{C}$ belongs to
`InMoralesRamisTable 4` if and only if $\lambda = p(2p - 1)$,
$\lambda = \frac{3}{8} + 2p(p + 1)$, or $\lambda = -\frac{1}{8} + \frac{2}{9}(1 + 3p)^2$ ($p \in
\mathbb{Z}$). -/
theorem inMoralesRamisTable_four_iff {lam : ℂ} :
    InMoralesRamisTable 4 lam ↔
      (∃ p : ℤ, lam = (p : ℂ) * (2 * (p : ℂ) - 1)) ∨
        (∃ p : ℤ, lam = (3 / 8 : ℂ) + 2 * (p : ℂ) * ((p : ℂ) + 1)) ∨
        (∃ p : ℤ, lam = -(1 / 8 : ℂ) + (2 / 9 : ℂ) * (1 + 3 * (p : ℂ)) ^ 2) :=
  inMoralesRamisFieldTable_four_iff

end DiscriminantSquaresAndShibayama

section KimuraTableWitnesses

private lemma not_inMoralesRamisFieldTable_one_neg_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : ¬ InMoralesRamisFieldTable 1 (-1 : K) := by
  rw [inMoralesRamisFieldTable_iff_reducible_or_dihedral (by decide)]
  rintro (⟨p, hp⟩ | ⟨p, hp⟩) <;>
  · have hsq : 0 ≤ ((p : K) + 1 / 2) ^ 2 := sq_nonneg _; push_cast at hp; nlinarith

/-- Non-vacuity witness for `InMoralesRamisFieldTable` over $\mathbb{Q}$: $(k, \lambda) = (4, 3)$
belongs to `InMoralesRamisFieldTable` outside $k = \pm 2$. -/
theorem exists_nontrivial_inMoralesRamisFieldTable :
    ∃ (k : ℤ) (lam : ℚ), k ≠ 2 ∧ k ≠ -2 ∧ InMoralesRamisFieldTable k lam :=
  ⟨4, 3, by decide, by decide, inMoralesRamisFieldTable_four_iff.mpr (Or.inl ⟨-1, by norm_num⟩)⟩

/-- Non-tautology witness for `InMoralesRamisFieldTable` over $\mathbb{Q}$: $(k, \lambda) =
(1, -1)$ does not belong to `InMoralesRamisFieldTable`. -/
theorem exists_nontrivial_not_inMoralesRamisFieldTable :
    ∃ (k : ℤ) (lam : ℚ), k ≠ 0 ∧ ¬ InMoralesRamisFieldTable k lam :=
  ⟨1, -1, one_ne_zero, not_inMoralesRamisFieldTable_one_neg_one⟩

/-- Non-vacuity witness for `InRealMoralesRamisTable`: $(k, \lambda) = (4, 3)$ belongs to the
real Morales–Ramis–Simó table outside $k = \pm 2$. -/
theorem exists_nontrivial_inRealMoralesRamisTable :
    ∃ (k : ℤ) (lam : ℝ), k ≠ 2 ∧ k ≠ -2 ∧ InRealMoralesRamisTable k lam :=
  ⟨4, 3, by decide, by decide, inRealMoralesRamisTable_four_iff.mpr (Or.inl ⟨-1, by norm_num⟩)⟩

/-- Non-tautology witness for `InRealMoralesRamisTable`: $(k, \lambda) = (1, -1)$ does not belong
to the real Morales–Ramis–Simó table. -/
theorem exists_nontrivial_not_inRealMoralesRamisTable :
    ∃ (k : ℤ) (lam : ℝ), k ≠ 0 ∧ ¬ InRealMoralesRamisTable k lam :=
  ⟨1, -1, one_ne_zero, not_inMoralesRamisFieldTable_one_neg_one⟩

/-- Non-vacuity witness for `InMoralesRamisTable`: $(k, \lambda) = (4, 3)$ belongs to the complex
Morales–Ramis–Simó table outside $k = \pm 2$. -/
theorem exists_nontrivial_inMoralesRamisTable :
    ∃ (k : ℤ) (lam : ℂ), k ≠ 2 ∧ k ≠ -2 ∧ InMoralesRamisTable k lam :=
  ⟨4, 3, by decide, by decide, inMoralesRamisTable_four_iff.mpr (Or.inl ⟨-1, by norm_num⟩)⟩

/-- Non-tautology witness for `InMoralesRamisTable`: $(k, \lambda) = (1, -1)$ does not belong to
the complex Morales–Ramis–Simó table. -/
theorem exists_nontrivial_not_inMoralesRamisTable :
    ∃ (k : ℤ) (lam : ℂ), k ≠ 0 ∧ ¬ InMoralesRamisTable k lam := by
  refine ⟨1, -1, one_ne_zero, fun h ↦ not_inMoralesRamisFieldTable_one_neg_one (K := ℝ) ?_⟩
  exact inMoralesRamisTable_ofReal_iff.mp (by simpa using h)

/-- Non-vacuity witness for `SatisfiesYoshidaExponentEq`: $(k, \lambda, \nu) = (4, 3, -5/4)$
satisfies $(2 \cdot 4 \cdot (-5/4))^2 = 100 = (4 + 2)^2 + 8 \cdot 4 \cdot (3 - 1)$. -/
theorem exists_nontrivial_satisfiesYoshidaExponentEq :
    ∃ (k : ℤ) (lam nu : ℂ), k ≠ 0 ∧ nu ≠ 0 ∧ SatisfiesYoshidaExponentEq k lam nu := by
  refine ⟨4, 3, -(5 / 4 : ℂ), by decide, by norm_num, ?_⟩
  rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply]; norm_num

/-- Non-tautology witness for `SatisfiesYoshidaExponentEq`: $(k, \lambda, \nu) = (4, 3, 0)$ fails
`SatisfiesYoshidaExponentEq`. -/
theorem exists_nontrivial_not_satisfiesYoshidaExponentEq :
    ∃ (k : ℤ) (lam nu : ℂ), k ≠ 0 ∧ ¬ SatisfiesYoshidaExponentEq k lam nu := by
  refine ⟨4, 3, 0, by decide, ?_⟩
  rw [satisfiesYoshidaExponentEq_iff, moralesRamisDiscriminant_apply]; norm_num

/-- Non-vacuity witness for `IsKimuraReducibleExponent`: $(k, \nu) = (4, -3/4)$ satisfies the
negated branch of `IsKimuraReducibleExponent` at $p = 1$. -/
theorem exists_nontrivial_isKimuraReducibleExponent :
    ∃ (k : ℤ) (nu : ℂ), k ≠ 0 ∧ IsKimuraReducibleExponent k nu :=
  ⟨4, -(3 / 4 : ℂ), by decide, 1, Or.inr (by norm_num)⟩

/-- Non-tautology witness for `IsKimuraReducibleExponent`: $(k, \nu) = (4, i)$ fails
`IsKimuraReducibleExponent` because every reducible exponent at nonzero integer $k$ is real. -/
theorem exists_nontrivial_not_isKimuraReducibleExponent :
    ∃ (k : ℤ) (nu : ℂ), k ≠ 0 ∧ ¬ IsKimuraReducibleExponent k nu := by
  refine ⟨4, Complex.I, by decide, ?_⟩
  rintro ⟨p, hp | hp⟩ <;>
  · have him := congr_arg Complex.im hp; norm_num at him

/-- Non-vacuity witness for `IsKimuraDihedralExponent`: $(k, \nu) = (4, 1/2)$ satisfies
`IsKimuraDihedralExponent` outside $k = \pm 2$ with $p = 0$. -/
theorem exists_nontrivial_isKimuraDihedralExponent :
    ∃ (k : ℤ) (nu : ℂ), k ≠ 2 ∧ k ≠ -2 ∧ IsKimuraDihedralExponent k nu :=
  ⟨4, (1 / 2 : ℂ), by decide, by decide, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩

/-- Non-tautology witness for `IsKimuraDihedralExponent`: $(k, \nu) = (4, i)$ fails
`IsKimuraDihedralExponent`. -/
theorem exists_nontrivial_not_isKimuraDihedralExponent :
    ∃ (k : ℤ) (nu : ℂ), k ≠ 0 ∧ ¬ IsKimuraDihedralExponent k nu := by
  refine ⟨4, Complex.I, by decide, ?_⟩
  rintro (h2 | hm2 | ⟨p, hp⟩)
  · omega
  · omega
  · have him := congr_arg Complex.im hp; norm_num at him

/-- Non-vacuity witness for `IsKimuraFiniteGroupExponent`: $(k, \nu) = (4, -1/3)$ satisfies the
sign-symmetric Schwarz octahedral $S_4$ row at $p = 0$. -/
theorem exists_nontrivial_isKimuraFiniteGroupExponent :
    ∃ (k : ℤ) (nu : ℂ), k ≠ 0 ∧ IsKimuraFiniteGroupExponent k nu :=
  ⟨4, -(1 / 3 : ℂ), by decide, Or.inr (Or.inl ⟨Or.inl rfl, 0, Or.inr (by norm_num)⟩)⟩

/-- Non-tautology witness for `IsKimuraFiniteGroupExponent`: $k = 1$ admits no Schwarz
finite-group exponent. -/
theorem exists_nontrivial_not_isKimuraFiniteGroupExponent :
    ∃ (k : ℤ) (nu : ℂ), k ≠ 0 ∧ ¬ IsKimuraFiniteGroupExponent k nu := by
  refine ⟨1, (1 / 3 : ℂ), by decide, ?_⟩
  rintro (⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩) <;> omega

/-- Non-vacuity witness for `SatisfiesKimuraYoshidaTable`: $(k, \lambda) = (4, 3)$ satisfies
`SatisfiesKimuraYoshidaTable 4 3` outside $k = \pm 2$. -/
theorem exists_nontrivial_satisfiesKimuraYoshidaTable :
    ∃ (k : ℤ) (lam : ℂ), k ≠ 2 ∧ k ≠ -2 ∧ SatisfiesKimuraYoshidaTable k lam := by
  refine ⟨4, 3, by decide, by decide, ?_⟩
  rw [satisfiesKimuraYoshidaTable_iff_inMoralesRamisTable, inMoralesRamisTable_iff,
    inMoralesRamisFieldTable_iff]
  exact ⟨by decide, Or.inl ⟨-1, by push_cast; norm_num⟩⟩

/-- Non-tautology witness for `SatisfiesKimuraYoshidaTable`: $(k, \lambda) = (4, 2)$ fails
`SatisfiesKimuraYoshidaTable 4 2` because $\Delta_{\mathrm{MR}}(4, 2) = 68$ is not the square of a
rational number. -/
theorem exists_nontrivial_not_satisfiesKimuraYoshidaTable :
    ∃ (k : ℤ) (lam : ℂ), k ≠ 0 ∧ ¬ SatisfiesKimuraYoshidaTable k lam := by
  refine ⟨4, 2, by decide, fun h ↦ ?_⟩
  have hR : InRealMoralesRamisTable 4 2 := inMoralesRamisTable_ofReal_iff.mp
    (by simpa using satisfiesKimuraYoshidaTable_iff_inMoralesRamisTable.mp h)
  obtain ⟨r, hr⟩ := exists_rat_sq_discriminant_of_inRealMoralesRamisTable
    (by decide) (by decide) hR
  rw [moralesRamisDiscriminant_apply] at hr
  have hrQ : r ^ 2 = 68 := by exact_mod_cast (show (r : ℝ) ^ 2 = 68 by push_cast at hr; linarith)
  have hq : (r.num : ℚ) ^ 2 = 68 * (r.den : ℚ) ^ 2 := by
    rw [← Rat.mul_den_eq_num r, mul_pow, hrQ]
  have hz : r.num ^ 2 = 68 * (r.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hz2 : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = ((68 * r.den ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs, hz]; push_cast; rfl
  have hnum : r.num.natAbs ^ 2 = 68 * r.den ^ 2 := Int.ofNat.inj hz2
  have hp17 : Nat.Prime 17 := by decide
  obtain ⟨m, hm⟩ := hp17.dvd_of_dvd_pow (⟨4 * r.den ^ 2, by linarith⟩ : 17 ∣ r.num.natAbs ^ 2)
  have h4den : 4 * r.den ^ 2 = 17 * m ^ 2 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 17)
    (by calc 17 * (4 * r.den ^ 2) = r.num.natAbs ^ 2 := by linarith
      _ = 17 * (17 * m ^ 2) := by rw [hm]; ring)
  have h17d : 17 ∣ r.den := hp17.dvd_of_dvd_pow
    (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 17 4) ⟨m ^ 2, h4den⟩)
  have h171 : 17 ∣ 1 := r.reduced.gcd_eq_one ▸ Nat.dvd_gcd ⟨m, hm⟩ h17d
  omega

end KimuraTableWitnesses

end Dynamics
