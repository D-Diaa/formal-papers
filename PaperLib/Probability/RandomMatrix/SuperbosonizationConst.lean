module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Superbosonization, Hubbard--Stratonovich, and Ingham--Siegel Normalization Constants

Closed-form Gamma-function and Dyson unitary group-volume representations for the normalization
constants arising in random matrix superbosonization, Hubbard--Stratonovich duality, and
Ingham--Siegel Fourier transforms across the three Dyson symmetry classes $\beta \in \{1, 2, 4\}$,
in Lean with standard Lean axioms:

* `ProbabilityTheory.dysonUnitaryVol`: volume
  $\mathrm{Vol}(U^{(\beta)}(n)) = \prod_{j=1}^n \frac{2\pi^{\beta j/2}}{\Gamma(\beta j/2)}$.
* `ProbabilityTheory.dysonFlagUnitRatio`: flag-manifold-to-symmetric-group volume ratio
  $\mathrm{FU}_d^{(\beta)} = \mathrm{Vol}(U^{(\beta)}(d)) / (d!\,\mathrm{Vol}(U^{(\beta)}(1))^d)$.
* `ProbabilityTheory.inghamSiegelConst`: Ingham--Siegel Fourier normalization constant
  $G_{m, c}^{(\beta)}$ expressed in terms of `dysonUnitaryVol`.
* `ProbabilityTheory.superbosonizationKappa`, `ProbabilityTheory.superbosonizationConst`, and
  `ProbabilityTheory.hubbardStratonovichConst`, together with the exact identities
  `superbosonizationConst_eq_groupVol` and `hubbardStratonovichConst_eq_mul_superbosonizationConst`,
  plus concrete evaluation witnesses `dysonUnitaryVol_one_witness` and
  `superbosonizationConst_unitary_witness`.
-/

public section

noncomputable section

open scoped BigOperators

namespace ProbabilityTheory

/-- Volume $\mathrm{Vol}(U^{(\beta)}(n)) =
\prod_{j=1}^n \frac{2\pi^{\beta j/2}}{\Gamma(\beta j/2)}$
of the compact Dyson unitary group $U^{(\beta)}(n)$. -/
def dysonUnitaryVol (β : DysonIndex) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n,
    2 * Real.pi ^ (((β : ℕ) : ℝ) * (j : ℝ) / 2) /
      Real.Gamma (((β : ℕ) : ℝ) * (j : ℝ) / 2)

theorem dysonUnitaryVol_def (β : DysonIndex) (n : ℕ) :
    dysonUnitaryVol β n =
      ∏ j ∈ Finset.Icc 1 n,
        2 * Real.pi ^ (((β : ℕ) : ℝ) * (j : ℝ) / 2) /
          Real.Gamma (((β : ℕ) : ℝ) * (j : ℝ) / 2) := by rfl

@[simp] theorem dysonUnitaryVol_zero (β : DysonIndex) : dysonUnitaryVol β 0 = 1 := by
  simp [dysonUnitaryVol_def]

theorem dysonUnitaryVol_succ (β : DysonIndex) (n : ℕ) :
    dysonUnitaryVol β (n + 1) =
      dysonUnitaryVol β n *
        (2 * Real.pi ^ (((β : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2) /
          Real.Gamma (((β : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2)) := by
  rw [dysonUnitaryVol_def, dysonUnitaryVol_def, Finset.prod_Icc_succ_top (by omega)]

theorem dysonUnitaryVol_pos (β : DysonIndex) (n : ℕ) : 0 < dysonUnitaryVol β n := by
  rw [dysonUnitaryVol_def]
  refine Finset.prod_pos fun j hj ↦ div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos ?_)
  have hβ : (0 : ℝ) < (β : ℕ) := Nat.cast_pos.mpr β.pos
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
  positivity

theorem dysonUnitaryVol_ne_zero (β : DysonIndex) (n : ℕ) : dysonUnitaryVol β n ≠ 0 :=
  (dysonUnitaryVol_pos β n).ne'

/-- Flag-manifold-to-symmetric-group volume ratio $\mathrm{FU}_d^{(\beta)}$. -/
def dysonFlagUnitRatio (β : DysonIndex) (d : ℕ) : ℝ :=
  (1 / (d.factorial : ℝ)) *
    ∏ j ∈ Finset.Icc 1 d,
      Real.pi ^ (((β : ℕ) : ℝ) * ((j : ℝ) - 1) / 2) *
        Real.Gamma (((β : ℕ) : ℝ) / 2) /
        Real.Gamma (((β : ℕ) : ℝ) * (j : ℝ) / 2)

theorem dysonFlagUnitRatio_def (β : DysonIndex) (d : ℕ) :
    dysonFlagUnitRatio β d =
      (1 / (d.factorial : ℝ)) *
        ∏ j ∈ Finset.Icc 1 d,
          Real.pi ^ (((β : ℕ) : ℝ) * ((j : ℝ) - 1) / 2) *
            Real.Gamma (((β : ℕ) : ℝ) / 2) /
            Real.Gamma (((β : ℕ) : ℝ) * (j : ℝ) / 2) := by rfl

@[simp] theorem dysonFlagUnitRatio_zero (β : DysonIndex) : dysonFlagUnitRatio β 0 = 1 := by
  simp [dysonFlagUnitRatio_def]

theorem dysonFlagUnitRatio_pos (β : DysonIndex) (d : ℕ) : 0 < dysonFlagUnitRatio β d := by
  rw [dysonFlagUnitRatio_def]
  have hβ : (0 : ℝ) < (β : ℕ) := Nat.cast_pos.mpr β.pos
  refine mul_pos (div_pos one_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)))
    (Finset.prod_pos fun j hj ↦ div_pos
      (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))) ?_)
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
  exact Real.Gamma_pos_of_pos (by positivity)

theorem dysonFlagUnitRatio_ne_zero (β : DysonIndex) (d : ℕ) : dysonFlagUnitRatio β d ≠ 0 :=
  (dysonFlagUnitRatio_pos β d).ne'

/-- Expresses `dysonFlagUnitRatio β d` as $\mathrm{Vol}(U^{(\beta)}(d)) /
(d!\,\mathrm{Vol}(U^{(\beta)}(1))^d)$. -/
theorem dysonFlagUnitRatio_eq_div_dysonUnitaryVol (β : DysonIndex) (d : ℕ) :
    dysonFlagUnitRatio β d =
      dysonUnitaryVol β d / ((d.factorial : ℝ) * (dysonUnitaryVol β 1) ^ d) := by
  rw [dysonFlagUnitRatio_def, dysonUnitaryVol_def]
  have hvol1 : dysonUnitaryVol β 1 =
      2 * Real.pi ^ (((β : ℕ) : ℝ) / 2) / Real.Gamma (((β : ℕ) : ℝ) / 2) := by
    simp [dysonUnitaryVol_def]
  have hpow1 : (dysonUnitaryVol β 1) ^ d =
      ∏ _j ∈ Finset.Icc 1 d,
        (2 * Real.pi ^ (((β : ℕ) : ℝ) / 2) / Real.Gamma (((β : ℕ) : ℝ) / 2)) := by
    rw [hvol1, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hpow1, ← div_div, div_right_comm, ← Finset.prod_div_distrib, one_div_mul_eq_div]
  congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hβ : (0 : ℝ) < (β : ℕ) := Nat.cast_pos.mpr β.pos
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
  have hpi : Real.pi ^ (((β : ℕ) : ℝ) * (j : ℝ) / 2) =
      Real.pi ^ (((β : ℕ) : ℝ) * ((j : ℝ) - 1) / 2) * Real.pi ^ (((β : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
  have hG1 : Real.Gamma (((β : ℕ) : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGj : Real.Gamma (((β : ℕ) : ℝ) * (j : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi2 : Real.pi ^ (((β : ℕ) : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [hpi]; field_simp [hG1, hGj, hpi2]

/-- Ingham--Siegel Fourier normalization constant $G_{m, c}^{(\beta)}$. -/
def inghamSiegelConst (β : DysonIndex) (m c : ℕ) : ℝ :=
  ((β.gamma2 : ℝ) / Real.pi) ^
      ((c : ℝ) * (((β : ℕ) : ℝ) * ((m : ℝ) + 1) / 2 - 1)) *
    ∏ j ∈ Finset.Icc (m + 1) (m + c),
      2 * Real.pi ^ (((β : ℕ) : ℝ) * (j : ℝ) / 2) /
        Real.Gamma (((β : ℕ) : ℝ) * (j : ℝ) / 2)

theorem inghamSiegelConst_def (β : DysonIndex) (m c : ℕ) :
    inghamSiegelConst β m c =
      ((β.gamma2 : ℝ) / Real.pi) ^
          ((c : ℝ) * (((β : ℕ) : ℝ) * ((m : ℝ) + 1) / 2 - 1)) *
        ∏ j ∈ Finset.Icc (m + 1) (m + c),
          2 * Real.pi ^ (((β : ℕ) : ℝ) * (j : ℝ) / 2) /
            Real.Gamma (((β : ℕ) : ℝ) * (j : ℝ) / 2) := by rfl

theorem inghamSiegelConst_pos (β : DysonIndex) (m c : ℕ) : 0 < inghamSiegelConst β m c := by
  rw [inghamSiegelConst_def]
  have hβ : (0 : ℝ) < (β : ℕ) := Nat.cast_pos.mpr β.pos
  have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
  refine mul_pos (Real.rpow_pos_of_pos (div_pos hg2 Real.pi_pos) _)
    (Finset.prod_pos fun j hj ↦ div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _)) ?_)
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
  exact Real.Gamma_pos_of_pos (by positivity)

theorem inghamSiegelConst_eq_div_dysonUnitaryVol (β : DysonIndex) (m c : ℕ) :
    inghamSiegelConst β m c =
      ((β.gamma2 : ℝ) / Real.pi) ^
          ((c : ℝ) * (((β : ℕ) : ℝ) * ((m : ℝ) + 1) / 2 - 1)) *
        (dysonUnitaryVol β (m + c) / dysonUnitaryVol β m) := by
  rw [inghamSiegelConst_def, dysonUnitaryVol_def, dysonUnitaryVol_def]; congr 1
  have hsplit : Finset.Icc 1 (m + c) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (m + c) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (m + c)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
  rw [hsplit, Finset.prod_union hdisj, ← dysonUnitaryVol_def,
    mul_div_cancel_left₀ _ (dysonUnitaryVol_ne_zero β m)]

/-- Superbosonization superdeterminant exponent
$\kappa = \frac{a - c + 1}{\gamma_1} + \frac{d - 1}{\gamma_2}$. -/
def superbosonizationKappa (β : DysonIndex) (a c d : ℕ) : ℝ :=
  ((a : ℝ) - (c : ℝ) + 1) / (β.gamma1 : ℝ) + ((d : ℝ) - 1) / (β.gamma2 : ℝ)

theorem superbosonizationKappa_def (β : DysonIndex) (a c d : ℕ) :
    superbosonizationKappa β a c d =
      ((a : ℝ) - (c : ℝ) + 1) / (β.gamma1 : ℝ) + ((d : ℝ) - 1) / (β.gamma2 : ℝ) := by rfl

theorem gamma1_mul_superbosonizationKappa (β : DysonIndex) (a c d : ℕ) :
    (β.gamma1 : ℝ) * superbosonizationKappa β a c d =
      ((a : ℝ) - (c : ℝ) + 1) + 2 * ((d : ℝ) - 1) / (β : ℝ) := by
  rw [superbosonizationKappa_def]
  have hβ : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr β.pos.ne'
  have hg1 : (β.gamma1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr β.gamma1_pos.ne'
  have hg2 : (β.gamma2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr β.gamma2_pos.ne'
  have hrel : ((β : ℕ) : ℝ) * (β.gamma1 : ℝ) = 2 * (β.gamma2 : ℝ) := by
    exact_mod_cast β.beta_mul_gamma1_eq_two_mul_gamma2
  field_simp [hβ, hg1, hg2]; linear_combination ((d : ℝ) - 1) * hrel

/-- Superbosonization normalization constant $C_{acd}^{(\beta)}$. -/
def superbosonizationConst (β : DysonIndex) (a c d : ℕ) : ℂ :=
  ((-2 * Real.pi * (β.gamma1 : ℝ) : ℝ) : ℂ) ^ (-((a * d : ℕ) : ℤ)) *
    ((-2 * Real.pi / (β.gamma2 : ℝ) : ℝ) : ℂ) ^ (c * d) *
    ((2 : ℝ) ^ (-(c : ℤ)) : ℂ) *
    (((β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2) : ℝ) : ℂ) *
    ((dysonUnitaryVol β a / dysonUnitaryVol β (a - c) : ℝ) : ℂ) *
    ∏ n ∈ Finset.Icc 1 d,
      ((Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d +
        2 * ((n : ℝ) - (d : ℝ)) / (β : ℝ)) : ℝ) : ℂ) /
      (Complex.I ^ (4 * (n - 1) / (β : ℕ)) *
        ((Real.pi ^ (2 * ((n : ℝ) - 1) / (β : ℝ)) : ℝ) : ℂ))

theorem superbosonizationConst_def (β : DysonIndex) (a c d : ℕ) :
    superbosonizationConst β a c d =
      ((-2 * Real.pi * (β.gamma1 : ℝ) : ℝ) : ℂ) ^ (-((a * d : ℕ) : ℤ)) *
        ((-2 * Real.pi / (β.gamma2 : ℝ) : ℝ) : ℂ) ^ (c * d) *
        ((2 : ℝ) ^ (-(c : ℤ)) : ℂ) *
        (((β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2) : ℝ) : ℂ) *
        ((dysonUnitaryVol β a / dysonUnitaryVol β (a - c) : ℝ) : ℂ) *
        ∏ n ∈ Finset.Icc 1 d,
          ((Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d +
            2 * ((n : ℝ) - (d : ℝ)) / (β : ℝ)) : ℝ) : ℂ) /
          (Complex.I ^ (4 * (n - 1) / (β : ℕ)) *
            ((Real.pi ^ (2 * ((n : ℝ) - 1) / (β : ℝ)) : ℝ) : ℂ)) := by rfl

/-- Generalized Hubbard--Stratonovich normalization constant $\widetilde{C}_{acd}^{(\beta)}$. -/
def hubbardStratonovichConst (β : DysonIndex) (a c d : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(c : ℤ)) *
    (2 * Real.pi * (β.gamma1 : ℝ)) ^ (-((a * d : ℕ) : ℤ)) *
    (2 * Real.pi / (β.gamma2 : ℝ)) ^ (c * d) *
    (β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2) *
    (dysonUnitaryVol β a / (dysonUnitaryVol β (a - c) * dysonFlagUnitRatio β.dual d))

theorem hubbardStratonovichConst_def (β : DysonIndex) (a c d : ℕ) :
    hubbardStratonovichConst β a c d =
      (2 : ℝ) ^ (-(c : ℤ)) *
        (2 * Real.pi * (β.gamma1 : ℝ)) ^ (-((a * d : ℕ) : ℤ)) *
        (2 * Real.pi / (β.gamma2 : ℝ)) ^ (c * d) *
        (β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2) *
        (dysonUnitaryVol β a /
          (dysonUnitaryVol β (a - c) * dysonFlagUnitRatio β.dual d)) := by rfl

theorem hubbardStratonovichConst_pos (β : DysonIndex) (a c d : ℕ) :
    0 < hubbardStratonovichConst β a c d := by
  rw [hubbardStratonovichConst_def]
  have hg1 : (0 : ℝ) < β.gamma1 := Nat.cast_pos.mpr β.gamma1_pos
  have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
  have hgt : (0 : ℝ) < β.gammaTilde := Nat.cast_pos.mpr β.gammaTilde_pos
  refine mul_pos (mul_pos (mul_pos (mul_pos (zpow_pos two_pos _)
    (zpow_pos (by positivity) _)) (pow_pos (by positivity) _))
    (Real.rpow_pos_of_pos hgt _)) ?_
  exact div_pos (dysonUnitaryVol_pos β a)
    (mul_pos (dysonUnitaryVol_pos β (a - c)) (dysonFlagUnitRatio_pos β.dual d))

private lemma cpow_ofReal_neg_zpow (x : ℝ) (_hx : 0 < x) (m : ℕ) :
    (((-x : ℝ) : ℂ) ^ (-(m : ℤ))) = (-1 : ℂ) ^ m * ((x ^ (-(m : ℤ)) : ℝ) : ℂ) := by
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]; push_cast
  rw [show (-x : ℂ) = (-1 : ℂ) * (x : ℂ) by ring, mul_pow, mul_inv]
  have hinv : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m := inv_eq_of_mul_eq_one_left (by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num)
  rw [hinv]

private lemma cpow_ofReal_neg_pow (x : ℝ) (m : ℕ) :
    (((-x : ℝ) : ℂ) ^ m) = (-1 : ℂ) ^ m * ((x ^ m : ℝ) : ℂ) := by
  push_cast; rw [show (-x : ℂ) = (-1 : ℂ) * (x : ℂ) by ring, mul_pow]

private lemma dysonUnitaryVol_orthogonal_two_mul_add_one (n : ℕ) :
    dysonUnitaryVol DysonIndex.orthogonal (2 * n + 1) =
      (2 : ℝ) ^ (1 + n * (n + 1)) * dysonUnitaryVol DysonIndex.symplectic n := by
  induction n with
  | zero =>
    rw [dysonUnitaryVol_def, dysonUnitaryVol_zero]
    simp only [Finset.Icc_self, Finset.prod_singleton, DysonIndex.orthogonal_val,
      Nat.cast_one, one_mul, mul_one]
    rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
    have hpi : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    field_simp [hpi]; norm_num
  | succ n ih =>
    have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
    rw [h1, dysonUnitaryVol_succ, dysonUnitaryVol_succ, ih, dysonUnitaryVol_succ]
    simp only [DysonIndex.orthogonal_val, DysonIndex.symplectic_val, Nat.cast_one, Nat.cast_ofNat,
      one_mul]
    have hdup := Real.Gamma_mul_Gamma_add_half ((n : ℝ) + 1)
    have hG3 : Real.Gamma (2 * ((n : ℝ) + 1)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hcast1 : (((2 * n + 1 + 1 : ℕ) : ℝ) / 2) = (n : ℝ) + 1 := by push_cast; ring
    have hcast2 : (((2 * n + 1 + 1 + 1 : ℕ) : ℝ) / 2) = (n : ℝ) + 1 + 1 / 2 := by push_cast; ring
    have hcast3 : (4 * ((n + 1 : ℕ) : ℝ) / 2) = 2 * ((n : ℝ) + 1) := by push_cast; ring
    rw [hcast1, hcast2, hcast3]
    have hpi1 : Real.pi ^ ((n : ℝ) + 1 + 1 / 2) =
        Real.pi ^ ((n : ℝ) + 1) * Real.sqrt Real.pi := by
      rw [Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]
    have hpi2 : Real.pi ^ (2 * ((n : ℝ) + 1)) =
        Real.pi ^ ((n : ℝ) + 1) * Real.pi ^ ((n : ℝ) + 1) := by
      rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
    have h2pow : (2 : ℝ) ^ (1 - 2 * ((n : ℝ) + 1)) =
        (2 : ℝ) ^ (-((2 * n + 1 : ℕ) : ℤ)) := by
      rw [show (1 - 2 * ((n : ℝ) + 1)) = (((-((2 * n + 1 : ℕ) : ℤ)) : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_intCast]
    rw [hpi1, hpi2]
    have hcomb :
        (2 * Real.pi ^ ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 1)) *
          (2 * (Real.pi ^ ((n : ℝ) + 1) * Real.sqrt Real.pi) /
            Real.Gamma ((n : ℝ) + 1 + 1 / 2)) =
        (2 : ℝ) ^ (2 * n + 2) *
          (2 * (Real.pi ^ ((n : ℝ) + 1) * Real.pi ^ ((n : ℝ) + 1)) /
            Real.Gamma (2 * ((n : ℝ) + 1))) := by
      have hdup' : Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1 + 1 / 2) =
          Real.sqrt Real.pi * (2 : ℝ) ^ (1 - 2 * ((n : ℝ) + 1)) *
            Real.Gamma (2 * ((n : ℝ) + 1)) := by rw [hdup]; ring
      calc
        (2 * Real.pi ^ ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 1)) *
            (2 * (Real.pi ^ ((n : ℝ) + 1) * Real.sqrt Real.pi) /
              Real.Gamma ((n : ℝ) + 1 + 1 / 2))
            = 4 * (Real.pi ^ ((n : ℝ) + 1) * Real.pi ^ ((n : ℝ) + 1)) * Real.sqrt Real.pi /
                (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1 + 1 / 2)) := by ring
        _ = 4 * (Real.pi ^ ((n : ℝ) + 1) * Real.pi ^ ((n : ℝ) + 1)) * Real.sqrt Real.pi /
              (Real.sqrt Real.pi * (2 : ℝ) ^ (1 - 2 * ((n : ℝ) + 1)) *
                Real.Gamma (2 * ((n : ℝ) + 1))) := by rw [hdup']
        _ = (2 : ℝ) ^ (2 * n + 2) *
              (2 * (Real.pi ^ ((n : ℝ) + 1) * Real.pi ^ ((n : ℝ) + 1)) /
                Real.Gamma (2 * ((n : ℝ) + 1))) := by
              rw [h2pow]
              have hsqpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
              have hzpow : (2 : ℝ) ^ (-((2 * n + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ two_ne_zero
              field_simp [hsqpi, hzpow, hG3]
              rw [zpow_neg, zpow_natCast, show 2 * n + 2 = (2 * n + 1) + 1 by ring, pow_succ']
              field_simp; ring
    rw [mul_assoc _ (2 * Real.pi ^ ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 1)), hcomb]
    have hp : (2 : ℝ) ^ (1 + n * (n + 1)) * (2 : ℝ) ^ (2 * n + 2) =
        (2 : ℝ) ^ (1 + (n + 1) * (n + 1 + 1)) := by rw [← pow_add]; congr 1; ring
    calc
      (2 : ℝ) ^ (1 + n * (n + 1)) * dysonUnitaryVol DysonIndex.symplectic n *
          ((2 : ℝ) ^ (2 * n + 2) *
            (2 * (Real.pi ^ ((n : ℝ) + 1) * Real.pi ^ ((n : ℝ) + 1)) /
              Real.Gamma (2 * ((n : ℝ) + 1))))
          = ((2 : ℝ) ^ (1 + n * (n + 1)) * (2 : ℝ) ^ (2 * n + 2)) *
              (dysonUnitaryVol DysonIndex.symplectic n *
                (2 * (Real.pi ^ ((n : ℝ) + 1) * Real.pi ^ ((n : ℝ) + 1)) /
                  Real.Gamma (2 * ((n : ℝ) + 1)))) := by ring
      _ = (2 : ℝ) ^ (1 + (n + 1) * (n + 1 + 1)) *
            (dysonUnitaryVol DysonIndex.symplectic n *
              (2 * (Real.pi ^ ((n : ℝ) + 1) * Real.pi ^ ((n : ℝ) + 1)) /
                Real.Gamma (2 * ((n : ℝ) + 1)))) := by rw [hp]

private lemma prod_Icc_I_pow (β : DysonIndex) (d : ℕ) :
    (∏ n ∈ Finset.Icc 1 d, Complex.I ^ (4 * (n - 1) / (β : ℕ))) =
      Complex.I ^ (2 * d * (d - 1) / (β : ℕ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, ← pow_add]; congr 1
    rcases β.eq_cases with rfl | rfl | rfl
    · simp only [DysonIndex.orthogonal_val, Nat.div_one, Nat.add_sub_cancel]
      cases d with | zero => simp | succ _ => simp; ring
    · simp only [DysonIndex.unitary_val, Nat.add_sub_cancel]
      rw [mul_assoc 2 d (d - 1), Nat.mul_div_cancel_left _ two_pos,
        mul_assoc 2 (d + 1) d, Nat.mul_div_cancel_left _ two_pos,
        show 4 * d = 2 * (2 * d) by ring, Nat.mul_div_cancel_left _ two_pos]
      cases d with | zero => simp | succ _ => simp; ring
    · simp only [DysonIndex.symplectic_val, Nat.add_sub_cancel]
      obtain ⟨m, hm⟩ : 2 ∣ d * (d - 1) := by
        cases d with
        | zero => simp
        | succ j => simpa [mul_comm] using (Nat.even_mul_succ_self j).two_dvd
      have hm' : 2 * d * (d - 1) = 4 * m := by linarith
      have hk' : 2 * (d + 1) * d = 4 * (m + d) := by
        have hdd : (d + 1) * d = d * (d - 1) + 2 * d := by
          cases d with | zero => simp | succ _ => simp; ring
        linarith
      rw [hm', hk', show 4 * d / 4 = d by omega, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_div_cancel_left _ (by norm_num)]

private lemma prod_Icc_Gamma_orthogonal (m d : ℕ) :
    (∏ n ∈ Finset.Icc 1 d, Real.Gamma ((m : ℝ) + 2 * (n : ℝ) - 1)) =
      (2 : ℝ) ^ (d * m + d ^ 2 + d) * Real.pi ^ (d * m + d ^ 2) *
        (dysonUnitaryVol DysonIndex.orthogonal m /
          dysonUnitaryVol DysonIndex.orthogonal (m + 2 * d)) := by
  induction d with
  | zero => simp [dysonUnitaryVol_ne_zero]
  | succ d ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    set k : ℕ := m + 2 * d
    have hvol2 : dysonUnitaryVol DysonIndex.orthogonal (k + 2) =
        dysonUnitaryVol DysonIndex.orthogonal k *
          ((2 * Real.pi ^ (((k : ℝ) + 1) / 2) / Real.Gamma (((k : ℝ) + 1) / 2)) *
            (2 * Real.pi ^ (((k : ℝ) + 1) / 2 + 1 / 2) /
              Real.Gamma (((k : ℝ) + 1) / 2 + 1 / 2))) := by
      rw [show k + 2 = (k + 1) + 1 by ring, dysonUnitaryVol_succ, dysonUnitaryVol_succ]
      simp only [DysonIndex.orthogonal_val, Nat.cast_one, one_mul]
      have h1 : (((k + 1 : ℕ) : ℝ) / 2) = ((k : ℝ) + 1) / 2 := by push_cast; ring
      have h2 : (((k + 1 + 1 : ℕ) : ℝ) / 2) = ((k : ℝ) + 1) / 2 + 1 / 2 := by push_cast; ring
      rw [h1, h2, mul_assoc]
    have hdup := Real.Gamma_mul_Gamma_add_half (((k : ℝ) + 1) / 2)
    have hsqpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hpi_mul : Real.pi ^ (((k : ℝ) + 1) / 2) * Real.pi ^ (((k : ℝ) + 1) / 2 + 1 / 2) =
        Real.pi ^ (k + 1) * Real.sqrt Real.pi := by
      rw [← Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow, ← Real.rpow_natCast Real.pi (k + 1),
        ← Real.rpow_add Real.pi_pos]
      congr 1; push_cast; ring
    have h2pow : (2 : ℝ) ^ (1 - 2 * (((k : ℝ) + 1) / 2)) = (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [show (1 - 2 * (((k : ℝ) + 1) / 2)) = ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_intCast]
    have hratio : dysonUnitaryVol DysonIndex.orthogonal k /
        dysonUnitaryVol DysonIndex.orthogonal (k + 2) =
        Real.Gamma ((k : ℝ) + 1) / ((2 : ℝ) ^ (k + 2) * Real.pi ^ (k + 1)) := by
      rw [hvol2, div_mul_cancel_left₀ (dysonUnitaryVol_ne_zero DysonIndex.orthogonal k) _]
      have hdup' : Real.Gamma (((k : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + 1) / 2 + 1 / 2) =
          Real.sqrt Real.pi * (2 : ℝ) ^ (1 - 2 * (((k : ℝ) + 1) / 2)) *
            Real.Gamma ((k : ℝ) + 1) := by
        rw [hdup, show 2 * (((k : ℝ) + 1) / 2) = (k : ℝ) + 1 by ring]; ring
      have hnum : (2 * Real.pi ^ (((k : ℝ) + 1) / 2) / Real.Gamma (((k : ℝ) + 1) / 2)) *
          (2 * Real.pi ^ (((k : ℝ) + 1) / 2 + 1 / 2) /
            Real.Gamma (((k : ℝ) + 1) / 2 + 1 / 2)) =
          4 * (Real.pi ^ (k + 1) * Real.sqrt Real.pi) /
            (Real.sqrt Real.pi * (2 : ℝ) ^ (1 - 2 * (((k : ℝ) + 1) / 2)) *
              Real.Gamma ((k : ℝ) + 1)) := by rw [← hdup', ← hpi_mul]; ring
      rw [hnum, h2pow, inv_div, zpow_neg, zpow_natCast]
      have hz2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp [hsqpi, hz2]
      rw [show k + 2 = (k + 1) + 1 by ring, pow_succ', show (4 : ℝ) = 2 * 2 by norm_num]; ring
    have hidx : m + 2 * (d + 1) = k + 2 := by dsimp [k]; ring
    have hsplit : dysonUnitaryVol DysonIndex.orthogonal m /
        dysonUnitaryVol DysonIndex.orthogonal (k + 2) =
        (dysonUnitaryVol DysonIndex.orthogonal m / dysonUnitaryVol DysonIndex.orthogonal k) *
          (dysonUnitaryVol DysonIndex.orthogonal k /
            dysonUnitaryVol DysonIndex.orthogonal (k + 2)) := by
      rw [div_mul_div_cancel₀ (dysonUnitaryVol_ne_zero DysonIndex.orthogonal k)]
    have harg : (m : ℝ) + 2 * ((d + 1 : ℕ) : ℝ) - 1 = (k : ℝ) + 1 := by
      simp only [k, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    have h2e : (d + 1) * m + (d + 1) ^ 2 + (d + 1) = (d * m + d ^ 2 + d) + (k + 2) := by
      dsimp [k]; ring
    have hpie : (d + 1) * m + (d + 1) ^ 2 = (d * m + d ^ 2) + (k + 1) := by
      dsimp [k]; ring
    have h2pow_eq : (2 : ℝ) ^ ((d + 1) * m + (d + 1) ^ 2 + (d + 1)) =
        (2 : ℝ) ^ (d * m + d ^ 2 + d) * (2 : ℝ) ^ (k + 2) := by rw [h2e, pow_add]
    have hpipow_eq : Real.pi ^ ((d + 1) * m + (d + 1) ^ 2) =
        Real.pi ^ (d * m + d ^ 2) * Real.pi ^ (k + 1) := by rw [hpie, pow_add]
    rw [hidx, hsplit, hratio, harg, h2pow_eq, hpipow_eq]
    have h2k : (2 : ℝ) ^ (k + 2) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hpik : Real.pi ^ (k + 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    field_simp [h2k, hpik]

private lemma prod_Icc_Gamma_unitary (m d : ℕ) :
    (∏ n ∈ Finset.Icc 1 d, Real.Gamma ((m : ℝ) + (n : ℝ))) =
      (2 : ℝ) ^ d * Real.pi ^ (d * m + d * (d + 1) / 2) *
        (dysonUnitaryVol DysonIndex.unitary m /
          dysonUnitaryVol DysonIndex.unitary (m + d)) := by
  induction d with
  | zero => simp [dysonUnitaryVol_ne_zero]
  | succ d ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    set k : ℕ := m + d
    have hratio : dysonUnitaryVol DysonIndex.unitary k /
        dysonUnitaryVol DysonIndex.unitary (k + 1) =
        Real.Gamma ((k : ℝ) + 1) / (2 * Real.pi ^ (k + 1)) := by
      rw [dysonUnitaryVol_succ,
        div_mul_cancel_left₀ (dysonUnitaryVol_ne_zero DysonIndex.unitary k) _]
      simp only [DysonIndex.unitary_val, Nat.cast_ofNat]
      have hexp : 2 * ((k + 1 : ℕ) : ℝ) / 2 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, inv_div]; push_cast; rfl
    have hidx : m + (d + 1) = k + 1 := by dsimp [k]; ring
    have hsplit : dysonUnitaryVol DysonIndex.unitary m /
        dysonUnitaryVol DysonIndex.unitary (k + 1) =
        (dysonUnitaryVol DysonIndex.unitary m / dysonUnitaryVol DysonIndex.unitary k) *
          (dysonUnitaryVol DysonIndex.unitary k /
            dysonUnitaryVol DysonIndex.unitary (k + 1)) := by
      rw [div_mul_div_cancel₀ (dysonUnitaryVol_ne_zero DysonIndex.unitary k)]
    have harg : (m : ℝ) + ((d + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      simp only [k, Nat.cast_add, Nat.cast_one]; ring
    have hpie : (d + 1) * m + (d + 1) * (d + 1 + 1) / 2 =
        (d * m + d * (d + 1) / 2) + (k + 1) := by
      obtain ⟨j, hj⟩ := (Nat.even_mul_succ_self d).two_dvd
      have hj1 : d * (d + 1) = 2 * j := hj
      have hj2 : (d + 1) * (d + 1 + 1) = 2 * (j + d + 1) := by
        have : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
        rw [show d + 1 + 1 = d + 2 by ring, this, hj1]; ring
      rw [hj1, hj2, Nat.mul_div_right _ two_pos, Nat.mul_div_right _ two_pos]
      dsimp [k]; ring
    have hpipow_eq : Real.pi ^ ((d + 1) * m + (d + 1) * (d + 1 + 1) / 2) =
        Real.pi ^ (d * m + d * (d + 1) / 2) * Real.pi ^ (k + 1) := by rw [hpie, pow_add]
    rw [hidx, hsplit, hratio, harg, hpipow_eq, pow_succ]
    have hpik : Real.pi ^ (k + 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    field_simp [hpik]

private lemma prod_Icc_Gamma_symplectic (m d : ℕ) :
    (∏ n ∈ Finset.Icc 1 d, Real.Gamma ((m : ℝ) + ((n : ℝ) + 1) / 2)) =
      (2 : ℝ) ^ d * Real.pi ^ ((d : ℝ) * (m : ℝ) + ((d * (d + 3) : ℕ) : ℝ) / 4) *
        (dysonUnitaryVol DysonIndex.orthogonal (2 * m + 1) /
          dysonUnitaryVol DysonIndex.orthogonal (2 * m + d + 1)) := by
  induction d with
  | zero => simp [dysonUnitaryVol_ne_zero]
  | succ d ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    set k : ℕ := 2 * m + d + 1
    have hratio : dysonUnitaryVol DysonIndex.orthogonal k /
        dysonUnitaryVol DysonIndex.orthogonal (k + 1) =
        Real.Gamma ((m : ℝ) + (((d + 1 : ℕ) : ℝ) + 1) / 2) /
          (2 * Real.pi ^ ((m : ℝ) + (((d + 1 : ℕ) : ℝ) + 1) / 2)) := by
      rw [dysonUnitaryVol_succ DysonIndex.orthogonal k,
        div_mul_cancel_left₀ (dysonUnitaryVol_ne_zero DysonIndex.orthogonal k) _]
      simp only [DysonIndex.orthogonal_val, Nat.cast_one, one_mul]
      have hexp : (((k + 1 : ℕ) : ℝ) / 2) =
          (m : ℝ) + (((d + 1 : ℕ) : ℝ) + 1) / 2 := by dsimp [k]; push_cast; ring
      rw [hexp, inv_div]
    have hidx : 2 * m + (d + 1) + 1 = k + 1 := by dsimp [k]; ring
    have hsplit : dysonUnitaryVol DysonIndex.orthogonal (2 * m + 1) /
        dysonUnitaryVol DysonIndex.orthogonal (k + 1) =
        (dysonUnitaryVol DysonIndex.orthogonal (2 * m + 1) /
            dysonUnitaryVol DysonIndex.orthogonal k) *
          (dysonUnitaryVol DysonIndex.orthogonal k /
            dysonUnitaryVol DysonIndex.orthogonal (k + 1)) := by
      rw [div_mul_div_cancel₀ (dysonUnitaryVol_ne_zero DysonIndex.orthogonal k)]
    have hpie : ((d + 1 : ℕ) : ℝ) * (m : ℝ) + (((d + 1) * (d + 1 + 3) : ℕ) : ℝ) / 4 =
        ((d : ℝ) * (m : ℝ) + ((d * (d + 3) : ℕ) : ℝ) / 4) +
          ((m : ℝ) + (((d + 1 : ℕ) : ℝ) + 1) / 2) := by push_cast; ring
    have hpipow_eq :
        Real.pi ^ (((d + 1 : ℕ) : ℝ) * (m : ℝ) + (((d + 1) * (d + 1 + 3) : ℕ) : ℝ) / 4) =
          Real.pi ^ ((d : ℝ) * (m : ℝ) + ((d * (d + 3) : ℕ) : ℝ) / 4) *
            Real.pi ^ ((m : ℝ) + (((d + 1 : ℕ) : ℝ) + 1) / 2) := by
      rw [hpie, Real.rpow_add Real.pi_pos]
    rw [hidx, hsplit, hratio, hpipow_eq, pow_succ]
    have hpik : Real.pi ^ ((m : ℝ) + (((d + 1 : ℕ) : ℝ) + 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    field_simp [hpik]

private lemma superbosonizationConst_reduce (β : DysonIndex) (a c d : ℕ) (hca : c ≤ a) (M : ℝ)
    (hM :
      (2 * Real.pi * (β.gamma1 : ℝ)) ^ (-((a * d : ℕ) : ℤ)) *
        (2 * Real.pi / (β.gamma2 : ℝ)) ^ (c * d) *
        (2 : ℝ) ^ (-(c : ℤ)) *
        (β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2) *
        (dysonUnitaryVol β a / dysonUnitaryVol β (a - c)) *
        (∏ n ∈ Finset.Icc 1 d,
          Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d +
            2 * ((n : ℝ) - (d : ℝ)) / (β : ℝ))) /
        Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / (β : ℝ)) =
      (2 * Real.pi) ^ d *
        (β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2 - (c : ℝ) * (d : ℝ)) /
        ((2 : ℝ) ^ ((a - c) * d) * (2 : ℝ) ^ c) * M) :
    superbosonizationConst β a c d =
      Complex.I ^ (-(2 * d * (d - 1) / (β : ℕ) : ℤ)) *
        (((2 * Real.pi) ^ d *
          (β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2 - (c : ℝ) * (d : ℝ)) /
          ((-2 : ℝ) ^ ((a - c) * d) * (2 : ℝ) ^ c) : ℝ) : ℂ) * (M : ℂ) := by
  rw [superbosonizationConst_def]
  have hpi_prod :
      (∏ n ∈ Finset.Icc 1 d, ((Real.pi ^ (2 * ((n : ℝ) - 1) / (β : ℝ)) : ℝ) : ℂ)) =
        ((Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / (β : ℝ)) : ℝ) : ℂ) := by
    have hreal : (∏ n ∈ Finset.Icc 1 d, Real.pi ^ (2 * ((n : ℝ) - 1) / (β : ℝ))) =
        Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / (β : ℝ)) := by
      clear hM
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.prod_Icc_succ_top (by omega), ih, ← Real.rpow_add Real.pi_pos]; congr 1
        have hcast1 : (((d + 1) * (d + 1 - 1) : ℕ) : ℝ) =
            ((d * (d - 1) : ℕ) : ℝ) + 2 * (d : ℝ) := by
          have : (d + 1) * (d + 1 - 1) = d * (d - 1) + 2 * d := by
            cases d with | zero => simp | succ _ => simp; ring
          exact_mod_cast this
        rw [hcast1]; push_cast; ring
    exact_mod_cast hreal
  have hI_inv :
      (∏ n ∈ Finset.Icc 1 d, Complex.I ^ (4 * (n - 1) / (β : ℕ)))⁻¹ =
        Complex.I ^ (-(2 * d * (d - 1) / (β : ℕ) : ℤ)) := by
    have hdivZ : ((2 * d * (d - 1) / (β : ℕ) : ℕ) : ℤ) =
        2 * (d : ℤ) * ((d : ℤ) - 1) / ((β : ℕ) : ℤ) := by
      cases d with
      | zero => simp
      | succ k => simp
    rw [prod_Icc_I_pow, ← zpow_natCast Complex.I (2 * d * (d - 1) / (β : ℕ)), hdivZ, ← zpow_neg]
  have hI0 : (∏ n ∈ Finset.Icc 1 d, Complex.I ^ (4 * (n - 1) / (β : ℕ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ Complex.I_ne_zero
  simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [hpi_prod]
  have hneg1 : ((-2 * Real.pi * (β.gamma1 : ℝ) : ℝ) : ℂ) ^ (-((a * d : ℕ) : ℤ)) =
      (-1 : ℂ) ^ (a * d) *
        (((2 * Real.pi * (β.gamma1 : ℝ)) ^ (-((a * d : ℕ) : ℤ)) : ℝ) : ℂ) := by
    rw [show -2 * Real.pi * (β.gamma1 : ℝ) = -(2 * Real.pi * (β.gamma1 : ℝ)) by ring]
    exact cpow_ofReal_neg_zpow (2 * Real.pi * (β.gamma1 : ℝ))
      (by have := β.gamma1_pos; positivity) (a * d)
  have hneg2 : ((-2 * Real.pi / (β.gamma2 : ℝ) : ℝ) : ℂ) ^ (c * d) =
      (-1 : ℂ) ^ (c * d) * (((2 * Real.pi / (β.gamma2 : ℝ)) ^ (c * d) : ℝ) : ℂ) := by
    rw [show -2 * Real.pi / (β.gamma2 : ℝ) = -(2 * Real.pi / (β.gamma2 : ℝ)) by ring]
    exact cpow_ofReal_neg_pow _ _
  have hneg2_ac : (((-2 : ℝ) ^ ((a - c) * d) : ℝ) : ℂ) =
      (-1 : ℂ) ^ ((a - c) * d) * (((2 : ℝ) ^ ((a - c) * d) : ℝ) : ℂ) := by
    push_cast; rw [show (-2 : ℂ) = (-1 : ℂ) * 2 by ring, mul_pow]
  have hsigns : (-1 : ℂ) ^ (a * d) * (-1 : ℂ) ^ (c * d) * (-1 : ℂ) ^ ((a - c) * d) = 1 := by
    rw [← pow_add, ← pow_add,
      show a * d + c * d + (a - c) * d = 2 * (a * d) by zify [hca]; ring, pow_mul]; norm_num
  have hGprod :
      (∏ n ∈ Finset.Icc 1 d,
        ((Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d +
          2 * ((n : ℝ) - (d : ℝ)) / (β : ℝ)) : ℝ) : ℂ)) =
      ((∏ n ∈ Finset.Icc 1 d,
        Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d +
          2 * ((n : ℝ) - (d : ℝ)) / (β : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hneg1, hneg2, hGprod]
  have hrealC :
      ((((2 * Real.pi * (β.gamma1 : ℝ)) ^ (-((a * d : ℕ) : ℤ)) *
        (2 * Real.pi / (β.gamma2 : ℝ)) ^ (c * d) *
        (2 : ℝ) ^ (-(c : ℤ)) *
        (β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2) *
        (dysonUnitaryVol β a / dysonUnitaryVol β (a - c)) *
        (∏ n ∈ Finset.Icc 1 d,
          Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d +
            2 * ((n : ℝ) - (d : ℝ)) / (β : ℝ))) /
        Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / (β : ℝ)) : ℝ) : ℂ)) =
      (((2 * Real.pi) ^ d *
        (β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2 - (c : ℝ) * (d : ℝ)) /
        ((2 : ℝ) ^ ((a - c) * d) * (2 : ℝ) ^ c) : ℝ) : ℂ) * (M : ℂ) := by
    exact_mod_cast hM
  have hneg_eq : (-1 : ℂ) ^ (a * d) * (-1 : ℂ) ^ (c * d) = ((-1 : ℂ) ^ ((a - c) * d))⁻¹ :=
    eq_inv_of_mul_eq_one_left hsigns
  calc
    (-1 : ℂ) ^ (a * d) * (((2 * Real.pi * (β.gamma1 : ℝ)) ^ (-((a * d : ℕ) : ℤ)) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ (c * d) * (((2 * Real.pi / (β.gamma2 : ℝ)) ^ (c * d) : ℝ) : ℂ)) *
        ((2 : ℝ) ^ (-(c : ℤ)) : ℂ) *
        (((β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2) : ℝ) : ℂ) *
        ((dysonUnitaryVol β a / dysonUnitaryVol β (a - c) : ℝ) : ℂ) *
        (((∏ n ∈ Finset.Icc 1 d,
          Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d +
            2 * ((n : ℝ) - (d : ℝ)) / (β : ℝ)) : ℝ) : ℂ) /
          ((∏ n ∈ Finset.Icc 1 d, Complex.I ^ (4 * (n - 1) / (β : ℕ))) *
            ((Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / (β : ℝ)) : ℝ) : ℂ)))
        = (∏ n ∈ Finset.Icc 1 d, Complex.I ^ (4 * (n - 1) / (β : ℕ)))⁻¹ *
            ((-1 : ℂ) ^ (a * d) * (-1 : ℂ) ^ (c * d)) *
            ((((2 * Real.pi * (β.gamma1 : ℝ)) ^ (-((a * d : ℕ) : ℤ)) *
              (2 * Real.pi / (β.gamma2 : ℝ)) ^ (c * d) *
              (2 : ℝ) ^ (-(c : ℤ)) *
              (β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2) *
              (dysonUnitaryVol β a / dysonUnitaryVol β (a - c)) *
              (∏ n ∈ Finset.Icc 1 d,
                Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d +
                  2 * ((n : ℝ) - (d : ℝ)) / (β : ℝ))) /
              Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / (β : ℝ)) : ℝ) : ℂ)) := by
          push_cast; ring
    _ = Complex.I ^ (-(2 * d * (d - 1) / (β : ℕ) : ℤ)) *
          ((-1 : ℂ) ^ (a * d) * (-1 : ℂ) ^ (c * d)) *
          (((2 * Real.pi) ^ d *
            (β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2 - (c : ℝ) * (d : ℝ)) /
            ((2 : ℝ) ^ ((a - c) * d) * (2 : ℝ) ^ c) : ℝ) : ℂ) * (M : ℂ) := by
          rw [hI_inv, hrealC]; ring
    _ = Complex.I ^ (-(2 * d * (d - 1) / (β : ℕ) : ℤ)) *
          (((2 * Real.pi) ^ d *
            (β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2 - (c : ℝ) * (d : ℝ)) /
            ((-2 : ℝ) ^ ((a - c) * d) * (2 : ℝ) ^ c) : ℝ) : ℂ) * (M : ℂ) := by
          simp only [Complex.ofReal_div, Complex.ofReal_mul]
          rw [hneg2_ac, hneg_eq]
          have hm1 : (-1 : ℂ) ^ ((a - c) * d) ≠ 0 := pow_ne_zero _ (by norm_num)
          have h2ac' : (((2 : ℝ) ^ ((a - c) * d) : ℝ) : ℂ) ≠ 0 := by norm_num
          have h2c' : (((2 : ℝ) ^ c : ℝ) : ℂ) ≠ 0 := by norm_num
          field_simp [hm1, h2ac', h2c']

/-- Group-volume representation of the superbosonization constant $C_{acd}^{(\beta)}$ across
the three Dyson symmetry classes $\beta \in \{1, 2, 4\}$ for $c \le a$. -/
theorem superbosonizationConst_eq_groupVol (β : DysonIndex) (a c d : ℕ) (hca : c ≤ a) :
    superbosonizationConst β a c d =
      Complex.I ^ (-(2 * d * (d - 1) / (β : ℕ) : ℤ)) *
        (((2 * Real.pi) ^ d *
          (β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2 - (c : ℝ) * (d : ℝ)) /
          ((-2 : ℝ) ^ ((a - c) * d) * (2 : ℝ) ^ c) : ℝ) : ℂ) *
        (match β.1 with
        | 1 => ((2 : ℝ) ^ (d ^ 2) * dysonUnitaryVol DysonIndex.orthogonal a /
            dysonUnitaryVol DysonIndex.orthogonal (a - c + 2 * d) : ℂ)
        | 2 => (dysonUnitaryVol DysonIndex.unitary a /
            dysonUnitaryVol DysonIndex.unitary (a - c + d) : ℂ)
        | _ => ((2 : ℝ) ^ (-(((2 * a + 1 - c) * c : ℕ) : ℤ)) *
            dysonUnitaryVol DysonIndex.orthogonal (2 * a + 1) /
            dysonUnitaryVol DysonIndex.orthogonal (2 * (a - c) + d + 1) : ℂ)) := by
  rcases β.eq_cases with rfl | rfl | rfl
  · have hmatch :
        (match DysonIndex.orthogonal.1 with
        | 1 => ((2 : ℝ) ^ (d ^ 2) * dysonUnitaryVol DysonIndex.orthogonal a /
            dysonUnitaryVol DysonIndex.orthogonal (a - c + 2 * d) : ℂ)
        | 2 => (dysonUnitaryVol DysonIndex.unitary a /
            dysonUnitaryVol DysonIndex.unitary (a - c + d) : ℂ)
        | _ => ((2 : ℝ) ^ (-(((2 * a + 1 - c) * c : ℕ) : ℤ)) *
            dysonUnitaryVol DysonIndex.orthogonal (2 * a + 1) /
            dysonUnitaryVol DysonIndex.orthogonal (2 * (a - c) + d + 1) : ℂ)) =
        (((2 : ℝ) ^ (d ^ 2) * dysonUnitaryVol DysonIndex.orthogonal a /
            dysonUnitaryVol DysonIndex.orthogonal (a - c + 2 * d) : ℝ) : ℂ) := by
      change ((2 : ℝ) ^ (d ^ 2) * dysonUnitaryVol DysonIndex.orthogonal a /
          dysonUnitaryVol DysonIndex.orthogonal (a - c + 2 * d) : ℂ) = _
      push_cast; rfl
    rw [hmatch]
    refine superbosonizationConst_reduce DysonIndex.orthogonal a c d hca _ ?_
    simp only [DysonIndex.gamma1_orthogonal, DysonIndex.gamma2_orthogonal,
      DysonIndex.gammaTilde_orthogonal, DysonIndex.orthogonal_val, Nat.cast_one, Nat.cast_ofNat]
    have hG : (∏ n ∈ Finset.Icc 1 d,
        Real.Gamma ((2 : ℝ) * superbosonizationKappa DysonIndex.orthogonal a c d +
          2 * ((n : ℝ) - (d : ℝ)) / 1)) =
        (2 : ℝ) ^ (d * (a - c) + d ^ 2 + d) * Real.pi ^ (d * (a - c) + d ^ 2) *
          (dysonUnitaryVol DysonIndex.orthogonal (a - c) /
            dysonUnitaryVol DysonIndex.orthogonal (a - c + 2 * d)) := by
      rw [← prod_Icc_Gamma_orthogonal (a - c) d]
      refine Finset.prod_congr rfl fun n _ ↦ ?_; congr 1
      have hk := gamma1_mul_superbosonizationKappa DysonIndex.orthogonal a c d
      simp only [DysonIndex.gamma1_orthogonal, DysonIndex.orthogonal_val, Nat.cast_ofNat,
        Nat.cast_one] at hk
      rw [hk, Nat.cast_sub hca]; ring
    rw [hG]
    have hv1 : dysonUnitaryVol DysonIndex.orthogonal (a - c) ≠ 0 := dysonUnitaryVol_ne_zero _ _
    rw [show (2 * Real.pi * 2) ^ (-((a * d : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-2 * ((a * d : ℕ) : ℝ)) * Real.pi ^ (-((a * d : ℕ) : ℝ)) by
        rw [← Real.rpow_intCast, show 2 * Real.pi * 2 = 2 ^ 2 * Real.pi by ring,
          Real.mul_rpow (by positivity) Real.pi_pos.le, ← Real.rpow_natCast (2 : ℝ) 2,
          ← Real.rpow_mul two_pos.le]; congr 1 <;> [congr 1; skip] <;> push_cast <;> ring]
    rw [show (2 * Real.pi / 1) ^ (c * d) =
        (2 : ℝ) ^ ((c * d : ℕ) : ℝ) * Real.pi ^ ((c * d : ℕ) : ℝ) by
        rw [div_one, mul_pow, Real.rpow_natCast, Real.rpow_natCast],
      ← Real.rpow_intCast (2 : ℝ) (-(c : ℤ)),
      ← Real.rpow_natCast (2 : ℝ) (d * (a - c) + d ^ 2 + d),
      ← Real.rpow_natCast Real.pi (d * (a - c) + d ^ 2),
      show (2 * Real.pi) ^ d = (2 : ℝ) ^ (d : ℝ) * Real.pi ^ (d : ℝ) by
        rw [mul_pow, Real.rpow_natCast, Real.rpow_natCast],
      ← Real.rpow_natCast (2 : ℝ) ((a - c) * d), ← Real.rpow_natCast (2 : ℝ) c,
      ← Real.rpow_natCast (2 : ℝ) (d ^ 2)]
    have hpi_exp : Real.pi ^ (-((a * d : ℕ) : ℝ)) * Real.pi ^ ((c * d : ℕ) : ℝ) *
        Real.pi ^ ((d * (a - c) + d ^ 2 : ℕ) : ℝ) / Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / 1) =
        Real.pi ^ (d : ℝ) := by
      rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
      congr 1
      have hdd1 : ((d * (d - 1) : ℕ) : ℝ) = (d : ℝ) ^ 2 - (d : ℝ) := by
        cases d with | zero => simp | succ _ => simp; ring
      rw [hdd1, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub hca]; ring
    have h2_exp : (2 : ℝ) ^ (-2 * ((a * d : ℕ) : ℝ)) * (2 : ℝ) ^ ((c * d : ℕ) : ℝ) *
        (2 : ℝ) ^ ((-(c : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ ((1 : ℝ) * (a : ℝ) * (c : ℝ) / 2) *
        (2 : ℝ) ^ ((d * (a - c) + d ^ 2 + d : ℕ) : ℝ) =
        (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ ((1 : ℝ) * (a : ℝ) * (c : ℝ) / 2 - (c : ℝ) * (d : ℝ)) /
          ((2 : ℝ) ^ (((a - c) * d : ℕ) : ℝ) * (2 : ℝ) ^ (c : ℝ)) *
          (2 : ℝ) ^ ((d ^ 2 : ℕ) : ℝ) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_sub two_pos, ← Real.rpow_add two_pos]
      congr 1
      simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
        Nat.cast_sub hca]; ring
    calc
      (2 : ℝ) ^ (-2 * ((a * d : ℕ) : ℝ)) * Real.pi ^ (-((a * d : ℕ) : ℝ)) *
          ((2 : ℝ) ^ ((c * d : ℕ) : ℝ) * Real.pi ^ ((c * d : ℕ) : ℝ)) *
          (2 : ℝ) ^ ((-(c : ℤ) : ℤ) : ℝ) *
          (2 : ℝ) ^ ((1 : ℝ) * (a : ℝ) * (c : ℝ) / 2) *
          (dysonUnitaryVol DysonIndex.orthogonal a /
            dysonUnitaryVol DysonIndex.orthogonal (a - c)) *
          ((2 : ℝ) ^ ((d * (a - c) + d ^ 2 + d : ℕ) : ℝ) *
            Real.pi ^ ((d * (a - c) + d ^ 2 : ℕ) : ℝ) *
            (dysonUnitaryVol DysonIndex.orthogonal (a - c) /
              dysonUnitaryVol DysonIndex.orthogonal (a - c + 2 * d))) /
          Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / 1)
          = ((2 : ℝ) ^ (-2 * ((a * d : ℕ) : ℝ)) * (2 : ℝ) ^ ((c * d : ℕ) : ℝ) *
              (2 : ℝ) ^ ((-(c : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ ((1 : ℝ) * (a : ℝ) * (c : ℝ) / 2) *
              (2 : ℝ) ^ ((d * (a - c) + d ^ 2 + d : ℕ) : ℝ)) *
            (Real.pi ^ (-((a * d : ℕ) : ℝ)) * Real.pi ^ ((c * d : ℕ) : ℝ) *
              Real.pi ^ ((d * (a - c) + d ^ 2 : ℕ) : ℝ) /
              Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / 1)) *
            ((dysonUnitaryVol DysonIndex.orthogonal a /
                dysonUnitaryVol DysonIndex.orthogonal (a - c)) *
              (dysonUnitaryVol DysonIndex.orthogonal (a - c) /
                dysonUnitaryVol DysonIndex.orthogonal (a - c + 2 * d))) := by ring
      _ = ((2 : ℝ) ^ (d : ℝ) * Real.pi ^ (d : ℝ) *
            (2 : ℝ) ^ ((1 : ℝ) * (a : ℝ) * (c : ℝ) / 2 - (c : ℝ) * (d : ℝ)) /
            ((2 : ℝ) ^ (((a - c) * d : ℕ) : ℝ) * (2 : ℝ) ^ (c : ℝ))) *
            ((2 : ℝ) ^ ((d ^ 2 : ℕ) : ℝ) * dysonUnitaryVol DysonIndex.orthogonal a /
              dysonUnitaryVol DysonIndex.orthogonal (a - c + 2 * d)) := by
          rw [h2_exp, hpi_exp, div_mul_div_cancel₀ hv1]; ring
  · have hmatch :
        (match DysonIndex.unitary.1 with
        | 1 => ((2 : ℝ) ^ (d ^ 2) * dysonUnitaryVol DysonIndex.orthogonal a /
            dysonUnitaryVol DysonIndex.orthogonal (a - c + 2 * d) : ℂ)
        | 2 => (dysonUnitaryVol DysonIndex.unitary a /
            dysonUnitaryVol DysonIndex.unitary (a - c + d) : ℂ)
        | _ => ((2 : ℝ) ^ (-(((2 * a + 1 - c) * c : ℕ) : ℤ)) *
            dysonUnitaryVol DysonIndex.orthogonal (2 * a + 1) /
            dysonUnitaryVol DysonIndex.orthogonal (2 * (a - c) + d + 1) : ℂ)) =
        ((dysonUnitaryVol DysonIndex.unitary a /
            dysonUnitaryVol DysonIndex.unitary (a - c + d) : ℝ) : ℂ) := by
      change (dysonUnitaryVol DysonIndex.unitary a /
          dysonUnitaryVol DysonIndex.unitary (a - c + d) : ℂ) = _
      push_cast; rfl
    rw [hmatch]
    refine superbosonizationConst_reduce DysonIndex.unitary a c d hca _ ?_
    simp only [DysonIndex.gamma1_unitary, DysonIndex.gamma2_unitary,
      DysonIndex.gammaTilde_unitary, DysonIndex.unitary_val, Nat.cast_one, Nat.cast_ofNat]
    have hG : (∏ n ∈ Finset.Icc 1 d,
        Real.Gamma ((1 : ℝ) * superbosonizationKappa DysonIndex.unitary a c d +
          2 * ((n : ℝ) - (d : ℝ)) / 2)) =
        (2 : ℝ) ^ d * Real.pi ^ (d * (a - c) + d * (d + 1) / 2) *
          (dysonUnitaryVol DysonIndex.unitary (a - c) /
            dysonUnitaryVol DysonIndex.unitary (a - c + d)) := by
      rw [← prod_Icc_Gamma_unitary (a - c) d]
      refine Finset.prod_congr rfl fun n _ ↦ ?_; congr 1
      have hk := gamma1_mul_superbosonizationKappa DysonIndex.unitary a c d
      simp only [DysonIndex.gamma1_unitary, DysonIndex.unitary_val, Nat.cast_one,
        Nat.cast_ofNat] at hk
      rw [hk, Nat.cast_sub hca]; ring
    rw [hG]
    have hv1 : dysonUnitaryVol DysonIndex.unitary (a - c) ≠ 0 := dysonUnitaryVol_ne_zero _ _
    simp only [mul_one, div_one, Real.one_rpow]
    rw [show (2 * Real.pi) ^ (-((a * d : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-((a * d : ℕ) : ℝ)) * Real.pi ^ (-((a * d : ℕ) : ℝ)) by
        rw [← Real.rpow_intCast, Real.mul_rpow (by positivity) Real.pi_pos.le]; simp,
      show (2 * Real.pi) ^ (c * d) =
        (2 : ℝ) ^ ((c * d : ℕ) : ℝ) * Real.pi ^ ((c * d : ℕ) : ℝ) by
        rw [mul_pow, Real.rpow_natCast, Real.rpow_natCast],
      ← Real.rpow_intCast (2 : ℝ) (-(c : ℤ)), ← Real.rpow_natCast (2 : ℝ) d,
      ← Real.rpow_natCast Real.pi (d * (a - c) + d * (d + 1) / 2),
      show (2 * Real.pi) ^ d = (2 : ℝ) ^ (d : ℝ) * Real.pi ^ (d : ℝ) by
        rw [mul_pow, Real.rpow_natCast, Real.rpow_natCast],
      ← Real.rpow_natCast (2 : ℝ) ((a - c) * d), ← Real.rpow_natCast (2 : ℝ) c]
    have hpi_exp : Real.pi ^ (-((a * d : ℕ) : ℝ)) * Real.pi ^ ((c * d : ℕ) : ℝ) *
        Real.pi ^ ((d * (a - c) + d * (d + 1) / 2 : ℕ) : ℝ) /
        Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / 2) = Real.pi ^ (d : ℝ) := by
      rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
      congr 1
      have hsum_d : ((d * (d + 1) / 2 : ℕ) : ℝ) = (d : ℝ) + ((d * (d - 1) : ℕ) : ℝ) / 2 := by
        cases d with
        | zero => simp
        | succ k =>
          obtain ⟨j, hj⟩ := (Nat.even_mul_succ_self k).two_dvd
          have hj1 : k * (k + 1) = 2 * j := hj
          have hj2 : (k + 1) * (k + 1 + 1) = 2 * (j + k + 1) := by
            have : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
            rw [show k + 1 + 1 = k + 2 by ring, this, hj1]; ring
          simp only [Nat.add_sub_cancel]
          rw [mul_comm (k + 1) k, hj1, hj2, Nat.mul_div_cancel_left _ two_pos]; push_cast; ring
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hca, hsum_d]; ring
    have h2_exp : (2 : ℝ) ^ (-((a * d : ℕ) : ℝ)) * (2 : ℝ) ^ ((c * d : ℕ) : ℝ) *
        (2 : ℝ) ^ ((-(c : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (d : ℝ) =
        (2 : ℝ) ^ (d : ℝ) / ((2 : ℝ) ^ (((a - c) * d : ℕ) : ℝ) * (2 : ℝ) ^ (c : ℝ)) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
      congr 1; simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, Nat.cast_sub hca]; ring
    calc
      (2 : ℝ) ^ (-((a * d : ℕ) : ℝ)) * Real.pi ^ (-((a * d : ℕ) : ℝ)) *
          ((2 : ℝ) ^ ((c * d : ℕ) : ℝ) * Real.pi ^ ((c * d : ℕ) : ℝ)) *
          (2 : ℝ) ^ ((-(c : ℤ) : ℤ) : ℝ) *
          (dysonUnitaryVol DysonIndex.unitary a / dysonUnitaryVol DysonIndex.unitary (a - c)) *
          ((2 : ℝ) ^ (d : ℝ) * Real.pi ^ ((d * (a - c) + d * (d + 1) / 2 : ℕ) : ℝ) *
            (dysonUnitaryVol DysonIndex.unitary (a - c) /
              dysonUnitaryVol DysonIndex.unitary (a - c + d))) /
          Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / 2)
          = ((2 : ℝ) ^ (-((a * d : ℕ) : ℝ)) * (2 : ℝ) ^ ((c * d : ℕ) : ℝ) *
              (2 : ℝ) ^ ((-(c : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (d : ℝ)) *
            (Real.pi ^ (-((a * d : ℕ) : ℝ)) * Real.pi ^ ((c * d : ℕ) : ℝ) *
              Real.pi ^ ((d * (a - c) + d * (d + 1) / 2 : ℕ) : ℝ) /
              Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / 2)) *
            ((dysonUnitaryVol DysonIndex.unitary a / dysonUnitaryVol DysonIndex.unitary (a - c)) *
              (dysonUnitaryVol DysonIndex.unitary (a - c) /
                dysonUnitaryVol DysonIndex.unitary (a - c + d))) := by ring
      _ = ((2 : ℝ) ^ (d : ℝ) * Real.pi ^ (d : ℝ) /
            ((2 : ℝ) ^ (((a - c) * d : ℕ) : ℝ) * (2 : ℝ) ^ (c : ℝ))) *
            (dysonUnitaryVol DysonIndex.unitary a /
              dysonUnitaryVol DysonIndex.unitary (a - c + d)) := by
          rw [h2_exp, hpi_exp, div_mul_div_cancel₀ hv1]; ring
  · have hmatch :
        (match DysonIndex.symplectic.1 with
        | 1 => ((2 : ℝ) ^ (d ^ 2) * dysonUnitaryVol DysonIndex.orthogonal a /
            dysonUnitaryVol DysonIndex.orthogonal (a - c + 2 * d) : ℂ)
        | 2 => (dysonUnitaryVol DysonIndex.unitary a /
            dysonUnitaryVol DysonIndex.unitary (a - c + d) : ℂ)
        | _ => ((2 : ℝ) ^ (-(((2 * a + 1 - c) * c : ℕ) : ℤ)) *
            dysonUnitaryVol DysonIndex.orthogonal (2 * a + 1) /
            dysonUnitaryVol DysonIndex.orthogonal (2 * (a - c) + d + 1) : ℂ)) =
        (((2 : ℝ) ^ (-(((2 * a + 1 - c) * c : ℕ) : ℤ)) *
            dysonUnitaryVol DysonIndex.orthogonal (2 * a + 1) /
            dysonUnitaryVol DysonIndex.orthogonal (2 * (a - c) + d + 1) : ℝ) : ℂ) := by
      change ((2 : ℝ) ^ (-(((2 * a + 1 - c) * c : ℕ) : ℤ)) *
          dysonUnitaryVol DysonIndex.orthogonal (2 * a + 1) /
          dysonUnitaryVol DysonIndex.orthogonal (2 * (a - c) + d + 1) : ℂ) = _
      push_cast; rfl
    rw [hmatch]
    refine superbosonizationConst_reduce DysonIndex.symplectic a c d hca _ ?_
    simp only [DysonIndex.gamma1_symplectic, DysonIndex.gamma2_symplectic,
      DysonIndex.gammaTilde_symplectic, DysonIndex.symplectic_val, Nat.cast_one, Nat.cast_ofNat]
    have hG : (∏ n ∈ Finset.Icc 1 d,
        Real.Gamma ((1 : ℝ) * superbosonizationKappa DysonIndex.symplectic a c d +
          2 * ((n : ℝ) - (d : ℝ)) / 4)) =
        (2 : ℝ) ^ d * Real.pi ^ ((d : ℝ) * ((a - c : ℕ) : ℝ) + ((d * (d + 3) : ℕ) : ℝ) / 4) *
          (dysonUnitaryVol DysonIndex.orthogonal (2 * (a - c) + 1) /
            dysonUnitaryVol DysonIndex.orthogonal (2 * (a - c) + d + 1)) := by
      rw [← prod_Icc_Gamma_symplectic (a - c) d]
      refine Finset.prod_congr rfl fun n _ ↦ ?_; congr 1
      have hk := gamma1_mul_superbosonizationKappa DysonIndex.symplectic a c d
      simp only [DysonIndex.gamma1_symplectic, DysonIndex.symplectic_val, Nat.cast_one,
        Nat.cast_ofNat] at hk
      rw [hk, Nat.cast_sub hca]; ring
    rw [hG, dysonUnitaryVol_orthogonal_two_mul_add_one a,
      dysonUnitaryVol_orthogonal_two_mul_add_one (a - c)]
    have hv1 : dysonUnitaryVol DysonIndex.symplectic (a - c) ≠ 0 := dysonUnitaryVol_ne_zero _ _
    simp only [mul_one]
    rw [show (2 * Real.pi) ^ (-((a * d : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-((a * d : ℕ) : ℝ)) * Real.pi ^ (-((a * d : ℕ) : ℝ)) by
        rw [← Real.rpow_intCast, Real.mul_rpow (by positivity) Real.pi_pos.le]; simp,
      show 2 * Real.pi / 2 = Real.pi by ring, ← Real.rpow_natCast Real.pi (c * d),
      ← Real.rpow_intCast (2 : ℝ) (-(c : ℤ)), ← Real.rpow_natCast (2 : ℝ) d,
      show (2 * Real.pi) ^ d = (2 : ℝ) ^ (d : ℝ) * Real.pi ^ (d : ℝ) by
        rw [mul_pow, Real.rpow_natCast, Real.rpow_natCast],
      ← Real.rpow_natCast (2 : ℝ) ((a - c) * d), ← Real.rpow_natCast (2 : ℝ) c,
      ← Real.rpow_intCast (2 : ℝ) (-(((2 * a + 1 - c) * c : ℕ) : ℤ)),
      ← Real.rpow_natCast (2 : ℝ) (1 + a * (a + 1)),
      ← Real.rpow_natCast (2 : ℝ) (1 + (a - c) * (a - c + 1))]
    have hpi_exp : Real.pi ^ (-((a * d : ℕ) : ℝ)) * Real.pi ^ ((c * d : ℕ) : ℝ) *
        Real.pi ^ ((d : ℝ) * ((a - c : ℕ) : ℝ) + ((d * (d + 3) : ℕ) : ℝ) / 4) /
        Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / 4) = Real.pi ^ (d : ℝ) := by
      rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
      congr 1
      have hdd1 : ((d * (d + 3) : ℕ) : ℝ) = 4 * (d : ℝ) + ((d * (d - 1) : ℕ) : ℝ) := by
        cases d with | zero => simp | succ _ => simp; ring
      rw [hdd1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hca]; ring
    have h2_exp : (2 : ℝ) ^ (-((a * d : ℕ) : ℝ)) * (2 : ℝ) ^ ((-(c : ℤ) : ℤ) : ℝ) *
        (2 : ℝ) ^ ((4 : ℝ) * (a : ℝ) * (c : ℝ) / 2) * (2 : ℝ) ^ (d : ℝ) *
        (2 : ℝ) ^ ((1 + (a - c) * (a - c + 1) : ℕ) : ℝ) =
        (2 : ℝ) ^ (d : ℝ) *
          (2 : ℝ) ^ ((4 : ℝ) * (a : ℝ) * (c : ℝ) / 2 - (c : ℝ) * (d : ℝ)) /
          ((2 : ℝ) ^ (((a - c) * d : ℕ) : ℝ) * (2 : ℝ) ^ (c : ℝ)) *
          ((2 : ℝ) ^ ((-(((2 * a + 1 - c) * c : ℕ) : ℤ) : ℤ) : ℝ) *
            (2 : ℝ) ^ ((1 + a * (a + 1) : ℕ) : ℝ)) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_sub two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1
      have hca2 : c ≤ 2 * a + 1 := by omega
      simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
        Nat.cast_sub hca, Nat.cast_sub hca2]
      push_cast; ring
    calc
      (2 : ℝ) ^ (-((a * d : ℕ) : ℝ)) * Real.pi ^ (-((a * d : ℕ) : ℝ)) *
          Real.pi ^ ((c * d : ℕ) : ℝ) *
          (2 : ℝ) ^ ((-(c : ℤ) : ℤ) : ℝ) *
          (2 : ℝ) ^ ((4 : ℝ) * (a : ℝ) * (c : ℝ) / 2) *
          (dysonUnitaryVol DysonIndex.symplectic a /
            dysonUnitaryVol DysonIndex.symplectic (a - c)) *
          ((2 : ℝ) ^ (d : ℝ) *
            Real.pi ^ ((d : ℝ) * ((a - c : ℕ) : ℝ) + ((d * (d + 3) : ℕ) : ℝ) / 4) *
            ((2 : ℝ) ^ ((1 + (a - c) * (a - c + 1) : ℕ) : ℝ) *
              dysonUnitaryVol DysonIndex.symplectic (a - c) /
              dysonUnitaryVol DysonIndex.orthogonal (2 * (a - c) + d + 1))) /
          Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / 4)
          = ((2 : ℝ) ^ (-((a * d : ℕ) : ℝ)) * (2 : ℝ) ^ ((-(c : ℤ) : ℤ) : ℝ) *
              (2 : ℝ) ^ ((4 : ℝ) * (a : ℝ) * (c : ℝ) / 2) * (2 : ℝ) ^ (d : ℝ) *
              (2 : ℝ) ^ ((1 + (a - c) * (a - c + 1) : ℕ) : ℝ)) *
            (Real.pi ^ (-((a * d : ℕ) : ℝ)) * Real.pi ^ ((c * d : ℕ) : ℝ) *
              Real.pi ^ ((d : ℝ) * ((a - c : ℕ) : ℝ) + ((d * (d + 3) : ℕ) : ℝ) / 4) /
              Real.pi ^ (((d * (d - 1) : ℕ) : ℝ) / 4)) *
            (dysonUnitaryVol DysonIndex.symplectic a /
                dysonUnitaryVol DysonIndex.symplectic (a - c) *
              (dysonUnitaryVol DysonIndex.symplectic (a - c) /
                dysonUnitaryVol DysonIndex.orthogonal (2 * (a - c) + d + 1))) := by ring
      _ = ((2 : ℝ) ^ (d : ℝ) * Real.pi ^ (d : ℝ) *
            (2 : ℝ) ^ ((4 : ℝ) * (a : ℝ) * (c : ℝ) / 2 - (c : ℝ) * (d : ℝ)) /
            ((2 : ℝ) ^ (((a - c) * d : ℕ) : ℝ) * (2 : ℝ) ^ (c : ℝ))) *
            ((2 : ℝ) ^ ((-(((2 * a + 1 - c) * c : ℕ) : ℤ) : ℤ) : ℝ) *
              ((2 : ℝ) ^ ((1 + a * (a + 1) : ℕ) : ℝ) *
                dysonUnitaryVol DysonIndex.symplectic a) /
              dysonUnitaryVol DysonIndex.orthogonal (2 * (a - c) + d + 1)) := by
          rw [h2_exp, hpi_exp, div_mul_div_cancel₀ hv1]; ring

/-- Exact Gamma-product ratio identity relating `hubbardStratonovichConst` and
`superbosonizationConst` for $c \le a$. -/
theorem hubbardStratonovichConst_eq_mul_superbosonizationConst
    (β : DysonIndex) (a c d : ℕ) (hca : c ≤ a) :
    (hubbardStratonovichConst β a c d : ℂ) =
      (-1 : ℂ) ^ (d * (a - c)) *
        (∏ n ∈ Finset.Icc 1 d,
          Complex.I ^ (4 * (n - 1) / (β : ℕ)) *
            (Real.Gamma (1 + 2 * (n : ℝ) / (β : ℝ)) : ℂ) /
            ((Real.Gamma (2 / (β : ℝ) + 1) : ℂ) *
              (Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d -
                2 * ((n : ℝ) - 1) / (β : ℝ)) : ℂ))) *
        superbosonizationConst β a c d := by
  rw [hubbardStratonovichConst_def, superbosonizationConst_def]
  have hβpos : (0 : ℝ) < (β : ℕ) := Nat.cast_pos.mpr β.pos
  have hβne : (β : ℝ) ≠ 0 := hβpos.ne'
  have hcpow1 : ((-2 * Real.pi * (β.gamma1 : ℝ) : ℝ) : ℂ) ^ (-((a * d : ℕ) : ℤ)) =
      (-1 : ℂ) ^ (a * d) *
        (((2 * Real.pi * (β.gamma1 : ℝ)) ^ (-((a * d : ℕ) : ℤ)) : ℝ) : ℂ) := by
    rw [show -2 * Real.pi * (β.gamma1 : ℝ) = -(2 * Real.pi * (β.gamma1 : ℝ)) by ring]
    exact cpow_ofReal_neg_zpow (2 * Real.pi * (β.gamma1 : ℝ))
      (by have := β.gamma1_pos; positivity) (a * d)
  have hcpow2 : ((-2 * Real.pi / (β.gamma2 : ℝ) : ℝ) : ℂ) ^ (c * d) =
      (-1 : ℂ) ^ (c * d) * (((2 * Real.pi / (β.gamma2 : ℝ)) ^ (c * d) : ℝ) : ℂ) := by
    rw [show (-2 * Real.pi / (β.gamma2 : ℝ)) = -(2 * Real.pi / (β.gamma2 : ℝ)) by ring]
    exact cpow_ofReal_neg_pow _ _
  have hsigns : (-1 : ℂ) ^ (d * (a - c)) * (-1 : ℂ) ^ (a * d) * (-1 : ℂ) ^ (c * d) = 1 := by
    rw [← pow_add, ← pow_add,
      show d * (a - c) + a * d + c * d = 2 * (a * d) by zify [hca]; ring, pow_mul]; norm_num
  have hGamma_refl :
      (∏ n ∈ Finset.Icc 1 d,
        (Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d +
          2 * ((n : ℝ) - (d : ℝ)) / (β : ℝ)) : ℂ)) =
      ∏ n ∈ Finset.Icc 1 d,
        (Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d -
          2 * ((n : ℝ) - 1) / (β : ℝ)) : ℂ) := by
    refine Finset.prod_bij (fun n _ ↦ d + 1 - n)
      (fun n hn ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).2; omega,
        by have := (Finset.mem_Icc.mp hn).1; omega⟩)
      (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        have := (Finset.mem_Icc.mp hn₁).2; have := (Finset.mem_Icc.mp hn₂).2; omega)
      (fun m hm ↦ ⟨d + 1 - m, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).2; omega,
        by have := (Finset.mem_Icc.mp hm).1; omega⟩,
        by have := (Finset.mem_Icc.mp hm).2; omega⟩)
      (fun n hn ↦ by
        congr 2
        rw [Nat.cast_sub (by have := (Finset.mem_Icc.mp hn).2; omega)]
        push_cast; ring)
  have hGamma_ne :
      (∏ n ∈ Finset.Icc 1 d,
        (Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d -
          2 * ((n : ℝ) - 1) / (β : ℝ)) : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro n hn; rw [Complex.ofReal_ne_zero]
    refine (Real.Gamma_pos_of_pos ?_).ne'
    rw [gamma1_mul_superbosonizationKappa]
    have hac : (0 : ℝ) ≤ (a : ℝ) - (c : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hca)
    have hdn : (0 : ℝ) ≤ (d : ℝ) - (n : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2)
    have hident : ((a : ℝ) - (c : ℝ) + 1) + 2 * ((d : ℝ) - 1) / (β : ℝ) -
        2 * ((n : ℝ) - 1) / (β : ℝ) =
        ((a : ℝ) - (c : ℝ)) + 1 + 2 * ((d : ℝ) - (n : ℝ)) / (β : ℝ) := by ring
    rw [hident]; positivity
  have hI_ne :
      (∏ n ∈ Finset.Icc 1 d, Complex.I ^ (4 * (n - 1) / (β : ℕ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ Complex.I_ne_zero
  have hfact : (d.factorial : ℝ) = ∏ n ∈ Finset.Icc 1 d, (n : ℝ) := by
    have hIcc : Finset.Icc 1 d = Finset.Ico 1 (d + 1) := by ext x; simp
    rw [hIcc, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
  have hflag_eq :
      ((dysonFlagUnitRatio β.dual d : ℝ) : ℂ)⁻¹ =
        ∏ n ∈ Finset.Icc 1 d,
          (Real.Gamma (1 + 2 * (n : ℝ) / (β : ℝ)) : ℂ) /
            ((Real.Gamma (2 / (β : ℝ) + 1) : ℂ) *
              ((Real.pi ^ (2 * ((n : ℝ) - 1) / (β : ℝ)) : ℝ) : ℂ)) := by
    have hreal : (dysonFlagUnitRatio β.dual d)⁻¹ =
        ∏ n ∈ Finset.Icc 1 d,
          Real.Gamma (1 + 2 * (n : ℝ) / (β : ℝ)) /
            (Real.Gamma (2 / (β : ℝ) + 1) * Real.pi ^ (2 * ((n : ℝ) - 1) / (β : ℝ))) := by
      rw [dysonFlagUnitRatio_def, one_div_mul_eq_div, inv_div, hfact, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun n hn ↦ ?_
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) :=
        Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      have hdual_val : ((β.dual : ℕ) : ℝ) = 4 / (β : ℝ) := by
        rcases β.eq_cases with rfl | rfl | rfl <;>
          norm_num [DysonIndex.dual_orthogonal, DysonIndex.dual_unitary,
            DysonIndex.dual_symplectic]
      have hG_num : Real.Gamma (1 + 2 * (n : ℝ) / (β : ℝ)) =
          (2 * (n : ℝ) / (β : ℝ)) * Real.Gamma (2 * (n : ℝ) / (β : ℝ)) := by
        rw [add_comm, Real.Gamma_add_one (by positivity : (0 : ℝ) < _).ne']
      have hG_den : Real.Gamma (2 / (β : ℝ) + 1) =
          (2 / (β : ℝ)) * Real.Gamma (2 / (β : ℝ)) :=
        Real.Gamma_add_one (by positivity : (0 : ℝ) < _).ne'
      rw [hdual_val, hG_num, hG_den]
      have he1 : 4 / (β : ℝ) * ((n : ℝ) - 1) / 2 = 2 * ((n : ℝ) - 1) / (β : ℝ) := by ring
      have he2 : 4 / (β : ℝ) / 2 = 2 / (β : ℝ) := by ring
      have he3 : 4 / (β : ℝ) * (n : ℝ) / 2 = 2 * (n : ℝ) / (β : ℝ) := by ring
      rw [he1, he2, he3]
      have hG1 : Real.Gamma (2 / (β : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hGn : Real.Gamma (2 * (n : ℝ) / (β : ℝ)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hpi : Real.pi ^ (2 * ((n : ℝ) - 1) / (β : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      field_simp [hβne, hn0, hG1, hGn, hpi]
    exact_mod_cast hreal
  have hprod_comb :
      (∏ n ∈ Finset.Icc 1 d,
        Complex.I ^ (4 * (n - 1) / (β : ℕ)) *
          (Real.Gamma (1 + 2 * (n : ℝ) / (β : ℝ)) : ℂ) /
          ((Real.Gamma (2 / (β : ℝ) + 1) : ℂ) *
            (Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d -
              2 * ((n : ℝ) - 1) / (β : ℝ)) : ℂ))) *
      (∏ n ∈ Finset.Icc 1 d,
        ((Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d +
          2 * ((n : ℝ) - (d : ℝ)) / (β : ℝ)) : ℝ) : ℂ) /
        (Complex.I ^ (4 * (n - 1) / (β : ℕ)) *
          ((Real.pi ^ (2 * ((n : ℝ) - 1) / (β : ℝ)) : ℝ) : ℂ))) =
      ((dysonFlagUnitRatio β.dual d : ℝ) : ℂ)⁻¹ := by
    simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [hGamma_refl, hflag_eq, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    set P1 := ∏ n ∈ Finset.Icc 1 d, Complex.I ^ (4 * (n - 1) / (β : ℕ))
    set P2 := ∏ n ∈ Finset.Icc 1 d, (Real.Gamma (1 + 2 * (n : ℝ) / (β : ℝ)) : ℂ)
    set P3 := ∏ n ∈ Finset.Icc 1 d, (Real.Gamma (2 / (β : ℝ) + 1) : ℂ)
    set P4 := ∏ n ∈ Finset.Icc 1 d,
      (Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d -
        2 * ((n : ℝ) - 1) / (β : ℝ)) : ℂ)
    set P5 := ∏ n ∈ Finset.Icc 1 d, ((Real.pi ^ (2 * ((n : ℝ) - 1) / (β : ℝ)) : ℝ) : ℂ)
    change (P1 * P2 / (P3 * P4)) * (P4 / (P1 * P5)) = P2 / (P3 * P5)
    have hP1 : P1 ≠ 0 := hI_ne
    have hP4 : P4 ≠ 0 := hGamma_ne
    field_simp [hP1, hP4]
  rw [hcpow1, hcpow2]
  calc
    (((2 : ℝ) ^ (-(c : ℤ)) *
        (2 * Real.pi * (β.gamma1 : ℝ)) ^ (-((a * d : ℕ) : ℤ)) *
        (2 * Real.pi / (β.gamma2 : ℝ)) ^ (c * d) *
        (β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2) *
        (dysonUnitaryVol β a /
          (dysonUnitaryVol β (a - c) * dysonFlagUnitRatio β.dual d)) : ℝ) : ℂ)
        = ((-1 : ℂ) ^ (d * (a - c)) * (-1 : ℂ) ^ (a * d) * (-1 : ℂ) ^ (c * d)) *
          ((2 : ℝ) ^ (-(c : ℤ)) : ℂ) *
          (((2 * Real.pi * (β.gamma1 : ℝ)) ^ (-((a * d : ℕ) : ℤ)) : ℝ) : ℂ) *
          (((2 * Real.pi / (β.gamma2 : ℝ)) ^ (c * d) : ℝ) : ℂ) *
          (((β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2) : ℝ) : ℂ) *
          ((dysonUnitaryVol β a / dysonUnitaryVol β (a - c) : ℝ) : ℂ) *
          ((dysonFlagUnitRatio β.dual d : ℝ) : ℂ)⁻¹ := by rw [hsigns, one_mul]; push_cast; ring
    _ = (-1 : ℂ) ^ (d * (a - c)) *
          (∏ n ∈ Finset.Icc 1 d,
            Complex.I ^ (4 * (n - 1) / (β : ℕ)) *
              (Real.Gamma (1 + 2 * (n : ℝ) / (β : ℝ)) : ℂ) /
              ((Real.Gamma (2 / (β : ℝ) + 1) : ℂ) *
                (Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d -
                  2 * ((n : ℝ) - 1) / (β : ℝ)) : ℂ))) *
          ((-1 : ℂ) ^ (a * d) *
              (((2 * Real.pi * (β.gamma1 : ℝ)) ^ (-((a * d : ℕ) : ℤ)) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ (c * d) * (((2 * Real.pi / (β.gamma2 : ℝ)) ^ (c * d) : ℝ) : ℂ)) *
            ((2 : ℝ) ^ (-(c : ℤ)) : ℂ) *
            (((β.gammaTilde : ℝ) ^ (((β : ℕ) : ℝ) * (a : ℝ) * (c : ℝ) / 2) : ℝ) : ℂ) *
            ((dysonUnitaryVol β a / dysonUnitaryVol β (a - c) : ℝ) : ℂ) *
            ∏ n ∈ Finset.Icc 1 d,
              ((Real.Gamma ((β.gamma1 : ℝ) * superbosonizationKappa β a c d +
                2 * ((n : ℝ) - (d : ℝ)) / (β : ℝ)) : ℝ) : ℂ) /
              (Complex.I ^ (4 * (n - 1) / (β : ℕ)) *
                ((Real.pi ^ (2 * ((n : ℝ) - 1) / (β : ℝ)) : ℝ) : ℂ))) := by
          rw [← hprod_comb]; ring

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete dimension-one evaluation of `dysonUnitaryVol` across all three Dyson classes. -/
theorem dysonUnitaryVol_one_witness :
    dysonUnitaryVol DysonIndex.orthogonal 1 = 2 ∧
      dysonUnitaryVol DysonIndex.unitary 1 = 2 * Real.pi ∧
      dysonUnitaryVol DysonIndex.symplectic 1 = 2 * Real.pi ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [dysonUnitaryVol_def, Finset.Icc_self, Finset.prod_singleton,
      DysonIndex.orthogonal_val, Nat.cast_one, one_mul]
    rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
    have hpi : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    field_simp [hpi]
  · simp [dysonUnitaryVol_def]
  · simp only [dysonUnitaryVol_def, Finset.Icc_self, Finset.prod_singleton,
      DysonIndex.symplectic_val, Nat.cast_ofNat, Nat.cast_one, mul_one]
    norm_num [Real.rpow_ofNat]

/-- Concrete $d = 2$ check of `superbosonizationConst_eq_groupVol` at $(a, c, d) = (2, 1, 2)$ for
$\beta = 2$. -/
theorem superbosonizationConst_unitary_witness :
    superbosonizationConst DysonIndex.unitary 2 1 2 = -(1 / (2 * (Real.pi : ℂ))) := by
  rw [superbosonizationConst_eq_groupVol DysonIndex.unitary 2 1 2 (by norm_num)]
  simp only [DysonIndex.unitary_val, DysonIndex.gammaTilde_unitary]
  have hvol2 : dysonUnitaryVol DysonIndex.unitary 2 = 4 * Real.pi ^ 3 := by
    rw [dysonUnitaryVol_succ, dysonUnitaryVol_succ, dysonUnitaryVol_zero]
    simp only [DysonIndex.unitary_val, Nat.cast_ofNat]
    norm_num [Real.rpow_one, Real.rpow_ofNat]; ring
  have hvol3 : dysonUnitaryVol DysonIndex.unitary 3 = 4 * Real.pi ^ 6 := by
    rw [dysonUnitaryVol_succ, hvol2]
    simp only [DysonIndex.unitary_val, Nat.cast_ofNat]
    have h1 : (2 : ℝ) * ((2 + 1 : ℕ) : ℝ) / 2 = 3 := by norm_num
    have hG3 : Real.Gamma (3 : ℝ) = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [h1, hG3, ← Real.rpow_natCast Real.pi 3]; norm_num; ring
  rw [hvol2, hvol3]
  have hI : Complex.I ^ (-(2 * ((2 : ℕ) : ℤ) * (((2 : ℕ) : ℤ) - 1) / ((2 : ℕ) : ℤ))) = -1 := by
    norm_num [zpow_neg]
  rw [hI]; push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]; norm_num

end ProbabilityTheory

end
