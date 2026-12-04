module

public import Mathlib.Data.Matrix.Basic

import PaperLib.NumberTheory.BinaryForm.DyadicMahlerSeries
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.PowerSeries.GaussNorm
import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann

/-!
# Dyadic Skolem--Delone--Nagell Zero Bound for Companion Cubic Recurrences

This module proves under standard Lean axioms the uniform upper bound $\le 5$ on the number of
zeros of any non-degenerate integer linear combination
$$s_n = A_1 (C_{P, Q}^n)_{1, 0} + A_2 (C_{P, Q}^n)_{2, 0} \qquad (n \in \mathbb{N})$$
of the off-constant entries in the first column of powers of the unimodular cubic companion matrix
$$C_{P, Q} = \begin{pmatrix} 0 & 0 & 1 \\ 1 & 0 & -Q \\ 0 & 1 & P \end{pmatrix}
  \in M_3(\mathbb{Z})$$
associated to the monic norm-one cubic polynomial $X^3 - P X^2 + Q X - 1$ ($P, Q \in \mathbb{Z}$),
assuming that $A_1, A_2$ are not both even and that $s_{r + M q}$ does not vanish identically on
$q \in \{0, 1, 2\}$ along any arithmetic progression $r + M \mathbb{N}$ ($M \ge 1$, $0 \le r < M$).

Combining the $2$-adic Mahler falling-factorial series from
`PaperLib.NumberTheory.BinaryForm.DyadicMahlerSeries` with $3 \times 3$ Cayley--Hamilton
recurrence bounds and Strassmann's theorem bounds the Weierstrass distinguished degree on every
$2$-adic residue progression modulo $M \in \{3, 6, 7, 14\}$ when $P, Q$ are not both odd and
modulo $M = 4$ when $P, Q$ are both odd, summing across all progressions to at most $5$ zeros.

## Main declarations

- `Matrix.cubicCompanion`: the $3 \times 3$ unimodular companion matrix $C_{P, Q}$ over $\mathbb{Z}$
  for $X^3 - P X^2 + Q X - 1$.
- `Matrix.cubicCompanion_def`: entrywise formula for `Matrix.cubicCompanion`.
- `Matrix.pow_eq_cubicCompanion_col0_comb`: expansion of $x^n$ in the basis $\{1, x, x^2\}$ via the
  first column of `Matrix.cubicCompanion P Q ^ n` whenever $x^3 - P x^2 + Q x - 1 = 0$.
- `Matrix.card_cubicCompanion_zeros_le_five`: any finite set $T \subseteq \mathbb{N}$ of zeros of a
  primitive mod-$2$, progression-nondegenerate linear form
  $n \mapsto A_1 (C_{P, Q}^n)_{1, 0} + A_2 (C_{P, Q}^n)_{2, 0}$ satisfies $|T| \le 5$.
-/

@[expose] public section

namespace Matrix

section CubicMatrix3

private instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The $3 \times 3$ integer companion matrix
$$C_{P, Q} = \begin{pmatrix} 0 & 0 & 1 \\ 1 & 0 & -Q \\ 0 & 1 & P \end{pmatrix}$$
associated with the monic norm-one cubic polynomial $X^3 - P X^2 + Q X - 1$. -/
def cubicCompanion (P Q : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 2 => -Q
    | 2, 1 => 1
    | 2, 2 => P
    | _, _ => 0

/-- Entrywise formula for `Matrix.cubicCompanion`. -/
theorem cubicCompanion_def (P Q : ℤ) (i j : Fin 3) :
    cubicCompanion P Q i j =
      match i.1, j.1 with
      | 0, 2 => 1
      | 1, 0 => 1
      | 1, 2 => -Q
      | 2, 1 => 1
      | 2, 2 => P
      | _, _ => 0 :=
  rfl

private def recVec (P Q : ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | n + 1 =>
    let v := recVec P Q n
    (v.2.2, v.1 - Q * v.2.2, v.2.1 + P * v.2.2)

private lemma cubicCompanion_mul_col (P Q : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) (j : Fin 3) :
    (cubicCompanion P Q * M) 0 j = M 2 j ∧
      (cubicCompanion P Q * M) 1 j = M 0 j - Q * M 2 j ∧
      (cubicCompanion P Q * M) 2 j = M 1 j + P * M 2 j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three, cubicCompanion, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  refine ⟨by ring, by ring, by ring⟩

private lemma cubicCompanion_pow_col0 (P Q : ℤ) (n : ℕ) :
    (cubicCompanion P Q ^ n) 0 0 = (recVec P Q n).1 ∧
      (cubicCompanion P Q ^ n) 1 0 = (recVec P Q n).2.1 ∧
      (cubicCompanion P Q ^ n) 2 0 = (recVec P Q n).2.2 := by
  induction n with
  | zero => simp [recVec]
  | succ n ih =>
    rw [pow_succ']
    obtain ⟨h0, h1, h2⟩ := cubicCompanion_mul_col P Q (cubicCompanion P Q ^ n) 0
    simp only [recVec, h0, h1, h2, ih.1, ih.2.1, ih.2.2, and_self]

private lemma cubicCompanion_pow_col1 (P Q : ℤ) (n : ℕ) :
    (cubicCompanion P Q ^ n) 0 1 = (recVec P Q (n + 1)).1 ∧
      (cubicCompanion P Q ^ n) 1 1 = (recVec P Q (n + 1)).2.1 ∧
      (cubicCompanion P Q ^ n) 2 1 = (recVec P Q (n + 1)).2.2 := by
  have hcol1 : ∀ i : Fin 3,
      (cubicCompanion P Q ^ n) i 1 = (cubicCompanion P Q ^ (n + 1)) i 0 := fun i ↦ by
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    simp [cubicCompanion]
  rw [hcol1 0, hcol1 1, hcol1 2]
  exact cubicCompanion_pow_col0 P Q (n + 1)

private lemma cubicCompanion_pow_col2 (P Q : ℤ) (n : ℕ) :
    (cubicCompanion P Q ^ n) 0 2 = (recVec P Q (n + 2)).1 ∧
      (cubicCompanion P Q ^ n) 1 2 = (recVec P Q (n + 2)).2.1 ∧
      (cubicCompanion P Q ^ n) 2 2 = (recVec P Q (n + 2)).2.2 := by
  have hcol2 : ∀ i : Fin 3,
      (cubicCompanion P Q ^ n) i 2 = (cubicCompanion P Q ^ (n + 1)) i 1 := fun i ↦ by
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    simp [cubicCompanion]
  rw [hcol2 0, hcol2 1, hcol2 2]
  exact cubicCompanion_pow_col1 P Q (n + 1)

private lemma pow_eq_recVec_comb {R : Type*} [CommRing R] {x : R} {P Q : ℤ}
    (hx : x ^ 3 - (P : R) * x ^ 2 + (Q : R) * x - 1 = 0) (n : ℕ) :
    x ^ n = ((recVec P Q n).1 : R) + ((recVec P Q n).2.1 : R) * x +
      ((recVec P Q n).2.2 : R) * x ^ 2 := by
  have hx3 : x ^ 3 = 1 - (Q : R) * x + (P : R) * x ^ 2 := by linear_combination hx
  induction n with
  | zero => simp [recVec]
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [recVec, Int.cast_add, Int.cast_sub, Int.cast_mul]
    calc (((recVec P Q n).1 : R) + ((recVec P Q n).2.1 : R) * x +
            ((recVec P Q n).2.2 : R) * x ^ 2) * x
        = ((recVec P Q n).1 : R) * x + ((recVec P Q n).2.1 : R) * x ^ 2 +
            ((recVec P Q n).2.2 : R) * x ^ 3 := by ring
      _ = (((recVec P Q n).2.2 : R)) +
            (((recVec P Q n).1 : R) - (Q : R) * ((recVec P Q n).2.2 : R)) * x +
            (((recVec P Q n).2.1 : R) + (P : R) * ((recVec P Q n).2.2 : R)) * x ^ 2 := by
          rw [hx3]; ring

/-- In any commutative ring `R`, if `x` satisfies `x ^ 3 - P * x ^ 2 + Q * x - 1 = 0`, then every
natural power `x ^ n` expands in `{1, x, x ^ 2}` with integer coefficients given by column `0` of
`Matrix.cubicCompanion P Q ^ n`. -/
theorem pow_eq_cubicCompanion_col0_comb {R : Type*} [CommRing R] {x : R} {P Q : ℤ}
    (hx : x ^ 3 - (P : R) * x ^ 2 + (Q : R) * x - 1 = 0) (n : ℕ) :
    x ^ n = ((cubicCompanion P Q ^ n) 0 0 : R) + ((cubicCompanion P Q ^ n) 1 0 : R) * x +
      ((cubicCompanion P Q ^ n) 2 0 : R) * x ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := cubicCompanion_pow_col0 P Q n
  rw [h0, h1, h2]
  exact pow_eq_recVec_comb hx n

private def c1Mat {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0 + M 1 1 + M 2 2

private def c2Mat {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : R :=
  (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
    (M 1 1 * M 2 2 - M 1 2 * M 2 1)

private def c3Mat {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
    M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
    M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

private lemma pow_three_eq_charpoly {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M ^ 3 = c1Mat M • M ^ 2 - c2Mat M • M + c3Mat M • (1 : Matrix (Fin 3) (Fin 3) R) := by
  have hfin2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hfin2, pow_succ, pow_zero, one_mul, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      c1Mat, c2Mat, c3Mat, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq] <;>
    ring

private def weightVec (A₁ A₂ : ℤ) : Fin 3 → ℤ :=
  fun i ↦ match i.1 with | 1 => A₁ | 2 => A₂ | _ => 0

private def linFormZ (A₁ A₂ : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  A₁ * M 1 0 + A₂ * M 2 0

private lemma sum_weightVec_eq_linFormZ (A₁ A₂ : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (∑ i : Fin 3, weightVec A₁ A₂ i * M i 0) = linFormZ A₁ A₂ M := by
  rw [Fin.sum_univ_three]
  simp only [weightVec, linFormZ, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, zero_add]

private noncomputable def linForm2 (A₁ A₂ : ℤ) (M : Matrix (Fin 3) (Fin 3) ℚ_[2]) : ℚ_[2] :=
  (A₁ : ℚ_[2]) * M 1 0 + (A₂ : ℚ_[2]) * M 2 0

private lemma sum_weightVec_eq_linForm2 (A₁ A₂ : ℤ) (M : Matrix (Fin 3) (Fin 3) ℚ_[2]) :
    (∑ i : Fin 3, (weightVec A₁ A₂ i : ℚ_[2]) * M i 0) = linForm2 A₁ A₂ M := by
  rw [Fin.sum_univ_three]
  simp only [weightVec, linForm2, Fin.val_zero, Fin.val_one, Fin.val_two, Int.cast_zero,
    zero_mul, zero_add]

private lemma linForm2_cast (A₁ A₂ : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    linForm2 A₁ A₂ (M.map (Int.cast : ℤ → ℚ_[2])) = (linFormZ A₁ A₂ M : ℚ_[2]) := by
  simp [linForm2, linFormZ]

private lemma linForm2_add (A₁ A₂ : ℤ) (M N : Matrix (Fin 3) (Fin 3) ℚ_[2]) :
    linForm2 A₁ A₂ (M + N) = linForm2 A₁ A₂ M + linForm2 A₁ A₂ N := by
  simp only [linForm2, Matrix.add_apply]; ring

private lemma linForm2_sub (A₁ A₂ : ℤ) (M N : Matrix (Fin 3) (Fin 3) ℚ_[2]) :
    linForm2 A₁ A₂ (M - N) = linForm2 A₁ A₂ M - linForm2 A₁ A₂ N := by
  simp only [linForm2, Matrix.sub_apply]; ring

private lemma linForm2_smul (A₁ A₂ : ℤ) (c : ℚ_[2]) (M : Matrix (Fin 3) (Fin 3) ℚ_[2]) :
    linForm2 A₁ A₂ (c • M) = c * linForm2 A₁ A₂ M := by
  simp only [linForm2, Matrix.smul_apply, smul_eq_mul]; ring

private lemma linForm2_mul_pow_add_three (A₁ A₂ : ℤ)
    (Cr ν : Matrix (Fin 3) (Fin 3) ℚ_[2]) (n : ℕ) :
    linForm2 A₁ A₂ (Cr * ν ^ (n + 3)) =
      c1Mat ν * linForm2 A₁ A₂ (Cr * ν ^ (n + 2)) -
        c2Mat ν * linForm2 A₁ A₂ (Cr * ν ^ (n + 1)) +
        c3Mat ν * linForm2 A₁ A₂ (Cr * ν ^ n) := by
  have hpow : ν ^ (n + 3) =
      c1Mat ν • ν ^ (n + 2) - c2Mat ν • ν ^ (n + 1) + c3Mat ν • ν ^ n := by
    rw [pow_add ν n 3, pow_three_eq_charpoly, mul_add, mul_sub,
      Algebra.mul_smul_comm, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      ← pow_add, ← pow_succ, mul_one]
  have hmul : Cr * ν ^ (n + 3) =
      c1Mat ν • (Cr * ν ^ (n + 2)) - c2Mat ν • (Cr * ν ^ (n + 1)) +
        c3Mat ν • (Cr * ν ^ n) := by
    rw [hpow, mul_add, mul_sub,
      Algebra.mul_smul_comm, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
  rw [hmul, linForm2_add, linForm2_sub, linForm2_smul, linForm2_smul, linForm2_smul]

private lemma norm_linForm2_le (A₁ A₂ : ℤ) (M : Matrix (Fin 3) (Fin 3) ℚ_[2]) {B : ℝ}
    (hM : ∀ i j, ‖M i j‖ ≤ B) :
    ‖linForm2 A₁ A₂ M‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hM 0 0)
  rw [linForm2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_mul (Padic.norm_int_le_one A₁) (hM 1 0) (norm_nonneg _) zero_le_one).trans
      (by linarith)
  · rw [norm_mul]
    exact (mul_le_mul (Padic.norm_int_le_one A₂) (hM 2 0) (norm_nonneg _) zero_le_one).trans
      (by linarith)

private lemma norm_mul_one_mat_le {X Y : Matrix (Fin 3) (Fin 3) ℚ_[2]} {B : ℝ}
    (hX : ∀ i j, ‖X i j‖ ≤ 1) (hY : ∀ i j, ‖Y i j‖ ≤ B) (i j : Fin 3) :
    ‖(X * Y) i j‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hY 0 0)
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_) <;>
    (rw [norm_mul]; exact (mul_le_mul (hX _ _) (hY _ _) (norm_nonneg _) zero_le_one).trans
      (by linarith))

private lemma norm_pow_le_one_of_le_one {ν : Matrix (Fin 3) (Fin 3) ℚ_[2]}
    (hν : ∀ i j, ‖ν i j‖ ≤ 1) (n : ℕ) (i j : Fin 3) :
    ‖(ν ^ n) i j‖ ≤ 1 := by
  induction n generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ']
    exact norm_mul_one_mat_le hν (ih · ·) i j

private lemma norm_det2_le_one {X : Matrix (Fin 3) (Fin 3) ℚ_[2]}
    (hX : ∀ i j, ‖X i j‖ ≤ 1) (i₁ j₁ i₂ j₂ : Fin 3) :
    ‖X i₁ j₁ * X i₂ j₂ - X i₁ j₂ * X i₂ j₁‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_mul (hX _ _) (hX _ _) (norm_nonneg _) zero_le_one).trans (by norm_num)
  · rw [norm_neg, norm_mul]
    exact (mul_le_mul (hX _ _) (hX _ _) (norm_nonneg _) zero_le_one).trans (by norm_num)

private lemma norm_cMat_le_one {ν : Matrix (Fin 3) (Fin 3) ℚ_[2]}
    (hν : ∀ i j, ‖ν i j‖ ≤ 1) :
    ‖c1Mat ν‖ ≤ 1 ∧ ‖c2Mat ν‖ ≤ 1 ∧ ‖c3Mat ν‖ ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hν 0 0) (hν 1 1))) (hν 2 2))
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (norm_det2_le_one hν 0 0 1 1) (norm_det2_le_one hν 0 0 2 2)))
        (norm_det2_le_one hν 1 1 2 2))
  · dsimp [c3Mat]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
    · rw [norm_mul]
      exact (mul_le_mul (hν 0 0) (norm_det2_le_one hν 1 1 2 2) (norm_nonneg _)
        zero_le_one).trans (by norm_num)
    · rw [norm_neg, norm_mul]
      exact (mul_le_mul (hν 0 1) (norm_det2_le_one hν 1 0 2 2) (norm_nonneg _)
        zero_le_one).trans (by norm_num)
    · rw [norm_mul]
      exact (mul_le_mul (hν 0 2) (norm_det2_le_one hν 1 0 2 1) (norm_nonneg _)
        zero_le_one).trans (by norm_num)

private lemma norm_two_padic : ‖(2 : ℚ_[2])‖ = (1 / 2 : ℝ) := by
  have h : ‖((2 : ℕ) : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p (p := 2)
  simpa [one_div] using h

private lemma norm_four_padic : ‖(4 : ℚ_[2])‖ = (1 / 4 : ℝ) := by
  have h : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 := by norm_num
  rw [h, norm_pow, norm_two_padic]
  norm_num

private lemma padicValNat_two_factorial_lt {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 2 n.factorial + 1 ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 1 with hn1 | hn2
    · have rfl_n : n = 1 := by omega
      subst rfl_n
      rw [Nat.factorial_one]
      have hdvd : 2 ^ padicValNat 2 1 ∣ 1 := by
        rw [Nat.padicValNat_def]
        exact pow_multiplicity_dvd 2 1
      have hle : 2 ^ padicValNat 2 1 ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
      rcases eq_or_ne (padicValNat 2 1) 0 with h0 | hne
      · omega
      · exfalso
        have hp : 2 ^ 1 ≤ 2 ^ padicValNat 2 1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    · have hdiv : 1 ≤ n / 2 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have hrec := TauCeti.padicValNat_factorial_eq_add_sum 2 n 1
      simp only [pow_one, Finset.sum_range_one, zero_add] at hrec
      have hih := ih (n / 2) hlt hdiv
      omega

private lemma norm_two_pow_div_factorial_le_half {n : ℕ} (hn : 1 ≤ n) :
    ‖((2 : ℚ_[2]) ^ n) / (n.factorial : ℚ_[2])‖ ≤ (1 / 2 : ℝ) := by
  have hfnz : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  rw [norm_div, norm_pow, norm_two_padic, Padic.norm_natCast_eq_zpow hfnz, Nat.cast_ofNat]
  have hv := padicValNat_two_factorial_lt hn
  have hexp : (1 / 2 : ℝ) ^ n / (2 : ℝ) ^ (-(padicValNat 2 n.factorial : ℤ)) =
      (2 : ℝ) ^ ((padicValNat 2 n.factorial : ℤ) - (n : ℤ)) := by
    rw [one_div, inv_pow, ← zpow_natCast (2 : ℝ) n, ← zpow_neg, div_eq_mul_inv, ← zpow_neg,
      neg_neg, ← zpow_add₀ (by norm_num), add_comm, sub_eq_add_neg]
  rw [hexp, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private lemma norm_four_pow_div_factorial_le_sixteenth {n : ℕ} (hn : 3 ≤ n) :
    ‖((4 : ℚ_[2]) ^ n) / (n.factorial : ℚ_[2])‖ ≤ (1 / 16 : ℝ) := by
  have h4 : (4 : ℚ_[2]) ^ n = (2 : ℚ_[2]) ^ n * (2 : ℚ_[2]) ^ n := by
    rw [← mul_pow]; norm_num
  rw [h4, mul_div_assoc, norm_mul, norm_pow, norm_two_padic]
  have h2n : (1 / 2 : ℝ) ^ n ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hn
      _ = 1 / 8 := by norm_num
  calc (1 / 2 : ℝ) ^ n * ‖(2 : ℚ_[2]) ^ n / (n.factorial : ℚ_[2])‖
      ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) :=
        mul_le_mul h2n (norm_two_pow_div_factorial_le_half (by omega)) (norm_nonneg _)
          (by positivity)
    _ = 1 / 16 := by norm_num

private lemma norm_int_dvd_pow_two_iff (z : ℤ) (m : ℕ) :
    ‖(z : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ m ↔ ((2 : ℤ) ^ m) ∣ z := by
  have hpow : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [one_div, inv_pow, ← zpow_natCast, zpow_neg]
  rw [hpow]
  simpa using Padic.norm_int_le_pow_iff_dvd (p := 2) z m

private lemma card_progression_zeros_le (A₁ A₂ : ℤ) {C : Matrix (Fin 3) (Fin 3) ℤ}
    {M r ub : ℕ}
    (hZ : ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin 3,
      ‖((((C ^ M - 1) ^ k) i j : ℤ) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ (k + k / 3))
    (hnz : ∃ q < 3, linFormZ A₁ A₂ (C ^ (r + M * q)) ≠ 0)
    (hdist : ∀ (f : PowerSeries ℚ_[2]) (s : ℕ),
      f.IsRestricted 1 →
      (∀ n : ℕ, f.coeff n = (1 / (n.factorial : ℚ_[2])) *
        linForm2 A₁ A₂ ((C ^ r).map (Int.cast : ℤ → ℚ_[2]) * Matrix.dyadicLog (C ^ M - 1) ^ n)) →
      TauCeti.PowerSeries.IsDistinguished 1 s f → s ≤ ub)
    (Qset : Finset ℕ) (hQ : ∀ q ∈ Qset, linFormZ A₁ A₂ (C ^ (r + M * q)) = 0) :
    Qset.card ≤ ub := by
  classical
  obtain ⟨f, hfr, hfeval, hfcoeff⟩ :=
    Matrix.exists_isRestricted_evalAt_nat_and_coeff_dyadicLog (weightVec A₁ A₂) 0 C M r hZ
  have hfeval' : ∀ q : ℕ, f.evalAt (q : ℚ_[2]) = (linFormZ A₁ A₂ (C ^ (r + M * q)) : ℚ_[2]) := by
    intro q
    rw [hfeval q, sum_weightVec_eq_linFormZ]
  have hfcoeff' : ∀ n : ℕ, f.coeff n = (1 / (n.factorial : ℚ_[2])) *
      linForm2 A₁ A₂ ((C ^ r).map (Int.cast : ℤ → ℚ_[2]) * Matrix.dyadicLog (C ^ M - 1) ^ n) := by
    intro n
    rw [hfcoeff n, sum_weightVec_eq_linForm2]
  have hf0 : f ≠ 0 := by
    intro h0
    obtain ⟨q, _, hqnz⟩ := hnz
    have hev := hfeval' q
    rw [h0, PowerSeries.evalAt_zero] at hev
    exact hqnz (Int.cast_injective hev.symm)
  obtain ⟨s, hs⟩ := TauCeti.PowerSeries.exists_isDistinguished zero_lt_one hfr hf0
  have hsub : (Qset.image (Nat.cast : ℕ → ℚ_[2]) : Set ℚ_[2]) ⊆
      {x : ℚ_[2] | ‖x‖ ≤ 1 ∧ f.evalAt x = 0} := by
    intro x hx
    rw [Finset.mem_coe] at hx
    obtain ⟨q, hq_mem, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨by simpa using Padic.norm_int_le_one (q : ℤ),
      by rw [hfeval' q, hQ q hq_mem, Int.cast_zero]⟩
  have henc := (Set.encard_le_encard hsub).trans
    (hs.encard_setOf_evalAt_eq_zero_le (L := ℚ_[2]) hfr)
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ Nat.cast_injective,
    Nat.cast_le] at henc
  exact henc.trans (hdist f s hfr hfcoeff' hs)

end CubicMatrix3

section CaseABound

private def modFin (N : ℕ) [NeZero N] (x : ℤ) : Fin N :=
  ⟨(x % (N : ℤ)).toNat, by
    have hpos : (0 : ℤ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have h0 : 0 ≤ x % (N : ℤ) := Int.emod_nonneg x hpos.ne'
    have hlt : x % (N : ℤ) < N := Int.emod_lt_of_pos x hpos
    omega⟩

private lemma modFin_coe (N : ℕ) [NeZero N] (x : ℤ) :
    ((modFin N x).1 : ℤ) = x % (N : ℤ) := by
  have hpos : (0 : ℤ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact Int.toNat_of_nonneg (Int.emod_nonneg x hpos.ne')

private lemma natCast_emod_eight (m : ℕ) : ((m % 8 : ℕ) : ℤ) = (m : ℤ) % 8 := by
  omega

private def m4Nat (p8 q8 : ℕ) : ℕ :=
  let p4 := p8 % 4
  let q4 := q8 % 4
  if p4 % 2 = 0 ∧ q4 % 2 = 0 then
    if p4 = 0 ∧ q4 = 0 then 3 else 6
  else if (p4 = 1 ∧ q4 = 2) ∨ (p4 = 2 ∧ q4 = 1) then 7 else 14

private lemma m4Nat_pos (p8 q8 : ℕ) : 0 < m4Nat p8 q8 := by
  dsimp [m4Nat]
  split_ifs <;> decide

private def stepMod8 (p8 q8 : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (st.2.2, (st.1 + (8 - q8 % 8) * st.2.2) % 8, (st.2.1 + (p8 % 8) * st.2.2) % 8)

private def iterMod8 (p8 q8 : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 0, 0)
  | n + 1 => stepMod8 p8 q8 (iterMod8 p8 q8 n)

private lemma iterMod8_eq_recVec_emod (P Q : ℤ) (n : ℕ) :
    ((iterMod8 (modFin 8 P).1 (modFin 8 Q).1 n).1 : ℤ) = (recVec P Q n).1 % 8 ∧
      ((iterMod8 (modFin 8 P).1 (modFin 8 Q).1 n).2.1 : ℤ) = (recVec P Q n).2.1 % 8 ∧
      ((iterMod8 (modFin 8 P).1 (modFin 8 Q).1 n).2.2 : ℤ) = (recVec P Q n).2.2 % 8 := by
  have hp8 : ((modFin 8 P).1 : ℤ) = P % 8 := modFin_coe 8 P
  have hq8 : ((modFin 8 Q).1 : ℤ) = Q % 8 := modFin_coe 8 Q
  have hp_lt := (modFin 8 P).2
  have hq_lt := (modFin 8 Q).2
  have hp_mod : (modFin 8 P).1 % 8 = (modFin 8 P).1 := Nat.mod_eq_of_lt hp_lt
  have hq_mod : (modFin 8 Q).1 % 8 = (modFin 8 Q).1 := Nat.mod_eq_of_lt hq_lt
  induction n with
  | zero => simp [iterMod8, recVec]
  | succ n ih =>
    simp only [iterMod8, stepMod8, recVec, hp_mod, hq_mod]
    refine ⟨ih.2.2, ?_, ?_⟩
    · rw [natCast_emod_eight, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq_lt.le]
      simp only [Nat.cast_ofNat, ih.1, ih.2.2, hq8]
      set u0 := (recVec P Q n).1
      set v := (recVec P Q n).2.2
      set q0 := Q / 8
      set q1 := Q % 8
      set v0 := v / 8
      set v1 := v % 8
      have hmul : (8 - q1) * v1 = 8 * v1 - q1 * v1 := by ring
      rw [hmul, ← Int.emod_add_emod]
      have hQ_eq : Q = 8 * q0 + q1 := by omega
      have hv_eq : v = 8 * v0 + v1 := by omega
      have hdiff : (u0 + (8 * v1 - q1 * v1)) - (u0 - (8 * q0 + q1) * (8 * v0 + v1)) =
          8 * (v1 + 8 * q0 * v0 + q0 * v1 + q1 * v0) := by ring
      rw [← hQ_eq, ← hv_eq] at hdiff
      omega
    · rw [natCast_emod_eight, Nat.cast_add, Nat.cast_mul]
      simp only [ih.2.1, ih.2.2, hp8]
      conv_rhs => rw [Int.add_emod, Int.mul_emod]
      conv_lhs => rw [Int.add_emod]
      rw [Int.emod_emod]

private def checkPeriodMod4 (p8 q8 : ℕ) : Bool :=
  let m := m4Nat p8 q8
  let u0 := iterMod8 p8 q8 m
  let u1 := iterMod8 p8 q8 (m + 1)
  let u2 := iterMod8 p8 q8 (m + 2)
  (u0.1 % 4 == 1) && (u0.2.1 % 4 == 0) && (u0.2.2 % 4 == 0) &&
    (u1.1 % 4 == 0) && (u1.2.1 % 4 == 1) && (u1.2.2 % 4 == 0) &&
    (u2.1 % 4 == 0) && (u2.2.1 % 4 == 0) && (u2.2.2 % 4 == 1)

private lemma checkPeriodMod4_true :
    ∀ p8 q8 : Fin 8, ¬ (p8.1 % 2 = 1 ∧ q8.1 % 2 = 1) →
      checkPeriodMod4 p8.1 q8.1 = true := by
  decide

private lemma dvd_four_cubicCompanion_pow_sub_one {P Q : ℤ} (hPQ : ¬ (Odd P ∧ Odd Q))
    (i j : Fin 3) :
    (4 : ℤ) ∣ (cubicCompanion P Q ^ m4Nat (modFin 8 P).1 (modFin 8 Q).1 - 1) i j := by
  have hnot_odd : ¬ ((modFin 8 P).1 % 2 = 1 ∧ (modFin 8 Q).1 % 2 = 1) := by
    rintro ⟨hp1, hq1⟩
    have hp_coe := modFin_coe 8 P
    have hq_coe := modFin_coe 8 Q
    exact hPQ ⟨Int.odd_iff.mpr (by omega), Int.odd_iff.mpr (by omega)⟩
  have hchk := checkPeriodMod4_true (modFin 8 P) (modFin 8 Q) hnot_odd
  dsimp only [checkPeriodMod4] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  set M := m4Nat (modFin 8 P).1 (modFin 8 Q).1
  have hu0 := iterMod8_eq_recVec_emod P Q M
  have hu1 := iterMod8_eq_recVec_emod P Q (M + 1)
  have hu2 := iterMod8_eq_recVec_emod P Q (M + 2)
  have hc0 := cubicCompanion_pow_col0 P Q M
  have hc1 := cubicCompanion_pow_col1 P Q M
  have hc2 := cubicCompanion_pow_col2 P Q M
  have hfin2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
  fin_cases j <;> fin_cases i <;>
    simp only [hfin2, Matrix.sub_apply, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, Fin.reduceEq, sub_zero, hc0.1, hc0.2.1, hc0.2.2, hc1.1, hc1.2.1, hc1.2.2,
      hc2.1, hc2.2.1, hc2.2.2] <;>
    omega

private def ubTermMod8 (p8 q8 a1 a2 r : ℕ) : ℕ :=
  let m := m4Nat p8 q8
  let ur := iterMod8 p8 q8 r
  let urm := iterMod8 p8 q8 (r + m)
  let sr := (a1 * ur.2.1 + a2 * ur.2.2) % 8
  let srm := (a1 * urm.2.1 + a2 * urm.2.2) % 8
  let diff := (srm + 8 - sr) % 8
  if sr % 4 = 0 then
    if diff = 0 then 2 else 1
  else 0

private def sumRangeNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeNat f n + f n

private lemma sumRangeNat_eq_finset_sum (f : ℕ → ℕ) (n : ℕ) :
    sumRangeNat f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeNat, Finset.sum_range_succ, ih]

private def ubSumMod8 (p8 q8 a1 a2 : ℕ) : ℕ :=
  sumRangeNat (ubTermMod8 p8 q8 a1 a2) (m4Nat p8 q8)

private lemma ubSumMod8_le_five_of_a1_one (b : Fin 8) :
    ∀ p8 q8 : Fin 8, ¬ (p8.1 % 2 = 1 ∧ q8.1 % 2 = 1) →
      ubSumMod8 p8.1 q8.1 1 b.1 ≤ 5 := by
  fin_cases b <;> decide

private lemma ubSumMod8_le_five_of_a2_one (c : Fin 4) :
    ∀ p8 q8 : Fin 8, ¬ (p8.1 % 2 = 1 ∧ q8.1 % 2 = 1) →
      ubSumMod8 p8.1 q8.1 (2 * c.1) 1 ≤ 5 := by
  fin_cases c <;> decide

private lemma odd_sq_emod_eight {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) : (u * u) % 8 = 1 := by
  have hu_eq : u = 8 * (u / 8) + u % 8 := by omega
  set r : ℤ := u % 8
  have hr_bounds : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  have hprod : u * u = 8 * (8 * (u / 8) ^ 2 + 2 * (u / 8) * r) + r * r := by
    conv_lhs => rw [hu_eq]
    ring
  rcases hr_bounds with hr | hr | hr | hr <;> (rw [hprod, hr]; omega)

private lemma dvd_four_mul_odd_iff {u x : ℤ} (hu : ¬ (2 : ℤ) ∣ u) :
    (4 : ℤ) ∣ u * x ↔ (4 : ℤ) ∣ x := by
  constructor
  · intro h
    have h4u : (4 : ℤ) ∣ u * (u * x) := dvd_mul_of_dvd_right h u
    have hu8 : (4 : ℤ) ∣ (u * u - 1) * x := by
      have h8 : (8 : ℤ) ∣ u * u - 1 := by have := odd_sq_emod_eight hu; omega
      exact (dvd_trans (by decide : (4 : ℤ) ∣ 8) h8).mul_right x
    have hx : x = u * (u * x) - (u * u - 1) * x := by ring
    rw [hx]
    exact dvd_sub h4u hu8
  · exact fun h ↦ dvd_mul_of_dvd_right h u

private lemma dvd_eight_mul_odd_iff {u x : ℤ} (hu : ¬ (2 : ℤ) ∣ u) :
    (8 : ℤ) ∣ u * x ↔ (8 : ℤ) ∣ x := by
  constructor
  · intro h
    have h8u : (8 : ℤ) ∣ u * (u * x) := dvd_mul_of_dvd_right h u
    have hu8 : (8 : ℤ) ∣ (u * u - 1) * x := by
      have h8 : (8 : ℤ) ∣ u * u - 1 := by have := odd_sq_emod_eight hu; omega
      exact h8.mul_right x
    have hx : x = u * (u * x) - (u * u - 1) * x := by ring
    rw [hx]
    exact dvd_sub h8u hu8
  · exact fun h ↦ dvd_mul_of_dvd_right h u

private lemma sum_ubTerm_le_five {P Q A₁ A₂ : ℤ} (hPQ : ¬ (Odd P ∧ Odd Q))
    (hA : ¬ ((2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₂)) :
    let M := m4Nat (modFin 8 P).1 (modFin 8 Q).1
    let C := cubicCompanion P Q
    ∑ r ∈ Finset.range M,
      (if (4 : ℤ) ∣ linFormZ A₁ A₂ (C ^ r) then
        if (8 : ℤ) ∣ (linFormZ A₁ A₂ (C ^ (r + M)) - linFormZ A₁ A₂ (C ^ r)) then 2 else 1
       else 0) ≤ 5 := by
  dsimp only
  set fp8 := modFin 8 P
  set fq8 := modFin 8 Q
  set M := m4Nat fp8.1 fq8.1 with hM_def
  set C := cubicCompanion P Q
  have hnot_odd : ¬ (fp8.1 % 2 = 1 ∧ fq8.1 % 2 = 1) := by
    rintro ⟨hp1, hq1⟩
    have hp_coe := modFin_coe 8 P
    have hq_coe := modFin_coe 8 Q
    exact hPQ ⟨Int.odd_iff.mpr (by omega), Int.odd_iff.mpr (by omega)⟩
  have hscale : ∀ u B₁ B₂ : ℤ, ¬ (2 : ℤ) ∣ u →
      (u * A₁) % 8 = B₁ % 8 → (u * A₂) % 8 = B₂ % 8 →
      ∀ r : ℕ,
        (if (4 : ℤ) ∣ linFormZ A₁ A₂ (C ^ r) then
          if (8 : ℤ) ∣ (linFormZ A₁ A₂ (C ^ (r + M)) - linFormZ A₁ A₂ (C ^ r)) then 2 else 1
         else 0) =
        ubTermMod8 fp8.1 fq8.1 (modFin 8 B₁).1 (modFin 8 B₂).1 r := by
    intro u B₁ B₂ hu hB1 hB2 r
    have hB1_nat : ((modFin 8 B₁).1 : ℤ) = B₁ % 8 := modFin_coe 8 B₁
    have hB2_nat : ((modFin 8 B₂).1 : ℤ) = B₂ % 8 := modFin_coe 8 B₂
    have hlin_eq : ∀ k : ℕ, (u * linFormZ A₁ A₂ (C ^ k)) % 8 =
        ((((modFin 8 B₁).1 * (iterMod8 fp8.1 fq8.1 k).2.1 +
            (modFin 8 B₂).1 * (iterMod8 fp8.1 fq8.1 k).2.2) % 8 : ℕ) : ℤ) := by
      intro k
      have hck := cubicCompanion_pow_col0 P Q k
      have huk := iterMod8_eq_recVec_emod P Q k
      rw [natCast_emod_eight, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hB1_nat, hB2_nat,
        huk.2.1, huk.2.2, linFormZ, hck.2.1, hck.2.2]
      have hmul_eq : u * (A₁ * (recVec P Q k).2.1 + A₂ * (recVec P Q k).2.2) =
          (u * A₁) * (recVec P Q k).2.1 + (u * A₂) * (recVec P Q k).2.2 := by ring
      rw [hmul_eq, Int.add_emod, Int.mul_emod (u * A₁), Int.mul_emod (u * A₂), hB1, hB2,
        ← Int.mul_emod, ← Int.mul_emod, Int.mul_emod B₁, Int.mul_emod B₂, ← Int.add_emod]
    set sr := ((modFin 8 B₁).1 * (iterMod8 fp8.1 fq8.1 r).2.1 +
        (modFin 8 B₂).1 * (iterMod8 fp8.1 fq8.1 r).2.2) % 8 with hsr_def
    set srm := ((modFin 8 B₁).1 * (iterMod8 fp8.1 fq8.1 (r + M)).2.1 +
        (modFin 8 B₂).1 * (iterMod8 fp8.1 fq8.1 (r + M)).2.2) % 8 with hsrm_def
    have hsr_lt : sr < 8 := Nat.mod_lt _ (by decide)
    have hsrm_lt : srm < 8 := Nat.mod_lt _ (by decide)
    have hsr : (u * linFormZ A₁ A₂ (C ^ r)) % 8 = (sr : ℤ) := hlin_eq r
    have hsrm : (u * linFormZ A₁ A₂ (C ^ (r + M))) % 8 = (srm : ℤ) := hlin_eq (r + M)
    have hd4 : ((4 : ℤ) ∣ linFormZ A₁ A₂ (C ^ r)) ↔ sr % 4 = 0 := by
      rw [← dvd_four_mul_odd_iff hu]
      omega
    have hd8 : ((8 : ℤ) ∣ (linFormZ A₁ A₂ (C ^ (r + M)) - linFormZ A₁ A₂ (C ^ r))) ↔
        (srm + 8 - sr) % 8 = 0 := by
      rw [← dvd_eight_mul_odd_iff hu, mul_sub]
      omega
    dsimp only [ubTermMod8]
    rw [← hM_def, ← hsr_def, ← hsrm_def]
    simp only [hd4, hd8]
  by_cases hA1 : (2 : ℤ) ∣ A₁
  · have hA2 : ¬ (2 : ℤ) ∣ A₂ := fun h2 ↦ hA ⟨hA1, h2⟩
    let c_val : ℤ := ((A₂ * A₁) % 8) / 2
    have hc_bounds : 0 ≤ c_val ∧ c_val < 4 := by omega
    let fc : Fin 4 := ⟨c_val.toNat, by omega⟩
    have hB1 : (A₂ * A₁) % 8 = (2 * (fc.1 : ℤ)) % 8 := by
      have : (fc.1 : ℤ) = c_val := Int.toNat_of_nonneg hc_bounds.1
      have : (2 : ℤ) ∣ A₂ * A₁ := dvd_mul_of_dvd_right hA1 A₂
      omega
    have hB2 : (A₂ * A₂) % 8 = (1 : ℤ) % 8 := odd_sq_emod_eight hA2
    have h1 := fun r ↦ hscale A₂ (2 * fc.1) 1 hA2 hB1 hB2 r
    have hfc2 : (modFin 8 (2 * (fc.1 : ℤ))).1 = 2 * fc.1 := by
      have hcoe := modFin_coe 8 (2 * (fc.1 : ℤ))
      have := fc.2
      omega
    have hone : (modFin 8 1).1 = 1 := by decide
    simp_rw [h1, hfc2, hone, hM_def, ← sumRangeNat_eq_finset_sum]
    exact ubSumMod8_le_five_of_a2_one fc fp8 fq8 hnot_odd
  · let fb := modFin 8 (A₁ * A₂)
    have hB1 : (A₁ * A₁) % 8 = (1 : ℤ) % 8 := odd_sq_emod_eight hA1
    have hB2 : (A₁ * A₂) % 8 = (fb.1 : ℤ) % 8 := by
      have hcoe := modFin_coe 8 (A₁ * A₂)
      have := fb.2
      omega
    have h1 := fun r ↦ hscale A₁ 1 fb.1 hA1 hB1 hB2 r
    have hone : (modFin 8 1).1 = 1 := by decide
    have hfb_mod : (modFin 8 fb.1).1 = fb.1 := by
      have hcoe := modFin_coe 8 fb.1
      have := fb.2
      omega
    simp_rw [h1, hone, hfb_mod, hM_def, ← sumRangeNat_eq_finset_sum]
    exact ubSumMod8_le_five_of_a1_one fb fp8 fq8 hnot_odd

private lemma ncard_zeros_le_five_caseA {P Q A₁ A₂ : ℤ} (hPQ : ¬ (Odd P ∧ Odd Q))
    (hA : ¬ ((2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₂))
    (hnz : ∀ M : ℕ, 0 < M → ∀ r < M,
      ∃ q < 3, linFormZ A₁ A₂ (cubicCompanion P Q ^ (r + M * q)) ≠ 0)
    (T : Finset ℕ) (hT : ∀ n ∈ T, linFormZ A₁ A₂ (cubicCompanion P Q ^ n) = 0) :
    T.card ≤ 5 := by
  let p8 := (modFin 8 P).1
  let q8 := (modFin 8 Q).1
  let C := cubicCompanion P Q
  let M := m4Nat p8 q8
  have hMpos : 0 < M := m4Nat_pos p8 q8
  let Z := C ^ M - 1
  have hZ4 : ∀ i j : Fin 3, (4 : ℤ) ∣ Z i j := dvd_four_cubicCompanion_pow_sub_one hPQ
  have hZk4 : ∀ k : ℕ, ∀ i j : Fin 3, ((4 : ℤ) ^ k) ∣ (Z ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
    | succ k ih =>
      intro i j
      rw [pow_succ', pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
      refine dvd_add (dvd_add ?_ ?_) ?_ <;> exact mul_dvd_mul (hZ4 _ _) (ih _ _)
  have hZ_norm : ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin 3,
      ‖(((Z ^ k) i j : ℤ) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ (k + k / 3) := by
    intro k _ i j
    have hdvd2 : ((2 : ℤ) ^ (2 * k)) ∣ (Z ^ k) i j := by
      rw [pow_mul]; simpa using hZk4 k i j
    exact ((norm_int_dvd_pow_two_iff _ (2 * k)).mpr hdvd2).trans
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
  let ν : Matrix (Fin 3) (Fin 3) ℚ_[2] := (1 / 4 : ℚ_[2]) • Matrix.dyadicLog Z
  have hμ_eq : Matrix.dyadicLog Z = (4 : ℚ_[2]) • ν := by
    ext i j
    simp only [ν, Matrix.smul_apply, smul_eq_mul]
    have h4 : (4 : ℚ_[2]) ≠ 0 := by norm_num
    field_simp [h4]
  have hμ_sub_Z : ∀ i j : Fin 3, ‖Matrix.dyadicLog Z i j - (Z i j : ℚ_[2])‖ ≤ 1 / 8 :=
    Matrix.norm_dyadicLog_sub_le_eighth Z hZ4
  have hν_norm : ∀ i j : Fin 3, ‖ν i j‖ ≤ 1 := by
    intro i j
    have hZ_ij : ‖(Z i j : ℚ_[2])‖ ≤ 1 / 4 := by
      have h := (norm_int_dvd_pow_two_iff (Z i j) 2).mpr (hZ4 i j)
      exact h.trans (by norm_num)
    have hμ_ij : ‖Matrix.dyadicLog Z i j‖ ≤ 1 / 4 := by
      have heq : Matrix.dyadicLog Z i j =
          (Matrix.dyadicLog Z i j - (Z i j : ℚ_[2])) + (Z i j : ℚ_[2]) :=
        (sub_add_cancel _ _).symm
      rw [heq]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((hμ_sub_Z i j).trans (by norm_num)) hZ_ij)
    simp only [ν, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_div, norm_one, norm_four_padic]
    linarith
  obtain ⟨hc1_le, hc2_le, hc3_le⟩ := norm_cMat_le_one hν_norm
  have hν_pow_norm : ∀ n : ℕ, ∀ i j : Fin 3, ‖(ν ^ n) i j‖ ≤ 1 :=
    norm_pow_le_one_of_le_one hν_norm
  let Qr (r : ℕ) : Finset ℕ := (T.filter (fun n ↦ n % M = r)).image (· / M)
  have hT_card : T.card ≤ ∑ r ∈ Finset.range M, (Qr r).card := by
    have hpart : T.card = ∑ r ∈ Finset.range M, (T.filter (fun n ↦ n % M = r)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext n
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hn ↦ ⟨n % M, Nat.mod_lt n hMpos, hn, rfl⟩, fun ⟨_, _, hn, _⟩ ↦ hn⟩
      · intro r₁ _ r₂ _ hne
        exact Finset.disjoint_filter.mpr fun n _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [hpart]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.card_image_of_injOn]
    intro n₁ hn₁ n₂ hn₂ hdiv
    rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
    change n₁ / M = n₂ / M at hdiv
    rw [← Nat.div_add_mod n₁ M, ← Nat.div_add_mod n₂ M, hdiv, hn₁.2, hn₂.2]
  refine hT_card.trans ((Finset.sum_le_sum fun r hr ↦ ?_).trans (sum_ubTerm_le_five hPQ hA))
  rw [Finset.mem_range] at hr
  refine card_progression_zeros_le A₁ A₂ hZ_norm (hnz M hMpos r hr) ?_ (Qr r) ?_
  · intro f s _ hfcoeff hs
    let Cr2 := (C ^ r).map (Int.cast : ℤ → ℚ_[2])
    let Mn (n : ℕ) : ℚ_[2] := linForm2 A₁ A₂ (Cr2 * ν ^ n)
    have hcoeff_eq : ∀ n : ℕ, f.coeff n = (((4 : ℚ_[2]) ^ n) / (n.factorial : ℚ_[2])) * Mn n := by
      intro n
      rw [hfcoeff n, show C ^ M - 1 = Z from rfl, hμ_eq, smul_pow, Algebra.mul_smul_comm,
        linForm2_smul]
      ring
    let B : ℝ := max (‖Mn 0‖) (max (‖Mn 1‖) (‖Mn 2‖))
    have hB_nonneg : 0 ≤ B := le_max_of_le_left (norm_nonneg _)
    have hMn_le : ∀ n : ℕ, ‖Mn n‖ ≤ B := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        match n with
        | 0 => exact le_max_left _ _
        | 1 => exact (le_max_left _ _).trans (le_max_right _ _)
        | 2 => exact (le_max_right _ _).trans (le_max_right _ _)
        | n + 3 =>
          have hrec : Mn (n + 3) =
              c1Mat ν * Mn (n + 2) - c2Mat ν * Mn (n + 1) + c3Mat ν * Mn n :=
            linForm2_mul_pow_add_three A₁ A₂ Cr2 ν n
          rw [hrec, sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
          · rw [norm_mul]
            exact (mul_le_mul hc1_le (ih (n + 2) (by omega)) (norm_nonneg _) zero_le_one).trans
              (by linarith)
          · rw [norm_neg, norm_mul]
            exact (mul_le_mul hc2_le (ih (n + 1) (by omega)) (norm_nonneg _) zero_le_one).trans
              (by linarith)
          · rw [norm_mul]
            exact (mul_le_mul hc3_le (ih n (by omega)) (norm_nonneg _) zero_le_one).trans
              (by linarith)
    have hB_pos : 0 < B := by
      by_contra hB0
      have hBeq : B = 0 := le_antisymm (not_lt.mp hB0) hB_nonneg
      have hf0 : f = 0 := by
        ext n
        rw [hcoeff_eq, map_zero]
        have hMn0 : Mn n = 0 := norm_eq_zero.mp (le_antisymm (hBeq ▸ hMn_le n) (norm_nonneg _))
        rw [hMn0, mul_zero]
      exact hs.ne_zero hf0
    have h16_2 : ‖(4 : ℚ_[2]) ^ 2 / (2 : ℚ_[2])‖ = 1 / 8 := by
      have : (4 : ℚ_[2]) ^ 2 / (2 : ℚ_[2]) = (2 : ℚ_[2]) ^ 3 := by norm_num
      rw [this, norm_pow, norm_two_padic]; norm_num
    have hG_ge : (1 / 8 : ℝ) * B ≤ f.gaussNorm norm 1 := by
      have hc0 := PowerSeries.le_gaussNorm norm 1 f hs.hasGaussNorm 0
      have hc1 := PowerSeries.le_gaussNorm norm 1 f hs.hasGaussNorm 1
      have hc2 := PowerSeries.le_gaussNorm norm 1 f hs.hasGaussNorm 2
      simp only [one_pow, mul_one, hcoeff_eq, Nat.factorial_zero, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one,
        norm_mul, one_mul, norm_four_padic, h16_2] at hc0 hc1 hc2
      rcases max_choice (‖Mn 0‖) (max (‖Mn 1‖) (‖Mn 2‖)) with h0 | h12
      · rw [show B = ‖Mn 0‖ from h0]; linarith
      · rcases max_choice (‖Mn 1‖) (‖Mn 2‖) with h1 | h2
        · rw [show B = ‖Mn 1‖ from h12.trans h1]; linarith
        · rw [show B = ‖Mn 2‖ from h12.trans h2]; linarith
    have hs_le_2 : s ≤ 2 := by
      refine hs.le_of_forall_lt fun m hm ↦ ?_
      rw [one_pow, mul_one, hcoeff_eq, norm_mul]
      calc ‖((4 : ℚ_[2]) ^ m) / (m.factorial : ℚ_[2])‖ * ‖Mn m‖
          ≤ (1 / 16 : ℝ) * B :=
            mul_le_mul (norm_four_pow_div_factorial_le_sixteenth hm) (hMn_le m)
              (norm_nonneg _) (by positivity)
        _ < (1 / 8 : ℝ) * B := by linarith
        _ ≤ f.gaussNorm norm 1 := hG_ge
    have hCr2_norm : ∀ i j : Fin 3, ‖Cr2 i j‖ ≤ 1 := fun i j ↦ by
      simp only [Cr2, Matrix.map_apply]; exact Padic.norm_int_le_one _
    have hMn_norm_1 : ∀ m : ℕ, ‖Mn m‖ ≤ 1 := fun m ↦
      norm_linForm2_le A₁ A₂ _ (norm_mul_one_mat_le hCr2_norm (hν_pow_norm m))
    have ha0_eq : f.coeff 0 = (linFormZ A₁ A₂ (C ^ r) : ℚ_[2]) := by
      rw [hcoeff_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      simp only [Mn, pow_zero, mul_one, Cr2, linForm2_cast]
    have ha1_norm : ‖f.coeff 1‖ ≤ 1 / 4 := by
      rw [hcoeff_eq, pow_one, Nat.factorial_one, Nat.cast_one, div_one, norm_mul, norm_four_padic]
      have := hMn_norm_1 1
      linarith
    have ha2_norm : ‖f.coeff 2‖ ≤ 1 / 8 := by
      rw [hcoeff_eq, Nat.factorial_two, Nat.cast_ofNat, norm_mul, h16_2]
      have := hMn_norm_1 2
      linarith
    by_cases h4 : (4 : ℤ) ∣ linFormZ A₁ A₂ (C ^ r)
    · simp only [show ((4 : ℤ) ∣ linFormZ A₁ A₂ (cubicCompanion P Q ^ r)) from h4, ↓reduceIte]
      by_cases h8 : (8 : ℤ) ∣ (linFormZ A₁ A₂ (C ^ (r + M)) - linFormZ A₁ A₂ (C ^ r))
      · simp only [show ((8 : ℤ) ∣
            (linFormZ A₁ A₂ (cubicCompanion P Q ^ (r + m4Nat (modFin 8 P).1 (modFin 8 Q).1)) -
              linFormZ A₁ A₂ (cubicCompanion P Q ^ r))) from h8, ↓reduceIte]
        exact hs_le_2
      · simp only [show ¬ ((8 : ℤ) ∣
            (linFormZ A₁ A₂ (cubicCompanion P Q ^ (r + m4Nat (modFin 8 P).1 (modFin 8 Q).1)) -
              linFormZ A₁ A₂ (cubicCompanion P Q ^ r))) from h8, ↓reduceIte]
        have ha1_eq : f.coeff 1 = linForm2 A₁ A₂ (Cr2 * Matrix.dyadicLog Z) := by
          rw [hfcoeff 1, show C ^ M - 1 = Z from rfl, Nat.factorial_one, Nat.cast_one, div_one,
            one_mul, pow_one]
        have hCrZ_eq : linFormZ A₁ A₂ (C ^ r * Z) =
            linFormZ A₁ A₂ (C ^ (r + M)) - linFormZ A₁ A₂ (C ^ r) := by
          have : C ^ r * Z = C ^ (r + M) - C ^ r := by
            dsimp [Z]; rw [mul_sub, mul_one, ← pow_add]
          rw [this]; simp only [linFormZ, Matrix.sub_apply]; ring
        have hCrZ_gt : (1 / 8 : ℝ) < ‖(linFormZ A₁ A₂ (C ^ r * Z) : ℚ_[2])‖ := by
          by_contra hle
          have hle' : ‖(linFormZ A₁ A₂ (C ^ r * Z) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ 3 :=
            (not_lt.mp hle).trans_eq (by norm_num)
          have hdvd8 : (8 : ℤ) ∣ linFormZ A₁ A₂ (C ^ r * Z) := by
            simpa using (norm_int_dvd_pow_two_iff (linFormZ A₁ A₂ (C ^ r * Z)) 3).mp hle'
          rw [hCrZ_eq] at hdvd8
          exact h8 hdvd8
        have hdiff1 : ‖f.coeff 1 - (linFormZ A₁ A₂ (C ^ r * Z) : ℚ_[2])‖ ≤ 1 / 8 := by
          rw [ha1_eq, ← linForm2_cast]
          have hmap_mul : (C ^ r * Z).map (Int.cast : ℤ → ℚ_[2]) =
              Cr2 * Z.map (Int.cast : ℤ → ℚ_[2]) := by
            ext i j
            simp [Cr2, Matrix.mul_apply]
          rw [hmap_mul, ← linForm2_sub, ← mul_sub]
          refine norm_linForm2_le A₁ A₂ _ (norm_mul_one_mat_le hCr2_norm fun i j ↦ ?_)
          simpa [Matrix.sub_apply] using hμ_sub_Z i j
        have ha1_gt : (1 / 8 : ℝ) < ‖f.coeff 1‖ := by
          have heq := Padic.norm_eq_of_norm_sub_lt_right (hdiff1.trans_lt hCrZ_gt)
          rwa [heq]
        have hG1 : (1 / 8 : ℝ) < f.gaussNorm norm 1 :=
          ha1_gt.trans_le (by simpa using PowerSeries.le_gaussNorm norm 1 f hs.hasGaussNorm 1)
        refine hs.le_of_forall_lt fun m hm ↦ ?_
        rcases eq_or_ne m 2 with rfl | hm2
        · simpa using ha2_norm.trans_lt hG1
        · have hm3 : 3 ≤ m := by omega
          rw [one_pow, mul_one, hcoeff_eq, norm_mul]
          calc ‖((4 : ℚ_[2]) ^ m) / (m.factorial : ℚ_[2])‖ * ‖Mn m‖
              ≤ (1 / 16 : ℝ) * 1 :=
                mul_le_mul (norm_four_pow_div_factorial_le_sixteenth hm3) (hMn_norm_1 m)
                  (norm_nonneg _) (by positivity)
            _ < f.gaussNorm norm 1 := by linarith
    · simp only [show ¬ ((4 : ℤ) ∣ linFormZ A₁ A₂ (cubicCompanion P Q ^ r)) from h4, ↓reduceIte]
      have ha0_gt : (1 / 4 : ℝ) < ‖f.coeff 0‖ := by
        rw [ha0_eq]
        by_contra hle
        have hle' : ‖(linFormZ A₁ A₂ (C ^ r) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ 2 :=
          (not_lt.mp hle).trans_eq (by norm_num)
        have hdvd4 : (4 : ℤ) ∣ linFormZ A₁ A₂ (C ^ r) := by
          simpa using (norm_int_dvd_pow_two_iff (linFormZ A₁ A₂ (C ^ r)) 2).mp hle'
        exact h4 hdvd4
      have hG0 : (1 / 4 : ℝ) < f.gaussNorm norm 1 :=
        ha0_gt.trans_le (by simpa using PowerSeries.le_gaussNorm norm 1 f hs.hasGaussNorm 0)
      refine hs.le_of_forall_lt fun m hm ↦ ?_
      rcases eq_or_ne m 1 with rfl | hm1
      · simpa using ha1_norm.trans_lt hG0
      · rcases eq_or_ne m 2 with rfl | hm2
        · simpa using (ha2_norm.trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)).trans_lt hG0
        · have hm3 : 3 ≤ m := by omega
          rw [one_pow, mul_one, hcoeff_eq, norm_mul]
          calc ‖((4 : ℚ_[2]) ^ m) / (m.factorial : ℚ_[2])‖ * ‖Mn m‖
              ≤ (1 / 16 : ℝ) * 1 :=
                mul_le_mul (norm_four_pow_div_factorial_le_sixteenth hm3) (hMn_norm_1 m)
                  (norm_nonneg _) (by positivity)
            _ < f.gaussNorm norm 1 := by linarith
  · intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_filter] at hn
    have hdiv : r + M * (n / M) = n := by
      rw [← hn.2, add_comm, Nat.div_add_mod]
    rw [hdiv]
    exact hT n hn.1

end CaseABound

section CaseBBound

private def wMat (p q : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => p
    | 0, 1 => -q + 2 * p + 2 * p ^ 2
    | 0, 2 => -2 * q + p - 4 * p * q + 6 * p ^ 2 + 4 * p ^ 3
    | 1, 0 => -q - p - 2 * p * q
    | 1, 1 => q + 2 * q ^ 2 - p - 4 * p * q - 2 * p ^ 2 - 4 * p ^ 2 * q
    | 1, 2 => q + 4 * q ^ 2 + p + 2 * p * q + 8 * p * q ^ 2 - 4 * p ^ 2 - 12 * p ^ 2 * q -
                4 * p ^ 3 - 8 * p ^ 3 * q
    | 2, 0 => -q + 2 * p + 2 * p ^ 2
    | 2, 1 => -2 * q + p - 4 * p * q + 6 * p ^ 2 + 4 * p ^ 3
    | 2, 2 => -q + 2 * q ^ 2 - 12 * p * q + 6 * p ^ 2 - 12 * p ^ 2 * q + 16 * p ^ 3 + 8 * p ^ 4
    | _, _ => 0

private lemma cubicCompanion_pow_four_sub_one_odd (p q : ℤ) :
    cubicCompanion (2 * p + 1) (2 * q + 1) ^ 4 - 1 = (2 : ℤ) • wMat p q := by
  have hfin2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hfin2, pow_succ, pow_zero, one_mul, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, cubicCompanion, wMat,
      Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, ↓reduceIte, Fin.reduceEq] <;>
    ring

private lemma wMat_mod_four_congr (p q : ℤ) (i j : Fin 3) :
    wMat p q i j % 4 = wMat (p % 4) (q % 4) i j % 4 := by
  set p4 := p % 4
  set q4 := q % 4
  set k1 := p / 4
  set k2 := q / 4
  have hp : p = 4 * k1 + p4 := by omega
  have hq : q = 4 * k2 + q4 := by omega
  conv_lhs => rw [hp, hq]
  fin_cases i <;> fin_cases j <;>
    (simp only [wMat, Matrix.of_apply]; ring_nf; omega)

private def checkWMatProps (p4 q4 : Fin 4) : Bool :=
  let W := wMat p4.1 q4.1
  let W2 := W * W
  let W3 := W2 * W
  let V := W - W2
  (decide (∀ i j : Fin 3, (2 : ℤ) ∣ W3 i j)) &&
    (c1Mat V % 4 == 0) && (c2Mat V % 4 == 0) && (c3Mat V % 2 == 0)

private lemma checkWMatProps_true : ∀ p4 q4 : Fin 4, checkWMatProps p4 q4 = true := by
  decide

private lemma wMat_cube_even_and_charpoly_div (p q : ℤ) :
    (∀ i j : Fin 3, (2 : ℤ) ∣ (wMat p q ^ 3) i j) ∧
      (4 : ℤ) ∣ c1Mat (wMat p q - wMat p q ^ 2) ∧
      (4 : ℤ) ∣ c2Mat (wMat p q - wMat p q ^ 2) ∧
      (2 : ℤ) ∣ c3Mat (wMat p q - wMat p q ^ 2) := by
  let fp := modFin 4 p
  let fq := modFin 4 q
  have hfp := modFin_coe 4 p
  have hfq := modFin_coe 4 q
  have hchk := checkWMatProps_true fp fq
  simp only [checkWMatProps, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  let cast4 : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)
  have hzmod4_iff : ∀ a b : ℤ, (a : ZMod 4) = (b : ZMod 4) ↔ a % 4 = b % 4 := by
    intro a b
    rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]
    norm_num
  have hW_entry : ∀ i j : Fin 3, cast4 (wMat p q i j) = cast4 (wMat fp.1 fq.1 i j) := by
    intro i j
    simp only [cast4, eq_intCast, hzmod4_iff]
    rw [hfp, hfq]
    exact wMat_mod_four_congr p q i j
  have hW_map : (wMat p q).map cast4 = (wMat fp.1 fq.1).map cast4 := by
    ext i j
    exact hW_entry i j
  have hW3_eq : ∀ i j : Fin 3, (wMat p q ^ 3) i j % 4 = (wMat fp.1 fq.1 ^ 3) i j % 4 := by
    intro i j
    rw [← hzmod4_iff]
    have hm := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 4) ↦ (M ^ 3) i j) hW_map
    simpa only [← Matrix.map_pow, Matrix.map_apply, cast4, eq_intCast] using hm
  have hV_entry : ∀ i j : Fin 3,
      cast4 ((wMat p q - wMat p q ^ 2) i j) =
        cast4 ((wMat fp.1 fq.1 - wMat fp.1 fq.1 ^ 2) i j) := by
    intro i j
    simp only [Matrix.sub_apply, sq, Matrix.mul_apply, Fin.sum_univ_three, map_sub, map_add,
      map_mul, hW_entry]
  have hc1_eq : c1Mat (wMat p q - wMat p q ^ 2) % 4 =
      c1Mat (wMat fp.1 fq.1 - wMat fp.1 fq.1 ^ 2) % 4 := by
    rw [← hzmod4_iff]
    change cast4 (c1Mat (wMat p q - wMat p q ^ 2)) =
      cast4 (c1Mat (wMat fp.1 fq.1 - wMat fp.1 fq.1 ^ 2))
    simp only [c1Mat, map_add, hV_entry]
  have hc2_eq : c2Mat (wMat p q - wMat p q ^ 2) % 4 =
      c2Mat (wMat fp.1 fq.1 - wMat fp.1 fq.1 ^ 2) % 4 := by
    rw [← hzmod4_iff]
    change cast4 (c2Mat (wMat p q - wMat p q ^ 2)) =
      cast4 (c2Mat (wMat fp.1 fq.1 - wMat fp.1 fq.1 ^ 2))
    simp only [c2Mat, map_add, map_sub, map_mul, hV_entry]
  have hc3_eq : c3Mat (wMat p q - wMat p q ^ 2) % 4 =
      c3Mat (wMat fp.1 fq.1 - wMat fp.1 fq.1 ^ 2) % 4 := by
    rw [← hzmod4_iff]
    change cast4 (c3Mat (wMat p q - wMat p q ^ 2)) =
      cast4 (c3Mat (wMat fp.1 fq.1 - wMat fp.1 fq.1 ^ 2))
    simp only [c3Mat, map_add, map_sub, map_mul, hV_entry]
  have hpow2 : wMat fp.1 fq.1 ^ 2 = wMat fp.1 fq.1 * wMat fp.1 fq.1 := sq _
  have hpow3 : wMat fp.1 fq.1 ^ 3 = wMat fp.1 fq.1 * wMat fp.1 fq.1 * wMat fp.1 fq.1 := by
    simp only [pow_succ, pow_zero, one_mul]
  refine ⟨fun i j ↦ ?_, ?_, ?_, ?_⟩
  · have hd := hchk.1.1.1 i j
    have he := hW3_eq i j
    rw [hpow3] at he
    omega
  · have he := hc1_eq
    rw [hpow2] at he
    have := hchk.1.1.2
    omega
  · have he := hc2_eq
    rw [hpow2] at he
    have := hchk.1.2
    omega
  · have he := hc3_eq
    rw [hpow2] at he
    have := hchk.2
    omega

private lemma norm_mul_sub_mul_le {a b a' b' : ℚ_[2]} {δ : ℝ}
    (_ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) (_hb' : ‖b'‖ ≤ 1)
    (hda : ‖a - a'‖ ≤ δ) (hdb : ‖b - b'‖ ≤ δ) :
    ‖a * b - a' * b'‖ ≤ δ := by
  have h0 : 0 ≤ δ := (norm_nonneg _).trans hda
  have hid : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [hid]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_mul hda hb (norm_nonneg _) h0).trans (by linarith)
  · rw [norm_mul]; exact (mul_le_mul ha' hdb (norm_nonneg _) zero_le_one).trans (by linarith)

private lemma ncard_zeros_le_five_caseB {P Q A₁ A₂ : ℤ} (hPQ : Odd P ∧ Odd Q)
    (hA : ¬ ((2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₂))
    (hnz : ∀ M : ℕ, 0 < M → ∀ r < M,
      ∃ q < 3, linFormZ A₁ A₂ (cubicCompanion P Q ^ (r + M * q)) ≠ 0)
    (T : Finset ℕ) (hT : ∀ n ∈ T, linFormZ A₁ A₂ (cubicCompanion P Q ^ n) = 0) :
    T.card ≤ 5 := by
  obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := hPQ
  let C := cubicCompanion (2 * p + 1) (2 * q + 1)
  let W := wMat p q
  let Z := C ^ 4 - 1
  have hZ_eq : Z = (2 : ℤ) • W := cubicCompanion_pow_four_sub_one_odd p q
  obtain ⟨hW3, hc1V, hc2V, hc3V⟩ := wMat_cube_even_and_charpoly_div p q
  have hWk_dvd : ∀ k : ℕ, ∀ i j : Fin 3, ((2 : ℤ) ^ (k / 3)) ∣ (W ^ k) i j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_or_ge k 3 with hk3 | hk3
      · intro i j
        rw [Nat.div_eq_of_lt hk3, pow_zero]
        exact one_dvd _
      · intro i j
        obtain ⟨m, rfl⟩ : ∃ m, k = 3 + m := ⟨k - 3, by omega⟩
        have hdiv : (3 + m) / 3 = 1 + m / 3 := by omega
        rw [hdiv, pow_add, pow_one, pow_add W 3 m, Matrix.mul_apply, Fin.sum_univ_three]
        refine dvd_add (dvd_add ?_ ?_) ?_ <;>
          exact mul_dvd_mul (hW3 _ _) (ih m (by omega) _ _)
  have hZ_norm : ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin 3,
      ‖(((Z ^ k) i j : ℤ) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ (k + k / 3) := by
    intro k _ i j
    refine (norm_int_dvd_pow_two_iff _ (k + k / 3)).mpr ?_
    rw [hZ_eq, smul_pow, Matrix.smul_apply, smul_eq_mul, pow_add]
    exact mul_dvd_mul_left ((2 : ℤ) ^ k) (hWk_dvd k i j)
  let ν : Matrix (Fin 3) (Fin 3) ℚ_[2] := (1 / 2 : ℚ_[2]) • Matrix.dyadicLog Z
  have hμ_eq : Matrix.dyadicLog Z = (2 : ℚ_[2]) • ν := by
    ext i j
    simp only [ν, Matrix.smul_apply, smul_eq_mul]
    have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
    field_simp [h2]
  let V := W - W ^ 2
  let V2 := V.map (Int.castRingHom ℚ_[2])
  have hν_sub_V : ∀ i j : Fin 3, ‖ν i j - V2 i j‖ ≤ 1 / 4 := fun i j ↦ by
    simpa only [ν, V2, V, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, eq_intCast] using
      Matrix.norm_half_dyadicLog_sub_le_fourth Z W hZ_eq hW3 i j
  have hV2_norm : ∀ i j : Fin 3, ‖V2 i j‖ ≤ 1 := fun i j ↦ by
    simp only [V2, Matrix.map_apply, eq_intCast]; exact Padic.norm_int_le_one _
  have hν_norm : ∀ i j : Fin 3, ‖ν i j‖ ≤ 1 := fun i j ↦ by
    have heq : ν i j = (ν i j - V2 i j) + V2 i j := (sub_add_cancel _ _).symm
    rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((hν_sub_V i j).trans (by norm_num)) (hV2_norm i j))
  have hc1_le : ‖c1Mat ν‖ ≤ 1 / 4 := by
    have hc1V2 : ‖c1Mat V2‖ ≤ 1 / 4 := by
      have hcast : c1Mat V2 = ((c1Mat V : ℤ) : ℚ_[2]) := by simp [V2, c1Mat]
      rw [hcast]
      exact ((norm_int_dvd_pow_two_iff (c1Mat V) 2).mpr hc1V).trans_eq (by norm_num)
    have hdiff : ‖c1Mat ν - c1Mat V2‖ ≤ 1 / 4 := by
      have : c1Mat ν - c1Mat V2 = (ν 0 0 - V2 0 0) + (ν 1 1 - V2 1 1) + (ν 2 2 - V2 2 2) := by
        simp only [c1Mat]; ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hν_sub_V 0 0) (hν_sub_V 1 1))) (hν_sub_V 2 2))
    have heq : c1Mat ν = (c1Mat ν - c1Mat V2) + c1Mat V2 := (sub_add_cancel _ _).symm
    rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hdiff hc1V2)
  have hdet2_diff : ∀ i₁ j₁ i₂ j₂ : Fin 3,
      ‖(ν i₁ j₁ * ν i₂ j₂ - ν i₁ j₂ * ν i₂ j₁) -
        (V2 i₁ j₁ * V2 i₂ j₂ - V2 i₁ j₂ * V2 i₂ j₁)‖ ≤ 1 / 4 := by
    intro i₁ j₁ i₂ j₂
    have hid : (ν i₁ j₁ * ν i₂ j₂ - ν i₁ j₂ * ν i₂ j₁) -
        (V2 i₁ j₁ * V2 i₂ j₂ - V2 i₁ j₂ * V2 i₂ j₁) =
        (ν i₁ j₁ * ν i₂ j₂ - V2 i₁ j₁ * V2 i₂ j₂) +
          -(ν i₁ j₂ * ν i₂ j₁ - V2 i₁ j₂ * V2 i₂ j₁) := by ring
    rw [hid]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact norm_mul_sub_mul_le (hν_norm _ _) (hν_norm _ _) (hV2_norm _ _) (hV2_norm _ _)
        (hν_sub_V _ _) (hν_sub_V _ _)
    · rw [norm_neg]
      exact norm_mul_sub_mul_le (hν_norm _ _) (hν_norm _ _) (hV2_norm _ _) (hV2_norm _ _)
        (hν_sub_V _ _) (hν_sub_V _ _)
  have hc2_le : ‖c2Mat ν‖ ≤ 1 / 4 := by
    have hc2V2 : ‖c2Mat V2‖ ≤ 1 / 4 := by
      have hcast : c2Mat V2 = ((c2Mat V : ℤ) : ℚ_[2]) := by simp [V2, c2Mat]
      rw [hcast]
      exact ((norm_int_dvd_pow_two_iff (c2Mat V) 2).mpr hc2V).trans_eq (by norm_num)
    have hdiff : ‖c2Mat ν - c2Mat V2‖ ≤ 1 / 4 := by
      have hid : c2Mat ν - c2Mat V2 =
          ((ν 0 0 * ν 1 1 - ν 0 1 * ν 1 0) - (V2 0 0 * V2 1 1 - V2 0 1 * V2 1 0)) +
          ((ν 0 0 * ν 2 2 - ν 0 2 * ν 2 0) - (V2 0 0 * V2 2 2 - V2 0 2 * V2 2 0)) +
          ((ν 1 1 * ν 2 2 - ν 1 2 * ν 2 1) - (V2 1 1 * V2 2 2 - V2 1 2 * V2 2 1)) := by
        simp only [c2Mat]; ring
      rw [hid]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hdet2_diff 0 0 1 1) (hdet2_diff 0 0 2 2))) (hdet2_diff 1 1 2 2))
    have heq : c2Mat ν = (c2Mat ν - c2Mat V2) + c2Mat V2 := (sub_add_cancel _ _).symm
    rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hdiff hc2V2)
  have hc3_le : ‖c3Mat ν‖ ≤ 1 / 2 := by
    have hc3V2 : ‖c3Mat V2‖ ≤ 1 / 2 := by
      have hcast : c3Mat V2 = ((c3Mat V : ℤ) : ℚ_[2]) := by simp [V2, c3Mat]
      rw [hcast]
      simpa [pow_one] using (norm_int_dvd_pow_two_iff (c3Mat V) 1).mpr hc3V
    have hdiff : ‖c3Mat ν - c3Mat V2‖ ≤ 1 / 4 := by
      have hid : c3Mat ν - c3Mat V2 =
          (ν 0 0 * (ν 1 1 * ν 2 2 - ν 1 2 * ν 2 1) -
            V2 0 0 * (V2 1 1 * V2 2 2 - V2 1 2 * V2 2 1)) +
          -(ν 0 1 * (ν 1 0 * ν 2 2 - ν 1 2 * ν 2 0) -
            V2 0 1 * (V2 1 0 * V2 2 2 - V2 1 2 * V2 2 0)) +
          (ν 0 2 * (ν 1 0 * ν 2 1 - ν 1 1 * ν 2 0) -
            V2 0 2 * (V2 1 0 * V2 2 1 - V2 1 1 * V2 2 0)) := by
        simp only [c3Mat]; ring
      rw [hid]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
      · exact norm_mul_sub_mul_le (hν_norm 0 0) (norm_det2_le_one hν_norm 1 1 2 2)
          (hV2_norm 0 0) (norm_det2_le_one hV2_norm 1 1 2 2) (hν_sub_V 0 0) (hdet2_diff 1 1 2 2)
      · rw [norm_neg]
        exact norm_mul_sub_mul_le (hν_norm 0 1) (norm_det2_le_one hν_norm 1 0 2 2)
          (hV2_norm 0 1) (norm_det2_le_one hV2_norm 1 0 2 2) (hν_sub_V 0 1) (hdet2_diff 1 0 2 2)
      · exact norm_mul_sub_mul_le (hν_norm 0 2) (norm_det2_le_one hν_norm 1 0 2 1)
          (hV2_norm 0 2) (norm_det2_le_one hV2_norm 1 0 2 1) (hν_sub_V 0 2) (hdet2_diff 1 0 2 1)
    have heq : c3Mat ν = (c3Mat ν - c3Mat V2) + c3Mat V2 := (sub_add_cancel _ _).symm
    rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hdiff.trans (by norm_num)) hc3V2)
  have hν_pow_norm : ∀ n : ℕ, ∀ i j : Fin 3, ‖(ν ^ n) i j‖ ≤ 1 :=
    norm_pow_le_one_of_le_one hν_norm
  let Qr (r : ℕ) : Finset ℕ := (T.filter (fun n ↦ n % 4 = r)).image (· / 4)
  have hT_card : T.card ≤ ∑ r ∈ Finset.range 4, (Qr r).card := by
    have hpart : T.card = ∑ r ∈ Finset.range 4, (T.filter (fun n ↦ n % 4 = r)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext n
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hn ↦ ⟨n % 4, Nat.mod_lt n (by decide), hn, rfl⟩, fun ⟨_, _, hn, _⟩ ↦ hn⟩
      · intro r₁ _ r₂ _ hne
        exact Finset.disjoint_filter.mpr fun n _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [hpart]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.card_image_of_injOn]
    intro n₁ hn₁ n₂ hn₂ hdiv
    rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
    change n₁ / 4 = n₂ / 4 at hdiv
    rw [← Nat.div_add_mod n₁ 4, ← Nat.div_add_mod n₂ 4, hdiv, hn₁.2, hn₂.2]
  have hub_each : ∀ r < 4, (Qr r).card ≤
      (if (2 : ℤ) ∣ linFormZ A₁ A₂ (C ^ r) then 2 else 0) := by
    intro r hr
    refine card_progression_zeros_le A₁ A₂ hZ_norm (hnz 4 (by decide) r hr) ?_ (Qr r) ?_
    · intro f s _ hfcoeff hs
      let Cr2 := (C ^ r).map (Int.cast : ℤ → ℚ_[2])
      let Mn (n : ℕ) : ℚ_[2] := linForm2 A₁ A₂ (Cr2 * ν ^ n)
      have hcoeff_eq : ∀ n : ℕ, f.coeff n =
          (((2 : ℚ_[2]) ^ n) / (n.factorial : ℚ_[2])) * Mn n := fun n ↦ by
        rw [hfcoeff n, show C ^ 4 - 1 = Z from rfl, hμ_eq, smul_pow, Algebra.mul_smul_comm,
          linForm2_smul]
        ring
      let B : ℝ := max (‖Mn 0‖) (max ((1 / 2 : ℝ) * ‖Mn 1‖) ((1 / 2 : ℝ) * ‖Mn 2‖))
      have hB_nonneg : 0 ≤ B := le_max_of_le_left (norm_nonneg _)
      have hMn_rec : ∀ n : ℕ, Mn (n + 3) =
          c1Mat ν * Mn (n + 2) - c2Mat ν * Mn (n + 1) + c3Mat ν * Mn n :=
        linForm2_mul_pow_add_three A₁ A₂ Cr2 ν
      have hMn_block : ∀ k : ℕ,
          ‖Mn (3 * k)‖ ≤ (1 / 2 : ℝ) ^ k * B ∧
            ‖Mn (3 * k + 1)‖ ≤ 2 * (1 / 2 : ℝ) ^ k * B ∧
            ‖Mn (3 * k + 2)‖ ≤ 2 * (1 / 2 : ℝ) ^ k * B := by
        intro k
        induction k with
        | zero =>
          simp only [mul_zero, zero_add, pow_zero, one_mul, mul_one]
          refine ⟨le_max_left _ _, ?_, ?_⟩
          · have h1 : (1 / 2 : ℝ) * ‖Mn 1‖ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
            linarith
          · have h2 : (1 / 2 : ℝ) * ‖Mn 2‖ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
            linarith
        | succ k ih =>
          have hpowB : 0 ≤ (1 / 2 : ℝ) ^ k * B := mul_nonneg (by positivity) hB_nonneg
          have hpowB1 : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) * B := mul_nonneg (by positivity) hB_nonneg
          have hpow_step : (1 / 2 : ℝ) ^ (k + 1) * B = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * B) := by
            rw [pow_succ]; ring
          have h2pow_step : 2 * (1 / 2 : ℝ) ^ (k + 1) * B = (1 / 2 : ℝ) ^ k * B := by
            rw [pow_succ]; ring
          have h3k3 : ‖Mn (3 * (k + 1))‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * B := by
            rw [show 3 * (k + 1) = (3 * k) + 3 by omega, hMn_rec (3 * k), sub_eq_add_neg]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
            · rw [norm_mul]
              have := mul_le_mul hc1_le ih.2.2 (norm_nonneg _) (by positivity)
              linarith
            · rw [norm_neg, norm_mul]
              have := mul_le_mul hc2_le ih.2.1 (norm_nonneg _) (by positivity)
              linarith
            · rw [norm_mul]
              have := mul_le_mul hc3_le ih.1 (norm_nonneg _) (by positivity)
              linarith
          have h3k4 : ‖Mn (3 * (k + 1) + 1)‖ ≤ 2 * (1 / 2 : ℝ) ^ (k + 1) * B := by
            rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, hMn_rec (3 * k + 1),
              sub_eq_add_neg]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
            · rw [norm_mul, show (3 * k + 1) + 2 = 3 * (k + 1) by omega]
              have := mul_le_mul hc1_le h3k3 (norm_nonneg _) (by positivity)
              linarith
            · rw [norm_neg, norm_mul, show (3 * k + 1) + 1 = 3 * k + 2 by omega]
              have := mul_le_mul hc2_le ih.2.2 (norm_nonneg _) (by positivity)
              linarith
            · rw [norm_mul]
              have := mul_le_mul hc3_le ih.2.1 (norm_nonneg _) (by positivity)
              linarith
          have h3k5 : ‖Mn (3 * (k + 1) + 2)‖ ≤ 2 * (1 / 2 : ℝ) ^ (k + 1) * B := by
            rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by omega, hMn_rec (3 * k + 2),
              sub_eq_add_neg]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
            · rw [norm_mul, show (3 * k + 2) + 2 = 3 * (k + 1) + 1 by omega]
              have := mul_le_mul hc1_le h3k4 (norm_nonneg _) (by positivity)
              linarith
            · rw [norm_neg, norm_mul, show (3 * k + 2) + 1 = 3 * (k + 1) by omega]
              have := mul_le_mul hc2_le h3k3 (norm_nonneg _) (by positivity)
              linarith
            · rw [norm_mul]
              have := mul_le_mul hc3_le ih.2.2 (norm_nonneg _) (by positivity)
              linarith
          exact ⟨h3k3, h3k4, h3k5⟩
      have hB_pos : 0 < B := by
        by_contra hB0
        have hBeq : B = 0 := le_antisymm (not_lt.mp hB0) hB_nonneg
        have hf0 : f = 0 := by
          ext n
          rw [hcoeff_eq, map_zero]
          obtain ⟨b0, b1, b2⟩ := hMn_block (n / 3)
          rw [hBeq, mul_zero] at b0 b1 b2
          have hle : ‖Mn n‖ ≤ 0 := by
            have hmod : n = 3 * (n / 3) ∨ n = 3 * (n / 3) + 1 ∨ n = 3 * (n / 3) + 2 := by omega
            rcases hmod with h | h | h <;> rw [h]
            · exact b0
            · exact b1
            · exact b2
          rw [norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)), mul_zero]
        exact hs.ne_zero hf0
      have h4_2 : ‖(2 : ℚ_[2]) ^ 2 / (2 : ℚ_[2])‖ = 1 / 2 := by
        have : (2 : ℚ_[2]) ^ 2 / (2 : ℚ_[2]) = 2 := by norm_num
        rw [this, norm_two_padic]
      have hB_le_G : B ≤ f.gaussNorm norm 1 := by
        have hc0 := PowerSeries.le_gaussNorm norm 1 f hs.hasGaussNorm 0
        have hc1 := PowerSeries.le_gaussNorm norm 1 f hs.hasGaussNorm 1
        have hc2 := PowerSeries.le_gaussNorm norm 1 f hs.hasGaussNorm 2
        simp only [one_pow, mul_one, hcoeff_eq, Nat.factorial_zero, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one,
          norm_mul, one_mul, norm_two_padic, h4_2] at hc0 hc1 hc2
        exact max_le hc0 (max_le hc1 hc2)
      have htail_lt_B : ∀ m : ℕ, 3 ≤ m → ‖f.coeff m‖ * (1 : ℝ) ^ m < B := by
        intro m hm
        rw [one_pow, mul_one, hcoeff_eq, norm_mul]
        rcases eq_or_ne m 3 with rfl | hm3
        · have h8_6 : ‖(2 : ℚ_[2]) ^ 3 / ((3 : ℕ).factorial : ℚ_[2])‖ ≤ 1 / 2 :=
            norm_two_pow_div_factorial_le_half (by decide)
          have hM3 := (hMn_block 1).1
          simp only [mul_one, pow_one] at hM3
          calc ‖(2 : ℚ_[2]) ^ 3 / ((3 : ℕ).factorial : ℚ_[2])‖ * ‖Mn 3‖
              ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * B) :=
                mul_le_mul h8_6 hM3 (norm_nonneg _) (by positivity)
            _ < B := by linarith
        · have hk1 : 1 ≤ m / 3 := by omega
          have hMm_le : ‖Mn m‖ ≤ B := by
            obtain ⟨b0, b1, b2⟩ := hMn_block (m / 3)
            have hpow_le : (1 / 2 : ℝ) ^ (m / 3) ≤ 1 / 2 := by
              calc (1 / 2 : ℝ) ^ (m / 3) ≤ (1 / 2 : ℝ) ^ 1 :=
                    pow_le_pow_of_le_one (by positivity) (by norm_num) hk1
                _ = 1 / 2 := by norm_num
            have hpowB_le : (1 / 2 : ℝ) ^ (m / 3) * B ≤ (1 / 2 : ℝ) * B :=
              mul_le_mul_of_nonneg_right hpow_le hB_nonneg
            have hmod : m = 3 * (m / 3) ∨ m = 3 * (m / 3) + 1 ∨ m = 3 * (m / 3) + 2 := by omega
            rcases hmod with h | h | h <;> rw [h]
            · linarith
            · linarith
            · linarith
          calc ‖(2 : ℚ_[2]) ^ m / (m.factorial : ℚ_[2])‖ * ‖Mn m‖
              ≤ (1 / 2 : ℝ) * B :=
                mul_le_mul (norm_two_pow_div_factorial_le_half (by omega)) hMm_le
                  (norm_nonneg _) (by positivity)
            _ < B := by linarith
      have hs_le_2 : s ≤ 2 := hs.le_of_forall_lt fun m hm ↦ (htail_lt_B m hm).trans_le hB_le_G
      by_cases h2 : (2 : ℤ) ∣ linFormZ A₁ A₂ (C ^ r)
      · simp only [h2, ↓reduceIte]
        exact hs_le_2
      · simp only [h2, ↓reduceIte]
        have ha0_eq : f.coeff 0 = (linFormZ A₁ A₂ (C ^ r) : ℚ_[2]) := by
          rw [hcoeff_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
          simp only [Mn, pow_zero, mul_one, Cr2, linForm2_cast]
        have ha0_gt : (1 / 2 : ℝ) < ‖f.coeff 0‖ := by
          rw [ha0_eq]
          by_contra hle
          have hle' : ‖(linFormZ A₁ A₂ (C ^ r) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ 1 :=
            (not_lt.mp hle).trans_eq (by norm_num)
          exact h2 (by simpa using (norm_int_dvd_pow_two_iff _ 1).mp hle')
        have hG0 : (1 / 2 : ℝ) < f.gaussNorm norm 1 :=
          ha0_gt.trans_le (by simpa using PowerSeries.le_gaussNorm norm 1 f hs.hasGaussNorm 0)
        refine hs.le_of_forall_lt fun m hm ↦ ?_
        rw [one_pow, mul_one, hcoeff_eq, norm_mul]
        have hCr2_norm : ∀ i j : Fin 3, ‖Cr2 i j‖ ≤ 1 := fun i j ↦ by
          simp only [Cr2, Matrix.map_apply]; exact Padic.norm_int_le_one _
        have hMm_1 : ‖Mn m‖ ≤ 1 :=
          norm_linForm2_le A₁ A₂ _ (norm_mul_one_mat_le hCr2_norm (hν_pow_norm m))
        calc ‖(2 : ℚ_[2]) ^ m / (m.factorial : ℚ_[2])‖ * ‖Mn m‖
            ≤ (1 / 2 : ℝ) * 1 :=
              mul_le_mul (norm_two_pow_div_factorial_le_half (by omega)) hMm_1
                (norm_nonneg _) (by positivity)
          _ < f.gaussNorm norm 1 := by linarith
    · intro q₀ hq₀
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq₀
      rw [Finset.mem_filter] at hn
      have hdiv : r + 4 * (n / 4) = n := by
        rw [← hn.2, add_comm, Nat.div_add_mod]
      rw [hdiv]
      exact hT n hn.1
  have hc0 := cubicCompanion_pow_col0 (2 * p + 1) (2 * q + 1) 0
  have hc1 := cubicCompanion_pow_col0 (2 * p + 1) (2 * q + 1) 1
  have hc2 := cubicCompanion_pow_col0 (2 * p + 1) (2 * q + 1) 2
  have hc3 := cubicCompanion_pow_col0 (2 * p + 1) (2 * q + 1) 3
  have hl0 : linFormZ A₁ A₂ (C ^ 0) = 0 := by
    simp only [C, linFormZ, hc0.2.1, hc0.2.2, recVec]; ring
  have hl1 : linFormZ A₁ A₂ (C ^ 1) = A₁ := by
    simp only [C, linFormZ, hc1.2.1, hc1.2.2, recVec]; ring
  have hl2 : linFormZ A₁ A₂ (C ^ 2) = A₂ := by
    simp only [C, linFormZ, hc2.2.1, hc2.2.2, recVec]; ring
  have hl3_dvd : ((2 : ℤ) ∣ linFormZ A₁ A₂ (C ^ 3)) ↔ ((2 : ℤ) ∣ (A₂ - A₁)) := by
    have hl3 : linFormZ A₁ A₂ (C ^ 3) = 2 * (-q * A₁ + p * A₂) + (A₂ - A₁) := by
      simp only [C, linFormZ, hc3.2.1, hc3.2.2, recVec]; ring
    rw [hl3]
    constructor
    · intro h
      have hsub := dvd_sub h (dvd_mul_right (2 : ℤ) (-q * A₁ + p * A₂))
      simpa using hsub
    · intro h
      exact dvd_add (dvd_mul_right (2 : ℤ) (-q * A₁ + p * A₂)) h
  have hsum4 : ∑ r ∈ Finset.range 4,
      (if (2 : ℤ) ∣ linFormZ A₁ A₂ (C ^ r) then 2 else 0) ≤ 4 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hl0, hl1, hl2, hl3_dvd,
      dvd_zero, ↓reduceIte]
    split_ifs <;> omega
  exact hT_card.trans ((Finset.sum_le_sum fun r hr ↦ hub_each r (Finset.mem_range.mp hr)).trans
    (hsum4.trans (by decide)))

/-- **Dyadic Skolem--Delone--Nagell bound for companion cubic recurrences**:
for any `P Q A₁ A₂ : ℤ` with `A₁, A₂` not both even such that the linear recurrence
`n ↦ A₁ * (cubicCompanion P Q ^ n) 1 0 + A₂ * (cubicCompanion P Q ^ n) 2 0` does not vanish on all
three initial terms `q ∈ {0, 1, 2}` of any arithmetic progression `r + M * q` (`0 < M`, `r < M`),
every finite set `T : Finset ℕ` of zeros of this recurrence satisfies `T.card ≤ 5`. -/
theorem card_cubicCompanion_zeros_le_five {P Q A₁ A₂ : ℤ}
    (hA : ¬ ((2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₂))
    (hnz : ∀ M : ℕ, 0 < M → ∀ r < M,
      ∃ q < 3, A₁ * (cubicCompanion P Q ^ (r + M * q)) 1 0 +
        A₂ * (cubicCompanion P Q ^ (r + M * q)) 2 0 ≠ 0)
    (T : Finset ℕ)
    (hT : ∀ n ∈ T, A₁ * (cubicCompanion P Q ^ n) 1 0 + A₂ * (cubicCompanion P Q ^ n) 2 0 = 0) :
    T.card ≤ 5 := by
  by_cases hPQ : Odd P ∧ Odd Q
  · exact ncard_zeros_le_five_caseB hPQ hA hnz T hT
  · exact ncard_zeros_le_five_caseA hPQ hA hnz T hT

end CaseBBound

end Matrix
